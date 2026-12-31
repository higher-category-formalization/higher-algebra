module

import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Operad.Examples
public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Operad.Generalized.Basic
public import HigherAlgebra.Quasicategory.RelativeProduct
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter6.SliceCounitSquares

/-!
# Relative products along inert morphisms

Let `q : X ⟶ N(Fin∗)` be a map from a quasicategory such that inert morphisms have coCartesian
lifts, and let `p : X ⟶ S` be an inner fibration. An object `x` over `⟨n⟩` has coCartesian edges
`x ⟶ x i` over the morphisms `ρ i : ⟨n⟩ ⟶ ⟨1⟩`. We say that `x` is an inert product relative to `p`
if these edges exhibit `x` as a product relative to `p` (`IsInertProduct`).

More generally, a family of inert morphisms `N ⟶ K j` is an inert partition if each ordinary element
of `N` is kept by exactly one of them (`FinitePointed.IsInertPartition`). If the targets of
coCartesian lifts `x ⟶ y j` of such a family are inert products, then `x` is an inert product if and
only if it is a product relative to `p` with the edges `x ⟶ y j`
(`isRelativeProduct_iff_isInertProduct`).

## Main results

* `HasInertProducts.hasRelativeLimitSquares`: if all objects are inert products relative to `p`,
  then squares of coCartesian edges over inert pushout squares are limits relative to `p`.
* `HasRelativeLimitSquares.hasInertProducts`: the converse holds if the objects over `⟨0⟩` are inert
  products. The proof is by induction on `n`, with the square of the inert morphisms from `⟨n + 1⟩`
  to `⟨n⟩`, `⟨1⟩` and `⟨0⟩`.
* `exists_isCocartesianSquare`: coCartesian edges `x ⟶ y`, `x ⟶ y'` and `y ⟶ w` over three sides of
  a commutative square of inert morphisms extend to a square of coCartesian edges.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits
  MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsSquareWithSides)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra

open FinitePointed (IsInert ρ)

namespace FinitePointed

/-- Inert morphisms `g j` with source `N` form an **inert partition** of `N` if each ordinary
element of `N` is kept by exactly one of them. -/
def IsInertPartition {N : FinitePointed.{u}} {J : Type u} {K : J → FinitePointed.{u}}
    (g : ∀ j, N ⟶ K j) : Prop :=
  (∀ j, IsInert (g j)) ∧ ∀ m : ULift.{u} (Fin N.arity), ∃! j, (g j).toFun (some m) ≠ none

variable {N : FinitePointed.{u}} {J : Type u} {K : J → FinitePointed.{u}} {g : ∀ j, N ⟶ K j}

/-- For an inert partition of `N`, the ordinary elements of `N` are the disjoint union of the
ordinary elements of the targets. -/
private theorem IsInertPartition.exists_equiv (h : IsInertPartition g) :
    ∃ α : (Σ j, ULift.{u} (Fin (K j).arity)) ≃ ULift.{u} (Fin N.arity),
      ∀ s, (g s.1).toFun (some (α s)) = some s.2 := by
  have key (s : Σ j, ULift.{u} (Fin (K j).arity)) : ∃ m, (g s.1).toFun (some m) = some s.2 := by
    obtain ⟨x, hx, -⟩ := h.1 s.1 s.2
    cases x with
    | none => exact absurd ((g s.1).map_point.symm.trans hx) (Option.some_ne_none _).symm
    | some m => exact ⟨m, hx⟩
  choose α hα using key
  refine ⟨Equiv.ofBijective α ⟨fun s t hst ↦ ?_, fun m ↦ ?_⟩, hα⟩
  · obtain ⟨j, i⟩ := s
    obtain ⟨j', i'⟩ := t
    obtain rfl : j = j' := (h.2 (α ⟨j, i⟩)).unique ((hα ⟨j, i⟩).trans_ne (Option.some_ne_none _))
      (by rw [hst]; exact (hα ⟨j', i'⟩).trans_ne (Option.some_ne_none _))
    have h₁ := (hα ⟨j, i⟩).symm.trans (hst ▸ hα ⟨j, i'⟩)
    rw [show i = i' from Option.some.inj h₁]
  · obtain ⟨j, hj, -⟩ := h.2 m
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hj
    exact ⟨⟨j, i⟩, Option.some.inj ((h.1 j i).unique (hα ⟨j, i⟩) hi)⟩

/-- The composite of two inert morphisms is inert. -/
theorem IsInert.comp {L M N : FinitePointed.{u}} {f : L ⟶ M} {g : M ⟶ N} (hf : IsInert f)
    (hg : IsInert g) : IsInert (f ≫ g) :=
  inert.comp_mem f g hf hg

/-- The morphism `ρ N i` keeps an ordinary element `j` if and only if `j = i`. -/
private theorem ρ_ne_none_iff (i j : ULift.{u} (Fin N.arity)) :
    (ρ N i).toFun (some j) ≠ none ↔ j = i := by
  rw [ρ_toFun]
  split_ifs with h
  · exact iff_of_true (Option.some_ne_none _) (Option.some.inj h)
  · exact iff_of_false (fun h ↦ h rfl) fun h' ↦ h (congrArg some h')

/-- The targets of the inert partition `inertComplement k`. -/
private def inertComplementObj {M N : FinitePointed.{u}} (k : M ⟶ N)
    (o : Option {j : ULift.{u} (Fin M.arity) // k.toFun (some j) = none}) : FinitePointed.{u} :=
  o.elim N fun _ ↦ obj 1

/-- An inert morphism `k` together with the morphisms `ρ M j` for the ordinary elements `j` that `k`
sends to the base point. -/
private def inertComplement {M N : FinitePointed.{u}} (k : M ⟶ N) (o) :
    M ⟶ inertComplementObj k o :=
  match o with
  | none => k
  | some j => ρ M j.1

private theorem isInertPartition_inertComplement {M N : FinitePointed.{u}} {k : M ⟶ N}
    (hk : IsInert k) : IsInertPartition (inertComplement k) := by
  refine ⟨fun o ↦ ?_, fun m ↦ ?_⟩
  · cases o with
    | none => exact hk
    | some j => exact isInert_ρ M j.1
  · by_cases h : k.toFun (some m) = none
    · refine ⟨some ⟨m, h⟩, (ρ_ne_none_iff _ _).2 rfl, fun o ho ↦ ?_⟩
      cases o with
      | none => exact absurd h ho
      | some j => exact congrArg some (Subtype.ext ((ρ_ne_none_iff _ _).1 ho).symm)
    · refine ⟨none, h, fun o ho ↦ ?_⟩
      cases o with
      | none => rfl
      | some j => exact absurd ((ρ_ne_none_iff _ _).1 ho ▸ j.2) h

/-- The morphisms with source the corner `M` of an inert pushout square: the morphism `f`, and the
composites of `g` with the morphisms `ρ M' j` for the elements `j` that are not kept by `k`. -/
private def inertSquarePartition {M N M' N' : FinitePointed.{u}} (f : M ⟶ N) (g : M ⟶ M')
    (k : M' ⟶ N') (o : Option {j : ULift.{u} (Fin M'.arity) // k.toFun (some j) = none}) :
    M ⟶ o.elim N fun _ ↦ obj 1 :=
  match o with
  | none => f
  | some j => g ≫ ρ M' j.1

private theorem IsInertPushoutSquare.isInertPartition {M N M' N' : FinitePointed.{u}} {f : M ⟶ N}
    {g : M ⟶ M'} {h : N ⟶ N'} {k : M' ⟶ N'} (H : IsInertPushoutSquare f g h k) :
    IsInertPartition (inertSquarePartition f g k) := by
  obtain ⟨w, hf, hg, -, -, H⟩ := H
  have w' (m : ULift.{u} (Fin M.arity)) : h.toFun (f.toFun (some m)) = k.toFun (g.toFun (some m)) :=
    congrArg (fun t : M ⟶ N' ↦ t.toFun (some m)) w
  refine ⟨fun o ↦ ?_, fun m ↦ ?_⟩
  · cases o with
    | none => exact hf
    | some j => exact hg.comp (isInert_ρ M' j.1)
  · have key (j : ULift.{u} (Fin M'.arity)) :
        (g ≫ ρ M' j).toFun (some m) ≠ none ↔ g.toFun (some m) = some j := by
      rw [Option.ne_none_iff_exists']
      exact ⟨fun ⟨a, ha⟩ ↦ (comp_ρ_toFun_eq_some_iff g j a _).1 ha,
        fun h ↦ ⟨⟨0⟩, (comp_ρ_toFun_eq_some_iff g j ⟨0⟩ _).2 h⟩⟩
    by_cases hm : f.toFun (some m) = none
    · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 ((H m).1.resolve_left (not_not.2 hm))
      have hj' : k.toFun (some j) = none := by
        rw [← hj, ← w', hm]
        exact h.map_point
      refine ⟨some ⟨j, hj'⟩, (key j).2 hj, fun o ho ↦ ?_⟩
      cases o with
      | none => exact absurd hm ho
      | some i =>
        have h : i = ⟨j, hj'⟩ := Subtype.ext (Option.some.inj (((key i.1).1 ho).symm.trans hj))
        rw [h]
    · refine ⟨none, hm, fun o ho ↦ ?_⟩
      cases o with
      | none => rfl
      | some i =>
        have hi := (key i.1).1 ho
        exact absurd ((w' m).trans ((congrArg k.toFun hi).trans i.2))
          ((H m).2 hm (hi.trans_ne (Option.some_ne_none _)))

end FinitePointed

namespace Operad

open FinitePointed (IsInertPartition)

variable {X S : SSet.{u}} (p : X ⟶ S) (q : X ⟶ FinitePointed.nerve.{u})

/-- The object `x` over `N` is a product relative to `p` with the edges `x ⟶ z i`, whenever these
are coCartesian lifts of the morphisms `ρ N i`. -/
def IsInertProduct (N : FinitePointed.{u}) (x : X _⦋0⦌) : Prop :=
  ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge x (z i)),
    (∀ i, IsCocartesianLift q (e i) (ρ N i)) →
      IsRelativeProduct p x fun i ↦ SSet.yonedaEquiv.symm (e i).edge

variable {p q} [X.Quasicategory] [S.Quasicategory] [InnerFibration p]
  {N : FinitePointed.{u}} {J : Type u} {K : J → FinitePointed.{u}} {g : ∀ j, N ⟶ K j}
  {x : X _⦋0⦌}

/-- Whether coCartesian lifts of given morphisms form a relative product does not depend on the
choice of the lifts. -/
theorem isRelativeProduct_iff_of_isCocartesianLift {y y' : J → X _⦋0⦌} {e : ∀ j, Edge x (y j)}
    {e' : ∀ j, Edge x (y' j)} (he : ∀ j, IsCocartesianLift q (e j) (g j))
    (he' : ∀ j, IsCocartesianLift q (e' j) (g j)) :
    IsRelativeProduct p x (fun j ↦ SSet.yonedaEquiv.symm (e j).edge) ↔
      IsRelativeProduct p x fun j ↦ SSet.yonedaEquiv.symm (e' j).edge := by
  choose k hk τ _ using fun j ↦ (he j).exists_invStruct (he' j)
  exact isRelativeProduct_iff_of_invStruct hk fun j ↦ (τ j).some

/-- **Partitions of inert products.** Let `g j : N ⟶ K j` be an inert partition and `e j : x ⟶ y j`
coCartesian lifts such that the objects `y j` are products along their edges over the morphisms
`ρ (K j) i`. Then `x` is a product relative to `p` with the edges `e j` if and only if it is a
product along its edges over the morphisms `ρ N i`. -/
theorem isRelativeProduct_iff_isInertProduct (hq : HasInertLifts q) (hg : IsInertPartition g)
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N)
    {y : J → X _⦋0⦌} {e : ∀ j, Edge x (y j)} (he : ∀ j, IsCocartesianLift q (e j) (g j))
    (hy : ∀ j, IsInertProduct p q (K j) (y j)) :
    IsRelativeProduct p x (fun j ↦ SSet.yonedaEquiv.symm (e j).edge) ↔ IsInertProduct p q N x := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨α, hα⟩ := hg.exists_equiv
  choose w d hd using fun j i ↦
    hq (K j) _ (ρ (K j) i) (FinitePointed.isInert_ρ (K j) i) (y j) (he j).1.target
  choose c τ using fun j i ↦ exists_compStruct (e j) (d j i)
  have hc (s : Σ j, ULift.{u} (Fin (K j).arity)) : IsCocartesianLift q (c s.1 s.2) (ρ N (α s)) := by
    rw [← comp_ρ_eq (hg.1 s.1) (hα s)]
    exact ⟨(he s.1).1.comp (τ s.1 s.2).some (hd s.1 s.2).1,
      (isCocartesianEdge_iff_of_compStruct (τ s.1 s.2).some (he s.1).2).1 (hd s.1 s.2).2⟩
  have h₁ {a b : X _⦋0⦌} (e : Edge a b) :
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e.edge = SSet.const a := by
    rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  rw [isRelativeProduct_iff_sigma (y := y)
    (g := fun j i ↦ SSet.yonedaEquiv.symm (d j i).edge)
    (h := fun j i ↦ SSet.yonedaEquiv.symm (c j i).edge) (fun j ↦ h₁ _)
    (fun j ↦ by rw [(e j).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    (fun j i ↦ isCompositeTriangle_of_compStruct (τ j i).some) fun j ↦ hy j _ _ (hd j)]
  have key {z : ULift.{u} (Fin N.arity) → X _⦋0⦌} {b : ∀ i, Edge x (z i)}
      (hb : ∀ i, IsCocartesianLift q (b i) (ρ N i)) :
      IsRelativeProduct p x (fun s : Σ j, ULift.{u} (Fin (K j).arity) ↦
        SSet.yonedaEquiv.symm (c s.1 s.2).edge) ↔
          IsRelativeProduct p x fun i ↦ SSet.yonedaEquiv.symm (b i).edge := by
    rw [← isRelativeProduct_equiv α]
    exact isRelativeProduct_iff_of_isCocartesianLift hc fun s ↦ hb (α s)
  refine ⟨fun h z b hb ↦ (key hb).1 h, fun h ↦ ?_⟩
  choose z b hb using fun i ↦ hq N _ (ρ N i) (FinitePointed.isInert_ρ N i) x hx
  exact (key hb).2 (h z b hb)

section

omit [X.Quasicategory] [S.Quasicategory] [InnerFibration p]

/-- The morphism `ρ ⟨1⟩ i` is the identity. -/
private theorem ρ_one (i : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity)) :
    ρ (FinitePointed.obj 1) i = 𝟙 _ := by
  refine Pointed.Hom.ext (funext fun x ↦ Option.ext fun a ↦ ?_)
  have h (a b : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity)) : a = b :=
    ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  refine (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 _) i a x).trans ?_
  rw [h a i]

end

/-- Every object over `⟨1⟩` is a product along its edge over the identity. -/
private theorem isInertProduct_one {x : X _⦋0⦌} : IsInertProduct p q (FinitePointed.obj 1) x := by
  intro z e he
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let _ : Unique (ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity)) :=
    ⟨⟨⟨0⟩⟩, fun a ↦ ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)⟩
  refine isRelativeProduct_of_isCartesianEdge
    (by rw [(e _).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    (isCartesianEdge_of_invStruct p ?_)
  obtain ⟨h₁, h₂⟩ := he default
  refine nonempty_invStruct_of_isCocartesianEdge (p := q) _ h₂ ?_
  exact ⟨(Edge.InvStruct.invStructId _).ofEq (ρ_one default ▸ h₁ |>.trans
    (nerve.σ₀_mk₀_eq (FinitePointed.obj 1)).symm |>.symm)⟩

/-- **Squares and inert products.** Consider a square over an inert pushout square whose edges are
coCartesian lifts, and suppose that its vertices `y`, `y'` and `w` are products along their edges
over the morphisms `ρ`. Then the square is a limit relative to `p` if and only if the initial vertex
`x` is a product along its edges over the morphisms `ρ`. -/
theorem isRelativeLimitDiagram_square_iff_isInertProduct (hq : HasInertLifts q)
    {M N M' N' : FinitePointed.{u}} {f : M ⟶ N} {g : M ⟶ M'} {h : N ⟶ N'} {k : M' ⟶ N'}
    (H : FinitePointed.IsInertPushoutSquare f g h k) {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    {x y y' w : X _⦋0⦌} {a : Edge x y} {b : Edge x y'} {d : Edge y w} {e : Edge y' w}
    (hσ : IsSquareWithSides σ a b d e) (ha : IsCocartesianLift q a f) (hb : IsCocartesianLift q b g)
    (he : IsCocartesianLift q e k) (hy : IsInertProduct p q N y) (hy' : IsInertProduct p q M' y')
    (hw : IsInertProduct p q N' w) :
    IsRelativeLimitDiagram p (HigherToposTheory.horn22LeftConeIsoSquare.hom ≫ σ) ↔
      IsInertProduct p q M x := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let A := {j : ULift.{u} (Fin M'.arity) // k.toFun (some j) = none}
  choose z c hc using fun j : A ↦ hq M' _ (ρ M' j.1) (FinitePointed.isInert_ρ M' j.1) y'
    hb.1.target
  choose c' τ using fun j : A ↦ exists_compStruct b (c j)
  -- the family of edges out of `y'`
  let Z (v : X _⦋0⦌) (o : Option A) : X _⦋0⦌ := o.elim v z
  let d' (o : Option A) : Edge y' (Z w o) := match o with
    | none => e
    | some j => c j
  let g' (o : Option A) : Edge x (Z y o) := match o with
    | none => a
    | some j => c' j
  have hd' (o) : IsCocartesianLift q (d' o) (FinitePointed.inertComplement k o) := by
    cases o with
    | none => exact he
    | some j => exact hc j
  have hg' (o) : IsCocartesianLift q (g' o) (FinitePointed.inertSquarePartition f g k o) := by
    cases o with
    | none => exact ha
    | some j => exact ⟨hb.1.comp (τ j).some (hc j).1,
        (isCocartesianEdge_iff_of_compStruct (τ j).some hb.2).1 (hc j).2⟩
  have h₁ := (isRelativeProduct_iff_isInertProduct (p := p) hq
    (FinitePointed.isInertPartition_inertComplement H.2.2.2.2.1) hb.1.target hd' fun o ↦ by
      cases o with
      | none => exact hw
      | some j => exact isInertProduct_one).2 hy'
  have h₂ := isRelativeProduct_iff_isInertProduct (p := p) hq H.isInertPartition ha.1.source hg'
    fun o ↦ by
      cases o with
      | none => exact hy
      | some j => exact isInertProduct_one
  rw [← h₂]
  refine isRelativeLimitDiagram_square_iff σ (y' := y') ?_ ?_ hσ.right h₁ hσ.left fun j ↦ ?_
  · refine (congrArg (stdSimplex.δ 1 ≫ ·) hσ.left.symm).trans ?_
    rw [a.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · refine (congrArg (stdSimplex.δ 0 ≫ ·) hσ.top.symm).trans ?_
    rw [b.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · exact (congrArg (HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle · _ _)
      hσ.top).mp (isCompositeTriangle_of_compStruct (τ j).some)

/-! ### CoCartesian squares -/

omit [S.Quasicategory] [InnerFibration p] in
/-- Three coCartesian lifts of inert morphisms over a commutative square extend to a square of
coCartesian lifts. -/
theorem exists_isCocartesianSquare (hq : HasInertLifts q) {M N M' N' : FinitePointed.{u}}
    {f : M ⟶ N} {g : M ⟶ M'} {h : N ⟶ N'} {k : M' ⟶ N'} (H : f ≫ h = g ≫ k) (hk : IsInert k)
    {x y y' w : X _⦋0⦌} {a : Edge x y} {b : Edge x y'} {d : Edge y w}
    (ha : IsCocartesianLift q a f) (hb : IsCocartesianLift q b g) (hd : IsCocartesianLift q d h) :
    ∃ (e : Edge y' w) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X), IsCocartesianLift q e k ∧
      IsSquareWithSides σ a b d e := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨w', e₀, he₀⟩ := hq M' N' k hk y' hb.1.target
  obtain ⟨c, ⟨s⟩⟩ := exists_compStruct a d
  obtain ⟨c₀, ⟨t₀⟩⟩ := exists_compStruct b e₀
  have hc : IsCocartesianLift q c (f ≫ h) :=
    ⟨ha.1.comp s hd.1, (isCocartesianEdge_iff_of_compStruct s ha.2).1 hd.2⟩
  have hc₀ : IsCocartesianLift q c₀ (f ≫ h) :=
    ⟨H ▸ hb.1.comp t₀ he₀.1, (isCocartesianEdge_iff_of_compStruct t₀ hb.2).1 he₀.2⟩
  obtain ⟨r, -, ⟨t⟩, hr⟩ := hc₀.exists_invStruct hc
  obtain ⟨e, ⟨v⟩⟩ := exists_compStruct e₀ r
  have t' : Nonempty (Edge.CompStruct b e c) := by
    rw [nonempty_compStruct_iff, ← HomotopyCategory.homMk_comp_homMk v, ← Category.assoc,
      HomotopyCategory.homMk_comp_homMk t₀, HomotopyCategory.homMk_comp_homMk t]
  obtain ⟨σ, hσ⟩ := HigherToposTheory.SliceClassification.exists_square_of_comp_eq a b d e
    ((HomotopyCategory.homMk_comp_homMk s).trans (HomotopyCategory.homMk_comp_homMk t'.some).symm)
  refine ⟨e, σ, ⟨by simpa using he₀.1.comp v hr, ?_⟩, hσ⟩
  exact (isCocartesianEdge_iff_of_compStruct t'.some hb.2).2 hc.2

omit [X.Quasicategory] in
/-- A square lies over a square of `N(Fin∗)` with given edges if and only if its edges do. -/
theorem isSquareOf_comp_iff {M N M' N' : FinitePointed.{u}} {f : M ⟶ N} {g : M ⟶ M'}
    {h : N ⟶ N'} {k : M' ⟶ N'} {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} {x y y' w : X _⦋0⦌}
    {a : Edge x y} {b : Edge x y'} {d : Edge y w} {e : Edge y' w}
    (hσ : IsSquareWithSides σ a b d e) : IsSquareOf f g h k (σ ≫ q) ↔
      EdgeOver q a f ∧ EdgeOver q b g ∧ EdgeOver q d h ∧ EdgeOver q e k := by
  rw [← symm_edge_comp_eq_nerveEdge_iff, ← symm_edge_comp_eq_nerveEdge_iff,
    ← symm_edge_comp_eq_nerveEdge_iff, ← symm_edge_comp_eq_nerveEdge_iff, hσ.left, hσ.top,
    hσ.bottom, hσ.right]
  exact Iff.rfl

variable (p q) in
/-- Every object is a product relative to `p` along its edges over the morphisms `ρ N i`. -/
def HasInertProducts : Prop :=
  ∀ (N : FinitePointed.{u}) (x : X _⦋0⦌), q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
    IsInertProduct p q N x

/-- If every object is a product relative to `p` along its edges over the morphisms `ρ N i`, then
coCartesian squares over inert pushout squares are limits relative to `p`. -/
theorem HasInertProducts.hasRelativeLimitSquares (hq : HasInertLifts q)
    (hp : HasInertProducts p q) : HasRelativeLimitSquares p q := by
  rintro M N M' N' f g h k H _ σ hσ rfl ha hb hd he
  obtain ⟨a, b, d, e, hσ'⟩ := Limits.exists_isSquareWithSides σ
  obtain ⟨ha', hb', hd', he'⟩ := (isSquareOf_comp_iff hσ').1 hσ
  exact (isRelativeLimitDiagram_square_iff_isInertProduct hq H hσ' ⟨ha', hσ'.left ▸ ha⟩
    ⟨hb', hσ'.top ▸ hb⟩ ⟨he', hσ'.right ▸ he⟩
    (hp _ _ ha'.target) (hp _ _ hb'.target) (hp _ _ he'.target)).2 (hp _ _ ha'.source)

end Operad

namespace FinitePointed

/-- The morphism `⟨n + 1⟩ ⟶ ⟨n⟩` that sends the last element to the base point. -/
def dropLast (n : ℕ) : obj.{u} (n + 1) ⟶ obj n :=
  ⟨fun x ↦ x.bind fun i ↦ if h : i.down.val < n then some ⟨⟨i.down.val, h⟩⟩ else none, rfl⟩

/-- The morphism to `⟨0⟩`. -/
def toZero (N : FinitePointed.{u}) : N ⟶ obj 0 :=
  ⟨fun _ ↦ none, rfl⟩

/-- The morphism to `⟨0⟩` is inert. -/
theorem isInert_toZero (N : FinitePointed.{u}) : IsInert (toZero N) :=
  fun i ↦ i.down.elim0

/-- The last ordinary element of `⟨n + 1⟩`. -/
abbrev last (n : ℕ) : ULift.{u} (Fin (obj.{u} (n + 1)).arity) := ⟨Fin.last n⟩

theorem dropLast_toFun_eq_some_iff {n : ℕ} (i : ULift.{u} (Fin (obj.{u} n).arity))
    (x : Option (ULift.{u} (Fin (obj.{u} (n + 1)).arity))) :
    (dropLast n).toFun x = some i ↔ x = some ⟨i.down.castSucc⟩ := by
  cases x with
  | none => exact iff_of_false (Option.some_ne_none _).symm (Option.some_ne_none _).symm
  | some j =>
    change (if h : j.down.val < n then some _ else none) = some i ↔ _
    split_ifs with h
    · rw [Option.some_inj, Option.some_inj, ULift.ext_iff, ULift.ext_iff, Fin.ext_iff, Fin.ext_iff]
      rfl
    · refine iff_of_false not_false fun h' ↦ h ?_
      rw [Option.some.inj h']
      exact i.down.isLt

theorem isInert_dropLast (n : ℕ) : IsInert (dropLast.{u} n) :=
  fun i ↦ ⟨_, (dropLast_toFun_eq_some_iff i _).2 rfl,
    fun _ h ↦ (dropLast_toFun_eq_some_iff i _).1 h⟩

/-- The set `⟨n + 1⟩` is the disjoint union of `⟨n⟩` and the last element. -/
theorem isInertPushoutSquare_dropLast (n : ℕ) :
    IsInertPushoutSquare (dropLast.{u} n) (ρ (obj (n + 1)) (last n)) (toZero _) (toZero _) := by
  refine ⟨rfl, isInert_dropLast n, isInert_ρ _ _, isInert_toZero _, isInert_toZero _, fun i ↦ ?_⟩
  have h : (dropLast.{u} n).toFun (some i) ≠ none ↔ i ≠ last n := by
    rw [Option.ne_none_iff_exists']
    refine ⟨?_, fun hi ↦ ⟨⟨i.down.castPred fun h ↦ hi (ULift.down_injective h)⟩,
      (dropLast_toFun_eq_some_iff _ _).2 ?_⟩⟩
    · rintro ⟨a, ha⟩ rfl
      exact (Fin.castSucc_lt_last a.down).ne (congrArg ULift.down
        (Option.some.inj ((dropLast_toFun_eq_some_iff _ _).1 ha))).symm
    · exact congrArg some (ULift.down_injective
        (Fin.castSucc_castPred i.down fun h ↦ hi (ULift.down_injective h)).symm)
  rw [h, ρ_ne_none_iff]
  exact ⟨ne_or_eq _ _, fun h h' ↦ absurd h' h⟩

end FinitePointed

namespace Operad

variable {X S : SSet.{u}} {p : X ⟶ S} {q : X ⟶ FinitePointed.nerve.{u}} [X.Quasicategory]
  [S.Quasicategory] [InnerFibration p]

/-- Suppose that coCartesian squares over inert pushout squares are limits relative to `p`, and that
the objects over `⟨0⟩` are products relative to `p` of the empty family. Then every object is a
product relative to `p` along its edges over the morphisms `ρ N i`. -/
theorem HasRelativeLimitSquares.hasInertProducts (hq : HasInertLifts q)
    (h : HasRelativeLimitSquares p q) (h₀ : ∀ w : X _⦋0⦌,
      q.app (op ⦋0⦌) w = ComposableArrows.mk₀ (FinitePointed.obj 0) →
        IsInertProduct p q (FinitePointed.obj 0) w) : HasInertProducts p q := by
  rintro ⟨n⟩
  induction n with
  | zero => exact h₀
  | succ n ih =>
    intro x hx
    have H := FinitePointed.isInertPushoutSquare_dropLast.{u} n
    obtain ⟨y, a, ha⟩ := hq _ _ _ H.2.1 x hx
    obtain ⟨y', b, hb⟩ := hq _ _ _ H.2.2.1 x hx
    obtain ⟨w, d, hd⟩ := hq _ _ _ H.2.2.2.1 y ha.1.target
    obtain ⟨e, σ, he, hσ⟩ := exists_isCocartesianSquare hq H.1 H.2.2.2.2.1 ha hb hd
    refine (isRelativeLimitDiagram_square_iff_isInertProduct hq H hσ ha hb he (ih y ha.1.target)
      isInertProduct_one (h₀ w hd.1.target)).1 (h _ _ _ _ _ _ _ _ H _ σ
        ((isSquareOf_comp_iff hσ).2 ⟨ha.1, hb.1, hd.1, he.1⟩) rfl ?_ ?_ ?_ ?_)
    · exact (congrArg (IsCocartesianEdge q) hσ.left).mp ha.2
    · exact (congrArg (IsCocartesianEdge q) hσ.top).mp hb.2
    · exact (congrArg (IsCocartesianEdge q) hσ.bottom).mp hd.2
    · exact (congrArg (IsCocartesianEdge q) hσ.right).mp he.2

end Operad

end HigherAlgebra
