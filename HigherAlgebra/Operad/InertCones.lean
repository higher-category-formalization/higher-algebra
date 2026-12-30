module

public import HigherAlgebra.MarkedSimplicialSet.MarkedCones
public import HigherAlgebra.Operad.DirectSum
public import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Marked cones over the inert morphisms to `⟨1⟩`

Let `inertEdges` be the set of edges of `N(Fin∗)` given by inert morphisms. An object `Z` of
`MarkedOver inertEdges` is a marked simplicial set over `N(Fin∗)` whose marked edges have inert
image. For a finite pointed set `N` the morphisms `ρ N i` form a cone `inertCone N` in `N(Fin∗)`.

Let `Z` be local for the left marked anodyne maps. This means that `Z ⟶ N(Fin∗)` is an inner
fibration such that inert morphisms have coCartesian lifts, and that the marked edges are the inert
edges (`isLocal_leftMarkedAnodyneOver_iff_hasInertLifts`). A marked cone over `inertCone N` in `Z`
is then the same as an object over `N` that is a direct sum of objects over `⟨1⟩`. This translates
the remaining conditions of an ∞-operad.

* All marked cones over the cones `inertCone N` are relative limits if and only if mapping spaces
  decompose as products (`hasMarkedLimits_inertCone_iff`). This uses the criterion for relative
  limits over the nerve of a category.
* All families of objects over `⟨1⟩` extend to marked cones if and only if they have direct sums
  (`liftsMarkedCones_inertCone_iff`).

Let `F : X ⟶ Y` be a map between local objects with the right lifting property for the left marked
anodyne maps. If `Y` satisfies the first condition and `X` the second one, then `F` lifts marked
cones over `inertCone N` (`liftsMarkedCones_inertCone_of_isLocal`). To see this, choose any marked
cone in `X` that extends the given family. Its image in `Y` and the given cone are direct sums of
the same family, so they differ by an invertible edge. A lift of this edge changes the chosen cone
into one with the correct image.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge isIso_homMk_iff_nonempty_invStruct nerveEdge
  simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConePoint)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open scoped Simplicial

universe u

namespace HigherAlgebra

open FinitePointed (IsInert ρ isInert_ρ)

/-- An isomorphism of finite pointed sets is inert. -/
theorem FinitePointed.isInert_of_isIso {M N : FinitePointed.{u}} (f : M ⟶ N) [IsIso f] :
    IsInert f := by
  have h₁ (x) : (inv f).toFun (f.toFun x) = x :=
    congrArg (fun g : M ⟶ M ↦ g.toFun x) (IsIso.hom_inv_id f)
  have h₂ (x) : f.toFun ((inv f).toFun x) = x :=
    congrArg (fun g : N ⟶ N ↦ g.toFun x) (IsIso.inv_hom_id f)
  exact fun i ↦ ⟨(inv f).toFun (some i), h₂ _, fun y hy ↦ by rw [← hy, h₁]⟩

namespace Operad

/-- The edges of the nerve of the category of finite pointed sets given by inert morphisms. -/
def inertEdges : Set ((Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :=
  {e | ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ IsInert f}

/-- Invertible edges are inert. -/
theorem mem_inertEdges_of_invStruct ⦃s t : FinitePointed.nerve.{u} _⦋0⦌⦄ (e : Edge s t)
    (h : Nonempty e.InvStruct) : SSet.yonedaEquiv.symm e.edge ∈ inertEdges.{u} := by
  obtain ⟨I⟩ := h
  have hs : s = ComposableArrows.mk₀ (s.obj 0) := ComposableArrows.ext₀ rfl
  have ht : t = ComposableArrows.mk₀ (t.obj 0) := ComposableArrows.ext₀ rfl
  obtain ⟨f, hf⟩ := exists_edgeOver (p := 𝟙 FinitePointed.nerve.{u}) e hs ht
  obtain ⟨g, hg⟩ := exists_edgeOver (p := 𝟙 FinitePointed.nerve.{u}) I.inv ht hs
  have : IsIso f := ⟨g, (hf.comp I.homInvId hg).unique (EdgeOver.id hs),
    (hg.comp I.invHomId hf).unique (EdgeOver.id ht)⟩
  exact ⟨_, _, f, congrArg SSet.yonedaEquiv.symm hf, FinitePointed.isInert_of_isIso f⟩

/-- Degenerate edges are inert. -/
theorem const_mem_inertEdges (s : FinitePointed.nerve.{u} _⦋0⦌) : SSet.const s ∈ inertEdges.{u} :=
  ⟨s.obj 0, s.obj 0, 𝟙 _, (Equiv.eq_symm_apply _).2 (ComposableArrows.ext₁ rfl rfl
    ((s.map_id 0).trans (Category.comp_id _).symm)), FinitePointed.isInert_of_isIso _⟩

private theorem δ_one_nerveEdge {M N : FinitePointed.{u}} (f : M ⟶ N) :
    stdSimplex.δ 1 ≫ nerveEdge f = SSet.const (ComposableArrows.mk₀ M) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp]
  exact (congrArg (FinitePointed.nerve.{u}.δ 1) (Equiv.apply_symm_apply _ _)).trans
    ((ComposableArrows.ext₀ rfl).trans
      (SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _).symm)

private theorem δ_zero_nerveEdge {M N : FinitePointed.{u}} (f : M ⟶ N) :
    stdSimplex.δ 0 ≫ nerveEdge f = SSet.const (ComposableArrows.mk₀ N) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp]
  exact (congrArg (FinitePointed.nerve.{u}.δ 0) (Equiv.apply_symm_apply _ _)).trans
    ((ComposableArrows.ext₀ rfl).trans
      (SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _).symm)

/-! ### Local objects -/

variable {Z : MarkedOver inertEdges.{u}}

private theorem hasInertLifts_iff {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    HasInertLifts p ↔ ∀ (x : (Δ[0] : SSet.{u}) ⟶ X), ∀ e ∈ inertEdges.{u},
      stdSimplex.δ 1 ≫ e = x ≫ p → ∃ e', IsInertEdge p e' ∧
        stdSimplex.δ 1 ≫ e' = x ∧ e' ≫ p = e := by
  constructor
  · rintro h x _ ⟨M, N, f, rfl, hf⟩ hx
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
    obtain ⟨y, e, he, hc⟩ := h M N f hf x (by
      rw [δ_one_nerveEdge, SSet.yonedaEquiv_symm_comp] at hx
      exact SSet.yonedaEquiv.symm.injective (hx.symm.trans (SSet.yonedaEquiv_symm_zero _).symm))
    have he' := (symm_edge_comp_eq_nerveEdge_iff e f).2 he
    refine ⟨_, ⟨⟨M, N, f, he', hf⟩, hc⟩, ?_, he'⟩
    rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · intro h M N f hf x hx
    obtain ⟨e, he, h₁, h₂⟩ := h (SSet.yonedaEquiv.symm x) (nerveEdge f) ⟨M, N, f, rfl, hf⟩ (by
      rw [δ_one_nerveEdge, SSet.yonedaEquiv_symm_comp, hx]
      exact (SSet.yonedaEquiv_symm_zero _).symm)
    let e' : Edge x (X.δ 0 (SSet.yonedaEquiv e)) := Edge.mk (SSet.yonedaEquiv e) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]) rfl
    have he' : SSet.yonedaEquiv.symm e'.edge = e := Equiv.symm_apply_apply _ _
    refine ⟨_, e', (symm_edge_comp_eq_nerveEdge_iff e' f).1 ?_, ?_⟩
    · rw [he', h₂]
    · rw [he']
      exact he.2

/-- An object is local for the left marked anodyne maps if and only if its map to `N(Fin∗)` is an
inner fibration, its marked edges are the inert edges, and inert morphisms have coCartesian
lifts. -/
theorem isLocal_leftMarkedAnodyneOver_iff_hasInertLifts [HasTerminal (MarkedOver inertEdges.{u})] :
    IsLocal (leftMarkedAnodyneOver inertEdges) Z ↔ InnerFibration Z.obj.hom.hom ∧
      Z.obj.left.marked = {e | IsInertEdge Z.obj.hom.hom e} ∧ HasInertLifts Z.obj.hom.hom := by
  rw [isLocal_leftMarkedAnodyneOver_iff_isCocartesianEdge const_mem_inertEdges, hasInertLifts_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun h ↦ by rw [h]; rfl

/-! ### The cones -/

-- The left cone over the discrete simplicial set on `J`.
local notation "C(" J ")" => simplicialLeftCone (nerve (Discrete J))

-- The cone point of the left cone over the discrete simplicial set on `J`.
local notation "pt(" J ")" => NatTrans.app simplicialLeftConePoint (nerve (Discrete J))

-- The inclusion of the discrete simplicial set on `J` into its left cone.
local notation "incl(" J ")" => NatTrans.app simplicialLeftConeDiagram (nerve (Discrete J))

section

variable {J : Type u} {X : SSet.{u}}

private theorem eq_const (x : (Δ[0] : SSet.{u}) ⟶ X) : x = SSet.const (SSet.yonedaEquiv x) :=
  SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm

private theorem δ_one_leg_comp (j : J) (c : C(J) ⟶ X) :
    stdSimplex.δ 1 ≫ discreteConeLeg j ≫ c = pt(J) ≫ c :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (δ_one_discreteConeLeg j))

private theorem δ_zero_leg_comp (j : J) (c : C(J) ⟶ X) :
    stdSimplex.δ 0 ≫ discreteConeLeg j ≫ c = discreteVertex j ≫ incl(J) ≫ c :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ c) (δ_zero_discreteConeLeg j)).trans (Category.assoc _ _ _))

/-- Two cones are equal if their cone points and all their legs are equal. -/
private theorem cone_hom_ext {c c' : C(J) ⟶ X} (h : pt(J) ≫ c = pt(J) ≫ c')
    (h' : ∀ j, discreteConeLeg j ≫ c = discreteConeLeg j ≫ c') : c = c' :=
  (existsUnique_discreteCone _ (fun j ↦ discreteConeLeg j ≫ c') fun j ↦
    (δ_one_leg_comp j c').trans (eq_const _)).unique ⟨h.trans (eq_const _), h'⟩
      ⟨eq_const _, fun _ ↦ rfl⟩

/-- Two maps from the discrete simplicial set on `J` are equal if they agree on all vertices. -/
private theorem nerve_hom_ext {a b : nerve (Discrete J) ⟶ X}
    (h : ∀ j, discreteVertex j ≫ a = discreteVertex j ≫ b) : a = b :=
  Cofan.IsColimit.hom_ext (nonempty_isColimit_discreteVertex J).some _ _ h

end

private theorem exists_inertCone (N : FinitePointed.{u}) :
    ∃ c : C(ULift.{u} (Fin N.arity)) ⟶ FinitePointed.nerve.{u},
      pt(_) ≫ c = SSet.const (ComposableArrows.mk₀ N) ∧
        ∀ i, discreteConeLeg i ≫ c = nerveEdge (ρ N i) :=
  (existsUnique_discreteCone _ _ fun i ↦ δ_one_nerveEdge (ρ N i)).exists

/-- The cone in `N(Fin∗)` with cone point `N` and legs `ρ N i`. -/
@[no_expose] noncomputable def inertCone (N : FinitePointed.{u}) :
    C(ULift.{u} (Fin N.arity)) ⟶ FinitePointed.nerve.{u} :=
  (exists_inertCone N).choose

/-- The cone point of `inertCone N` is `N`. -/
theorem point_inertCone (N : FinitePointed.{u}) :
    pt(_) ≫ inertCone N = SSet.const (ComposableArrows.mk₀ N) :=
  (exists_inertCone N).choose_spec.1

/-- The legs of `inertCone N` are the morphisms `ρ N i`. -/
theorem leg_inertCone (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
    discreteConeLeg i ≫ inertCone N = nerveEdge (ρ N i) :=
  (exists_inertCone N).choose_spec.2 i

/-- The legs of `inertCone N` are inert. -/
theorem leg_inertCone_mem (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
    discreteConeLeg i ≫ inertCone N ∈ inertEdges.{u} :=
  ⟨_, _, _, leg_inertCone N i, isInert_ρ N i⟩

private theorem vertex_inertCone (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
    discreteVertex i ≫ incl(_) ≫ inertCone N =
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) := by
  rw [← δ_zero_leg_comp, leg_inertCone, δ_zero_nerveEdge]

/-! ### Marked cones and direct sums -/

section

variable {N : FinitePointed.{u}} {X : SSet.{u}}

/-- The leg of a cone as an edge. -/
private noncomputable def legEdge (c : C(ULift.{u} (Fin N.arity)) ⟶ X) (i) :
    Edge (SSet.yonedaEquiv (pt(_) ≫ c)) (SSet.yonedaEquiv (discreteVertex i ≫ incl(_) ≫ c)) :=
  Edge.mk (SSet.yonedaEquiv (discreteConeLeg i ≫ c))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, δ_one_leg_comp])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, δ_zero_leg_comp])

private theorem legEdge_symm (c : C(ULift.{u} (Fin N.arity)) ⟶ X) (i) :
    SSet.yonedaEquiv.symm (legEdge c i).edge = discreteConeLeg i ≫ c := Equiv.symm_apply_apply _ _

variable (hZ : Z.obj.left.marked = {e | IsInertEdge Z.obj.hom.hom e})
include hZ

/-- A marked cone is a direct sum. -/
private theorem isDirectSum_legEdge
    {c : C(ULift.{u} (Fin N.arity)) ⟶ Z.obj.left.obj}
    (h : IsMarkedCone (inertCone N) Z c) : IsDirectSum Z.obj.hom.hom _ _ (legEdge c) := by
  refine ⟨?_, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, h.1, point_inertCone]
    exact SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _
  · rw [← symm_edge_comp_eq_nerveEdge_iff, legEdge_symm, Category.assoc, h.1, leg_inertCone]
  · have := h.2 i
    rw [hZ] at this
    rw [legEdge_symm]
    exact this.2

/-- A direct sum gives a marked cone. -/
private theorem exists_isMarkedCone {z : ULift.{u} (Fin N.arity) → Z.obj.left.obj _⦋0⦌}
    {s : Z.obj.left.obj _⦋0⦌} {e : ∀ i, Edge s (z i)} (h : IsDirectSum Z.obj.hom.hom z s e) :
    ∃ c, IsMarkedCone (inertCone N) Z c ∧ pt(_) ≫ c = SSet.const s ∧
      ∀ i, discreteConeLeg i ≫ c = SSet.yonedaEquiv.symm (e i).edge := by
  obtain ⟨c, h₁, h₂⟩ := (existsUnique_discreteCone s (fun i ↦ SSet.yonedaEquiv.symm (e i).edge)
    fun i ↦ (e i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)).exists
  have h₃ (i) : SSet.yonedaEquiv.symm (e i).edge ≫ Z.obj.hom.hom = nerveEdge (ρ N i) :=
    (symm_edge_comp_eq_nerveEdge_iff _ _).2 (h.2 i).1
  refine ⟨c, ⟨cone_hom_ext ?_ fun i ↦ ?_, fun i ↦ ?_⟩, h₁, h₂⟩
  · rw [point_inertCone, ← Category.assoc, h₁, SSet.const_comp, h.1]
  · rw [leg_inertCone, ← Category.assoc, h₂, h₃]
  · rw [hZ, h₂]
    exact ⟨⟨_, _, _, h₃ i, isInert_ρ N i⟩, (h.2 i).2⟩

/-- Let the marked edges of `Z` be the inert edges. Marked cones over the cones `inertCone N` are
limits relative to `N(Fin∗)` if and only if mapping spaces into an object over `N` are products of
mapping spaces into the targets of coCartesian lifts of the morphisms `ρ N i`. -/
theorem hasMarkedLimits_inertCone_iff [Z.obj.left.obj.Quasicategory] :
    (∀ N, HasMarkedLimits (inertCone N) ((isTerminalBase const_mem_inertEdges).from Z)) ↔
      HasSegalMappingSpaces Z.obj.hom.hom := by
  have hb : ((isTerminalBase const_mem_inertEdges).from Z).hom.left.hom = Z.obj.hom.hom :=
    hom_base _ _
  unfold HasMarkedLimits
  rw [hb]
  constructor
  · intro H M N f x y hx hy z e he
    obtain ⟨c, hc, h₁, h₂⟩ := exists_isMarkedCone hZ (N := N) ⟨hy, he⟩
    exact (isRelativeLimitDiagram_iff_isMappingSpaceProduct h₁ h₂ (fun i ↦ (he i).1) hy).1
      (H N c hc) x M f hx
  · intro H N c hc
    have h := isDirectSum_legEdge hZ hc
    exact (isRelativeLimitDiagram_iff_isMappingSpaceProduct (eq_const _)
      (fun i ↦ (legEdge_symm c i).symm) (fun i ↦ (h.2 i).1) h.1).2
        fun z M f hz ↦ H M N f z _ hz h.1 _ _ h.2

/-- Let the marked edges of `Z` be the inert edges. The map from `Z` to `N(Fin∗)` lifts marked cones
over the cones `inertCone N` if and only if all families of objects over `⟨1⟩` have direct sums. -/
theorem liftsMarkedCones_inertCone_iff :
    (∀ N, LiftsMarkedCones (inertCone N) ((isTerminalBase const_mem_inertEdges).from Z)) ↔
      HasSegalObjects Z.obj.hom.hom := by
  have hb : ((isTerminalBase const_mem_inertEdges).from Z).hom.left.hom = Z.obj.hom.hom :=
    hom_base _ _
  unfold LiftsMarkedCones
  rw [hb]
  constructor
  · intro H N z hz
    let z' : nerve (Discrete (ULift.{u} (Fin N.arity))) ⟶ Z.obj.left.obj :=
      Cofan.IsColimit.desc (nonempty_isColimit_discreteVertex _).some fun i ↦ SSet.const (z i)
    have hz' (i) : discreteVertex i ≫ z' = SSet.const (z i) :=
      Cofan.IsColimit.fac (nonempty_isColimit_discreteVertex _).some _ i
    obtain ⟨c, hc, h₁, -⟩ := H N z' (inertCone N) ⟨Category.comp_id _, leg_inertCone_mem N⟩
      (nerve_hom_ext fun i ↦ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Z.obj.hom.hom) (hz' i))).trans
          (((SSet.const_comp _ _).trans (congrArg SSet.const (hz i))).trans
            (vertex_inertCone N i).symm))
    have h := isDirectSum_legEdge hZ hc
    have hi (i) : SSet.yonedaEquiv (discreteVertex i ≫ incl(_) ≫ c) = z i := by
      rw [h₁, hz', SSet.yonedaEquiv_const]
    exact ⟨_, fun i ↦ Edge.mk (legEdge c i).edge (legEdge c i).src_eq
      ((legEdge c i).tgt_eq.trans (hi i)), h.1, fun i ↦ h.2 i⟩
  · intro H N z c' hc' hz
    obtain rfl : c' = inertCone N := (Category.comp_id _).symm.trans hc'.1
    have hz' (i) : (discreteVertex i ≫ z) ≫ Z.obj.hom.hom = _ :=
      ((Category.assoc _ _ _).trans (congrArg (discreteVertex i ≫ ·) hz)).trans
        (vertex_inertCone N i)
    obtain ⟨s, e, h⟩ := H N (fun i ↦ SSet.yonedaEquiv (discreteVertex i ≫ z)) fun i ↦
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hz' i))).trans
        (SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _)
    obtain ⟨c, hc, -, h₂⟩ := exists_isMarkedCone hZ (N := N) h
    refine ⟨c, hc, nerve_hom_ext fun i ↦ ?_, hc.1⟩
    rw [← δ_zero_leg_comp, h₂, (e i).δ_zero_yonedaEquiv_symm]
    exact Equiv.symm_apply_apply _ _

end

/-! ### Lifting marked cones along maps between local objects -/

/-- Let `F : X ⟶ Y` be a map between local objects that has the right lifting property for the left
marked anodyne maps. If mapping spaces in `Y` decompose as products, and all families of objects of
`X` over `⟨1⟩` have direct sums, then `F` lifts marked cones over `inertCone N`. -/
theorem liftsMarkedCones_inertCone_of_isLocal [HasTerminal (MarkedOver inertEdges.{u})]
    {X Y : MarkedOver inertEdges.{u}} [X.obj.left.obj.Quasicategory]
    [Y.obj.left.obj.Quasicategory] (hX : IsLocal (leftMarkedAnodyneOver inertEdges) X)
    (hY : IsLocal (leftMarkedAnodyneOver inertEdges) Y) (F : X ⟶ Y)
    (hF : (leftMarkedAnodyneOver inertEdges).rlp F) (h₂ : HasSegalMappingSpaces Y.obj.hom.hom)
    (h₃ : HasSegalObjects X.obj.hom.hom) (N : FinitePointed.{u}) :
    LiftsMarkedCones (inertCone N) F := by
  have hF' : HigherToposTheory.SimplicialMap.IsCategoricalFibration F.hom.left.hom :=
    (leftMarkedAnodyneOver_rlp_iff_isCategoricalFibration const_mem_inertEdges
      mem_inertEdges_of_invStruct hX hY F).1 hF
  have iF : InnerFibration F.hom.left.hom := ((leftMarkedAnodyne_rlp_iff _).1
    ((leftMarkedAnodyneOver_rlp_iff F).1 hF)).1
  have hl := (liftsMarkedCones_inertCone_iff
    (isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.1 hX).2.1).2 h₃ N
  obtain ⟨iX, mX, -⟩ := isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.1 hX
  obtain ⟨iY, mY, -⟩ := isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.1 hY
  intro z c' hc' hz
  let f : X.obj.left.obj ⟶ Y.obj.left.obj := F.hom.left.hom
  -- A marked cone `c` in `X` that extends `z`.
  have hz' : z ≫ X.obj.hom.hom = incl(_) ≫ inertCone N :=
    (congrArg (z ≫ ·) (hom_comp F).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.obj.hom.hom) hz).trans ((Category.assoc _ _ _).trans
        (congrArg (incl(_) ≫ ·) hc'.1))))
  obtain ⟨c, hc, h₁, -⟩ := hl z (inertCone N) ⟨Category.comp_id _, leg_inertCone_mem N⟩
    ((congrArg (z ≫ ·) (hom_base _ _)).trans hz')
  have hcF : incl(_) ≫ c ≫ f = incl(_) ≫ c' := by rw [← Category.assoc, h₁, hz]
  have h := isDirectSum_legEdge mX hc
  -- An invertible edge `g` from the point of the image of `c` to the point of `c'`.
  have ht (i) : SSet.yonedaEquiv (discreteVertex i ≫ incl(_) ≫ c ≫ f) =
      SSet.yonedaEquiv (discreteVertex i ≫ incl(_) ≫ c') := by rw [hcF]
  have h' := isDirectSum_legEdge mY (hc.map F)
  let e (i) : Edge (SSet.yonedaEquiv (pt(_) ≫ c ≫ f))
      (SSet.yonedaEquiv (discreteVertex i ≫ incl(_) ≫ c')) :=
    Edge.mk (legEdge (c ≫ f) i).edge (legEdge (c ≫ f) i).src_eq
      ((legEdge (c ≫ f) i).tgt_eq.trans (ht i))
  have he : IsDirectSum Y.obj.hom.hom _ _ e := ⟨h'.1, fun i ↦ h'.2 i⟩
  obtain ⟨g, hg, -, hge, -⟩ := he.exists_invStruct h₂ (isDirectSum_legEdge mY hc')
  -- The edge `g` lifts to an invertible edge `l` of `X`.
  obtain ⟨t, l, hle, hl'⟩ := ((isCategoricalFibration_iff_exists_edge f).1 hF').2
    (SSet.yonedaEquiv (pt(_) ≫ c)) _ g
      ((isEquivalenceEdge_edge_iff g).2 ((isIso_homMk_iff_nonempty_invStruct g).2 hg))
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct l).1 ((isEquivalenceEdge_edge_iff l).1 hle)
  have ht' : f.app _ t = _ := (l.map f).tgt_eq.symm.trans ((congrArg _ hl').trans g.tgt_eq)
  -- The composites of the inverse of `l` with the legs of `c` can be chosen over the legs of `c'`.
  have hv (i) : f.app _ (SSet.yonedaEquiv (discreteVertex i ≫ incl(_) ≫ c)) =
      SSet.yonedaEquiv (discreteVertex i ≫ incl(_) ≫ c') :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (ht i)
  let d (i) : Edge (f.app _ t) (f.app _ (SSet.yonedaEquiv (discreteVertex i ≫ incl(_) ≫ c))) :=
    Edge.mk (legEdge c' i).edge ((legEdge c' i).src_eq.trans ht'.symm)
      ((legEdge c' i).tgt_eq.trans (hv i).symm)
  have hd (i) : ∃ a : Edge t (SSet.yonedaEquiv (discreteVertex i ≫ incl(_) ≫ c)),
      Nonempty (Edge.CompStruct I.inv (legEdge c i) a) ∧ f.app _ a.edge = (legEdge c' i).edge := by
    obtain ⟨τ⟩ := hge i
    have h₄ : Nonempty (Edge.CompStruct (l.map f) (d i) ((legEdge c i).map f)) :=
      ⟨Edge.CompStruct.mk τ.simplex (τ.d₂.trans hl'.symm) τ.d₀
        (τ.d₁.trans (SSet.yonedaEquiv_comp _ _))⟩
    have h₅ := nonempty_compStruct_iff.1 ⟨(I.map f).invHomId⟩
    refine exists_compStruct_map_eq f I.inv (legEdge c i) (c := d i) (Nonempty.some ?_)
    rw [nonempty_compStruct_iff] at h₄ ⊢
    exact (congrArg (_ ≫ ·) h₄.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (h₅.trans (HomotopyCategory.homMk_id _))).trans (Category.id_comp _)))
  choose a ha haf using hd
  have hq : f ≫ Y.obj.hom.hom = X.obj.hom.hom := hom_comp F
  have hc'' := isDirectSum_legEdge mY hc'
  have := (isIso_homMk_iff_nonempty_invStruct I.inv).2 ⟨I.invStructInv⟩
  have hI := isCocartesianEdge_of_isIso_homMk X.obj.hom.hom I.inv
  obtain ⟨c₁, hc₁, h₆, h₇⟩ := exists_isMarkedCone mX (N := N) (s := t) (e := a) ⟨by
      rw [← hq]
      exact (congrArg (Y.obj.hom.hom.app _) ht').trans hc''.1, fun i ↦ ⟨by
        rw [← hq]
        exact (congrArg (Y.obj.hom.hom.app _) (haf i)).trans (hc''.2 i).1,
        (isCocartesianEdge_iff_of_compStruct (ha i).some hI).1 (h.2 i).2⟩⟩
  refine ⟨c₁, hc₁, nerve_hom_ext fun i ↦ ?_, cone_hom_ext ?_ fun i ↦ ?_⟩
  · rw [← δ_zero_leg_comp, h₇, (a i).δ_zero_yonedaEquiv_symm, ← h₁]
    exact Equiv.symm_apply_apply _ _
  · rw [← Category.assoc, h₆, SSet.const_comp, eq_const (pt(_) ≫ c')]
    exact congrArg SSet.const ht'
  · rw [← Category.assoc, h₇, SSet.yonedaEquiv_symm_comp]
    exact (congrArg SSet.yonedaEquiv.symm (haf i)).trans (legEdge_symm c' i)

end Operad

end HigherAlgebra
