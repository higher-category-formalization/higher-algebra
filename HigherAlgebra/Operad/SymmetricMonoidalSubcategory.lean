module

public import HigherAlgebra.Operad.TensorFunctorStability
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter6.ProductConnectivity

/-!
# Subcategories of a symmetric monoidal ∞-category that are closed under the tensor product

Let `q : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category, that is, a coCartesian fibration that is
an ∞-operad. A class `D` of objects over `⟨1⟩` that is closed under equivalences is stable under the
operations of `q` for all arities if it is stable for the arities `0` and `2`
(`isStableUnderOperations_id_iff`). The proof is by induction on the arity `n`. The active morphism
`⟨n + 1⟩ ⟶ ⟨1⟩` factors through the morphism `⟨n + 1⟩ ⟶ ⟨2⟩` that sends the last element to the last
element and all others to the first one.

If `D` is given by a property `P` of the objects of the fiber over `⟨1⟩`, then the condition for the
arity `0` says that a unit object has `P`, and the condition for the arity `2` says that `P` is
closed under a tensor product functor
(`isStableUnderOperations_fiberClass_iff`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory Opposite
  SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherAlgebra.FinitePointed (IsInert allToOne isInert_ρ ρ)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-! ### Morphisms of finite pointed sets -/

private theorem hom_ext {M N : FinitePointed.{u}} {f g : M ⟶ N}
    (h : ∀ i, f.toFun (some i) = g.toFun (some i)) : f = g := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact f.map_point.trans g.map_point.symm
  | some i => exact h i

/-- The active morphism that sends the last element to the last element and the others to the first
one. -/
private def lastOrFirst (n : ℕ) : FinitePointed.obj.{u} (n + 1) ⟶ FinitePointed.obj 2 :=
  ⟨Option.map fun i ↦ ⟨if i.down.val < n then 0 else 1⟩, rfl⟩

/-- The inert morphism that forgets the last element. -/
private def forgetLast (n : ℕ) : FinitePointed.obj.{u} (n + 1) ⟶ FinitePointed.obj n :=
  ⟨fun x ↦ x.bind fun i ↦ if h : i.down.val < n then some ⟨⟨i.down.val, h⟩⟩ else none, rfl⟩

private theorem lastOrFirst_allToOne (n : ℕ) :
    lastOrFirst.{u} n ≫ allToOne _ = allToOne _ := hom_ext fun _ ↦ rfl

private theorem ρ_some (N : FinitePointed.{u}) (i j : ULift.{u} (Fin N.arity)) :
    (ρ N i).toFun (some j) = if j = i then some ⟨0⟩ else none := by
  change (if some j = some i then _ else _) = _
  simp only [Option.some.injEq]

private theorem lastOrFirst_ρ_one (n : ℕ) : lastOrFirst.{u} n ≫ ρ (FinitePointed.obj 2) ⟨1⟩ =
    ρ (FinitePointed.obj (n + 1)) ⟨Fin.last n⟩ := by
  refine hom_ext fun ⟨i⟩ ↦ ?_
  rw [ρ_some]
  change (ρ (FinitePointed.obj 2) ⟨1⟩).toFun (some ⟨if i.val < n then 0 else 1⟩) = _
  rw [ρ_some]
  have := i.isLt
  simp only [ULift.up.injEq, Fin.ext_iff, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; simp_all; done) | (exfalso; simp_all; omega)

private theorem lastOrFirst_ρ_zero (n : ℕ) :
    lastOrFirst.{u} n ≫ ρ (FinitePointed.obj 2) ⟨0⟩ = forgetLast n ≫ allToOne _ := by
  refine hom_ext fun ⟨i⟩ ↦ ?_
  change (ρ (FinitePointed.obj 2) ⟨0⟩).toFun (some ⟨if i.val < n then 0 else 1⟩) =
    (allToOne _).toFun (if h : i.val < n then some ⟨⟨i.val, h⟩⟩ else none)
  rw [ρ_some]
  split_ifs <;> first | rfl | simp_all

private theorem forgetLast_ρ (n : ℕ) (i : ULift.{u} (Fin n)) :
    forgetLast.{u} n ≫ ρ (FinitePointed.obj n) i =
      ρ (FinitePointed.obj (n + 1)) ⟨i.down.castSucc⟩ := by
  refine hom_ext fun ⟨j⟩ ↦ ?_
  rw [ρ_some]
  change (ρ (FinitePointed.obj n) i).toFun
    (if h : j.val < n then some ⟨⟨j.val, h⟩⟩ else none) = _
  split_ifs with h₁ h₂ h₂
  · obtain rfl : j = i.down.castSucc := congrArg ULift.down h₂
    rw [ρ_some, ite_eq_left]
    rfl
  · rw [ρ_some, ite_eq_right]
    rintro rfl
    exact h₂ rfl
  · obtain rfl : j = i.down.castSucc := congrArg ULift.down h₂
    exact absurd i.down.isLt h₁
  · rfl

/-! ### Reduction to the arities zero and two -/

variable {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}} {D : X _⦋0⦌ → Prop}

omit [X.Quasicategory] in
private theorem exists_isCocartesianLift (hq : IsCocartesianFibration q) {M N : FinitePointed.{u}}
    (f : M ⟶ N) {x : X _⦋0⦌} (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
    ∃ (y : X _⦋0⦌) (d : Edge x y), IsCocartesianLift q d f :=
  exists_cocartesian_edge hq (nerve.edgeMk f) hx

private theorem isCocartesianLift_comp {L M N : FinitePointed.{u}} {f : L ⟶ M} {g : M ⟶ N}
    {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z} (ha : IsCocartesianLift q a f)
    (hb : IsCocartesianLift q b g) :
    ∃ c : Edge x z, IsCocartesianLift q c (f ≫ g) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨c, ⟨τ⟩⟩ := exists_compStruct a b
  exact ⟨c, ha.1.comp τ hb.1, (isCocartesianEdge_iff_of_compStruct τ ha.2).1 hb.2⟩

/-- The targets of two coCartesian lifts of a morphism to `⟨1⟩` with the same source are both in `D`
or both not in `D`. -/
private theorem IsRepleteClass.of_isCocartesianLift (hD : IsRepleteClass q D)
    {M : FinitePointed.{u}} {f : M ⟶ FinitePointed.obj 1} {x y y' : X _⦋0⦌} {e : Edge x y}
    {e' : Edge x y'} (he : IsCocartesianLift q e f) (he' : IsCocartesianLift q e' f) (hy : D y) :
    D y' := by
  obtain ⟨k, hk, -, hk'⟩ := he.exists_invStruct he'
  exact hD.of_invStruct hk' hk hy

private theorem of_arity (hq : IsCocartesianFibration q) (hD : IsRepleteClass q D)
    (h₀ : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y),
      IsCocartesianLift q e (allToOne (FinitePointed.obj 0)) → D y)
    (h₂ : ∀ ⦃x y : X _⦋0⦌⦄ ⦃z : ULift.{u} (Fin 2) → X _⦋0⦌⦄ (e : ∀ i, Edge x (z i)) (d : Edge x y),
      IsDirectSum q (N := FinitePointed.obj 2) z x e →
        IsCocartesianLift q d (allToOne (FinitePointed.obj 2)) → (∀ i, D (z i)) → D y) (n : ℕ) :
    ∀ ⦃x y : X _⦋0⦌⦄ ⦃z : ULift.{u} (Fin n) → X _⦋0⦌⦄ (e : ∀ i, Edge x (z i)) (d : Edge x y),
      IsDirectSum q (N := FinitePointed.obj n) z x e →
        IsCocartesianLift q d (allToOne (FinitePointed.obj n)) → (∀ i, D (z i)) → D y := by
  induction n with
  | zero => exact fun _ _ _ _ d _ hd _ ↦ h₀ d hd
  | succ n ih =>
    intro x y z e d he hd hz
    -- Divide the active morphism through the arity two.
    obtain ⟨w, a, ha⟩ := exists_isCocartesianLift hq (lastOrFirst n) he.1
    obtain ⟨y', b, hb⟩ := exists_isCocartesianLift hq (allToOne (FinitePointed.obj 2)) ha.1.target
    obtain ⟨m, hm⟩ := isCocartesianLift_comp ha hb
    rw [lastOrFirst_allToOne] at hm
    refine hD.of_isCocartesianLift hm hd ?_
    choose t c hc using fun i ↦ exists_isCocartesianLift hq (ρ (FinitePointed.obj 2) i) ha.1.target
    refine h₂ c b ⟨ha.1.target, hc⟩ hb ?_
    -- The first component is given by the first `n` objects, the second one by the last object.
    have t₁ : D (t ⟨1⟩) := by
      obtain ⟨s, hs⟩ := isCocartesianLift_comp ha (hc ⟨1⟩)
      rw [lastOrFirst_ρ_one] at hs
      exact hD.of_isCocartesianLift (he.2 ⟨Fin.last n⟩) hs (hz ⟨Fin.last n⟩)
    have t₀ : D (t ⟨0⟩) := by
      obtain ⟨s, hs⟩ := isCocartesianLift_comp ha (hc ⟨0⟩)
      rw [lastOrFirst_ρ_zero] at hs
      obtain ⟨x', π, hπ⟩ := exists_isCocartesianLift hq (forgetLast n) he.1
      obtain ⟨t', g, hg⟩ := exists_isCocartesianLift hq (allToOne (FinitePointed.obj n)) hπ.1.target
      obtain ⟨s', hs'⟩ := isCocartesianLift_comp hπ hg
      refine hD.of_isCocartesianLift hs' hs ?_
      choose t'' c'' hc'' using
        fun i ↦ exists_isCocartesianLift hq (ρ (FinitePointed.obj n) i) hπ.1.target
      refine ih c'' g ⟨hπ.1.target, hc''⟩ hg fun i ↦ ?_
      obtain ⟨v, hv⟩ := isCocartesianLift_comp hπ (hc'' i)
      rw [forgetLast_ρ] at hv
      exact hD.of_isCocartesianLift (he.2 ⟨i.down.castSucc⟩) hv (hz ⟨i.down.castSucc⟩)
    rintro ⟨i⟩
    fin_cases i
    · exact t₀
    · exact t₁

private theorem isCocartesianEdge_id {S : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsCocartesianEdge (𝟙 S) e :=
  (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
    fun _ _ c sq _ ↦ CommSq.HasLift.mk' ⟨c, by simpa using sq.w.symm, Category.comp_id _⟩

/-- Every object `N` of `Fin∗` is a direct sum of copies of `⟨1⟩` in the nerve of `Fin∗`. -/
theorem isDirectSum_edgeMk_ρ (N : FinitePointed.{u}) :
    IsDirectSum (𝟙 FinitePointed.nerve.{u}) (fun _ ↦ ComposableArrows.mk₀ (FinitePointed.obj 1))
      (ComposableArrows.mk₀ N) fun i ↦ nerve.edgeMk (ρ N i) :=
  ⟨rfl, fun _ ↦ ⟨rfl, isCocartesianEdge_id _⟩⟩

/-- A class of objects over `⟨1⟩` of a symmetric monoidal ∞-category is stable under the operations
if and only if it is stable under the operations of arity `0` and `2`. -/
theorem isStableUnderOperations_id_iff (hq : IsCocartesianFibration q) (hD : IsRepleteClass q D) :
    IsStableUnderOperations (𝟙 _) q D ↔
      (∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y),
        IsCocartesianLift q e (allToOne (FinitePointed.obj 0)) → D y) ∧
      ∀ ⦃x y : X _⦋0⦌⦄ ⦃z : ULift.{u} (Fin 2) → X _⦋0⦌⦄ (e : ∀ i, Edge x (z i)) (d : Edge x y),
        IsDirectSum q (N := FinitePointed.obj 2) z x e →
          IsCocartesianLift q d (allToOne (FinitePointed.obj 2)) → (∀ i, D (z i)) → D y := by
  refine ⟨fun h ↦ ⟨fun x y e he ↦ ?_, fun x y z e d he hd hz ↦ ?_⟩, fun h N x y z e d he hec hd hdc
    hz ↦ ?_⟩
  · exact h (N := FinitePointed.obj 0) (z := fun i ↦ i.down.elim0) (e := fun i ↦ i.down.elim0)
      (d := e) ⟨he.1.source, fun i ↦ i.down.elim0⟩ (fun i ↦ i.down.elim0)
        ((congrArg (EdgeOver · e _) (Category.comp_id q)).mpr he.1) he.2 fun i ↦ i.down.elim0
  · exact h (N := FinitePointed.obj 2) (e := e) (d := d)
      ⟨he.1, fun i ↦ ⟨(he.2 i).1, isCocartesianEdge_id _⟩⟩ (fun i ↦ (he.2 i).2)
        ((congrArg (EdgeOver · d _) (Category.comp_id q)).mpr hd.1) hd.2 hz
  · exact of_arity hq hD h.1 h.2 N.arity e d ⟨he.1, fun i ↦ ⟨(he.2 i).1, hec i⟩⟩
      ⟨(congrArg (EdgeOver · d _) (Category.comp_id q)).mp hd, hdc⟩ hz

/-! ### Unit object and tensor product -/

/-- A symmetric monoidal ∞-category has a unit object. -/
theorem exists_unitObject (hq : IsCocartesianFibration q) (hq' : IsInfinityOperad q) :
    ∃ (u : (nerveFiber q (FinitePointed.obj 1)) _⦋0⦌) (v : X _⦋0⦌)
      (e : Edge v ((nerveFiberι q (FinitePointed.obj 1)).app (op ⦋0⦌) u)),
      IsCocartesianLift q e (allToOne (FinitePointed.obj 0)) := by
  obtain ⟨v, -, hv, -⟩ := hq'.2.2 (FinitePointed.obj 0) (fun i ↦ i.down.elim0)
    fun i ↦ i.down.elim0
  obtain ⟨w, d, hd⟩ := exists_isCocartesianLift hq (allToOne (FinitePointed.obj 0)) hv
  obtain ⟨u, rfl⟩ := exists_nerveFiber_vertex hd.1.target
  exact ⟨u, v, d, hd⟩

/-- A symmetric monoidal ∞-category has a tensor product functor on the product of two copies of the
fiber over `⟨1⟩`. -/
theorem exists_tensorProduct (hq : IsCocartesianFibration q) (hq' : IsInfinityOperad q) :
    ∃ G : (nerveFiber q (FinitePointed.obj 1) ⊗ nerveFiber q (FinitePointed.obj 1) : SSet.{u}) ⟶
        nerveFiber q (FinitePointed.obj 1),
      IsTensorFunctor q
        (T' := fun _ : ULift.{u} (Fin 2) ↦ ComposableArrows.mk₀ (FinitePointed.obj 1))
        (fun i ↦ nerve.edgeMk (ρ (FinitePointed.obj 2) i))
        (nerve.edgeMk (allToOne (FinitePointed.obj 2)))
        (lift (Pi.π (fun _ ↦ nerveFiber q (FinitePointed.obj 1)) ⟨0⟩)
          (Pi.π (fun _ ↦ nerveFiber q (FinitePointed.obj 1)) ⟨1⟩) ≫ G) := by
  let C := nerveFiber q (FinitePointed.obj 1)
  obtain ⟨G, hG⟩ := isInfinityOperad_id.exists_isTensorFunctor hq (by rwa [Category.comp_id])
    (isDirectSum_edgeMk_ρ (FinitePointed.obj 2)) (nerve.edgeMk (allToOne (FinitePointed.obj 2)))
  let j : (C ⊗ C : SSet.{u}) ⟶ ∏ᶜ fun _ : ULift.{u} (Fin 2) ↦ C :=
    Pi.lift fun i ↦ if i = ⟨0⟩ then fst _ _ else snd _ _
  have hj : lift (Pi.π (fun _ : ULift.{u} (Fin 2) ↦ C) ⟨0⟩) (Pi.π (fun _ ↦ C) ⟨1⟩) ≫ j = 𝟙 _ := by
    refine Pi.hom_ext _ _ fun ⟨i⟩ ↦ ?_
    rw [Category.assoc, Limits.Pi.lift_comp_π, Category.id_comp]
    fin_cases i <;> simp
  refine ⟨j ≫ G, ?_⟩
  have h : lift (Pi.π (fun _ : ULift.{u} (Fin 2) ↦ C) ⟨0⟩) (Pi.π (fun _ ↦ C) ⟨1⟩) ≫ j ≫ G = G := by
    rw [← Category.assoc, hj, Category.id_comp]
  exact h.symm ▸ hG

/-- Let `P` be a property of the objects of the fiber over `⟨1⟩` that is closed under isomorphisms.
Let `u` be a unit object and `G` a tensor product functor on this fiber. Then the class of `P` is
stable under the operations of `q` if and only if `u` has `P` and `P` is closed under `G`. -/
theorem isStableUnderOperations_fiberClass_iff (hq : IsCocartesianFibration q)
    (hq' : IsInfinityOperad q)
    {P : ObjectProperty (nerveFiber q (FinitePointed.obj 1)).HomotopyCategory}
    [P.IsClosedUnderIsomorphisms] {u : (nerveFiber q (FinitePointed.obj 1)) _⦋0⦌}
    (hu : ∃ (v : X _⦋0⦌) (e : Edge v ((nerveFiberι q (FinitePointed.obj 1)).app (op ⦋0⦌) u)),
      IsCocartesianLift q e (allToOne (FinitePointed.obj 0)))
    {G : (nerveFiber q (FinitePointed.obj 1) ⊗ nerveFiber q (FinitePointed.obj 1) : SSet.{u}) ⟶
      nerveFiber q (FinitePointed.obj 1)}
    (hG : IsTensorFunctor q
      (T' := fun _ : ULift.{u} (Fin 2) ↦ ComposableArrows.mk₀ (FinitePointed.obj 1))
      (fun i ↦ nerve.edgeMk (ρ (FinitePointed.obj 2) i))
      (nerve.edgeMk (allToOne (FinitePointed.obj 2)))
      (lift (Pi.π (fun _ ↦ nerveFiber q (FinitePointed.obj 1)) ⟨0⟩)
        (Pi.π (fun _ ↦ nerveFiber q (FinitePointed.obj 1)) ⟨1⟩) ≫ G)) :
    IsStableUnderOperations (𝟙 _) q (fiberClass P) ↔ P (HomotopyCategory.mk u) ∧
      ∀ x y : (nerveFiber q (FinitePointed.obj 1)) _⦋0⦌, P (HomotopyCategory.mk x) →
        P (HomotopyCategory.mk y) → P (HomotopyCategory.mk (G.app (op ⦋0⦌) (x, y))) := by
  have hD := isRepleteClass_fiberClass P
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨v, e, he⟩ := hu
  -- The values of `G` are the targets of coCartesian lifts of the active morphism of arity two.
  have key {w y : X _⦋0⦌} {z : ULift.{u} (Fin 2) → (nerveFiber q (FinitePointed.obj 1)) _⦋0⦌}
      {a : ∀ i, Edge w ((nerveFiberι q (FinitePointed.obj 1)).app (op ⦋0⦌) (z i))} {d : Edge w y}
      (ha : IsDirectSum q (N := FinitePointed.obj 2) _ w a)
      (hd : IsCocartesianLift q d (allToOne (FinitePointed.obj 2))) :
      fiberClass P y ↔ P (HomotopyCategory.mk (G.app (op ⦋0⦌) (z ⟨0⟩, z ⟨1⟩))) := by
    obtain ⟨y, rfl⟩ := exists_nerveFiber_vertex hd.1.target
    obtain ⟨w, rfl⟩ := exists_nerveFiber_vertex ha.1
    obtain ⟨c, hc⟩ := HigherToposTheory.exists_pi_simplex z
    obtain rfl : (fun i ↦ (Pi.π (fun _ ↦ nerveFiber q (FinitePointed.obj 1)) i).app (op ⦋0⦌) c) =
      z := funext hc
    obtain ⟨i⟩ := hG.nonempty_iso (w := w) (c := c) (y := y) a ha.2 d hd.1 hd.2
    exact (fiberClass_iff y).trans (P.prop_iff_of_iso i).symm
  rw [isStableUnderOperations_id_iff hq hD]
  refine and_congr ⟨fun h ↦ (fiberClass_iff u).1 (h e he), fun hP x y d hd ↦ ?_⟩
    ⟨fun h x y hx hy ↦ ?_, fun h w y z a d ha hd hz ↦ ?_⟩
  · -- Two objects over `⟨0⟩` are equivalent.
    obtain ⟨k, ⟨I⟩, hk, -⟩ := IsDirectSum.exists_invStruct (N := FinitePointed.obj 0)
      (z := fun i ↦ i.down.elim0) (e := fun i ↦ i.down.elim0) (e' := fun i ↦ i.down.elim0)
      hq'.2.1 ⟨hd.1.source, fun i ↦ i.down.elim0⟩ ⟨he.1.source, fun i ↦ i.down.elim0⟩
    have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 ⟨I⟩
    obtain ⟨m, hm⟩ := isCocartesianLift_comp ⟨hk, isCocartesianEdge_of_isIso_homMk q k⟩ he
    rw [Category.id_comp] at hm
    exact hD.of_isCocartesianLift hm hd ((fiberClass_iff u).2 hP)
  · let z : ULift.{u} (Fin 2) → (nerveFiber q (FinitePointed.obj 1)) _⦋0⦌ :=
      fun i ↦ if i = ⟨0⟩ then x else y
    have hz (i) : P (HomotopyCategory.mk (z i)) := by
      dsimp only [z]
      split_ifs <;> assumption
    obtain ⟨w, a, hw, ha⟩ := hq'.2.2 (FinitePointed.obj 2) _ fun i ↦ nerveFiber_over (z i)
    obtain ⟨t, d, hd⟩ := exists_isCocartesianLift hq (allToOne (FinitePointed.obj 2)) hw
    exact (key ⟨hw, ha⟩ hd).1 (h a d ⟨hw, ha⟩ hd fun i ↦ (fiberClass_iff _).2 (hz i))
  · choose z' hz' hzP using hz
    obtain rfl : (fun i ↦ (nerveFiberι q (FinitePointed.obj 1)).app (op ⦋0⦌) (z' i)) = z :=
      funext hz'
    exact (key ha hd).2 (h _ _ (hzP _) (hzP _))

end HigherAlgebra.Operad
