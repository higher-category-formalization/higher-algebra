module

public import HigherAlgebra.FinitePointed.ChosenSubset
public import HigherToposTheory.Chapter3.CocartesianSliceExponentials
-- The comparison of the two public transposes needs the definition of the relative one.
import all HigherToposTheory.Chapter3.RelativeSliceExponentials
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Equivalences on the inverse-image components

Higher Algebra, Proposition 2.4.1.5(2), p. 284. We use the unrestricted relative
exponential of HTT 3.2.2.13 with the constant family of values in a quasicategory.
The test on an edge over a pointed map reduces to the chosen lifts of that very map,
one for each subset of ordinary target inputs. The comparison is over the interval
before making the evaluation in the target.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet
open HigherToposTheory HigherToposTheory.NerveSimplices
open HigherToposTheory.CocartesianSliceExponentials
open scoped Simplicial

universe u

noncomputable section

namespace HigherAlgebra.Operad.SubsetDiagramEdges
open FinitePointed.ChosenSubset

variable {M N : FinitePointed.{u}} {C : SSet.{u}}

-- Over a point the coCartesian condition detects equivalences, by duality.
private theorem overTerminal [C.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsCocartesianEdge (terminal.from C) e ↔ IsEquivalenceEdge e := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h : IsTerminal (⊤_ SSet.{u}).op := by
    let _ : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    exact terminalIsTerminal.isTerminalObj SSet.opFunctor _
  change IsCartesianEdge (SSet.opFunctor.map (terminal.from C)) (edgeOp e) ↔ _
  rw [← isEquivalenceEdge_op_iff]
  have k := isCartesianEdge_iff_isIso_homMk_of_isTerminal
    (SSet.opFunctor.map (terminal.from C)) h (Edge.mk' (SSet.yonedaEquiv (edgeOp e)))
  rw [Edge.mk'_edge, Equiv.symm_apply_apply] at k
  exact k

private theorem overProduct [C.Quasicategory] (S : SSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ S ⨯ C) :
    IsCocartesianEdge prod.fst e ↔ IsEquivalenceEdge (e ≫ prod.snd) := by
  have h : IsCocartesianFibration (terminal.from C) :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ terminalIsTerminal)
  exact (isCocartesianEdge_iff_of_isPullback h (IsPullback.of_hasBinaryProduct' S C).flip e).trans
    (overTerminal _)

-- The reverse inclusion uses the test lift over the same base arrow.
private theorem edgeChosen {M : FinitePointed.{u}} {B : FinitePointed.ChosenSubset.{u}}
    {S : Set (ULift.{u} (Fin M.arity))} (g : mk M S ⟶ B)
    (hg : projection.IsStronglyCartesian (projection.map g) g) :
    edge g = edge (lift B g.1) := by
  let f : M ⟶ B.1 := g.1
  have hg₁ : projection.IsStronglyCartesian f g := hg
  have hφ : projection.IsHomLift (𝟙 M ≫ f) (lift B f) := by
    rw [Category.id_comp]
    exact (lift_isStronglyCartesian B f).toIsHomLift
  obtain ⟨χ, ⟨hχ, _⟩, _⟩ := Functor.IsStronglyCartesian.universal_property projection
    (a := mk M S) (b := B) f g (a' := inverseImage B f) (𝟙 M) (𝟙 M ≫ f) rfl
      (lift B f)
  have h : S = {x | ∃ y ∈ B.2, f.toFun (some x) = some y} := by
    apply Set.Subset.antisymm
    · intro x hx
      have he : (𝟙 M : M ⟶ M) = χ.1 :=
        @IsHomLift.eq_of_isHomLift _ _ _ _ projection (inverseImage B f) (mk M S) (𝟙 M) χ hχ
      apply χ.2 x x _ hx
      rw [← he]
      rfl
    · rintro x ⟨y, hy, hxy⟩
      exact g.2 x y hxy hy
  obtain ⟨g, hg'⟩ := g
  let q : M ⟶ B.1 := g
  have aux (R : Set (ULift.{u} (Fin M.arity))) (e : R = (inverseImage B q).2)
      (h' : ∀ x y, q.toFun (some x) = some y → y ∈ B.2 → x ∈ R) :
      edge (⟨q, h'⟩ : mk M R ⟶ B) = edge (lift B q) := by
    subst R
    rfl
  exact aux S h hg'

private theorem cartesian_eq_lift {A B : FinitePointed.ChosenSubset.{u}} (g : A ⟶ B)
    (hg : projection.IsStronglyCartesian (projection.map g) g) :
    edge g = edge (lift B (projection.map g)) := by
  obtain ⟨M, S⟩ := A
  exact edgeChosen (M := M) (S := S) g hg

private theorem edge_identity {D : Type u} [SmallCategory D] (x : D) :
    edge (𝟙 x) = SSet.const (nerveEquiv.symm x) := by
  apply SSet.yonedaEquiv.injective
  have h : (SSet.const (X := Δ[1]) (Y := CategoryTheory.nerve D) (nerveEquiv.symm x)) =
      stdSimplex.σ (0 : Fin 1) ≫ SSet.const (nerveEquiv.symm x) :=
    (SSet.comp_const _ _).symm
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv h.symm)
  rw [stdSimplex.yonedaEquiv_σ_comp]
  refine Eq.trans ((SSet.yonedaEquiv (X := CategoryTheory.nerve D) (n := ⦋1⦌)).apply_symm_apply
    (ComposableArrows.mk₁ (𝟙 x))) ?_
  have hs := SSet.yonedaEquiv_const (X := CategoryTheory.nerve D) (nerveEquiv.symm x)
  refine Eq.trans ?_ (congrArg ((CategoryTheory.nerve D).σ (0 : Fin 1)) hs.symm)
  exact congrArg (fun e ↦ e.edge) (CategoryTheory.nerve.edgeMk_id x)

private theorem identity_lift (A : FinitePointed.ChosenSubset.{u}) :
    edge (lift A (𝟙 A.1)) = SSet.const (nerveEquiv.symm A) := by
  rw [← edge_identity]
  have h : projection.IsStronglyCartesian (projection.map (𝟙 A)) (𝟙 A) := by
    rw [projection.map_id]
    infer_instance
  exact (cartesian_eq_lift (𝟙 A) h).symm

private theorem const_equivalence [C.Quasicategory] (v : C _⦋0⦌) :
    IsEquivalenceEdge (SSet.const (X := Δ[1]) v) := by
  have h := isIso_homMk_iff_nonempty_invStruct (Edge.mk' (SSet.yonedaEquiv
    (SSet.const (X := Δ[1]) v)))
  refine h.2 ⟨(Edge.InvStruct.invStructId v).ofEq ?_⟩
  rw [Edge.mk'_edge]
  rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) v,
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rfl

private theorem eq_lift_over {g : (Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve
    FinitePointed.ChosenSubset.{u}} (α : M ⟶ N)
    (hc : IsCartesianEdge (nerveMap projection) g)
    (h : g ≫ nerveMap projection = edge α) :
    ∃ T : Set (ULift.{u} (Fin N.arity)), g = edge (lift (mk N T) α) := by
  obtain ⟨A, B, f, rfl⟩ := edge_exists g
  rw [edge_map] at h
  have h' := cartesian_eq_lift f
    ((isCartesianEdge_nerveMap_iff_isStronglyCartesian projection _).1 hc)
  rw [h']
  obtain ⟨X, _⟩ := A
  obtain ⟨Y, T⟩ := B
  have he := arrow_eq_of_edge_eq h
  cases he
  exact ⟨T, rfl⟩

/-- The chosen interval lift over α with target (N,T). Its source is
`(M, {x | ∃ y ∈ T, α(some x) = some y})`, so an input killed by α never contributes. -/
def componentLift (α : M ⟶ N) (T : Set (ULift.{u} (Fin N.arity))) :
    (Δ[1] : SSet.{u}) ⟶ pullback (nerveMap projection.{u}) (edge α) :=
  pullback.lift (edge (lift (mk N T) α)) (𝟙 _)
    (show edge (lift (mk N T) α) ≫ nerveMap projection.{u} = 𝟙 _ ≫ edge α by
      rw [edge_map, Category.id_comp]
      rfl)

/-- The component of a diagram on the interval at T, from the value on the inverse image of T
to the value on T. The second map in the pullback pair is the identity of the full interval. -/
def component (α : M ⟶ N) (D : pullback (nerveMap projection.{u}) (edge α) ⟶ C)
    (T : Set (ULift.{u} (Fin N.arity))) : (Δ[1] : SSet.{u}) ⟶ C :=
  componentLift α T ≫ D

private theorem chosen_cartesian (α : M ⟶ N) (T : Set (ULift.{u} (Fin N.arity))) :
    IsCartesianEdge (pullback.snd (nerveMap projection.{u}) (edge α)) (componentLift α T) := by
  apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback (nerveMap projection) _)
  rw [componentLift, pullback.lift_fst]
  exact (isCartesianEdge_nerveMap_iff_isStronglyCartesian projection _).2
    (lift_isStronglyCartesian (mk N T) α)

-- Every interval edge maps either to the full interval or to a single endpoint.
-- In the second case the strict fiber has no nonidentity Cartesian arrows.
private theorem chosen_or_const (α : M ⟶ N)
    (a : (Δ[1] : SSet.{u}) ⟶ pullback (nerveMap projection.{u}) (edge α))
    (ha : IsCartesianEdge (pullback.snd _ _) a) :
    (∃ T, a = componentLift α T) ∨ ∃ x, a = SSet.const x := by
  let p := nerveMap projection.{u}
  have hcart := (FinitePointed.ChosenSubset.isCartesianFibration.isCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback p (edge α)) a).1 ha
  have sq : (a ≫ pullback.fst p (edge α)) ≫ p =
      (a ≫ pullback.snd p (edge α)) ≫ edge α := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  rcases stdSimplex_one_edge_eq_id_or_const (a ≫ pullback.snd p (edge α)) with h | ⟨i, h⟩
  · rw [h, Category.id_comp] at sq
    obtain ⟨T, hT⟩ := eq_lift_over α hcart sq
    left
    refine ⟨T, pullback.hom_ext ?_ ?_⟩
    · rw [componentLift, pullback.lift_fst]
      exact hT
    · rw [componentLift, pullback.lift_snd]
      exact h
  · rw [h, SSet.const_comp] at sq
    obtain ⟨X, hX⟩ := (nerveEquiv (C := FinitePointed.{u})).symm.surjective
      ((edge α).app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))
    rw [← hX, ← edge_identity] at sq
    obtain ⟨T, hT⟩ := eq_lift_over (𝟙 X) hcart sq
    have hid := identity_lift (mk X T)
    have hx : a ≫ pullback.fst p (edge α) = SSet.const (nerveEquiv.symm (mk X T)) := hT.trans hid
    right
    let v : (Δ[1] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
    have hv : a = v ≫ a := by
      apply pullback.hom_ext
      · rw [Category.assoc, hx]
        exact (SSet.comp_const _ _).symm
      · rw [Category.assoc, h, SSet.comp_const]
    exact ⟨_, hv.trans (SSet.const_comp _ _)⟩

private theorem product_fibration (C S : SSet.{u}) [C.Quasicategory] :
    IsCocartesianFibration ((Over.star S).obj C).hom := by
  have h : IsCocartesianFibration (terminal.from C) :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ terminalIsTerminal)
  have hs : ((Over.star S).obj C).hom = (prod.fst : S ⨯ C ⟶ S) :=
    Over.star_obj_hom S C
  rw [hs]
  exact isCocartesianFibration_of_isPullback (IsPullback.of_hasBinaryProduct' S C).flip h

private theorem overConstant [C.Quasicategory] (S : SSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ ((Over.star S).obj C).left) :
    IsCocartesianEdge ((Over.star S).obj C).hom e ↔
      IsEquivalenceEdge (e ≫ (Over.forgetAdjStar S).counit.app C) := by
  have hs : ((Over.star S).obj C).hom = (prod.fst : S ⨯ C ⟶ S) :=
    Over.star_obj_hom S C
  rw [hs, Over.forgetAdjStar_counit_app]
  exact overProduct S e

open HigherToposTheory.RelativeSliceExponentials (pullbackTranspose)

/-- CoCartesianity of a classified edge over a specified interval is detected on the transposed
diagram, at all Cartesian edges of the indexing pullback. -/
theorem isCocartesianEdge_iff [C.Quasicategory] {k : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve}
    (e : Over.mk k ⟶ exponential (nerveMap projection) C) :
    IsCocartesianEdge (exponential (nerveMap projection.{u}) C).hom e.left ↔
      ∀ a : Δ[1] ⟶ pullback (nerveMap projection) k,
        IsCartesianEdge (pullback.snd _ _) a →
          IsEquivalenceEdge (a ≫ transposeEquiv (nerveMap projection) k C e) := by
  let p := nerveMap projection.{u}
  let q := ((Over.star FinitePointed.nerve.{u}).obj C).hom
  let f : Over.mk k ⟶ RelativeSliceExponentials.exponential p q := e
  refine (RelativeSliceExponentials.isCocartesianEdge_exponential_iff
    FinitePointed.ChosenSubset.isCartesianFibration (product_fibration C _) f).trans ?_
  refine forall_congr' fun a ↦ forall_congr' fun _ ↦ ?_
  have hp := isCocartesianEdge_iff_of_isPullback (product_fibration C _)
    (IsPullback.of_hasPullback q k) (a ≫ pullbackTranspose f)
  rw [Category.assoc, RelativeSliceExponentials.pullbackTranspose_fst] at hp
  refine hp.trans ((overConstant (C := C) _ _).trans ?_)
  rw [Category.assoc]
  rw [transposeEquiv_eq, Over.forgetAdjStar_counit_app]
  unfold RelativeSliceExponentials.transposeEquiv
  rw [Adjunction.homEquiv_counit]
  rfl

/-- Higher Algebra, Proposition 2.4.1.5(2). The diagram edge over α is coCartesian if and only
if the induced arrow from the value on α⁻¹T to the value on T is an equivalence, for every T.
No restriction is imposed on α, on the cardinality of T, or on the existence of products. -/
theorem isCocartesianEdge_iff_components [C.Quasicategory] (α : M ⟶ N)
    (e : Over.mk (edge.{u,u} α) ⟶ exponential (nerveMap projection.{u}) C) :
    IsCocartesianEdge (exponential (nerveMap projection.{u}) C).hom e.left ↔
      ∀ T, IsEquivalenceEdge
        (component α (transposeEquiv (nerveMap projection.{u}) (edge.{u,u} α) C e) T) := by
  rw [isCocartesianEdge_iff e]
  constructor
  · intro h T
    exact h (componentLift α T) (chosen_cartesian α T)
  · intro h a ha
    rcases chosen_or_const α a ha with ⟨T, rfl⟩ | ⟨x, rfl⟩
    · exact h T
    · rw [SSet.const_comp]
      exact const_equivalence _

end HigherAlgebra.Operad.SubsetDiagramEdges

end
