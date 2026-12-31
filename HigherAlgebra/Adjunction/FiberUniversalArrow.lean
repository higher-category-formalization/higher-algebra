module

public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter6.UniversalArrows
public import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import all HigherAlgebra.Adjunction.RelativeLeftAdjoint
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Quasicategory.MappingSpacePullback
import all HigherToposTheory.Chapter5.AccessibleLocalizations
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.RightMappingSpaceFibrations

/-!
# Universal arrows on a fiber

For the free left module comparison in HA 4.2.4.2–6, a product of mapping spaces
describes maps on the total category. Pull back over the identity in the base
to recover the comparison on a fixed fiber. Two universal arrows from the same
object then determine an equivalence with a prescribed composition triangle.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsEquivalenceEdge opEdge quasicategory_op IsUniversalArrowTo)
open LeanFormalizations.Quasicategories
  (rightMappingSpace rightMappingSpaceMap HasSimplicialHomotopyInverse
    rightMappingSpace_kanComplex isPullback_rightMappingSpaceMap fibration_rightMappingSpaceMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Adjunction

private theorem fiberComparison_of_terminal
    {P X T B K : SSet.{u}} [T.KanComplex] [B.KanComplex] [K.KanComplex]
    {i : P ⟶ X} {r : P ⟶ T} {p : X ⟶ B} [Fibration p] {g : T ⟶ B}
    (sq : IsPullback i r p g) (hT : IsTerminal T) (k : X ⟶ K)
    (h : HasSimplicialHomotopyInverse (lift p k)) :
    HasSimplicialHomotopyInverse (i ≫ k) := by
  -- The pullback of the product projection over the point T is K itself.
  let uK := hT.from K
  let j := lift (uK ≫ g) (𝟙 K)
  have w : j ≫ fst B K = uK ≫ g := by simp [j]
  have pb : IsPullback j uK (fst B K) g := by
    refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _
      (fun s ↦ s.fst ≫ snd B K) ?_ ?_ ?_)
    · intro s
      apply CartesianMonoidalCategory.hom_ext
      · have hu : (s.fst ≫ snd B K) ≫ uK = s.snd := hT.hom_ext _ _
        rw [Category.assoc, w, ← Category.assoc, hu, s.condition]
      · simp [j]
    · intro s
      exact hT.hom_ext _ _
    · intro s m hm _
      change m ≫ j = s.fst at hm
      rw [← hm]
      simp [j]
  have hK : Fibration (terminal.from K) := inferInstance
  let : Fibration (fst B K) := (SSet.modelCategoryQuillen.fibration_iff _).2
    ((SSet.modelCategoryQuillen.J.rlp).of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct B K) terminalIsTerminal).flip
      ((SSet.modelCategoryQuillen.fibration_iff _).1 hK))
  refine hasSimplicialHomotopyInverse_baseChange_of_fibration sq pb (by simp) h ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · have hu : (i ≫ k) ≫ uK = r := hT.hom_ext _ _
      rw [Category.assoc, w, ← Category.assoc, hu, ← sq.w, Category.assoc i]
      simp
    · simp [j]
  · exact hT.hom_ext _ _

/-- If the mapping space comparison with a product over the base is an equivalence,
its second component on the strict fiber is an equivalence. Opposites implement
precomposition in the free module application. -/
public theorem hasSimplicialHomotopyInverse_fiberComparison
    {P X B K : SSet.{u}} [B.Quasicategory] [K.KanComplex]
    {i : P ⟶ X} {r : P ⟶ Δ[0]} {p : X ⟶ B} [InnerFibration p] {a : Δ[0] ⟶ B}
    (sq : IsPullback i r p a) (x y : P _⦋0⦌)
    (k : rightMappingSpace (opObjEquiv.symm (i.app (op ⦋0⦌) x))
      (opObjEquiv.symm (i.app (op ⦋0⦌) y)) ⟶ K)
    (h : HasSimplicialHomotopyInverse
      (lift (rightMappingSpaceMap (opFunctor.map p) (opObjEquiv.symm (i.app (op ⦋0⦌) x))
        (opObjEquiv.symm (i.app (op ⦋0⦌) y))) k)) :
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMap (opFunctor.map i) (opObjEquiv.symm x) (opObjEquiv.symm y) ≫ k) := by
  let x₀ := opObjEquiv.symm x
  let y₀ := opObjEquiv.symm y
  let u₀ := (opFunctor.map r).app (op ⦋0⦌) x₀
  let v₀ := (opFunctor.map r).app (op ⦋0⦌) y₀
  -- The bottom left object in the mapping-space pullback is terminal.
  let e := rightMappingSpaceIsoOfIso (stdSimplex.opIso ⦋0⦌) u₀ v₀
  obtain ⟨ht⟩ := HigherAlgebra.Quasicategory.nonempty_isTerminal_rightMappingSpace_point
    ((stdSimplex.opIso ⦋0⦌).hom.app (op ⦋0⦌) u₀)
    ((stdSimplex.opIso ⦋0⦌).hom.app (op ⦋0⦌) v₀)
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : (Δ[0] : SSet.{u}).op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : InnerFibration (opFunctor.map p) := innerFibration_op p
  let a₀ := (opFunctor.map i).app (op ⦋0⦌) x₀
  let b₀ := (opFunctor.map i).app (op ⦋0⦌) y₀
  have := rightMappingSpace_kanComplex u₀ v₀
  have := rightMappingSpace_kanComplex ((opFunctor.map p).app (op ⦋0⦌) a₀)
    ((opFunctor.map p).app (op ⦋0⦌) b₀)
  have := fibration_rightMappingSpaceMap (opFunctor.map p) a₀ b₀
  exact fiberComparison_of_terminal
    (isPullback_rightMappingSpaceMap (isPullback_opFunctor sq) x₀ y₀) (ht.ofIso e.symm) k h

private theorem universalArrow_triangle_iff {X C : SSet.{u}} [C.Quasicategory]
    (U : X ⟶ C) {x y : X _⦋0⦌} {m : C _⦋0⦌} (f : Edge x y)
    (s : Edge m (U.app (op ⦋0⦌) x)) (t : Edge m (U.app (op ⦋0⦌) y)) :
    homMk ((opEdge f).map (opFunctor.map U)) ≫ homMk (opEdge s) = homMk (opEdge t) ↔
      Nonempty (Edge.CompStruct s (f.map U) t) := by
  refine (Quasicategories.homMk_opEdge_comp_iff (f := s) (g := f.map U) (h := t)).trans ?_
  constructor
  · exact LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
  · rintro ⟨c⟩
    exact HomotopyCategory.homMk_comp_homMk c

/-- Universal arrows from the same object are related by a comparison extending
to a triangle. Every such comparison is invertible and unique up to homotopy. -/
public theorem exists_unique_equivalence_of_universalArrows
    {X C : SSet.{u}} [X.Quasicategory] [C.Quasicategory] [C.op.Quasicategory]
    (U : X ⟶ C) {x y : X _⦋0⦌} {m : C _⦋0⦌}
    (s : Edge m (U.app (op ⦋0⦌) x)) (t : Edge m (U.app (op ⦋0⦌) y))
    (hs : IsUniversalArrowTo (opFunctor.map U) (w := opObjEquiv.symm x) (opEdge s))
    (ht : IsUniversalArrowTo (opFunctor.map U) (w := opObjEquiv.symm y) (opEdge t)) :
    (∃ f : Edge x y, Nonempty (Edge.CompStruct s (f.map U) t) ∧
      IsEquivalenceEdge (SSet.yonedaEquiv.symm f.edge)) ∧
    ∀ f g : Edge x y, Nonempty (Edge.CompStruct s (f.map U) t) →
      Nonempty (Edge.CompStruct s (g.map U) t) →
      homMk f = homMk g ∧ IsEquivalenceEdge (SSet.yonedaEquiv.symm f.edge) := by
  let : X.op.Quasicategory := quasicategory_op
  have equiv (f : Edge x y) (h : IsIso (homMk (opEdge f))) :
      IsEquivalenceEdge (SSet.yonedaEquiv.symm f.edge) :=
    HigherToposTheory.isIso_homMk_of_edge_eq f _ (Equiv.apply_symm_apply _ _).symm
      (HigherToposTheory.isIso_homMk_of_isIso_opEdge f h)
  constructor
  · obtain ⟨a, haIso, ha⟩ := hs.exists_isIso ht
    obtain ⟨f, rfl⟩ := Quasicategories.opEdge_surjective (x := x) (y := y) a
    exact ⟨f, (universalArrow_triangle_iff U f s t).1 ha, equiv f haIso⟩
  · intro f g hf hg
    have hfOp := (universalArrow_triangle_iff U f s t).2 hf
    have hgOp := (universalArrow_triangle_iff U g s t).2 hg
    exact ⟨Quasicategories.homMk_opEdge_eq_iff.mp (hs.homMk_eq (hfOp.trans hgOp.symm)),
      equiv f ((hs.iff_isIso hfOp).1 ht)⟩

end HigherAlgebra.Adjunction
