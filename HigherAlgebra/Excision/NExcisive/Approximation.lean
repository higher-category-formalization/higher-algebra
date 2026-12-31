module

public import HigherAlgebra.Excision.Differentiable
public import HigherAlgebra.Excision.NExcisive
public import HigherAlgebra.Quasicategories.Triangles
public import HigherToposTheory.Chapter5.Localizations
import HigherAlgebra.Excision.NExcisive.ApproximationValues
import HigherAlgebra.Excision.NExcisive.CartesianReplacement
import HigherAlgebra.Excision.NExcisive.FunctorCubes
import HigherAlgebra.Limits.CommutingColimits
import HigherAlgebra.Limits.EquivalentCones
import HigherAlgebra.Limits.LocalizedCones
import HigherAlgebra.Quasicategories.ExchangeVariables
import HigherAlgebra.Quasicategories.PrecompositionFamilies
import HigherToposTheory.Chapter1.FinitePosetAttachment
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The excisive approximation

Let `C` have finite colimits and a final object, and let `D` be differentiable. We show that the
inclusion of the `n`-excisive functors into `Fun(C, D)` has a left adjoint and that this left
adjoint is left exact (`exists_leftAdjoint_nExcisiveFunctors_ι`).

We treat all functors at once. Let `E` be `Fun(C, D)`. The evaluation functor `C ⟶ Fun(E, D)` is the
first member of an approximation tower. Let `M : C ⟶ Fun(E, D)` be the colimit of this tower, and
let `L : E ⟶ Fun(C, D)` be the functor with exchanged variables. The value of the tower at an
object `F` of `E` is an approximation tower that starts at `F`. Hence `L(F)` is `n`-excisive, and
the arrow `F ⟶ L(F)` is inverted by the `n`-excisive functors. So `L` is the left adjoint.

A finite limit cone in `E` is preserved by all the evaluation functors `E ⟶ D`. The functors that
preserve it are stable under finite limits and sequential colimits. So all the functors `M(c)`
preserve it, and this says that `L` is left exact.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherAlgebra.Limits HigherAlgebra.Localization HigherAlgebra.Quasicategories
open HigherToposTheory.CoefficientSheafIntersection (functorSwapHom functorSwapIso_hom_evalAtVertex)
open HigherToposTheory.FilteredDiagonalBaseChange (admitsFiniteColimits_op_ihom)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits
  admitsFiniteLimits_iff_exists_isLimitDiagram)
open HigherToposTheory.SliceClassification (swapFamily swapFamily_swapFamily swapFamily_app
  swapFamily_evaluation)
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S : Type u} {C D : SSet.{u}} [D.Quasicategory]

/-- A pointwise finite limit cone of functors. -/
private theorem isLimitDiagram_comp_evalAtVertex (hD : AdmitsFiniteLimits D) {A K : SSet.{u}}
    [K.Finite] {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom A).obj D} (hq : IsLimitDiagram q)
    (a : A _⦋0⦌) : IsLimitDiagram (q ≫ evalAtVertex a D) :=
  (isLimitDiagram_functor_iff _ fun _ ↦
    (admitsFiniteLimits_iff_exists_isLimitDiagram D).1 hD K _).1 hq a

/-- A functor that is equivalent to `F` preserves the limit cones that `F` preserves. -/
private theorem isLimitDiagram_comp_of_isEquivalenceEdge {A K : SSet.{u}}
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A} {f : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj D}
    {v w : ((ihom A).obj D) _⦋0⦌} (h : IsArrow f v w) (hf : IsEquivalenceEdge f)
    (hv : IsLimitDiagram (q ≫ (functionSpaceVertexEquiv A D).symm v)) :
    IsLimitDiagram (q ≫ (functionSpaceVertexEquiv A D).symm w) := by
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv A D).surjective v
  obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv A D).surjective w
  rw [Equiv.symm_apply_apply] at hv ⊢
  have h' := h.map ((pre q).app D)
  rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre] at h'
  exact (isLimitDiagram_iff_of_isEquivalenceEdge h' (IsEquivalenceEdge.comp_functor hf _)).1 hv

/-- Let `Z` be a Cartesian cube of functors. If the functors `Z(T)` for nonempty `T` preserve a
limit cone, then so does `Z(∅)`. -/
private theorem isLimitDiagram_comp_of_isCartesianCube [Finite S] (hD : AdmitsFiniteLimits D)
    {A K : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A)
    {Z : nerve (Set S) ⟶ (ihom A).obj D} (hZ : IsCartesianCube Z)
    (h : ∀ T : Set S, T.Nonempty → IsLimitDiagram (q ≫ (functionSpaceVertexEquiv A D).symm
      (Z.app (op ⦋0⦌) (nerveVertex T)))) :
    IsLimitDiagram (q ≫ (functionSpaceVertexEquiv A D).symm
      (Z.app (op ⦋0⦌) (nerveVertex ∅))) := by
  obtain ⟨c, hl, hr, hc⟩ := hZ
  have : (nerve {T : Set S // T.Nonempty}).Finite := FinitePosetAttachment.nerveFin
  have hv : c.app (op ⦋0⦌) (simplicialLeftConeVertex _) = nerveVertex ∅ :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hl).trans (SSet.yonedaEquiv_const _))
  rw [← hv]
  refine isLimitDiagram_comp_of_pointwise q (c ≫ Z)
    (fun x ↦ isLimitDiagram_comp_evalAtVertex hD hc _) fun k ↦ ?_
  obtain ⟨T, rfl⟩ := nerveVertex_surjective k
  have hT : c.app (op ⦋0⦌) (leftConeBaseVertex (nerveVertex T)) = nerveVertex T.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) (nerveVertex T)).trans
      (ComposableArrows.ext₀ rfl)
  have h' := h T.1 T.2
  rw [← hT] at h'
  exact h'

/-- There is an arrow from the identity of `Fun(C, D)` to a left exact functor with excisive values,
and all the values of this arrow are inverted by the excisive functors. -/
private theorem exists_approximation [Finite S] [C.Quasicategory] (hC : AdmitsFiniteColimits C)
    (ht : ∃ t : C _⦋0⦌, IsFinal C t) (hD : IsDifferentiable D) :
    ∃ (L : (ihom C).obj D ⟶ (ihom C).obj D)
      (β : (Δ[1] : SSet.{u}) ⟶ (ihom ((ihom C).obj D)).obj ((ihom C).obj D)),
      IsArrow β (functionSpaceVertexEquiv _ _ (𝟙 _)) (functionSpaceVertexEquiv _ _ L) ∧
      (∀ x, IsCubeExcisive S ((functionSpaceVertexEquiv C D).symm (L.app (op ⦋0⦌) x))) ∧
      (∀ x, ∀ G : C ⟶ D, IsCubeExcisive S G → IsEquivalenceEdge
        (LocalEquivalences.representedEdge (functionSpaceVertexEquiv C D G)
          (β ≫ evalAtVertex x _))) ∧
      PreservesFiniteLimitDiagrams L := by
  obtain ⟨hD₁, hD₂, hD₃⟩ := (isDifferentiable_iff D).1 hD
  obtain ⟨t, ht⟩ := ht
  obtain ⟨J, hJ⟩ := exists_isJoinCube (S := S) hC ht
  let E := (ihom C).obj D
  let U : C ⟶ (ihom E).obj D := swapFamily (𝟙 E)
  have hE (Φ : nerve (ULift.{u} ℕ) ⟶ (ihom E).obj D) := exists_colimitDiagram_functorSimplicialSet Φ
    fun _ ↦ hD₂ _
  have hE' {q : simplicialRightCone (nerve (ULift.{u} ℕ)) ⟶ (ihom E).obj D}
      (hq : IsColimitDiagram q) (G) : IsColimitDiagram (q ≫ evalAtVertex G D) :=
    (isColimitDiagram_functorSimplicialSet_iff (K := nerve (ULift.{u} ℕ)) q
      fun _ ↦ hD₂ _).1 hq G
  obtain ⟨X, hX, hX₀⟩ := hJ.exists_isApproximationTower (admitsFiniteColimits_op_ihom E D hD₁) hE U
  let M : C ⟶ (ihom E).obj D := (functionSpaceVertexEquiv C _).symm (X.app _ (nerveVertex ⊤))
  have hM : functionSpaceVertexEquiv C _ M = X.app _ (nerveVertex ⊤) :=
    Equiv.apply_symm_apply _ _
  let α := nerveLEEdge (le_top : stage 0 ≤ ⊤) ≫ X
  have hα : IsArrow α (functionSpaceVertexEquiv C _ U) (functionSpaceVertexEquiv C _ M) := by
    rw [hM, ← hX₀]
    exact (isArrow_nerveLEEdge _).map X
  have hβ := hα.map (functorSwapHom C E D)
  rw [functorSwapHom_app, functorSwapHom_app, swapFamily_swapFamily] at hβ
  have tower (G : E _⦋0⦌) : IsApproximationTower J (X ≫ (ihom C).map (evalAtVertex G D)) :=
    hX.postcomp (admitsFiniteColimits_op_ihom E D hD₁) (fun Z hZ ↦ hZ.comp_evalAtVertex hD₁ G)
      fun q hq ↦ hE' hq G
  refine ⟨swapFamily M, α ≫ functorSwapHom C E D, hβ, fun G ↦ ?_, fun G G' hG' ↦ ?_,
    fun K _ q hq ↦ isLimitDiagram_functor_of_pointwise _ fun c ↦ ?_⟩
  · have h := (tower G).isCubeExcisive hJ hD
    rw [swapFamily_app, Equiv.symm_apply_apply]
    refine (congrArg (IsCubeExcisive S) ?_).mp h
    rw [Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_post, hM]
    rfl
  · rw [Category.assoc, show functorSwapHom C E D ≫ evalAtVertex G _ = _ from
      functorSwapIso_hom_evalAtVertex C E D G, Category.assoc]
    exact (tower G).isEquivalenceEdge_representedEdge hJ hD₁ hG'
  · rw [Category.assoc, swapFamily_evaluation, ← evalAtVertex_app_functionSpaceVertexEquiv, hM]
    refine hX.value_mem (admitsFiniteColimits_op_ihom E D hD₁)
      (R := fun v ↦ IsLimitDiagram (q ≫ (functionSpaceVertexEquiv E D).symm v))
      isLimitDiagram_comp_of_isEquivalenceEdge
      (fun Z hZ ↦ isLimitDiagram_comp_of_isCartesianCube hD₁ q hZ)
      (fun Φ hΦ hΦ' ↦ hD₃.isLimitDiagram_comp q Φ (fun _ ↦ hE' hΦ _) hΦ') (fun c ↦ ?_) c
    rw [hX₀, evalAtVertex_app_functionSpaceVertexEquiv, ← swapFamily_evaluation,
      swapFamily_swapFamily, Category.id_comp]
    exact isLimitDiagram_comp_evalAtVertex hD₁ hq c

/-- A functor that is equivalent to an excisive functor is excisive. -/
private theorem IsCubeExcisive.of_isEquivalenceEdge {F G : C ⟶ D} (hF : IsCubeExcisive S F)
    {f : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj D}
    (h : IsArrow f (functionSpaceVertexEquiv C D F) (functionSpaceVertexEquiv C D G))
    (hf : IsEquivalenceEdge f) : IsCubeExcisive S G := by
  intro X hX
  have h' := h.map ((pre X).app D)
  rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre] at h'
  exact (isCartesianCube_iff_of_isEquivalenceEdge h' (IsEquivalenceEdge.comp_functor hf _)).1
    (hF X hX)

private theorem isClosedUnderIsomorphisms_isNExcisive (n : ℕ) :
    ObjectProperty.IsClosedUnderIsomorphisms (C := ((ihom C).obj D).HomotopyCategory) fun x ↦
      IsNExcisive n ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)) where
  of_iso {x y} e hx := by
    have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
    obtain ⟨f, hf⟩ :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e.hom
    refine IsCubeExcisive.of_isEquivalenceEdge hx (f := SSet.yonedaEquiv.symm f.edge) ?_
      ((isEquivalenceEdge_edge_iff f).2 (hf ▸ e.isIso_hom))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact isArrow_edge f

/-- Let `C` have finite colimits and a final object, and let `D` be differentiable. Then the
inclusion of the `n`-excisive functors into `Fun(C, D)` has a left adjoint, and every such left
adjoint sends finite limit cones to limit cones. -/
theorem exists_leftAdjoint_nExcisiveFunctors_ι (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C) (ht : ∃ t : C _⦋0⦌, IsFinal C t) (hD : IsDifferentiable D)
    (n : ℕ) :
    (∃ P : (ihom C).obj D ⟶ (nExcisiveFunctors C D n : SSet.{u}),
      IsQuasicategoryLeftAdjoint P (nExcisiveFunctors C D n).ι) ∧
    ∀ P : (ihom C).obj D ⟶ (nExcisiveFunctors C D n : SSet.{u}),
      IsQuasicategoryLeftAdjoint P (nExcisiveFunctors C D n).ι →
        PreservesFiniteLimitDiagrams P := by
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let R : ObjectProperty ((ihom C).obj D).HomotopyCategory := fun x ↦
    IsNExcisive n ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x))
  obtain ⟨L, β, hβ, hL, hinv, hlim⟩ :=
    exists_approximation (S := ULift.{u} (Fin (n + 1))) hC ht hD
  have hβ' (x : ((ihom C).obj D) _⦋0⦌) : β ≫ evalAtVertex x _ ∈ arrowsInvertedBy R := by
    intro z hz
    have h := hinv x _ hz
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hβx (x : ((ihom C).obj D) _⦋0⦌) : IsArrow (β ≫ evalAtVertex x _) x (L.app (op ⦋0⦌) x) := by
    have h := hβ.map (evalAtVertex x _)
    rwa [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv] at h
  constructor
  · refine isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism R fun x ↦
      ⟨β ≫ evalAtVertex x _, ?_, (isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).2
        ⟨?_, hβ' x⟩⟩
    · exact (hβx x).1
    · exact (congrArg (fun v ↦ R (HomotopyCategory.mk v)) (hβx x).2).mpr (hL x)
  · intro P hP K _ q hq
    obtain ⟨g, hg, -⟩ := (existsUnique_comp_nExcisiveFunctors_ι_iff n L).2 hL
    have : R.IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_isNExcisive n
    obtain ⟨h₀, h₁⟩ := isArrow_functionSpaceVertexEquiv_iff.1 hβ
    have h := areHomotopic_leftAdjoint_of_mem_arrowsInvertedBy (R := R) (g := g) hP (uncurry β)
      h₀ (h₁.trans hg.symm) fun x ↦ by
        rw [← comp_evalAtVertex]
        exact hβ' x
    refine (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).2 ?_
    refine isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι R) _ ?_
    exact (congrArg IsLimitDiagram ((Category.assoc _ _ _).trans (congrArg (q ≫ ·) hg))).mpr
      (hlim K q hq)

end HigherAlgebra.Excision
