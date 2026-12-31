module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherToposTheory.Chapter4.KappaSmallColimits
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.PresheafAmbient
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HigherAlgebra.Additive.CoproductComparison
import HigherAlgebra.Additive.Corepresentable
import HigherAlgebra.Excision.Evaluation
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Excision.FilteredColimits
import HigherAlgebra.FiniteSpaces.PointedInduction
import HigherAlgebra.FiniteSpaces.Smallness
import HigherAlgebra.Limits.FiniteSubcoproducts
import HigherAlgebra.Limits.LiftedCoproducts
import HigherAlgebra.Pointed.LoopFunctor
import HigherAlgebra.Pointed.SuspensionFunctor
import HigherAlgebra.Pointed.ZeroEdges
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Spectra.SphereGenerator
import HigherAlgebra.Spectra.StabilizationLift
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.AdditiveHomotopyCategory
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.Pretriangulated
import HigherAlgebra.Stable.ShiftFunctors
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.SuspensionUnit
import HigherAlgebra.Stable.Triangulated
import HigherAlgebra.Stable.UniverseLift
import HigherAlgebra.Triangulated.ColimitDetection
import HigherAlgebra.Triangulated.ShiftOfEquivalence
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
import HigherToposTheory.Chapter4.FullKappaSmallColimits
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.EssentiallySmallRealizationFibers
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import HigherToposTheory.Chapter7.YonedaPathComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Small colimits, exact functors, and compact objects in stable quasicategories

Higher Algebra, Proposition 1.4.4.1 (p. 154):

1. A stable quasicategory admits small colimits iff it admits small coproducts
   (`admitsSmallColimits_iff_admitsKappaSmallCoproducts`).
2. Between stable quasicategories admitting small colimits, an exact functor preserves
   small colimits iff it preserves small coproducts
   (`preservesSmallColimits_iff_preservesKappaSmallCoproducts`).
3. In a stable quasicategory admitting small colimits, an object is compact iff every
   map from it to a small coproduct in the homotopy category factors through a finite
   subcoproduct (`isCompactObject_iff_finite_subcoproduct_factorization`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open HigherToposTheory.FunctorFilteredColimits (hasLeftExactFilteredColimits_spaces)
open HigherToposTheory.IndAmbient (liftCone isColimitDiagram_liftCone_iff)
open HigherAlgebra.Additive HigherAlgebra.Excision HigherAlgebra.FiniteSpaces
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open HigherAlgebra.Spectra HigherAlgebra.Stable HigherAlgebra.Triangulated
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsKappaSmall IsZero
  PreservesKappaSmallColimits exists_edge_of_homotopyCategory_hom isKappaSmall_ulift_iff
  quasicategory_ulift_iff)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-! ### Part 1 and Part 2: Small colimits and exact functors -/

/-- A stable quasicategory admits small colimits iff it admits small coproducts. -/
public theorem admitsSmallColimits_iff_admitsKappaSmallCoproducts
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsStable C) :
    AdmitsSmallColimits.{u} C ↔ AdmitsKappaSmallCoproducts C Cardinal.univ.{u, u + 1} := by
  constructor
  · intro hCol A hA X
    have hSmall : Small.{u} A :=
      (Cardinal.small_iff_lift_mk_lt_univ.{u + 1, u} (α := A)).2 (by simpa [HasCardinalLT] using hA)
    let : FunctorToTypes.Small.{u} (nerve (Discrete A)) := LocalMorphismClasses.small_nerve_discrete A
    obtain ⟨q, hq, hcol⟩ := hCol (discreteDiagram X)
    refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨q, hq⟩, ?_⟩
    change IsInfinityColimit _ _
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hcol
  · intro hCoprod K hK p
    have hp := (isStable_iff_admitsPullbacks_and_admitsPushouts.mp hC).2.2.1
    exact (isKappaClosed_of_admitsKappaSmallCoproducts isRegular_univ hp hCoprod).exists_colimitDiagram
      ((isKappaSmall_univ_iff K).mpr hK) p

/-- Between stable quasicategories admitting small colimits, an exact functor preserves
small colimits iff it preserves small coproducts. -/
public theorem preservesSmallColimits_iff_preservesKappaSmallCoproducts
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsStable C) (hD : IsStable D) (hCol : AdmitsSmallColimits.{u} C)
    {F : C ⟶ D} (hF : IsExact F) :
    PreservesSmallColimits.{u} F ↔ PreservesKappaSmallCoproducts F Cardinal.univ.{u, u + 1} := by
  have hPushC : AdmitsPushouts C := (isStable_iff_admitsPullbacks_and_admitsPushouts.mp hC).2.2.1
  have hCl : IsKappaClosed C Cardinal.univ.{u, u + 1} :=
    isKappaClosed_of_admitsKappaSmallCoproducts isRegular_univ hPushC
      ((admitsSmallColimits_iff_admitsKappaSmallCoproducts hC).1 hCol)
  have hPresFin : PreservesFiniteColimits F := (preservesFiniteColimits_iff_isExact hC hD).2 hF
  have hPresPush : PreservesPushouts F := fun q hq => hPresFin (Λ[2, 0] : SSet.{u + 1}) q hq
  have hSmallIff : PreservesSmallColimits.{u} F ↔
      PreservesKappaSmallColimits F Cardinal.univ.{u, u + 1} := by
    rw [preservesKappaSmallColimits_iff_isColimitDiagram F Cardinal.univ.{u, u + 1}]
    constructor
    · intro h K hK q hq
      let : FunctorToTypes.Small.{u} K := (isKappaSmall_univ_iff K).1 hK
      exact h q hq
    · intro h K hK q hq
      exact h ((isKappaSmall_univ_iff K).2 hK) q hq
  rw [hSmallIff,
    preservesKappaSmallColimits_iff_preservesPushouts_and_preservesKappaSmallCoproducts hCl F]
  exact ⟨fun h => h.2, fun h => ⟨hPresPush, h⟩⟩

/-! ### Part 3 helpers -/

/-- Exact functors commute with suspension sections up to homotopy. -/
private theorem areHomotopic_suspension_comp_of_isExact {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (hC : IsStable C) (hD : IsStable D)
    {sC : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hsC : IsSuspensionSection sC)
    {sD : D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D} (hsD : IsSuspensionSection sD)
    {F : C ⟶ D} (hF : IsExact F) :
    AreHomotopic (suspension sC ≫ F) (F ≫ suspension sD) := by
  let Sq := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  have h1 : ∀ x : C _⦋0⦌, ∃ X S, IsSuspensionSquare X S
      ((sC ≫ (ihom Sq).map F).app (op ⦋0⦌) x) := by
    intro x
    have hsq := hsC.isSuspensionSquare x
    let σ : Sq ⟶ C := (functionSpaceVertexEquiv Sq C).symm (sC.app (op ⦋0⦌) x)
    have hev (v : Sq _⦋0⦌) :
        σ.app (op ⦋0⦌) v = (evalAtVertex v C).app (op ⦋0⦌) (sC.app (op ⦋0⦌) x) := by
      have h := evalAtVertex_app_functionSpaceVertexEquiv σ v
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    have hcomp : (sC ≫ (ihom Sq).map F).app (op ⦋0⦌) x = functionSpaceVertexEquiv Sq D (σ ≫ F) := by
      change ((ihom Sq).map F).app (op ⦋0⦌) (sC.app (op ⦋0⦌) x) = _
      rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    have hevF (v : Sq _⦋0⦌) :
        (evalAtVertex v D).app (op ⦋0⦌) ((sC ≫ (ihom Sq).map F).app (op ⦋0⦌) x) =
          F.app (op ⦋0⦌) (σ.app (op ⦋0⦌) v) := by
      rw [hcomp, evalAtVertex_app_functionSpaceVertexEquiv]
      rfl
    refine ⟨F.app (op ⦋0⦌) x, F.app (op ⦋0⦌) ((suspension sC).app (op ⦋0⦌) x),
      ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · rw [hevF, hev, hsq.zero_zero]
    · rw [hevF, hev, hsq.one_one]; rfl
    · rw [hevF]; exact hF.isZero_app ((hev _).symm ▸ hsq.one_zero)
    · rw [hevF]; exact hF.isZero_app ((hev _).symm ▸ hsq.zero_one)
    · rw [hcomp, Equiv.symm_apply_apply]
      exact hF.isPushoutSquare_comp hC hD hsq.isPushoutSquare
  have h2 : ∀ x : C _⦋0⦌, ∃ X S, IsSuspensionSquare X S ((F ≫ sD).app (op ⦋0⦌) x) :=
    fun x => ⟨_, _, hsD.isSuspensionSquare (F.app (op ⦋0⦌) x)⟩
  let l := Subcomplex.lift (sC ≫ (ihom Sq).map F) (range_le_suspensionSquares _ h1)
  let r := Subcomplex.lift (F ≫ sD) (range_le_suspensionSquares _ h2)
  have heq0 : l ≫ (suspensionSquares D).ι ≫ evalAtVertex (squareShapeVertex 0 0) D =
      r ≫ (suspensionSquares D).ι ≫ evalAtVertex (squareShapeVertex 0 0) D := by
    rw [← Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hsC.comp_evalAtVertex_zero_zero,
      Category.id_comp, Category.assoc, hsD.comp_evalAtVertex_zero_zero, Category.comp_id]
  have hhom := (areHomotopic_of_comp_trivialKanFibration
    (trivialKanFibrations_suspensionSquares hD.1 hD.hasCofiber) heq0).comp_right
    ((suspensionSquares D).ι ≫ evalAtVertex (squareShapeVertex 1 1) D)
  have hL : l ≫ (suspensionSquares D).ι ≫ evalAtVertex (squareShapeVertex 1 1) D =
      suspension sC ≫ F := by
    rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, ihom_map_comp_evalAtVertex,
      ← Category.assoc]; rfl
  have hR : r ≫ (suspensionSquares D).ι ≫ evalAtVertex (squareShapeVertex 1 1) D =
      F ≫ suspension sD := by
    rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc]; rfl
  rwa [hL, hR] at hhom

/-- A discrete cocone in a quasicategory that admits coproducts of that shape is a colimit
diagram if its legs form a colimiting cofan in the homotopy category. -/
private theorem isColimitDiagram_of_isColimit_cofan {D : SSet.{u}} [D.Quasicategory]
    {I : Type u} (q : simplicialRightCone (nerve (Discrete I)) ⟶ D)
    (hex : ∃ r : simplicialRightCone (nerve (Discrete I)) ⟶ D,
      simplicialRightConeDiagram.app _ ≫ r = simplicialRightConeDiagram.app _ ≫ q ∧
        IsColimitDiagram r)
    (hCofan : IsColimit (Cofan.mk (mk (colimitConeApex q)) fun i : I =>
      homMk (colimitConeLeg q (discreteVertex i)))) :
    IsColimitDiagram q := by
  let K := nerve (Discrete I)
  let p : K ⟶ D := simplicialRightConeDiagram.app K ≫ q
  obtain ⟨r, hr, hr_col⟩ := hex
  let u : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨r, hr⟩
  let v : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hu_init : IsInitial (simplicialUndercategory p) u := by
    change IsInfinityColimit p u
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hr_col
  obtain ⟨e_raw, he_src, he_tgt⟩ := hu_init.exists_hom v
  let e : Edge u v := Edge.mk e_raw he_src he_tgt
  let π := simplicialUndercategoryProjection p
  have hπ_u : π.app (op ⦋0⦌) u = colimitConeApex r := by
    have h := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm u) π
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm u ≫ simplicialUndercategoryProjection p) =
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ r)
    rw [simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
    dsimp only [u]
    rw [Equiv.apply_symm_apply]
    rfl
  have hπ_v : π.app (op ⦋0⦌) v = colimitConeApex q := by
    have h := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm v) π
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ simplicialUndercategoryProjection p) =
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)
    rw [simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
    dsimp only [v]
    rw [Equiv.apply_symm_apply]
    rfl
  let e' : Edge (colimitConeApex r) (colimitConeApex q) := (e.map π).ofEq hπ_u hπ_v
  -- For each `i : I`, the edge `e` restricts to a 2-simplex exhibiting `leg_r i ≫ e' = leg_q i`.
  have hcomm (i : I) :
      homMk (colimitConeLeg r (discreteVertex i)) ≫ homMk e' =
        eqToHom (congrArg mk (congrArg (fun f : K ⟶ D => f.app (op ⦋0⦌) (discreteVertex i)) hr)) ≫
          homMk (colimitConeLeg q (discreteVertex i)) := by
    let xi := p.app (op ⦋0⦌) (discreteVertex i)
    let j : (Δ[0] : SSet.{u}) ⟶ K := SSet.const (discreteVertex i)
    have hjp : j ≫ p = SSet.const xi := SSet.const_comp (discreteVertex i) p
    let chg := simplicialUndercategoryChange (r := SSet.const xi) p j (𝟙 D)
      (by rw [Category.comp_id]; exact hjp)
    let l : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const xi) :=
      SSet.yonedaEquiv.symm e.edge ≫ chg
    let vu : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const xi) :=
      SSet.yonedaEquiv.symm u ≫ chg
    let vv : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const xi) :=
      SSet.yonedaEquiv.symm v ≫ chg
    let probe {n : ℕ} (z : (Δ[n] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const xi)) :
        (Δ[0 + n + 1] : SSet.{u}) ⟶ D :=
      (simplicialJoinStdIso 0 n).inv ≫ (simplicialUndercategoryHomEquiv (SSet.const xi) _ z).val
    have hface (k : Fin 2) :
        stdSimplex.δ k.succ ≫ probe l = probe (stdSimplex.δ k ≫ l) := by
      have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ k)
      have hd : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ k) =
          SimplexCategory.δ k.succ := by fin_cases k <;> decide
      rw [hd, CategoryTheory.Functor.map_id] at h
      dsimp only [probe]
      rw [simplicialUndercategoryHomEquiv_naturality (SSet.const xi) (stdSimplex.δ k) l,
        ← Category.assoc, ← Category.assoc]
      have hinv : stdSimplex.δ k.succ ≫ (simplicialJoinStdIso 0 1).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ k)) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        erw [h, Iso.inv_hom_id_assoc]
        rfl
      rw [hinv]
    have hbase : stdSimplex.δ 0 ≫ probe l = SSet.yonedaEquiv.symm e'.edge := by
      have hproj : stdSimplex.δ 0 ≫ probe l = l ≫ simplicialUndercategoryProjection (SSet.const xi) := by
        rw [simplicialUndercategoryProjection_homEquiv]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ _ = _
        rw [show SimplexCategory.δ (0 : Fin 3) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ by decide,
          ← simplicialJoinStdIso_inr]
        dsimp only [probe]
        rw [Category.assoc, Iso.hom_inv_id_assoc]
      rw [hproj]
      dsimp only [l, chg]
      rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    have hprobe_eq {w : simplicialRightCone K ⟶ D} (hw : simplicialRightConeDiagram.app K ≫ w = p)
        (vw : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const xi))
        (hvw_def : vw = SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv p).symm ⟨w, hw⟩) ≫ chg) :
        SSet.yonedaEquiv (probe vw) = (colimitConeLeg w (discreteVertex i)).edge := by
      dsimp only [probe]
      rw [hvw_def]
      erw [colimitConeLeg_edge]
      congr 1
      dsimp only [chg]
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id,
        ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    have hδ2 : D.δ 2 (SSet.yonedaEquiv (probe l)) = (colimitConeLeg r (discreteVertex i)).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, show (2 : Fin 3) = (1 : Fin 2).succ by rfl, hface 1]
      have h1 : stdSimplex.δ 1 ≫ l = vu := by
        dsimp only [l, vu]
        rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
      rw [h1]
      exact hprobe_eq hr vu rfl
    have hδ1 : D.δ 1 (SSet.yonedaEquiv (probe l)) = (colimitConeLeg q (discreteVertex i)).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, show (1 : Fin 3) = (0 : Fin 2).succ by rfl, hface 0]
      have h0 : stdSimplex.δ 0 ≫ l = vv := by
        dsimp only [l, vv]
        rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
      rw [h0]
      exact hprobe_eq rfl vv rfl
    have hδ0 : D.δ 0 (SSet.yonedaEquiv (probe l)) = e'.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hbase, Equiv.apply_symm_apply]
    have hsrc_eq : (colimitConeDiagram r).app (op ⦋0⦌) (discreteVertex i) =
        (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i) :=
      congrArg (fun f : K ⟶ D => f.app (op ⦋0⦌) (discreteVertex i)) hr
    let eqLeg : Edge ((colimitConeDiagram r).app (op ⦋0⦌) (discreteVertex i)) (colimitConeApex q) :=
      (colimitConeLeg q (discreteVertex i)).ofEq hsrc_eq.symm rfl
    have htri : homMk (colimitConeLeg r (discreteVertex i)) ≫ homMk e' = homMk eqLeg :=
      HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (SSet.yonedaEquiv (probe l)) hδ2 hδ0 hδ1)
    have heqLeg : homMk eqLeg =
        eqToHom (congrArg mk hsrc_eq) ≫ homMk (colimitConeLeg q (discreteVertex i)) := by
      have hgen : ∀ {x₁ x₂ y : D _⦋0⦌} (a : Edge x₁ y) (b : Edge x₂ y) (hx : x₁ = x₂),
          a.edge = b.edge → homMk a = eqToHom (congrArg mk hx) ≫ homMk b := by
        rintro _ _ _ a b rfl he; simp [Edge.ext he]
      exact hgen eqLeg (colimitConeLeg q (discreteVertex i)) hsrc_eq rfl
    exact htri.trans heqLeg
  -- Both `r` and `q` induce colimiting cofans in `D.HomotopyCategory`, so `homMk e'` is iso.
  obtain ⟨hCofan_r⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hr_col
  have hCofan_r' : IsColimit (Cofan.mk (mk (colimitConeApex r)) fun i : I =>
      eqToHom (congrArg mk (congrArg (fun f : K ⟶ D => f.app (op ⦋0⦌) (discreteVertex i)) hr)).symm ≫
        homMk (colimitConeLeg r (discreteVertex i))) := by
    refine Cofan.IsColimit.mk _
      (fun s => Cofan.IsColimit.desc hCofan_r fun i =>
        eqToHom (congrArg mk (congrArg (fun f : K ⟶ D => f.app (op ⦋0⦌) (discreteVertex i)) hr)) ≫ s.inj i)
      (fun s i => by
        change (eqToHom _ ≫ homMk (colimitConeLeg r (discreteVertex i))) ≫ _ = s.inj i
        rw [Category.assoc]
        erw [Cofan.IsColimit.fac hCofan_r]
        rw [← Category.assoc]
        erw [eqToHom_trans, eqToHom_refl, Category.id_comp])
      (fun s m hm => by
        apply Cofan.IsColimit.hom_ext hCofan_r
        intro i
        erw [Cofan.IsColimit.fac hCofan_r]
        have h : (eqToHom _ ≫ homMk (colimitConeLeg r (discreteVertex i))) ≫ m = s.inj i := hm i
        change homMk (colimitConeLeg r (discreteVertex i)) ≫ m = eqToHom _ ≫ s.inj i
        rw [← h, ← Category.assoc, ← Category.assoc]
        erw [eqToHom_trans, eqToHom_refl, Category.id_comp])
  have he'_iso : IsIso (homMk e') := by
    let iso := hCofan_r'.coconePointUniqueUpToIso hCofan
    have heq : homMk e' = iso.hom := by
      apply Cofan.IsColimit.hom_ext hCofan_r'
      intro i
      have hfac := hCofan_r'.comp_coconePointUniqueUpToIso_hom hCofan ⟨i⟩
      change (eqToHom _ ≫ homMk (colimitConeLeg r (discreteVertex i))) ≫ iso.hom =
        homMk (colimitConeLeg q (discreteVertex i)) at hfac
      change (eqToHom _ ≫ homMk (colimitConeLeg r (discreteVertex i))) ≫ homMk e' =
        (eqToHom _ ≫ homMk (colimitConeLeg r (discreteVertex i))) ≫ iso.hom
      rw [Category.assoc, hcomm i]
      erw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp, hfac]
      rfl
    rw [heq]
    infer_instance
  -- Left fibration `π` reflects equivalences, so `e` is an equivalence in `simplicialUndercategory p`.
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have he_iso : IsIso (homMk e) :=
    isIso_homMk_of_isLeftFibration π (isLeftFibration_simplicialUndercategoryProjection p) e
      (isIso_homMk_of_edge_eq e' (e.map π) rfl he'_iso)
  have hv_init : IsInitial (simplicialUndercategory p) v := by
    have : (simplicialUndercategory p).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    have hu_fin : IsFinal (simplicialUndercategory p).op (SSet.opObjEquiv.symm u) :=
      (isInitial_iff_isFinal_op u).1 hu_init
    have he_op : Nonempty (mk (SSet.opObjEquiv.symm u) ≅ mk (SSet.opObjEquiv.symm v)) := by
      exact (nonempty_iso_op_iff (x := u) (y := v)).2 ⟨asIso (homMk e)⟩
    exact (isInitial_iff_isFinal_op v).2 (isFinal_of_nonempty_iso hu_fin he_op)
  change IsInfinityColimit p v at hv_init
  rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply] at hv_init

/-- The homotopy category of a quasicategory is equivalent to that of its universe lift. -/
private noncomputable def uliftHomotopyCategoryEquiv (C : SSet.{u}) [C.Quasicategory] :
    C.HomotopyCategory ≌ ((SSet.uliftFunctor.{u + 1, u}).obj C).HomotopyCategory := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let liftEdge {x y : C _⦋0⦌} (e : Edge x y) :
      Edge (X := L.obj C) (ULift.up x : (L.obj C) _⦋0⦌) (ULift.up y : (L.obj C) _⦋0⦌) :=
    Edge.mk (ULift.up e.edge : (L.obj C) _⦋1⦌) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)
  let unliftEdge {x y : (L.obj C) _⦋0⦌} (e : Edge x y) : Edge x.down y.down :=
    Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)
  let F : C.HomotopyCategory ⥤ (L.obj C).HomotopyCategory :=
    { obj := fun X => mk (ULift.up (HomotopyCategory.objEquiv X) : (L.obj C) _⦋0⦌)
      map := fun {X Y} f =>
        homMk (liftEdge (exists_edge_of_homotopyCategory_hom f).choose)
      map_id := fun X => by
        induction X using SSet.HomotopyCategory.rec with | mk x =>
        let e : Edge x x := (exists_edge_of_homotopyCategory_hom (𝟙 (mk x))).choose
        have he : homMk e = 𝟙 (mk x) := (exists_edge_of_homotopyCategory_hom (𝟙 (mk x))).choose_spec
        have hcomp : homMk e ≫ homMk (Edge.id x) = homMk (Edge.id x) := by
          rw [HomotopyCategory.homMk_id, Category.comp_id, he]
        obtain ⟨T⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
        have h1 : homMk (liftEdge e) ≫ homMk (Edge.id (X := L.obj C) (ULift.up x)) =
            homMk (Edge.id (X := L.obj C) (ULift.up x)) :=
          HomotopyCategory.homMk_comp_homMk
            (Edge.CompStruct.mk (ULift.up T.simplex : (L.obj C) _⦋2⦌)
              (congrArg ULift.up T.d₂) (congrArg ULift.up T.d₀) (congrArg ULift.up T.d₁))
        erw [HomotopyCategory.homMk_id, Category.comp_id] at h1
        exact h1
      map_comp := fun {X Y Z} f g => by
        induction X using SSet.HomotopyCategory.rec with | mk x =>
        induction Y using SSet.HomotopyCategory.rec with | mk y =>
        induction Z using SSet.HomotopyCategory.rec with | mk z =>
        let ef : Edge x y := (exists_edge_of_homotopyCategory_hom f).choose
        have hef : homMk ef = f := (exists_edge_of_homotopyCategory_hom f).choose_spec
        let eg : Edge y z := (exists_edge_of_homotopyCategory_hom g).choose
        have heg : homMk eg = g := (exists_edge_of_homotopyCategory_hom g).choose_spec
        let efg : Edge x z := (exists_edge_of_homotopyCategory_hom (f ≫ g)).choose
        have hefg : homMk efg = f ≫ g := (exists_edge_of_homotopyCategory_hom (f ≫ g)).choose_spec
        have hcomp : homMk ef ≫ homMk eg = homMk efg := by rw [hef, heg, hefg]
        obtain ⟨T⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
        exact (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
          (e₀₁ := liftEdge ef) (e₁₂ := liftEdge eg) (e₀₂ := liftEdge efg)
          (ULift.up T.simplex : (L.obj C) _⦋2⦌)
          (congrArg ULift.up T.d₂) (congrArg ULift.up T.d₀) (congrArg ULift.up T.d₁))).symm }
  have hF_edge {x y : C _⦋0⦌} (e : Edge x y) : F.map (homMk e) = homMk (liftEdge e) := by
    let e' : Edge x y := (exists_edge_of_homotopyCategory_hom (homMk e)).choose
    have he' : homMk e' = homMk e := (exists_edge_of_homotopyCategory_hom (homMk e)).choose_spec
    have hcomp : homMk e' ≫ homMk (Edge.id y) = homMk e := by
      rw [HomotopyCategory.homMk_id, Category.comp_id, he']
    obtain ⟨T⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
    have h1 : homMk (liftEdge e') ≫ homMk (Edge.id (X := L.obj C) (ULift.up y)) =
        homMk (liftEdge e) :=
      HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
        (ULift.up T.simplex : (L.obj C) _⦋2⦌)
        (congrArg ULift.up T.d₂) (congrArg ULift.up T.d₀) (congrArg ULift.up T.d₁))
    erw [HomotopyCategory.homMk_id, Category.comp_id] at h1
    exact h1
  let G : (L.obj C).HomotopyCategory ⥤ C.HomotopyCategory :=
    { obj := fun X => mk (HomotopyCategory.objEquiv X).down
      map := fun {X Y} f =>
        homMk (unliftEdge (exists_edge_of_homotopyCategory_hom f).choose)
      map_id := fun X => by
        induction X using SSet.HomotopyCategory.rec with | mk x =>
        let e : Edge x x := (exists_edge_of_homotopyCategory_hom (𝟙 (mk x))).choose
        have he : homMk e = 𝟙 (mk x) := (exists_edge_of_homotopyCategory_hom (𝟙 (mk x))).choose_spec
        have hcomp : homMk e ≫ homMk (Edge.id x) = homMk (Edge.id x) := by
          rw [HomotopyCategory.homMk_id, Category.comp_id, he]
        obtain ⟨T⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
        have h1 : homMk (unliftEdge e) ≫ homMk (Edge.id x.down) = homMk (Edge.id x.down) :=
          HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
            T.simplex.down (congrArg ULift.down T.d₂) (congrArg ULift.down T.d₀)
            (congrArg ULift.down T.d₁))
        erw [HomotopyCategory.homMk_id, Category.comp_id] at h1
        exact h1
      map_comp := fun {X Y Z} f g => by
        induction X using SSet.HomotopyCategory.rec with | mk x =>
        induction Y using SSet.HomotopyCategory.rec with | mk y =>
        induction Z using SSet.HomotopyCategory.rec with | mk z =>
        let ef : Edge x y := (exists_edge_of_homotopyCategory_hom f).choose
        have hef : homMk ef = f := (exists_edge_of_homotopyCategory_hom f).choose_spec
        let eg : Edge y z := (exists_edge_of_homotopyCategory_hom g).choose
        have heg : homMk eg = g := (exists_edge_of_homotopyCategory_hom g).choose_spec
        let efg : Edge x z := (exists_edge_of_homotopyCategory_hom (f ≫ g)).choose
        have hefg : homMk efg = f ≫ g := (exists_edge_of_homotopyCategory_hom (f ≫ g)).choose_spec
        have hcomp : homMk ef ≫ homMk eg = homMk efg := by rw [hef, heg, hefg]
        obtain ⟨T⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
        exact (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
          (e₀₁ := unliftEdge ef) (e₁₂ := unliftEdge eg) (e₀₂ := unliftEdge efg)
          T.simplex.down (congrArg ULift.down T.d₂) (congrArg ULift.down T.d₀)
          (congrArg ULift.down T.d₁))).symm }
  have hG_edge {x y : (L.obj C) _⦋0⦌} (e : Edge x y) : G.map (homMk e) = homMk (unliftEdge e) := by
    let e' : Edge x y := (exists_edge_of_homotopyCategory_hom (homMk e)).choose
    have he' : homMk e' = homMk e := (exists_edge_of_homotopyCategory_hom (homMk e)).choose_spec
    have hcomp : homMk e' ≫ homMk (Edge.id y) = homMk e := by
      rw [HomotopyCategory.homMk_id, Category.comp_id, he']
    obtain ⟨T⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
    have h1 : homMk (unliftEdge e') ≫ homMk (Edge.id y.down) = homMk (unliftEdge e) :=
      HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
        T.simplex.down (congrArg ULift.down T.d₂) (congrArg ULift.down T.d₀)
        (congrArg ULift.down T.d₁))
    erw [HomotopyCategory.homMk_id, Category.comp_id] at h1
    exact h1
  refine CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents (fun X => Iso.refl _) fun {X Y} f => ?_)
    (NatIso.ofComponents (fun X => Iso.refl _) fun {X Y} f => ?_)
  · induction X using SSet.HomotopyCategory.rec with | mk x =>
    induction Y using SSet.HomotopyCategory.rec with | mk y =>
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    change homMk e ≫ 𝟙 _ = 𝟙 _ ≫ G.map (F.map (homMk e))
    rw [Category.comp_id, Category.id_comp]
    erw [hF_edge, hG_edge]
    rfl
  · induction X using SSet.HomotopyCategory.rec with | mk x =>
    induction Y using SSet.HomotopyCategory.rec with | mk y =>
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    change F.map (G.map (homMk e)) ≫ 𝟙 _ = 𝟙 _ ≫ homMk e
    rw [Category.comp_id, Category.id_comp]
    erw [hG_edge, hF_edge]
    rfl

/-! ### Part 3: Characterization of compact objects -/

/-- In a stable quasicategory admitting small colimits, an object `X` is compact iff
every map from `X` into a small coproduct in the homotopy category factors through a
finite subcoproduct. -/
public theorem isCompactObject_iff_finite_subcoproduct_factorization
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsStable C) (hCol : AdmitsSmallColimits.{u} C)
    (X : C _⦋0⦌) :
    IsCompactObject.{u + 1, u} X ↔
      ∀ (I : Type (u + 1)) [Small.{u} I] (Y : I → C.HomotopyCategory) (c : Cofan Y),
        Nonempty (IsColimit c) → ∀ f : mk X ⟶ c.pt,
        ∃ (s : Finset I) (d : Cofan (fun i : ↥s => Y i.val)) (hd : IsColimit d)
          (g : mk X ⟶ d.pt),
          g ≫ Cofan.IsColimit.desc hd (fun i => c.inj i.val) = f := by
  constructor
  · intro hX I _ Y c hc f
    exact exists_finite_subcoproduct_factorization hCol hX Y c hc f
  intro hX
  -- Work in the next universe: `C' = ulift C`, `Spc = spaces.{u+1}`, `Sp = spectrumObjects Spc`.
  let UL := SSet.uliftFunctor.{u + 2, u + 1}
  let C' : SSet.{u + 2} := UL.obj C
  let : C'.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have hC' : IsStable C' := isStable_ulift_iff.2 hC
  let Spc : SSet.{u + 2} := spaces.{u + 1}
  let Sp : SSet.{u + 2} := spectrumObjects Spc
  let : Sp.Quasicategory := quasicategory_spectrumObjects Spc
  have hSpacesPres := isPresentableQuasicategory_spaces.{u + 1}
  have htSpaces : ∃ t, IsFinal Spc t := exists_isFinal_spaces
  have hpSpaces : AdmitsPullbacks Spc := fun p => admitsSmallLimits_spaces.{u + 1} p
  have hSp : IsStable Sp := isStable_spectrumObjects htSpaces hpSpaces
  obtain ⟨z⟩ := nonempty_zeroSphere.{u + 1}
  -- 1. Corepresented functor `f : C' ⟶ Spc` is reduced and excisive, hence lifts to exact `F : C' ⟶ Sp`.
  let f : C' ⟶ Spc := printedCovariantYonedaRestriction X
  have hf_fin : PreservesFiniteLimits f :=
    fun J _ q hq => isLimitDiagram_comp_printedCovariantYonedaRestriction X q hq
  have hf_re : IsReduced f ∧ IsExcisive f :=
    (reduced_excisive_iff_preservesFiniteLimits hC').2 hf_fin
  obtain ⟨F, hF_ex, hF_hom⟩ := exists_exact_comp_omegaInfinity hC' htSpaces hpSpaces z hf_re.1 hf_re.2
  -- 2. Obtain the sphere spectrum `𝕊 ∈ Sp` with compactness, corepresentability, and zero detection.
  obtain ⟨L, hL, h𝕊_comp, ⟨h𝕊_corep⟩, h𝕊_detect⟩ := exists_sphereSpectrum z
  let 𝕊 : Sp _⦋0⦌ := L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u + 1})
  -- 3. Equip `C'.HomotopyCategory` and `Sp.HomotopyCategory` with preadditive & triangulated structures.
  obtain ⟨_, _⟩ := hC'.exists_preadditive
  have : HasFiniteProducts C'.HomotopyCategory := hC'.hasFiniteProducts_and_nonempty_preadditive.1
  have : HasFiniteCoproducts C'.HomotopyCategory := by
    have : HasFiniteBiproducts C'.HomotopyCategory := .of_hasFiniteProducts
    infer_instance
  obtain ⟨_, _⟩ := hSp.exists_preadditive
  have : HasFiniteProducts Sp.HomotopyCategory := hSp.hasFiniteProducts_and_nonempty_preadditive.1
  have : HasFiniteCoproducts Sp.HomotopyCategory := by
    have : HasFiniteBiproducts Sp.HomotopyCategory := .of_hasFiniteProducts
    infer_instance
  have : HasZeroObject Sp.HomotopyCategory := hasZeroObject_of_hasTerminal_object
  obtain ⟨sC', hsC'⟩ := exists_isSuspensionSection hC'.1 hC'.hasCofiber
  obtain ⟨sSp, hsSp⟩ := exists_isSuspensionSection hSp.1 hSp.hasCofiber
  obtain ⟨tSp, htSp⟩ := exists_isLoopSection hSp.1 hSp.hasFiber
  have := hC'.isEquivalence_mapHomotopyCategory_suspension hsC'
  have := hSp.isEquivalence_mapHomotopyCategory_suspension hsSp
  obtain ⟨_, ⟨eC'⟩⟩ := exists_hasShift_shiftFunctor_one_iso (mapHomotopyCategory (suspension sC'))
  obtain ⟨_, ⟨eSp⟩⟩ := exists_hasShift_shiftFunctor_one_iso (mapHomotopyCategory (suspension sSp))
  obtain ⟨_, _, _, _⟩ := hSp.exists_isSuspensionTriangulation hsSp eSp
  -- 4. Lift the set-level natural isomorphism `Hom_{hC'}(X↑, -) ≅ Hom_{hSp}(𝕊, F(-))` to `AddCommGrpCat`.
  obtain ⟨hX_corep⟩ := nonempty_corepresentableBy_spacesπ₀_of_zigzag f (ULift.up X)
    (Relation.EqvGen.symm _ _ (printedCovariantYonedaRestriction_pointUnder_zigzag X))
  obtain ⟨hFΩ_iso⟩ := hF_hom.nonempty_mapHomotopyCategory_iso
  have hFcomp : mapHomotopyCategory (F ≫ omegaInfinity Spc z) =
      mapHomotopyCategory F ⋙ mapHomotopyCategory (omegaInfinity Spc z) :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp F (omegaInfinity Spc z))
  let X' : C' _⦋0⦌ := ULift.up X
  let α : mapHomotopyCategory f ⋙ spacesπ₀.{u + 1} ≅
      (mapHomotopyCategory F ⋙ mapHomotopyCategory (omegaInfinity Spc z)) ⋙ spacesπ₀.{u + 1} :=
    Functor.isoWhiskerRight (hFΩ_iso.symm ≪≫ eqToIso hFcomp) spacesπ₀.{u + 1}
  let eSet : preadditiveCoyoneda.obj (op (HomotopyCategory.mk X')) ⋙
        forget AddCommGrpCat ≅
      (mapHomotopyCategory F ⋙ preadditiveCoyoneda.obj (op (HomotopyCategory.mk 𝕊))) ⋙
        forget AddCommGrpCat :=
    NatIso.ofComponents
      (fun Y => Equiv.toIso
        ((hX_corep.homEquiv (Y := Y)).trans
          ((α.app Y).toEquiv.trans (h𝕊_corep.homEquiv (Y := (mapHomotopyCategory F).obj Y)).symm)))
      fun {Y Y'} g => by
        ext u
        apply (h𝕊_corep.homEquiv (Y := (mapHomotopyCategory F).obj Y')).injective
        change (h𝕊_corep.homEquiv ((h𝕊_corep.homEquiv.symm ((α.hom.app Y') (hX_corep.homEquiv (u ≫ g)))))) =
          h𝕊_corep.homEquiv ((h𝕊_corep.homEquiv.symm ((α.hom.app Y) (hX_corep.homEquiv u))) ≫
            (mapHomotopyCategory F).map g)
        rw [Equiv.apply_symm_apply]
        erw [hX_corep.homEquiv_comp, h𝕊_corep.homEquiv_comp, Equiv.apply_symm_apply]
        exact ConcreteCategory.congr_hom (α.hom.naturality g) (hX_corep.homEquiv u)
  have hX'_corep :
      (preadditiveCoyoneda.obj (op (HomotopyCategory.mk X')) ⋙
        forget AddCommGrpCat).CorepresentableBy (HomotopyCategory.mk X') :=
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ => rfl }
  obtain ⟨eGrp, -⟩ := exists_iso_of_corepresentable hX'_corep eSet
  -- 5. `mapHomotopyCategory F` commutes with shift by 1.
  obtain ⟨hComm⟩ := (areHomotopic_suspension_comp_of_isExact hC' hSp hsC' hsSp hF_ex).nonempty_mapHomotopyCategory_iso
  have hSuspC : mapHomotopyCategory (suspension sC' ≫ F) =
      mapHomotopyCategory (suspension sC') ⋙ mapHomotopyCategory F :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
  have hSuspD : mapHomotopyCategory (F ≫ suspension sSp) =
      mapHomotopyCategory F ⋙ mapHomotopyCategory (suspension sSp) :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
  let commF : CategoryTheory.shiftFunctor C'.HomotopyCategory (1 : ℤ) ⋙ mapHomotopyCategory F ≅
      mapHomotopyCategory F ⋙ CategoryTheory.shiftFunctor Sp.HomotopyCategory (1 : ℤ) :=
    Functor.isoWhiskerRight eC' (mapHomotopyCategory F) ≪≫
      (eqToIso hSuspC).symm ≪≫ hComm ≪≫ eqToIso hSuspD ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory F) eSp.symm
  -- 6. Zero detection in `Sp.HomotopyCategory` with respect to `HasShift`.
  have hDetect : ∀ Z : Sp.HomotopyCategory,
      (∀ n : ℤ, Subsingleton (mk 𝕊 ⟶ Z⟦n⟧)) → Limits.IsZero Z := by
    intro Z hZ
    induction Z using SSet.HomotopyCategory.rec with | mk E =>
    refine isZero_homotopyCategory_mk (h𝕊_detect sSp tSp hsSp htSp E fun n => ?_)
    obtain ⟨i⟩ := hSp.nonempty_shiftFunctor_iso hsSp htSp eSp n
    let := hZ n
    exact ((Iso.refl (mk 𝕊)).homCongr (i.app (mk E))).symm.subsingleton
  -- 7. `Sp` is presentable of size `u + 1`, hence admits `(u + 1)`-small colimits.
  let : (pointedFiniteSpaces.{u + 1} : SSet.{u + 2}).Quasicategory :=
    pointedFiniteSpaces_quasicategory
  have hSpPres : IsPresentableQuasicategory.{u + 1, u + 2} Sp :=
    (presentable_and_exists_leftAdjoint_eval_reducedExcisiveFunctors
      isEssentiallySmallQuasicategory_pointedFiniteSpaces hSpacesPres).1
  have hSpCol : AdmitsSmallColimits.{u + 1} Sp := hSpPres.2
  -- 8. Show `F` preserves lifts of `u`-small coproduct diagrams of `C`.
  have hF_presLifted : ∀ (I : Type (u + 1)), HasCardinalLT I Cardinal.univ.{u, u + 1} →
      ∀ q : simplicialRightCone (nerve (Discrete I)) ⟶ C,
        IsCoproductDiagram q → IsColimitDiagram (liftCone.{u + 1, u + 2} q ≫ F) := by
    intro I hI q hq
    have : Small.{u} I :=
      (Cardinal.small_iff_lift_mk_lt_univ.{u + 1, u} (α := I)).2 (by simpa [HasCardinalLT] using hI)
    let J := ULift.{u + 2} I
    have : Small.{u + 1} J := ⟨I, ⟨(Equiv.ulift : J ≃ I)⟩⟩
    -- `Sp.HomotopyCategory` has `J`-indexed coproducts.
    have hHasCoprodSp : HasColimitsOfShape (Discrete J) Sp.HomotopyCategory := by
      refine ⟨fun K => ?_⟩
      let Y : J → Sp.HomotopyCategory := K.obj ∘ Discrete.mk
      let y := fun j => HomotopyCategory.objEquiv (Y j)
      let : FunctorToTypes.Small.{u + 1} (nerve (Discrete J)) :=
        LocalMorphismClasses.small_nerve_discrete J
      obtain ⟨r, hr, hr_col⟩ := hSpCol (discreteDiagram y)
      obtain ⟨hc⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hr_col
      have hy : (fun j => mk ((colimitConeDiagram r).app (op ⦋0⦌) (discreteVertex j))) = Y := by
        funext j
        have h := (congrArg (fun k => k.app (op ⦋0⦌) (discreteVertex j)) hr).trans
          (discreteDiagram_app_zero y j)
        exact congrArg mk h
      have : HasColimit (Discrete.functor Y) :=
        ⟨⟨Cofan.mk (mk (colimitConeApex r)) fun j =>
          eqToHom (congrFun hy j).symm ≫ homMk (colimitConeLeg r (discreteVertex j)),
          Cofan.IsColimit.mk _
            (fun s => Cofan.IsColimit.desc hc fun j => eqToHom (congrFun hy j) ≫ s.inj j)
            (fun s j => by
              change (eqToHom _ ≫ homMk (colimitConeLeg r (discreteVertex j))) ≫ _ = s.inj j
              rw [Category.assoc]
              erw [Cofan.IsColimit.fac hc]
              rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
            (fun s m hm => by
              apply Cofan.IsColimit.hom_ext hc
              intro j
              erw [Cofan.IsColimit.fac hc]
              have h : (eqToHom _ ≫ homMk (colimitConeLeg r (discreteVertex j))) ≫ m = s.inj j := hm j
              change homMk (colimitConeLeg r (discreteVertex j)) ≫ m = eqToHom _ ≫ s.inj j
              rw [← h, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
                Category.id_comp])⟩⟩
      exact hasColimit_of_iso (Discrete.natIsoFunctor (F := K))
    -- `preadditiveCoyoneda.obj (op (mk 𝕊))` preserves `J`-indexed coproducts.
    have : PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op (mk 𝕊))) := by
      refine ⟨fun {K} => ?_⟩
      let Y : J → Sp.HomotopyCategory := K.obj ∘ Discrete.mk
      have : PreservesColimit (Discrete.functor Y) (preadditiveCoyoneda.obj (op (mk 𝕊))) := by
        have : HasCoproduct Y := hHasCoprodSp.has_colimit _
        refine preservesColimit_preadditiveCoyoneda_of_finite_factorization (mk 𝕊)
          (coproductIsCoproduct Y) fun f => ?_
        exact exists_finite_subcoproduct_factorization hSpCol h𝕊_comp Y _
          ⟨coproductIsCoproduct Y⟩ f
      exact preservesColimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := K)).symm
    -- `preadditiveCoyoneda.obj (op (HomotopyCategory.mk X'))` preserves `J`-indexed coproducts.
    have : PreservesColimitsOfShape (Discrete J)
        (preadditiveCoyoneda.obj (op (HomotopyCategory.mk X'))) := by
      let eqv := uliftHomotopyCategoryEquiv C
      refine ⟨fun {K} => ?_⟩
      let Y : J → C'.HomotopyCategory := K.obj ∘ Discrete.mk
      have : PreservesColimit (Discrete.functor Y)
          (preadditiveCoyoneda.obj (op (HomotopyCategory.mk X'))) := by
        -- If `Discrete.functor Y` has a colimit, every map from `mk X'` factors through a finite subcoproduct.
        refine ⟨fun {c} hc => ?_⟩
        have hFact : ∀ f : HomotopyCategory.mk X' ⟶ c.pt,
            ∃ (s : Finset J) (d : Cofan (fun j : ↥s => Y j.val)) (hd : IsColimit d)
              (g : HomotopyCategory.mk X' ⟶ d.pt),
              g ≫ Cofan.IsColimit.desc hd (fun j => c.ι.app ⟨j.val⟩) = f := by
          intro f
          let Y₀ : I → C.HomotopyCategory := fun i => eqv.inverse.obj (Y ⟨i⟩)
          let c₀ : Cofan Y₀ := Cofan.mk (eqv.inverse.obj c.pt) fun i =>
            eqv.inverse.map (c.ι.app ⟨⟨i⟩⟩)
          have hc₀ : IsColimit c₀ := by
            have hcInv : IsColimit (eqv.inverse.mapCocone c) := isColimitOfPreserves eqv.inverse hc
            let coc (s : Cofan Y₀) : Cocone (Discrete.functor Y ⋙ eqv.inverse) := Cocone.mk s.pt
              { app := fun ⟨⟨i⟩⟩ => s.inj i
                naturality := fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ h => by
                  obtain rfl : i = j := congrArg ULift.down (Discrete.eq_of_hom h)
                  simp }
            refine Cofan.IsColimit.mk _ (fun s => hcInv.desc (coc s))
              (fun s i => hcInv.fac (coc s) ⟨⟨i⟩⟩)
              (fun s m hm => hcInv.hom_ext fun ⟨⟨i⟩⟩ => by
                have hfac : eqv.inverse.map (c.ι.app ⟨⟨i⟩⟩) ≫ hcInv.desc (coc s) = s.inj i :=
                  hcInv.fac (coc s) ⟨⟨i⟩⟩
                change eqv.inverse.map (c.ι.app ⟨⟨i⟩⟩) ≫ m =
                  eqv.inverse.map (c.ι.app ⟨⟨i⟩⟩) ≫ hcInv.desc (coc s)
                rw [hfac]
                exact hm i)
          let f₀ : HomotopyCategory.mk X ⟶ c₀.pt := eqv.inverse.map f
          obtain ⟨s₀, d₀, hd₀, g₀, hg₀⟩ := hX I Y₀ c₀ ⟨hc₀⟩ f₀
          let s : Finset J := s₀.map ⟨ULift.up, ULift.up_injective⟩
          let d : Cofan (fun j : ↥s => Y j.val) :=
            Cofan.mk (eqv.functor.obj d₀.pt) fun j =>
              (eqv.counitIso.app (Y j.val)).inv ≫
                eqv.functor.map (d₀.inj ⟨j.val.down, (Finset.mem_map' _).mp j.property⟩)
          have hd : IsColimit d := by
            have hdF : IsColimit (eqv.functor.mapCocone d₀) := isColimitOfPreserves eqv.functor hd₀
            let coc (t : Cofan (fun j : ↥s => Y j.val)) :
                Cocone (Discrete.functor (fun i : ↥s₀ => Y₀ i.val) ⋙ eqv.functor) :=
              Cocone.mk t.pt
                { app := fun ⟨i⟩ => (eqv.counitIso.app (Y ⟨i.val⟩)).hom ≫
                    t.inj ⟨⟨i.val⟩, Finset.mem_map_of_mem _ i.property⟩
                  naturality := fun ⟨i⟩ ⟨j⟩ h => by
                    obtain rfl : i = j := Discrete.eq_of_hom h
                    simp }
            refine Cofan.IsColimit.mk _ (fun t => hdF.desc (coc t))
              (fun t j => by
                change ((eqv.counitIso.app (Y j.val)).inv ≫
                  eqv.functor.map (d₀.inj ⟨j.val.down, (Finset.mem_map' _).mp j.property⟩)) ≫
                  hdF.desc (coc t) = t.inj j
                rw [Category.assoc]
                have hfac : eqv.functor.map (d₀.inj ⟨j.val.down, (Finset.mem_map' _).mp j.property⟩) ≫
                    hdF.desc (coc t) = (eqv.counitIso.app (Y j.val)).hom ≫ t.inj j :=
                  hdF.fac (coc t) ⟨⟨j.val.down, (Finset.mem_map' _).mp j.property⟩⟩
                rw [hfac, Iso.inv_hom_id_assoc])
              (fun t m hm => hdF.hom_ext fun ⟨i⟩ => by
                have h1 : ((eqv.counitIso.app (Y ⟨i.val⟩)).inv ≫ eqv.functor.map (d₀.inj i)) ≫ m =
                    t.inj ⟨⟨i.val⟩, Finset.mem_map_of_mem _ i.property⟩ :=
                  hm ⟨⟨i.val⟩, Finset.mem_map_of_mem _ i.property⟩
                have hfac : eqv.functor.map (d₀.inj i) ≫ hdF.desc (coc t) =
                    (eqv.counitIso.app (Y ⟨i.val⟩)).hom ≫
                      t.inj ⟨⟨i.val⟩, Finset.mem_map_of_mem _ i.property⟩ :=
                  hdF.fac (coc t) ⟨i⟩
                change eqv.functor.map (d₀.inj i) ≫ m =
                  eqv.functor.map (d₀.inj i) ≫ hdF.desc (coc t)
                rw [hfac, ← h1, Category.assoc, Iso.hom_inv_id_assoc])
          let g : HomotopyCategory.mk X' ⟶ d.pt := eqv.functor.map g₀
          refine ⟨s, d, hd, g, ?_⟩
          have hdesc : Cofan.IsColimit.desc hd (fun j => c.ι.app ⟨j.val⟩) =
              eqv.functor.map (Cofan.IsColimit.desc hd₀ (fun i => c₀.inj i.val)) ≫
                (eqv.counitIso.app c.pt).hom := by
            apply Cofan.IsColimit.hom_ext hd
            intro j
            rw [Cofan.IsColimit.fac]
            change c.ι.app ⟨j.val⟩ =
              ((eqv.counitIso.app (Y j.val)).inv ≫
                eqv.functor.map (d₀.inj ⟨j.val.down, (Finset.mem_map' _).mp j.property⟩)) ≫
              eqv.functor.map (Cofan.IsColimit.desc hd₀ (fun i => c₀.inj i.val)) ≫
                (eqv.counitIso.app c.pt).hom
            rw [Category.assoc, ← Functor.map_comp_assoc, Cofan.IsColimit.fac]
            have hnat : (eqv.inverse ⋙ eqv.functor).map (c.ι.app ⟨j.val⟩) ≫
                eqv.counitIso.hom.app c.pt =
                eqv.counitIso.hom.app (Y j.val) ≫ c.ι.app ⟨j.val⟩ :=
              eqv.counitIso.hom.naturality (c.ι.app ⟨j.val⟩)
            change c.ι.app ⟨j.val⟩ =
              (eqv.counitIso.app (Y j.val)).inv ≫
                (eqv.inverse ⋙ eqv.functor).map (c.ι.app ⟨j.val⟩) ≫ eqv.counitIso.hom.app c.pt
            rw [hnat]
            exact (Iso.inv_hom_id_assoc (eqv.counitIso.app (Y j.val)) _).symm
          rw [hdesc, ← Category.assoc]
          have hmap : g ≫ eqv.functor.map (Cofan.IsColimit.desc hd₀ fun i => c₀.inj i.val) =
              eqv.functor.map (eqv.inverse.map f) :=
            (eqv.functor.map_comp g₀ _).symm.trans (congrArg eqv.functor.map hg₀)
          have hnat : eqv.functor.map (eqv.inverse.map f) ≫ (eqv.counitIso.app c.pt).hom =
              (eqv.counitIso.app (HomotopyCategory.mk X')).hom ≫ f :=
            eqv.counitIso.hom.naturality f
          exact (congrArg (· ≫ (eqv.counitIso.app c.pt).hom) hmap).trans
            (hnat.trans (Category.id_comp f))
        let cCofan : Cofan Y := Cofan.mk c.pt fun j => c.ι.app ⟨j⟩
        have hcCofan : IsColimit cCofan := by
          let coc (s : Cofan Y) : Cocone (Discrete.functor Y) := Cocone.mk s.pt
            { app := fun ⟨j⟩ => s.inj j
              naturality := fun ⟨a⟩ ⟨b⟩ h => by obtain rfl : a = b := Discrete.eq_of_hom h; simp }
          exact Cofan.IsColimit.mk _ (fun s => hc.desc (coc s))
            (fun s j => hc.fac (coc s) ⟨j⟩)
            (fun s m hm => hc.hom_ext fun ⟨j⟩ => by
              change c.ι.app ⟨j⟩ ≫ m = c.ι.app ⟨j⟩ ≫ hc.desc (coc s)
              rw [hc.fac (coc s) ⟨j⟩]
              exact hm j)
        have := preservesColimit_preadditiveCoyoneda_of_finite_factorization
          (HomotopyCategory.mk X') hcCofan hFact
        exact ⟨isColimitOfPreserves (preadditiveCoyoneda.obj (op (HomotopyCategory.mk X'))) hc⟩
      exact preservesColimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := K)).symm
    -- Transport along `eGrp` and detect colimit preservation of `mapHomotopyCategory F`.
    have hPresComp : PreservesColimitsOfShape (Discrete J)
        (mapHomotopyCategory F ⋙ preadditiveCoyoneda.obj (op (mk 𝕊))) :=
      preservesColimitsOfShape_of_natIso eGrp
    have : PreservesColimitsOfShape (Discrete J) (mapHomotopyCategory F) :=
      (preservesColimitsOfShape_iff_comp_preadditiveCoyoneda (Discrete J)
        (mapHomotopyCategory F) commF (mk 𝕊) hDetect).2 hPresComp
    -- Upgrade homotopy-category coproduct preservation of `F` to `IsColimitDiagram (liftCone q ≫ F)`.
    let jIso := FiniteAlexandrovSheafShape.uliftNerveIso
      (Discrete.equivalence (Equiv.ulift : J ≃ I)).inverse
      (Discrete.equivalence (Equiv.ulift : J ≃ I)).functor
      (Discrete.functor_ext fun i => Discrete.ext rfl)
      (Discrete.functor_ext fun j => Discrete.ext rfl)
    let q' : simplicialRightCone (nerve (Discrete J)) ⟶ C' :=
      simplicialRightConeFunctor.map jIso.inv ≫ liftCone.{u + 1, u + 2} q
    have hq'_col : IsColimitDiagram q' :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso jIso.inv) _).1
        ((isColimitDiagram_liftCone_iff q).2 hq)
    obtain ⟨hCofan_q'⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hq'_col
    have hCofan_q'F : IsColimit (Cofan.mk (mk (colimitConeApex (q' ≫ F))) fun j : J =>
        homMk (colimitConeLeg (q' ≫ F) (discreteVertex j))) := by
      have hmap := isColimitOfPreserves (mapHomotopyCategory F) hCofan_q'
      have hleg (j : J) : homMk (colimitConeLeg (q' ≫ F) (discreteVertex j)) =
          (mapHomotopyCategory F).map (homMk (colimitConeLeg q' (discreteVertex j))) := by
        change homMk (colimitConeLeg (q' ≫ F) (discreteVertex j)) =
          homMk ((colimitConeLeg q' (discreteVertex j)).map F)
        apply congrArg homMk
        apply Edge.ext
        change (colimitConeLeg (q' ≫ F) (discreteVertex j)).edge =
          F.app (op ⦋1⦌) (colimitConeLeg q' (discreteVertex j)).edge
        rw [colimitConeLeg_edge (q' ≫ F), colimitConeLeg_edge q', ← SSet.yonedaEquiv_comp]
        congr 1
      refine Cofan.IsColimit.mk _
        (fun s => hmap.desc (Cocone.mk s.pt
          { app := fun ⟨j⟩ => s.inj j
            naturality := fun ⟨a⟩ ⟨b⟩ h => by obtain rfl : a = b := Discrete.eq_of_hom h; simp }))
        (fun s j => by
          change homMk (colimitConeLeg (q' ≫ F) (discreteVertex j)) ≫ _ = s.inj j
          rw [hleg j]
          exact hmap.fac _ ⟨j⟩)
        (fun s m hm => hmap.hom_ext fun ⟨j⟩ => by
          have hfac : (mapHomotopyCategory F).map (homMk (colimitConeLeg q' (discreteVertex j))) ≫
              hmap.desc (Cocone.mk s.pt
                { app := fun ⟨j⟩ => s.inj j
                  naturality := fun ⟨a⟩ ⟨b⟩ h => by
                    obtain rfl : a = b := Discrete.eq_of_hom h; simp }) = s.inj j :=
            hmap.fac _ ⟨j⟩
          change (mapHomotopyCategory F).map (homMk (colimitConeLeg q' (discreteVertex j))) ≫ m =
            (mapHomotopyCategory F).map (homMk (colimitConeLeg q' (discreteVertex j))) ≫ _
          rw [hfac, ← hleg j]
          exact hm j)
    have hq'F_col : IsColimitDiagram (q' ≫ F) := by
      apply isColimitDiagram_of_isColimit_cofan (q' ≫ F)
      · let : FunctorToTypes.Small.{u + 1} (nerve (Discrete J)) :=
          LocalMorphismClasses.small_nerve_discrete J
        exact hSpCol (K := nerve (Discrete J))
          (simplicialRightConeDiagram.app (nerve (Discrete J)) ≫ q' ≫ F)
      · exact hCofan_q'F
    have hrew : simplicialRightConeFunctor.map jIso.inv ≫ (liftCone.{u + 1, u + 2} q ≫ F) =
        q' ≫ F := by
      dsimp only [q']
      rw [Category.assoc]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso jIso.inv) _).2 (hrew.symm ▸ hq'F_col)
  -- 9. Conclude `F` preserves `u`-small colimits, hence `u`-small filtered colimits.
  have hPushC : AdmitsPushouts C := (isStable_iff_admitsPullbacks_and_admitsPushouts.mp hC).2.2.1
  have hClC : IsKappaClosed C Cardinal.univ.{u, u + 1} :=
    isKappaClosed_of_admitsKappaSmallCoproducts isRegular_univ hPushC
      ((admitsSmallColimits_iff_admitsKappaSmallCoproducts hC).1 hCol)
  have hFPush : PreservesPushouts F := fun q hq =>
    ((preservesFiniteColimits_iff_isExact hC' hSp).2 hF_ex) (Λ[2, 0] : SSet.{u + 2}) q hq
  have hF_presAll : PreservesKappaSmallColimits F Cardinal.univ.{u, u + 1} :=
    (preservesKappaSmallColimits_iff_preservesLiftedCoproducts hClC hFPush).2 hF_presLifted
  have hFiltC : HasSmallKappaFilteredColimits.{u + 1, 0, u} C Cardinal.aleph0 :=
    ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p => hCol p⟩
  have hF_cont : IsSmallKappaContinuous.{u + 2, 0, u} F Cardinal.aleph0 := by
    refine ⟨(hasSmallKappaFilteredColimits_ulift_iff.{u + 1, 0, u} (C := C)).2 hFiltC,
      inferInstance, fun {K} _ _ c hc => ?_⟩
    have : FunctorToTypes.Small.{u + 1} K :=
      fun d => small_map (equivShrink.{u} (K.obj d))
    let J := FunctorToTypes.shrink.{u + 1} K
    let e : UL.obj J ≅ K := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
    have hJ_u : FunctorToTypes.Small.{u} J :=
      fun d => small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
    have hUL_small : IsKappaSmall (UL.obj J) Cardinal.univ.{u, u + 1} :=
      (isKappaSmall_ulift_iff J _).2 ((isKappaSmall_univ_iff J).2 hJ_u)
    have hc' : IsColimitDiagram (simplicialRightConeFunctor.map e.hom ≫ c) :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc
    have hFc' : IsColimitDiagram ((simplicialRightConeFunctor.map e.hom ≫ c) ≫ F) :=
      (preservesKappaSmallColimits_iff_isColimitDiagram F Cardinal.univ.{u, u + 1}).1
        hF_presAll hUL_small _ hc'
    have hcomp : (simplicialRightConeFunctor.map e.hom ≫ c) ≫ F =
        simplicialRightConeFunctor.map e.hom ≫ (c ≫ F) := Category.assoc _ _ _
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) (c ≫ F)).2 (hcomp ▸ hFc')
  -- 10. `Ω∞` preserves `(u+1)`-small filtered colimits, hence `u`-small filtered colimits.
  have hΩ_cont1 : IsSmallKappaContinuous.{u + 2, 0, u + 1} (omegaInfinity Spc z) Cardinal.aleph0 :=
    isSmallKappaContinuous_eval_reducedExcisiveFunctors hasLeftExactFilteredColimits_spaces z.val
  have hΩ_cont : IsSmallKappaContinuous.{u + 2, 0, u} (omegaInfinity Spc z) Cardinal.aleph0 := by
    refine ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} _ hK p => by
        let : FunctorToTypes.Small.{u + 1} K := fun d => small_map (equivShrink.{u} (K.obj d))
        exact hΩ_cont1.domain.exists_colimit (K := K) hK p⟩,
      inferInstance, fun {K} _ hK c hc => ?_⟩
    let : FunctorToTypes.Small.{u + 1} K := fun d => small_map (equivShrink.{u} (K.obj d))
    exact hΩ_cont1.preserves_colimit hK c hc
  -- 11. Therefore `F ≫ Ω∞`, hence `f = printedCovariantYonedaRestriction X`, is `ℵ₀`-continuous.
  have hFΩ_cont : IsSmallKappaContinuous.{u + 2, 0, u} (F ≫ omegaInfinity Spc z) Cardinal.aleph0 :=
    ⟨hF_cont.domain, hΩ_cont.codomain, fun {K} _ hK c hc => by
      have hcomp : c ≫ (F ≫ omegaInfinity Spc z) = (c ≫ F) ≫ omegaInfinity Spc z :=
        (Category.assoc _ _ _).symm
      exact hcomp.symm ▸ hΩ_cont.preserves_colimit hK (c ≫ F) (hF_cont.preserves_colimit hK c hc)⟩
  have hf_cont : IsSmallKappaContinuous.{u + 2, 0, u} f Cardinal.aleph0 :=
    ⟨hFΩ_cont.domain, hFΩ_cont.codomain, fun {K} _ hK c hc =>
      (isColimitDiagram_iff_of_areHomotopic (hF_hom.comp_left c)).1
        (hFΩ_cont.preserves_colimit hK c hc)⟩
  exact (isKappaCompactObject_iff_isSmallKappaContinuous X).2 hf_cont

end HigherAlgebra.Stable
