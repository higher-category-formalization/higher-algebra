module

public import HigherAlgebra.Limits.CompactCoproducts
public import HigherAlgebra.Stable.CompactFamilyClosure
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherAlgebra.Triangulated.CompactGeneration
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Excision.FilteredColimits
import HigherAlgebra.Excision.RightExact
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Limits.ConeComparison
import HigherAlgebra.Pointed.LoopFunctor
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Pointed.SuspensionFunctor
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Spectra.ExactLift
import HigherAlgebra.Spectra.ShiftedEvaluation
import HigherAlgebra.Spectra.SphereDetection
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.AdditiveHomotopyCategory
import HigherAlgebra.Stable.ExactFunctor
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.IndGeneration
import HigherAlgebra.Stable.LocalSmallness
import HigherAlgebra.Stable.ShiftFunctors
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.Triangulated
import HigherAlgebra.Stable.UniverseLift
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AccKappaSubcategory
import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import HigherToposTheory.Chapter7.YonedaPathComponents
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Homotopy-category criterion for compact objects and compact generation in stable ∞-categories

In a stable quasicategory `C` admitting small colimits, an object `X` is compact in `C`
if and only if `X` satisfies the finite subcoproduct factorization criterion in `hC`
(`HigherAlgebra.Triangulated.IsCompactInCategory`).

Combining this with local smallness detection (`HigherAlgebra.Stable.IsStable.isLocallySmall_of_small_hom`),
coproduct lifting (`HigherAlgebra.Limits.admitsSmallColimits_of_hasCoproducts_homotopyCategory`),
and compact family closure (`HigherAlgebra.Stable.IsStable.isKappaCompactlyGenerated_of_compact_family`),
we obtain the homotopy-category criterion for compact generation of stable ∞-categories
(Higher Algebra, Remark 1.4.4.3).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Limits
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Spectra
open HigherAlgebra.Triangulated
open LeanFormalizations.Quasicategories
  (IsFinal IsKappaSmall IsZero quasicategory_ulift_iff fullyFaithfulSSetULift)
open SSet.HomotopyCategory (mk homMk objEquiv)
open scoped Simplicial Prod

universe u v

namespace HigherAlgebra.Stable

section AdditiveAndShiftHelpers

/-- A natural bijection `Hom(X₁, Y) ≃ Hom(X₂, G Y)` for an additive functor `G` between
preadditive categories (with binary biproducts in the domain) automatically respects addition. -/
private def addEquiv_of_natural_homEquiv
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    [Preadditive D₁] [HasBinaryBiproducts D₁] [Preadditive D₂]
    {G : D₁ ⥤ D₂} [G.Additive] {X₁ : D₁} {X₂ : D₂}
    (e : ∀ Y : D₁, (X₁ ⟶ Y) ≃ (X₂ ⟶ G.obj Y))
    (hnat : ∀ {Y Z : D₁} (f : X₁ ⟶ Y) (g : Y ⟶ Z), e Z (f ≫ g) = e Y f ≫ G.map g)
    (Y : D₁) : (X₁ ⟶ Y) ≃+ (X₂ ⟶ G.obj Y) where
  toEquiv := e Y
  map_add' f g := by
    change e Y (f + g) = e Y f + e Y g
    have h : f + g = biprod.lift f g ≫ (biprod.fst + biprod.snd) := by
      rw [Preadditive.comp_add, biprod.lift_fst, biprod.lift_snd]
    rw [h, hnat, G.map_add, Preadditive.comp_add, ← hnat, ← hnat, biprod.lift_fst, biprod.lift_snd]

/-- A functor between categories with zero morphisms that maps a zero object to a zero object
preserves zero morphisms. -/
private theorem preservesZeroMorphisms_of_map_isZero
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    [HasZeroMorphisms D₁] [HasZeroMorphisms D₂]
    {G : D₁ ⥤ D₂} {z : D₁}
    (hz₁ : CategoryTheory.Limits.IsZero z) (hz₂ : CategoryTheory.Limits.IsZero (G.obj z)) :
    G.PreservesZeroMorphisms where
  map_zero X Y := by
    have h0 : (0 : X ⟶ Y) = hz₁.from_ X ≫ hz₁.to_ Y := by
      rw [hz₁.eq_of_tgt (hz₁.from_ X) 0, zero_comp]
    rw [h0, G.map_comp, hz₂.eq_of_tgt (G.map (hz₁.from_ X)) 0, zero_comp]

/-- An exact functor between stable quasicategories induces an additive functor on homotopy
categories. -/
private theorem isAdditive_mapHomotopyCategory_of_isExact
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsStable C) (hD : IsStable D)
    [Preadditive C.HomotopyCategory] [HasBinaryProducts C.HomotopyCategory]
    [Preadditive D.HomotopyCategory]
    {F : C ⟶ D} (hF : IsExact F) :
    (SSet.mapHomotopyCategory F).Additive := by
  have hFinLim : PreservesFiniteLimits F := (preservesFiniteLimits_iff_isExact hC hD).2 hF
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory F) := by
    refine preservesFiniteProducts_mapHomotopyCategory F fun J _ d ↦ ?_
    have : (nerve (Discrete J)).Finite :=
      SSet.finite_of_iso (discreteNerveIsoCoproduct J).symm
    obtain ⟨c, hc⟩ := hC.exists_isInfinityLimit d
    let q := (simplicialOvercategoryVertexEquiv d c).val
    have hqDiag : simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ q = d :=
      (simplicialOvercategoryVertexEquiv d c).property
    have hqLim : IsLimitDiagram q := (isInfinityLimit_iff_isLimitDiagram d c).1 hc
    exact ⟨q, hqDiag, hqLim, hFinLim (nerve (Discrete J)) q hqLim⟩
  have : (SSet.mapHomotopyCategory F).PreservesZeroMorphisms := by
    obtain ⟨z, hz⟩ := hC.1
    exact preservesZeroMorphisms_of_map_isZero (isZero_homotopyCategory hz)
      (isZero_homotopyCategory (hF.isZero_app hz))
  exact Functor.additive_of_preserves_binary_products (SSet.mapHomotopyCategory F)

/-- An exact functor between stable quasicategories commutes with suspension functors up to
homotopy. -/
private theorem areHomotopic_exact_suspension
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsStable C) (hD : IsStable D)
    {sC : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hsC : IsSuspensionSection sC)
    {sD : D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D} (hsD : IsSuspensionSection sD)
    {F : C ⟶ D} (hF : IsExact F) :
    AreHomotopic (F ≫ suspension sD) (suspension sC ≫ F) := by
  let a : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D := F ≫ sD
  let b : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D :=
    sC ≫ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F
  have ha : ∀ x : C _⦋0⦌, ∃ X S, IsSuspensionSquare X S (a.app (op ⦋0⦌) x) :=
    fun x ↦ ⟨_, _, hsD.isSuspensionSquare (F.app (op ⦋0⦌) x)⟩
  have hb : ∀ x : C _⦋0⦌, ∃ X S, IsSuspensionSquare X S (b.app (op ⦋0⦌) x) := by
    intro x
    have hSqC := hsC.isSuspensionSquare x
    let σ := (functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C).symm (sC.app (op ⦋0⦌) x)
    have hVal : (functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) D).symm (b.app (op ⦋0⦌) x) =
        σ ≫ F := by
      apply (functionSpaceVertexEquiv _ D).injective
      rw [Equiv.apply_symm_apply]
      change ((ihom _).map F).app (op ⦋0⦌) (sC.app (op ⦋0⦌) x) =
        functionSpaceVertexEquiv _ D (σ ≫ F)
      rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    have hEval (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
        (evalAtVertex v D).app (op ⦋0⦌) (b.app (op ⦋0⦌) x) =
          F.app (op ⦋0⦌) ((evalAtVertex v C).app (op ⦋0⦌) (sC.app (op ⦋0⦌) x)) := by
      have h1 : b.app (op ⦋0⦌) x = functionSpaceVertexEquiv _ D (σ ≫ F) := by
        rw [← hVal, Equiv.apply_symm_apply]
      have h2 : sC.app (op ⦋0⦌) x = functionSpaceVertexEquiv _ C σ :=
        (Equiv.apply_symm_apply _ _).symm
      rw [h1, h2, evalAtVertex_app_functionSpaceVertexEquiv,
        evalAtVertex_app_functionSpaceVertexEquiv]
      rfl
    refine ⟨F.app (op ⦋0⦌) x, F.app (op ⦋0⦌) ((suspension sC).app (op ⦋0⦌) x), ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hEval]; exact congrArg (F.app (op ⦋0⦌)) hSqC.zero_zero
    · rw [hEval]; exact congrArg (F.app (op ⦋0⦌)) hSqC.one_one
    · rw [hEval]; exact hF.isZero_app hSqC.one_zero
    · rw [hEval]; exact hF.isZero_app hSqC.zero_one
    · rw [hVal]
      exact hF.isPushoutSquare_comp hC hD hSqC.isPushoutSquare
  have h00 : a ≫ evalAtVertex (squareShapeVertex 0 0) D =
      b ≫ evalAtVertex (squareShapeVertex 0 0) D := by
    dsimp only [a, b]
    rw [Category.assoc, hsD.comp_evalAtVertex_zero_zero, Category.comp_id, Category.assoc]
    have hNat : (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F ≫
        evalAtVertex (squareShapeVertex 0 0) D =
        evalAtVertex (squareShapeVertex 0 0) C ≫ F := by
      ext n x; rfl
    rw [hNat, ← Category.assoc, hsC.comp_evalAtVertex_zero_zero, Category.id_comp]
  have hab : AreHomotopic a b :=
    (areHomotopic_of_comp_trivialKanFibration
      (trivialKanFibrations_suspensionSquares hD.1 hD.hasCofiber)
      (f := SSet.Subcomplex.lift a (range_le_suspensionSquares a ha))
      (g := SSet.Subcomplex.lift b (range_le_suspensionSquares b hb)) h00).comp_right
        (suspensionSquares D).ι
  have h11 := hab.comp_right (evalAtVertex (squareShapeVertex 1 1) D)
  have hNat11 : (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F ≫
      evalAtVertex (squareShapeVertex 1 1) D =
      evalAtVertex (squareShapeVertex 1 1) C ≫ F := by
    ext n x; rfl
  have ha11 : a ≫ evalAtVertex (squareShapeVertex 1 1) D = F ≫ suspension sD := Category.assoc _ _ _
  have hb11 : b ≫ evalAtVertex (squareShapeVertex 1 1) D = suspension sC ≫ F := by
    dsimp only [b]; rw [Category.assoc, hNat11, ← Category.assoc]; rfl
  rwa [ha11, hb11] at h11

/-- An exact functor between stable quasicategories commutes with all integer shift functors up
to homotopy. -/
private theorem areHomotopic_exact_shiftFunctor
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsStable C) (hD : IsStable D)
    {sC tC : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (hsC : IsSuspensionSection sC) (htC : IsLoopSection tC)
    {sD tD : D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D}
    (hsD : IsSuspensionSection sD) (htD : IsLoopSection tD)
    {F : C ⟶ D} (hF : IsExact F) (n : ℤ) :
    AreHomotopic (F ≫ shiftFunctor sD tD n) (shiftFunctor sC tC n ≫ F) := by
  have hSusp := areHomotopic_exact_suspension hC hD hsC hsD hF
  have hLoop : AreHomotopic (F ≫ loopFunctor tD) (loopFunctor tC ≫ F) := by
    have h1 : AreHomotopic (F ≫ loopFunctor tD) ((loopFunctor tC ≫ suspension sC) ≫ F ≫ loopFunctor tD) := by
      have h := (hC.areHomotopic_loopFunctor_comp_suspension hsC htC).symm.comp_right (F ≫ loopFunctor tD)
      rwa [Category.id_comp] at h
    have h2 : AreHomotopic (loopFunctor tC ≫ (suspension sC ≫ F) ≫ loopFunctor tD)
        (loopFunctor tC ≫ (F ≫ suspension sD) ≫ loopFunctor tD) :=
      (hSusp.symm.comp_right (loopFunctor tD)).comp_left (loopFunctor tC)
    have h3 : AreHomotopic (loopFunctor tC ≫ F ≫ suspension sD ≫ loopFunctor tD)
        (loopFunctor tC ≫ F) := by
      have h := (hD.areHomotopic_suspension_comp_loopFunctor hsD htD).comp_left (loopFunctor tC ≫ F)
      rwa [Category.comp_id] at h
    rw [Category.assoc] at h1
    simp only [Category.assoc] at h2
    exact (h1.trans h2).trans h3
  have hPow : ∀ (GC : C ⟶ C) (GD : D ⟶ D), AreHomotopic (F ≫ GD) (GC ≫ F) →
      ∀ m : ℕ, AreHomotopic (F ≫ functorPow GD m) (functorPow GC m ≫ F) := by
    intro GC GD hG m
    induction m with
    | zero =>
      change AreHomotopic (F ≫ 𝟙 D) (𝟙 C ≫ F)
      rw [Category.comp_id, Category.id_comp]
      exact AreHomotopic.refl F
    | succ m ih =>
      have hD1 : functorPow GD (m + 1) = functorPow GD m ≫ GD :=
        Function.iterate_succ_apply' (fun G ↦ G ≫ GD) m (𝟙 D)
      have hC1 : functorPow GC (m + 1) = functorPow GC m ≫ GC :=
        Function.iterate_succ_apply' (fun G ↦ G ≫ GC) m (𝟙 C)
      rw [hD1, hC1, ← Category.assoc, Category.assoc]
      exact (ih.comp_right GD).trans ((by rw [Category.assoc]; exact hG.comp_left (functorPow GC m)))
  cases n with
  | ofNat m =>
    exact hPow (suspension sC) (suspension sD) hSusp m
  | negSucc m =>
    exact hPow (loopFunctor tC) (loopFunctor tD) hLoop (m + 1)

/-- Functoriality of `SSet.mapHomotopyCategory` on morphisms of composed simplicial maps. -/
private theorem mapHomotopyCategory_comp_map {A B D : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] [D.Quasicategory] (F : A ⟶ B) (G : B ⟶ D)
    {X Y : A.HomotopyCategory} (f : X ⟶ Y) :
    (SSet.mapHomotopyCategory (F ≫ G)).map f =
      (SSet.mapHomotopyCategory G).map ((SSet.mapHomotopyCategory F).map f) := by
  induction X using SSet.HomotopyCategory.rec with | _ a
  induction Y using SSet.HomotopyCategory.rec with | _ b
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  let e' : SSet.Edge a b := e.ofEq rfl rfl
  have hf : f = homMk e' := he.symm
  subst hf
  have h1 := SSet.mapHomotopyCategory_map_homMk (F ≫ G) e'
  have h2 := SSet.mapHomotopyCategory_map_homMk F e'
  have h3 := SSet.mapHomotopyCategory_map_homMk G (e'.map F)
  exact h1.trans ((congrArg homMk (SSet.Edge.ext rfl)).trans
    (h3.symm.trans (congrArg _ h2.symm)))

/-- An equivalence of hom-sets induced by an equivalence functor, with `toFun = F.map` definitionally. -/
private noncomputable def mapEquivOfIsEquivalence {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (F : D₁ ⥤ D₂) [F.IsEquivalence] {A B : D₁} : (A ⟶ B) ≃ (F.obj A ⟶ F.obj B) where
  toFun := F.map
  invFun g := F.preimage g
  left_inv f := F.preimage_map f
  right_inv g := F.map_preimage g

/-- A vertex `x : C _⦋0⦌` lifted to `(SSet.uliftFunctor.{max u v, u}).obj C _⦋0⦌`, typed cleanly
for implicit-transparency rewriting. -/
private def uliftVertex {C : SSet.{u}} (x : C _⦋0⦌) :
    ((SSet.uliftFunctor.{max u v, u}).obj C) _⦋0⦌ :=
  ULift.up x

/-- The equivalence between `C.HomotopyCategory` and `((SSet.uliftFunctor.{v, u}).obj C).HomotopyCategory`. -/
private noncomputable def homotopyCategoryULiftEquiv (C : SSet.{u}) [C.Quasicategory] :
    C.HomotopyCategory ≌ ((SSet.uliftFunctor.{max u v, u}).obj C).HomotopyCategory :=
  CategoryTheory.Equivalence.mk
    (homotopyCategoryULiftUp.{max u v} C)
    (homotopyCategoryULiftDown.{max u v} C)
    (NatIso.ofComponents (fun X ↦ eqToIso (by
      induction X using SSet.HomotopyCategory.rec with | _ a =>
      exact (homotopyCategoryULiftDown_obj.{max u v, u} C (ULift.up.{max u v, u} a)).symm)) (fun {X Y} f ↦ by
      induction X using SSet.HomotopyCategory.rec with | _ a
      induction Y using SSet.HomotopyCategory.rec with | _ b
      obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
      let e' : SSet.Edge a b := e.ofEq rfl rfl
      have hf : f = homMk e' := he.symm
      subst hf
      have h1 := homotopyCategoryULiftUp_map.{max u v} C e'
      have h2 := homotopyCategoryULiftDown_map.{max u v} C (edgeULiftUp.{max u v} e')
      have h3 : edgeULiftDown (edgeULiftUp.{max u v} e') = e' := SSet.Edge.ext rfl
      have h4 : (homotopyCategoryULiftDown.{max u v} C).map
          ((homotopyCategoryULiftUp.{max u v} C).map (homMk e')) = homMk e' :=
        (congrArg (homotopyCategoryULiftDown.{max u v} C).map h1).trans
          (h2.trans (congrArg homMk h3))
      dsimp only [Functor.id_map, Functor.comp_map, eqToIso.hom]
      rw [h4]
      change homMk e' ≫ eqToHom rfl = eqToHom rfl ≫ homMk e'
      simp))
    (NatIso.ofComponents (fun X ↦ eqToIso (by
      induction X using SSet.HomotopyCategory.rec with | _ a =>
      have : ((SSet.uliftFunctor.{max u v, u}).obj C).Quasicategory :=
        (quasicategory_ulift_iff C).2 inferInstance
      change (homotopyCategoryULiftUp.{max u v} C).obj
        ((homotopyCategoryULiftDown.{max u v} C).obj (mk a)) = mk a
      rw [homotopyCategoryULiftDown_obj]
      rfl)) (fun {X Y} f ↦ by
      have : ((SSet.uliftFunctor.{max u v, u}).obj C).Quasicategory :=
        (quasicategory_ulift_iff C).2 inferInstance
      induction X using SSet.HomotopyCategory.rec with | _ a
      induction Y using SSet.HomotopyCategory.rec with | _ b
      obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
      let e' : SSet.Edge a b := e.ofEq rfl rfl
      have hf : f = homMk e' := he.symm
      subst hf
      have h1 := homotopyCategoryULiftDown_map.{max u v} C e'
      have h2 := homotopyCategoryULiftUp_map.{max u v} C (edgeULiftDown e')
      have h3 : edgeULiftUp.{max u v} (edgeULiftDown e') = e' := SSet.Edge.ext rfl
      have h4 : (homotopyCategoryULiftUp.{max u v} C).map
          ((homotopyCategoryULiftDown.{max u v} C).map (homMk e')) = homMk e' :=
        (congrArg (homotopyCategoryULiftUp.{max u v} C).map h1).trans
          (h2.trans (congrArg homMk h3))
      dsimp only [Functor.id_map, Functor.comp_map, eqToIso.hom]
      rw [h4]
      change homMk e' ≫ eqToHom rfl = eqToHom rfl ≫ homMk e'
      simp))

/-- Reindex a colimit cofan along an equivalence of indexing types. -/
private noncomputable def isColimit_cofan_reindex {D : Type*} [Category* D]
    {J A : Type*} (e : J ≃ A) {X : A → D} {cA : Cofan X} (hcA : IsColimit cA) :
    IsColimit (Cofan.mk cA.pt (fun j : J ↦ cA.inj (e j))) :=
  Cofan.IsColimit.mk _
    (fun t ↦ Cofan.IsColimit.desc hcA fun a ↦
      eqToHom (congrArg X (e.apply_symm_apply a).symm) ≫ t.inj (e.symm a))
    (fun t j ↦ by
      change cA.inj (e j) ≫ _ = t.inj j
      rw [Cofan.IsColimit.fac]
      have hEq : ∀ (k : J) (hk : e k = e j),
          eqToHom (congrArg X hk.symm) ≫ t.inj k = t.inj j := by
        intro k hk; obtain rfl := e.injective hk; simp
      exact hEq (e.symm (e j)) (e.apply_symm_apply (e j)))
    (fun t m hm ↦ by
      apply Cofan.IsColimit.hom_ext hcA
      intro a
      rw [Cofan.IsColimit.fac]
      obtain ⟨j, rfl⟩ := e.surjective a
      have hmj : cA.inj (e j) ≫ m = t.inj j := hm j
      rw [hmj]
      have hEq : ∀ (k : J) (hk : e k = e j),
          eqToHom (congrArg X hk.symm) ≫ t.inj k = t.inj j := by
        intro k hk; obtain rfl := e.injective hk; simp
      exact (hEq (e.symm (e j)) (e.apply_symm_apply (e j))).symm)

/-- Transfer a `u`-small diagram in `(SSet.uliftFunctor.{u + 2, u + 1}).obj C` down to `C` and
lift its colimit cone back up. -/
private theorem exists_colimitDiagram_ulift_of_small {C : SSet.{u + 1}} [C.Quasicategory]
    (col : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)
    {L : SSet.{u + 2}} [FunctorToTypes.Small.{u} L]
    (p : L ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj C) :
    ∃ q : simplicialRightCone L ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj C,
      simplicialRightConeDiagram.app L ≫ q = p ∧ IsColimitDiagram q := by
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let L₀ : SSet.{u + 1} :=
    { obj := fun n ↦ ULift.{u + 1} (Shrink.{u} (L.obj n))
      map := fun f ↦ TypeCat.ofHom fun x ↦
        ULift.up (equivShrink.{u} _ (L.map f ((equivShrink.{u} _).symm x.down)))
      map_id := fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ by
        apply ULift.ext; simp
      map_comp := fun f g ↦ ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ by
        apply ULift.ext; simp }
  let eL : (SSet.uliftFunctor.{u + 2, u + 1}).obj L₀ ≅ L :=
    { hom :=
        { app := fun n ↦ TypeCat.ofHom fun x ↦ (equivShrink.{u} _).symm x.down.down
          naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩⟩ ↦ by
            change (equivShrink.{u} _).symm
              (equivShrink.{u} _ (L.map f ((equivShrink.{u} _).symm x))) =
              L.map f ((equivShrink.{u} _).symm x)
            exact Equiv.symm_apply_apply _ _ }
      inv :=
        { app := fun n ↦ TypeCat.ofHom fun x ↦ ULift.up (ULift.up (equivShrink.{u} _ x))
          naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
            change ULift.up (ULift.up (equivShrink.{u} _ (L.map f x))) =
              ULift.up (ULift.up (equivShrink.{u} _ (L.map f ((equivShrink.{u} _).symm
                (equivShrink.{u} _ x)))))
            rw [Equiv.symm_apply_apply] }
      hom_inv_id := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩⟩ ↦ by
        change ULift.up (ULift.up (equivShrink.{u} _ ((equivShrink.{u} _).symm x))) =
          ULift.up (ULift.up x)
        rw [Equiv.apply_symm_apply])
      inv_hom_id := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        change (equivShrink.{u} _).symm (equivShrink.{u} _ x) = x
        exact Equiv.symm_apply_apply _ _) }
  have hSmallL₀ : FunctorToTypes.Small.{u} L₀ := fun n ↦
    small_of_injective (f := fun x : L₀.obj n ↦ x.down)
      (fun a b h ↦ by cases a; cases b; cases h; rfl)
  let p₀ : L₀ ⟶ C := fullyFaithfulSSetULift.{u + 1, u + 2}.preimage (eL.hom ≫ p)
  obtain ⟨q₀, hq₀Diag, hq₀Col⟩ := col hSmallL₀ p₀
  let qLift : simplicialRightCone L ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj C :=
    simplicialRightConeFunctor.map eL.inv ≫
      (uliftRightConeIso.{u + 1, u + 2} L₀).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map q₀
  have hIsoInv : IsIso eL.inv := Iso.isIso_inv eL
  have hqLiftCol : IsColimitDiagram qLift :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso eL.inv) _).1
      ((isColimitDiagram_ulift_iff q₀).2 hq₀Col)
  have hqLiftDiag : simplicialRightConeDiagram.app L ≫ qLift = p := by
    calc
      simplicialRightConeDiagram.app L ≫ qLift
          = (simplicialRightConeDiagram.app L ≫ simplicialRightConeFunctor.map eL.inv) ≫
              (uliftRightConeIso.{u + 1, u + 2} L₀).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map q₀ := by
            dsimp only [qLift]; rw [Category.assoc]
      _ = eL.inv ≫ (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj L₀) ≫
              (uliftRightConeIso.{u + 1, u + 2} L₀).inv) ≫
              (SSet.uliftFunctor.{u + 2, u + 1}).map q₀ := by
            rw [← simplicialRightConeDiagram.naturality eL.inv, Functor.id_map, Category.assoc,
              Category.assoc]
      _ = eL.inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (simplicialRightConeDiagram.app L₀ ≫ q₀) := by
            rw [uliftRightConeIso_diagram, Functor.map_comp]
      _ = p := by
            rw [hq₀Diag, Functor.FullyFaithful.map_preimage, Iso.inv_hom_id_assoc]
  exact ⟨qLift, hqLiftDiag, hqLiftCol⟩

/-- An edge between two cocones in `simplicialUndercategory p` induces a commutative triangle
with the cocone legs at every vertex `k : K _⦋0⦌`. -/
private theorem homMk_colimitConeLeg_comp_comparison {K D : SSet.{u}} [D.Quasicategory]
    {p : K ⟶ D} {q₁ q₂ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D}
    (hq₁ : simplicialRightConeDiagram.app K ≫ q₁ = p)
    (hq₂ : simplicialRightConeDiagram.app K ≫ q₂ = p)
    (eComp : SSet.Edge ((simplicialUndercategoryVertexEquiv p).symm ⟨q₁, hq₁⟩)
      ((simplicialUndercategoryVertexEquiv p).symm ⟨q₂, hq₂⟩))
    (hApex₁ : (simplicialUndercategoryProjection p).app (op ⦋0⦌)
      ((simplicialUndercategoryVertexEquiv p).symm ⟨q₁, hq₁⟩) = colimitConeApex q₁)
    (hApex₂ : (simplicialUndercategoryProjection p).app (op ⦋0⦌)
      ((simplicialUndercategoryVertexEquiv p).symm ⟨q₂, hq₂⟩) = colimitConeApex q₂)
    (k : K _⦋0⦌) :
    eqToHom (congrArg mk (ConcreteCategory.congr_hom (NatTrans.congr_app hq₁ (op ⦋0⦌)) k).symm) ≫
      homMk (colimitConeLeg q₁ k) ≫ eqToHom (congrArg mk hApex₁.symm) ≫
      homMk (eComp.map (simplicialUndercategoryProjection p)) =
    eqToHom (congrArg mk (ConcreteCategory.congr_hom (NatTrans.congr_app hq₂ (op ⦋0⦌)) k).symm) ≫
      homMk (colimitConeLeg q₂ k) ≫ eqToHom (congrArg mk hApex₂.symm) := by
  let v₁ := (simplicialUndercategoryVertexEquiv p).symm ⟨q₁, hq₁⟩
  let v₂ := (simplicialUndercategoryVertexEquiv p).symm ⟨q₂, hq₂⟩
  let eJoin : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ D :=
    (simplicialUndercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm eComp.edge)).val
  let σ2 : (Δ[2] : SSet.{u}) ⟶ D :=
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ eJoin
  have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ σ2 =
      SSet.yonedaEquiv.symm (colimitConeLeg q₁ k).edge := by
    have hLeg₁ := colimitConeLeg_edge q₁ k
    rw [hLeg₁, Equiv.symm_apply_apply]
    have h1 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hNat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          (simplicialJoinStdIso 0 1).hom = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (2 : Fin 3) := by
        have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
        have hEq : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
            SimplexCategory.δ (2 : Fin 3) := by decide
        rw [hEq, CategoryTheory.Functor.map_id] at h
        exact h
      rw [hNat, Iso.inv_hom_id_assoc]
    have h2 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ eJoin = q₁ := by
      have h := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (1 : Fin 2))
        (SSet.yonedaEquiv.symm eComp.edge)
      rw [← h]
      have hv0 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eComp.edge =
          SSet.yonedaEquiv.symm v₁ := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact eComp.src_eq
      rw [hv0, ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    calc
      stdSimplex.δ (2 : Fin 3) ≫ σ2
          = (simplicialJoinStdIso 0 0).inv ≫
              (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
                simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{u}))) ≫ eJoin := by
            dsimp only [σ2]; rw [← Category.assoc, h1, Category.assoc, Category.assoc]
      _ = (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ eJoin := by
            rw [← CategoryTheory.Functor.map_comp,
              ← Category.assoc (simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 _)),
              ← CategoryTheory.Functor.map_comp]
            congr 3
      _ = (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q₁ := by
            rw [h2]
  have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ σ2 =
      SSet.yonedaEquiv.symm (colimitConeLeg q₂ k).edge := by
    have hLeg₂ := colimitConeLeg_edge q₂ k
    rw [hLeg₂, Equiv.symm_apply_apply]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hNat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
          (simplicialJoinStdIso 0 1).hom = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
        have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
        have hEq : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) =
            SimplexCategory.δ (1 : Fin 3) := by decide
        rw [hEq, CategoryTheory.Functor.map_id] at h
        exact h
      rw [hNat, Iso.inv_hom_id_assoc]
    have h2 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ eJoin = q₂ := by
      have h := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (0 : Fin 2))
        (SSet.yonedaEquiv.symm eComp.edge)
      rw [← h]
      have hv1 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eComp.edge =
          SSet.yonedaEquiv.symm v₂ := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact eComp.tgt_eq
      rw [hv1, ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    calc
      stdSimplex.δ (1 : Fin 3) ≫ σ2
          = (simplicialJoinStdIso 0 0).inv ≫
              (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
                simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{u}))) ≫ eJoin := by
            dsimp only [σ2]; rw [← Category.assoc, h1, Category.assoc, Category.assoc]
      _ = (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ eJoin := by
            rw [← CategoryTheory.Functor.map_comp,
              ← Category.assoc (simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 _)),
              ← CategoryTheory.Functor.map_comp]
            congr 3
      _ = (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q₂ := by
            rw [h2]
  have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ σ2 =
      SSet.yonedaEquiv.symm (eComp.map (simplicialUndercategoryProjection p)).edge := by
    have h1 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
      refine (Iso.comp_inv_eq _).2 ?_
      rw [simplicialJoinStdIso_inr,
        show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) by decide]
      rfl
    have hInr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{u})) =
        simplicialJoinInr K Δ[1] :=
      (simplicialJoinInr_naturality _ (𝟙 _)).trans (Category.id_comp _)
    have hProj : simplicialJoinInr K Δ[1] ≫ eJoin =
        SSet.yonedaEquiv.symm eComp.edge ≫ simplicialUndercategoryProjection p :=
      (simplicialUndercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm eComp.edge)).symm
    calc
      stdSimplex.δ (0 : Fin 3) ≫ σ2
          = simplicialJoinInr K Δ[1] ≫ eJoin := by
            dsimp only [σ2]; rw [← Category.assoc, h1, ← Category.assoc, hInr]
      _ = SSet.yonedaEquiv.symm (eComp.map (simplicialUndercategoryProjection p)).edge := by
            rw [hProj, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  have hTri : homMk ((colimitConeLeg q₁ k).ofEq
        (ConcreteCategory.congr_hom (NatTrans.congr_app hq₁ (op ⦋0⦌)) k) hApex₁.symm) ≫
        homMk (eComp.map (simplicialUndercategoryProjection p)) =
      homMk ((colimitConeLeg q₂ k).ofEq
        (ConcreteCategory.congr_hom (NatTrans.congr_app hq₂ (op ⦋0⦌)) k) hApex₂.symm) := by
    refine SSet.HomotopyCategory.homMk_comp_homMk (.mk (SSet.yonedaEquiv σ2) ?_ ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hδ2, Equiv.apply_symm_apply]; rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hδ0, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hδ1, Equiv.apply_symm_apply]; rfl
  have hOfEq : ∀ {a₁ a₂ b₁ b₂ : D _⦋0⦌} (e : Edge a₁ b₁) (ha : a₁ = a₂) (hb : b₁ = b₂),
      homMk (e.ofEq ha hb) = eqToHom (congrArg mk ha.symm) ≫ homMk e ≫ eqToHom (congrArg mk hb) := by
    rintro a₁ _ b₁ _ e rfl rfl; cases e; rfl
  have h1 := hOfEq (colimitConeLeg q₁ k)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hq₁ (op ⦋0⦌)) k) hApex₁.symm
  have h2 := hOfEq (colimitConeLeg q₂ k)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hq₂ (op ⦋0⦌)) k) hApex₂.symm
  have h3 := (congrArg (· ≫ homMk (eComp.map (simplicialUndercategoryProjection p))) h1.symm).trans
    (hTri.trans h2)
  rw [Category.assoc, Category.assoc] at h3
  exact h3

end AdditiveAndShiftHelpers

section CompactObjectCriterion

/-- Step 1 of `isCompactObject_of_isCompactInCategory`: natural bijection
`Hom_{h(C↑)}(x↑, Y) ≃ Hom_{h(Sp)}(𝕊, F Y)`. -/
private theorem exists_natural_homEquiv_spectrumLift
    {C : SSet.{u + 1}} [C.Quasicategory]
    (x : C _⦋0⦌)
    (z : {s : (pointedFiniteSpaces.{u + 1} : SSet.{u + 2}) _⦋0⦌ // IsZeroSphere s})
    {F : (SSet.uliftFunctor.{u + 2, u + 1}).obj C ⟶ (spectrumObjects spaces.{u + 1} : SSet.{u + 2})}
    (hFHom : AreHomotopic (F ≫ omegaInfinity spaces.{u + 1} z)
      (printedCovariantYonedaRestriction x))
    {L : spaces.{u + 1} ⟶ (spectrumObjects spaces.{u + 1} : SSet.{u + 2})}
    (hLadj : IsQuasicategoryLeftAdjoint L (omegaInfinity spaces.{u + 1} z)) :
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C).Quasicategory :=
      (quasicategory_ulift_iff C).2 inferInstance
    let : (spectrumObjects spaces.{u + 1} : SSet.{u + 2}).Quasicategory :=
      quasicategory_spectrumObjects spaces.{u + 1}
    ∃ e0 : ∀ Y : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C).HomotopyCategory,
        (mk (uliftVertex.{u + 1, u + 2} x) ⟶ Y) ≃
          (mk (L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u + 1})) ⟶
            (SSet.mapHomotopyCategory F).obj Y),
      ∀ {Y Z} (f : mk (uliftVertex.{u + 1, u + 2} x) ⟶ Y) (g : Y ⟶ Z),
        e0 Z (f ≫ g) = e0 Y f ≫ (SSet.mapHomotopyCategory F).map g := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : (spectrumObjects spaces.{u + 1} : SSet.{u + 2}).Quasicategory :=
    quasicategory_spectrumObjects spaces.{u + 1}
  obtain ⟨adjSp⟩ := hLadj.nonempty_adjunction
  obtain ⟨hCorep⟩ := nonempty_corepresentableBy_spacesπ₀_of_zigzag
    (printedCovariantYonedaRestriction x) (uliftVertex.{u + 1, u + 2} x)
    (printedCovariantYonedaRestriction_pointUnder_zigzag x).symm
  obtain ⟨isoFΩ⟩ := hFHom.nonempty_mapHomotopyCategory_iso
  let e0 (Y : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C).HomotopyCategory) :
      (mk (uliftVertex.{u + 1, u + 2} x) ⟶ Y) ≃
        (mk (L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u + 1})) ⟶
          (SSet.mapHomotopyCategory F).obj Y) :=
    (hCorep.homEquiv (Y := Y)).trans
      ((Equiv.ofBijective (spacesπ₀.map (isoFΩ.inv.app Y))
        ((isIso_iff_bijective _).1 (spacesπ₀.map_isIso (isoFΩ.inv.app Y)))).trans
        ((spacesπ₀CorepresentableBy.{u + 1}.homEquiv).symm.trans
          (adjSp.homEquiv (mk (spaces.ofKan onePointSpace.{u + 1}))
            ((SSet.mapHomotopyCategory F).obj Y)).symm))
  refine ⟨e0, fun {Y Z} f g ↦ ?_⟩
  dsimp only [e0, Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [hCorep.homEquiv_comp]
  have hNat1 : spacesπ₀.map (isoFΩ.inv.app Z)
      ((SSet.mapHomotopyCategory (printedCovariantYonedaRestriction x) ⋙ spacesπ₀).map g
        (hCorep.homEquiv f)) =
      (SSet.mapHomotopyCategory (F ≫ omegaInfinity spaces.{u + 1} z) ⋙ spacesπ₀).map g
        (spacesπ₀.map (isoFΩ.inv.app Y) (hCorep.homEquiv f)) := by
    have h := ConcreteCategory.congr_hom
      (congrArg (fun φ ↦ spacesπ₀.map φ) (isoFΩ.inv.naturality g)) (hCorep.homEquiv f)
    simpa only [Functor.map_comp, types_comp_apply, Functor.comp_map] using h
  have hMapComp : (SSet.mapHomotopyCategory (F ≫ omegaInfinity spaces.{u + 1} z)).map g =
      (SSet.mapHomotopyCategory (omegaInfinity spaces.{u + 1} z)).map
        ((SSet.mapHomotopyCategory F).map g) := by
    induction Y using SSet.HomotopyCategory.rec with | _ a
    induction Z using SSet.HomotopyCategory.rec with | _ b
    obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
    let e' : SSet.Edge a b := e.ofEq rfl rfl
    have hg : g = homMk e' := he.symm
    subst hg
    have h1 := SSet.mapHomotopyCategory_map_homMk (F ≫ omegaInfinity spaces.{u + 1} z) e'
    have h2 := SSet.mapHomotopyCategory_map_homMk F e'
    have h3 := SSet.mapHomotopyCategory_map_homMk (omegaInfinity spaces.{u + 1} z) (e'.map F)
    exact h1.trans ((congrArg homMk (SSet.Edge.ext rfl)).trans
      (h3.symm.trans (congrArg _ h2.symm)))
  have hNat1' : spacesπ₀.map (isoFΩ.inv.app Z)
      ((SSet.mapHomotopyCategory (printedCovariantYonedaRestriction x) ⋙ spacesπ₀).map g
        (hCorep.homEquiv f)) =
      spacesπ₀.map ((SSet.mapHomotopyCategory (omegaInfinity spaces.{u + 1} z)).map
        ((SSet.mapHomotopyCategory F).map g))
        (spacesπ₀.map (isoFΩ.inv.app Y) (hCorep.homEquiv f)) :=
    hNat1.trans (ConcreteCategory.congr_hom (congrArg spacesπ₀.map hMapComp) _)
  rw [hNat1']
  let uY : mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
      (SSet.mapHomotopyCategory (omegaInfinity spaces.{u + 1} z)).obj
        ((SSet.mapHomotopyCategory F).obj Y) :=
    spacesπ₀CorepresentableBy.{u + 1}.homEquiv.symm
      (spacesπ₀.map (isoFΩ.inv.app Y) (hCorep.homEquiv f))
  have hNat2 : spacesπ₀CorepresentableBy.{u + 1}.homEquiv.symm
      (spacesπ₀.map ((SSet.mapHomotopyCategory (omegaInfinity spaces.{u + 1} z)).map
        ((SSet.mapHomotopyCategory F).map g))
        (spacesπ₀.map (isoFΩ.inv.app Y) (hCorep.homEquiv f))) =
      uY ≫ (SSet.mapHomotopyCategory (omegaInfinity spaces.{u + 1} z)).map
        ((SSet.mapHomotopyCategory F).map g) := by
    apply spacesπ₀CorepresentableBy.{u + 1}.homEquiv.injective
    have hComp := spacesπ₀CorepresentableBy.{u + 1}.homEquiv_comp
      ((SSet.mapHomotopyCategory (omegaInfinity spaces.{u + 1} z)).map
        ((SSet.mapHomotopyCategory F).map g)) uY
    exact (spacesπ₀CorepresentableBy.{u + 1}.homEquiv.apply_symm_apply _).trans
      ((congrArg _ (spacesπ₀CorepresentableBy.{u + 1}.homEquiv.apply_symm_apply _).symm).trans
        hComp.symm)
  have hAdj := adjSp.homEquiv_naturality_right_symm uY ((SSet.mapHomotopyCategory F).map g)
  exact (congrArg (adjSp.homEquiv (mk (spaces.ofKan onePointSpace.{u + 1}))
    ((SSet.mapHomotopyCategory F).obj Z)).symm hNat2).trans hAdj

/-- Step 2 of `isCompactObject_of_isCompactInCategory`: shifted natural additive equivalences
`Hom_{hC}(X_n, Y) ≃+ Hom_{h(Sp)}(𝕊[n], F(Y↑))` with `X_n` compact in `hC`. -/
private theorem exists_shifted_addEquiv_spectrumLift
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsStable C)
    (x : C _⦋0⦌) (hx : IsCompactInCategory.{u} (mk x))
    (z : {s : (pointedFiniteSpaces.{u + 1} : SSet.{u + 2}) _⦋0⦌ // IsZeroSphere s})
    (hSpFin : ∃ t, IsFinal spaces.{u + 1} t) (hSpPb : AdmitsPullbacks spaces.{u + 1})
    {sC tC : (SSet.uliftFunctor.{u + 2, u + 1}).obj C ⟶
      (ihom ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1])).obj ((SSet.uliftFunctor.{u + 2, u + 1}).obj C)}
    (hsC : IsSuspensionSection sC) (htC : IsLoopSection tC)
    {sSp tSp : (spectrumObjects spaces.{u + 1} : SSet.{u + 2}) ⟶
      (ihom ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1])).obj (spectrumObjects spaces.{u + 1} : SSet.{u + 2})}
    (hsSp : IsSuspensionSection sSp) (htSp : IsLoopSection tSp)
    {F : (SSet.uliftFunctor.{u + 2, u + 1}).obj C ⟶ (spectrumObjects spaces.{u + 1} : SSet.{u + 2})}
    (hFExact : IsExact F)
    (hFHom : AreHomotopic (F ≫ omegaInfinity spaces.{u + 1} z)
      (printedCovariantYonedaRestriction x))
    {L : spaces.{u + 1} ⟶ (spectrumObjects spaces.{u + 1} : SSet.{u + 2})}
    (hLadj : IsQuasicategoryLeftAdjoint L (omegaInfinity spaces.{u + 1} z))
    [Preadditive C.HomotopyCategory] [HasBinaryBiproducts C.HomotopyCategory]
    [Preadditive (spectrumObjects spaces.{u + 1} : SSet.{u + 2}).HomotopyCategory] :
    ∀ n : ℤ,
      let ulEquiv := homotopyCategoryULiftEquiv.{u + 1, u + 2} C
      let 𝕊 := L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u + 1})
      let Xn : C.HomotopyCategory :=
        ulEquiv.inverse.obj (mk ((shiftFunctor sC tC n).app (op ⦋0⦌) (uliftVertex.{u + 1, u + 2} x)))
      IsCompactInCategory.{u} Xn ∧
      ∃ e : ∀ Y : C.HomotopyCategory,
          (Xn ⟶ Y) ≃+ (mk ((shiftFunctor sSp tSp n).app (op ⦋0⦌) 𝕊) ⟶
            (ulEquiv.functor ⋙ SSet.mapHomotopyCategory F).obj Y),
        ∀ {Y Z : C.HomotopyCategory} (f : Xn ⟶ Y) (g : Y ⟶ Z),
          e Z (f ≫ g) = e Y f ≫ (ulEquiv.functor ⋙ SSet.mapHomotopyCategory F).map g := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : (spectrumObjects spaces.{u + 1} : SSet.{u + 2}).Quasicategory :=
    quasicategory_spectrumObjects spaces.{u + 1}
  have hLiftStab : IsStable ((SSet.uliftFunctor.{u + 2, u + 1}).obj C) := isStable_ulift_iff.2 hC
  have hSpStab : IsStable (spectrumObjects spaces.{u + 1} : SSet.{u + 2}) :=
    isStable_spectrumObjects hSpFin hSpPb
  obtain ⟨_, ⟨_⟩⟩ := hLiftStab.hasFiniteProducts_and_nonempty_preadditive
  have : (SSet.mapHomotopyCategory F).Additive :=
    isAdditive_mapHomotopyCategory_of_isExact hLiftStab hSpStab hFExact
  let ulEquiv := homotopyCategoryULiftEquiv.{u + 1, u + 2} C
  let ulUp := ulEquiv.functor
  let ulDown := ulEquiv.inverse
  have : ulUp.IsEquivalence := ulEquiv.isEquivalence_functor
  have : ulDown.IsEquivalence := ulEquiv.isEquivalence_inverse
  have : ulUp.PreservesZeroMorphisms := by
    obtain ⟨zC, hzC⟩ := hC.1
    exact preservesZeroMorphisms_of_map_isZero (isZero_homotopyCategory hzC)
      (isZero_homotopyCategory ⟨isInitial_ulift_iff.2 hzC.1, isFinal_ulift_iff.2 hzC.2⟩)
  have : HasBinaryProducts C.HomotopyCategory := hasBinaryProducts_of_hasBinaryBiproducts
  have : ulUp.Additive := Functor.additive_of_preserves_binary_products ulUp
  have : (ulUp ⋙ SSet.mapHomotopyCategory F).Additive := inferInstance
  obtain ⟨e0, he0_nat⟩ := exists_natural_homEquiv_spectrumLift x z hFHom hLadj
  intro n
  let xLift : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C) _⦋0⦌ := uliftVertex.{u + 1, u + 2} x
  let 𝕊 := L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u + 1})
  let SC := SSet.mapHomotopyCategory (shiftFunctor sC tC n)
  let SC' := SSet.mapHomotopyCategory (shiftFunctor sC tC (-n))
  let SSp := SSet.mapHomotopyCategory (shiftFunctor sSp tSp n)
  let SSp' := SSet.mapHomotopyCategory (shiftFunctor sSp tSp (-n))
  have : SC.IsEquivalence := hLiftStab.isEquivalence_mapHomotopyCategory_shiftFunctor hsC htC n
  have : SC'.IsEquivalence := hLiftStab.isEquivalence_mapHomotopyCategory_shiftFunctor hsC htC (-n)
  have : SSp.IsEquivalence := hSpStab.isEquivalence_mapHomotopyCategory_shiftFunctor hsSp htSp n
  have : SSp'.IsEquivalence := hSpStab.isEquivalence_mapHomotopyCategory_shiftFunctor hsSp htSp (-n)
  have hCompXn : IsCompactInCategory.{u}
      (ulDown.obj (mk ((shiftFunctor sC tC n).app (op ⦋0⦌) xLift))) :=
    hx.map_equivalence (ulEquiv.trans (SC.asEquivalence.trans ulEquiv.symm))
  obtain ⟨isoCAdd⟩ := hLiftStab.nonempty_mapHomotopyCategory_shiftFunctor_iso hsC htC n (-n)
  obtain ⟨isoSpAdd⟩ := hSpStab.nonempty_mapHomotopyCategory_shiftFunctor_iso hsSp htSp (-n) n
  obtain ⟨isoComm⟩ :=
    (areHomotopic_exact_shiftFunctor hLiftStab hSpStab hsC htC hsSp htSp hFExact (-n)).nonempty_mapHomotopyCategory_iso
  have hZeroC : shiftFunctor sC tC (0 : ℤ) = 𝟙 _ := rfl
  have hZeroSp : shiftFunctor sSp tSp (0 : ℤ) = 𝟙 _ := rfl
  have hIsoX0 : SC'.obj (mk ((shiftFunctor sC tC n).app (op ⦋0⦌) xLift)) ≅ mk xLift :=
    isoCAdd.app (mk xLift) ≪≫ eqToIso (by rw [add_neg_cancel, hZeroC]; rfl)
  let hIsoSpInv : ∀ W : (spectrumObjects spaces.{u + 1} : SSet.{u + 2}).HomotopyCategory,
      SSp.obj (SSp'.obj W) ≅ W := fun W ↦
    isoSpAdd.app W ≪≫ eqToIso (by rw [neg_add_cancel, hZeroSp]; rfl)
  let vSh : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C).HomotopyCategory :=
    mk ((shiftFunctor sC tC n).app (op ⦋0⦌) xLift)
  let eRaw (Y : C.HomotopyCategory) :
      (ulDown.obj vSh ⟶ Y) ≃
        (mk ((shiftFunctor sSp tSp n).app (op ⦋0⦌) 𝕊) ⟶
          (ulUp ⋙ SSet.mapHomotopyCategory F).obj Y) :=
    ((mapEquivOfIsEquivalence ulUp).trans
      (Iso.homCongr (ulEquiv.counitIso.app vSh) (Iso.refl _))).trans <|
    ((mapEquivOfIsEquivalence SC').trans
      (Iso.homCongr hIsoX0 (Iso.refl _))).trans <|
    (e0 (SC'.obj (ulUp.obj Y))).trans <|
    (Iso.homCongr (Iso.refl _) (isoComm.symm.app (ulUp.obj Y))).trans <|
    ((mapEquivOfIsEquivalence SSp).trans
      (Iso.homCongr (Iso.refl _) (hIsoSpInv ((SSet.mapHomotopyCategory F).obj (ulUp.obj Y)))))
  have heRaw_nat : ∀ {Y Z : C.HomotopyCategory} (f) (g : Y ⟶ Z),
      eRaw Z (f ≫ g) = eRaw Y f ≫ (ulUp ⋙ SSet.mapHomotopyCategory F).map g := by
    intro Y Z f g
    have hStep : ∀ (W : C.HomotopyCategory) (h : ulDown.obj vSh ⟶ W),
        eRaw W h =
          SSp.map (e0 (SC'.obj (ulUp.obj W))
              (hIsoX0.inv ≫ SC'.map ((ulEquiv.counitIso.app vSh).inv ≫ ulUp.map h)) ≫
            isoComm.inv.app (ulUp.obj W)) ≫
            (hIsoSpInv ((SSet.mapHomotopyCategory F).obj (ulUp.obj W))).hom := by
      intro W h
      change 𝟙 _ ≫ SSp.map (𝟙 _ ≫ e0 (SC'.obj (ulUp.obj W))
          (hIsoX0.inv ≫ SC'.map ((ulEquiv.counitIso.app vSh).inv ≫ ulUp.map h ≫ 𝟙 _) ≫ 𝟙 _) ≫
        isoComm.inv.app (ulUp.obj W)) ≫
        (hIsoSpInv ((SSet.mapHomotopyCategory F).obj (ulUp.obj W))).hom = _
      rw [Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp]
    have hUlComp : ulUp.map (f ≫ g) = ulUp.map f ≫ ulUp.map g := ulUp.map_comp f g
    have hSCComp : ∀ {A B D} (u : A ⟶ B) (v : B ⟶ D), SC'.map (u ≫ v) = SC'.map u ≫ SC'.map v :=
      fun u v ↦ SC'.map_comp u v
    rw [hStep Z (f ≫ g), hStep Y f, hUlComp, ← Category.assoc, hSCComp,
      ← Category.assoc, he0_nat]
    have hNatComm : (SSet.mapHomotopyCategory F).map (SC'.map (ulUp.map g)) ≫
        isoComm.inv.app (ulUp.obj Z) =
        isoComm.inv.app (ulUp.obj Y) ≫ SSp'.map ((SSet.mapHomotopyCategory F).map (ulUp.map g)) := by
      have h := isoComm.inv.naturality (ulUp.map g)
      rw [mapHomotopyCategory_comp_map, mapHomotopyCategory_comp_map] at h
      exact h
    let e0Y := e0 (SC'.obj (ulUp.obj Y))
      (hIsoX0.inv ≫ SC'.map ((ulEquiv.counitIso.app vSh).inv ≫ ulUp.map f))
    have hMid : (e0Y ≫ (SSet.mapHomotopyCategory F).map (SC'.map (ulUp.map g))) ≫
          isoComm.inv.app (ulUp.obj Z) =
        (e0Y ≫ isoComm.inv.app (ulUp.obj Y)) ≫
          SSp'.map ((SSet.mapHomotopyCategory F).map (ulUp.map g)) :=
      (Category.assoc _ _ _).trans ((congrArg (e0Y ≫ ·) hNatComm).trans (Category.assoc _ _ _).symm)
    refine (congrArg (fun k ↦ SSp.map k ≫ (hIsoSpInv _).hom) hMid).trans ?_
    refine ((congrArg (· ≫ _) (SSp.map_comp _ _)).trans (Category.assoc _ _ _)).trans ?_
    refine ((Category.assoc _ _ _).trans ?_).symm
    refine congrArg (SSp.map _ ≫ ·) ?_
    let u := (SSet.mapHomotopyCategory F).map (ulUp.map g)
    have hNatSp : SSp.map (SSp'.map u) ≫ (hIsoSpInv _).hom = (hIsoSpInv _).hom ≫ u := by
      have h := isoSpAdd.hom.naturality u
      have hIdMap : ∀ {A B : (spectrumObjects spaces.{u + 1} : SSet.{u + 2}).HomotopyCategory}
          (v : A ⟶ B), (SSet.mapHomotopyCategory (𝟙 _)).map v = v := by
        intro A B v
        induction A using SSet.HomotopyCategory.rec with | _ a
        induction B using SSet.HomotopyCategory.rec with | _ b
        obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom v
        let e' : SSet.Edge a b := e.ofEq rfl rfl
        have hv : v = homMk e' := he.symm
        subst hv
        exact (SSet.mapHomotopyCategory_map_homMk (𝟙 _) e').trans
          (congrArg homMk (SSet.Edge.ext rfl))
      have hEq0 : ∀ (k : ℤ) (hk : k = 0),
          (SSet.mapHomotopyCategory (shiftFunctor sSp tSp k)).map u ≫
            eqToHom (by rw [hk, hZeroSp]; rfl) =
          eqToHom (by rw [hk, hZeroSp]; rfl) ≫ u := by
        rintro k rfl
        change (SSet.mapHomotopyCategory (𝟙 _)).map u ≫ 𝟙 _ = 𝟙 _ ≫ u
        exact (congrArg (· ≫ 𝟙 _) (hIdMap u)).trans
          ((Category.comp_id u).trans (Category.id_comp u).symm)
      dsimp only [hIsoSpInv, Iso.trans_hom, eqToIso.hom]
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
        ((Category.assoc _ _ _).trans
          (congrArg (isoSpAdd.hom.app _ ≫ ·) (hEq0 (-n + n) (neg_add_cancel n)))))).trans
            (Category.assoc _ _ _).symm
    exact hNatSp.symm
  exact ⟨hCompXn, fun Y ↦ addEquiv_of_natural_homEquiv eRaw heRaw_nat Y, heRaw_nat⟩

/-- Backward direction of HA 1.4.4.1(3): in a stable quasicategory `C` admitting small colimits,
every object satisfying the finite subcoproduct factorization test in the homotopy category `hC`
is a compact object of `C`. -/
public theorem IsStable.isCompactObject_of_isCompactInCategory
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsStable C) (col : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)
    (x : C _⦋0⦌) (hx : IsCompactInCategory.{u} (mk x)) :
    IsCompactObject.{u + 1, u} x := by
  let LiftC : SSet.{u + 2} := (SSet.uliftFunctor.{u + 2, u + 1}).obj C
  let : LiftC.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have hLiftStab : IsStable LiftC := isStable_ulift_iff.2 hC
  let Sp : SSet.{u + 2} := spectrumObjects spaces.{u + 1}
  let : Sp.Quasicategory := quasicategory_spectrumObjects spaces.{u + 1}
  have hSpFin : ∃ t, IsFinal spaces.{u + 1} t := ⟨_, isFinal_onePointSpace.{u + 1}⟩
  have hSpPb : AdmitsPullbacks spaces.{u + 1} := fun p ↦
    let ⟨q, h1, _, h2⟩ := exists_limitDiagram_spaces p
    ⟨q, h1, h2⟩
  have hSpStab : IsStable Sp := isStable_spectrumObjects hSpFin hSpPb
  -- Choose a zero-sphere and shift sections on `LiftC` and `Sp`.
  obtain ⟨⟨z, hz⟩⟩ := nonempty_zeroSphere.{u + 1}
  obtain ⟨sC, hsC⟩ := exists_isSuspensionSection hLiftStab.1 hLiftStab.hasCofiber
  obtain ⟨tC, htC⟩ := exists_isLoopSection hLiftStab.1 hLiftStab.hasFiber
  obtain ⟨sSp, hsSp⟩ := exists_isSuspensionSection hSpStab.1 hSpStab.hasCofiber
  obtain ⟨tSp, htSp⟩ := exists_isLoopSection hSpStab.1 hSpStab.hasFiber
  -- Lift `printedCovariantYonedaRestriction x : LiftC ⟶ spaces.{u + 1}` to an exact functor
  -- `F : LiftC ⟶ Sp` with `F ≫ Ω∞ ≃ printedCovariantYonedaRestriction x`.
  let yx : LiftC ⟶ spaces.{u + 1} := printedCovariantYonedaRestriction x
  have hyxFinLim : PreservesFiniteLimits yx := fun K _ q hq ↦
    isLimitDiagram_comp_printedCovariantYonedaRestriction x q hq
  have hyxRedExc : IsReduced yx ∧ IsExcisive yx :=
    (reduced_excisive_iff_preservesFiniteLimits hLiftStab).2 hyxFinLim
  obtain ⟨F, hFExact, hFHom⟩ := exists_exact_lift_omegaInfinity hLiftStab hSpFin hSpPb
    ⟨z, hz⟩ yx hyxRedExc
  -- Obtain the sphere spectrum detection package on `Sp`.
  obtain ⟨hPresSp, L, hLadj, hSComp, _, hSDetectIso⟩ :=
    exists_sphere_spectrum_detection ⟨z, hz⟩ hsSp htSp
  let 𝕊 : Sp _⦋0⦌ := L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u + 1})
  -- Preadditive structures on `C.HomotopyCategory` and `Sp.HomotopyCategory`.
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  have : HasBinaryBiproducts C.HomotopyCategory := .of_hasBinaryProducts
  obtain ⟨_, ⟨_⟩⟩ := hSpStab.hasFiniteProducts_and_nonempty_preadditive
  let ulEquiv : C.HomotopyCategory ≌ LiftC.HomotopyCategory :=
    homotopyCategoryULiftEquiv.{u + 1, u + 2} C
  let ulUp : C.HomotopyCategory ⥤ LiftC.HomotopyCategory := ulEquiv.functor
  let ulDown : LiftC.HomotopyCategory ⥤ C.HomotopyCategory := ulEquiv.inverse
  have : ulDown.IsEquivalence := ulEquiv.isEquivalence_inverse
  -- Steps 1–2: Shifted natural additive equivalences `Hom_{hC}(X_n, Y) ≃+ Hom_{h(Sp)}(𝕊[n], F(Y↑))`.
  have hShiftAddEquiv := exists_shifted_addEquiv_spectrumLift hC x hx ⟨z, hz⟩ hSpFin hSpPb
    hsC htC hsSp htSp hFExact hFHom hLadj
  -- Step 3: `F : LiftC ⟶ Sp` preserves all `u`-small coproducts.
  have hFSmallCop : ∀ (A : Type (u + 2)) [Small.{u} A]
      (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 2}) ⟶ LiftC),
      IsColimitDiagram q → IsColimitDiagram (q ≫ F) := by
    intro A _ q hq
    -- Reindex `A` to `J : Type (u + 1)` with `Small.{u} J` via `Shrink.{u} A`.
    let J : Type (u + 1) := ULift.{u + 1} (Shrink.{u} A)
    have : Small.{u} J := small_of_injective (f := fun j : J ↦ j.down) (fun a b h ↦ by cases a; cases b; cases h; rfl)
    let eAJ : J ≃ A := Equiv.ulift.trans (equivShrink A).symm
    -- Compare `q ≫ F` with a colimit diagram `q'` of `colimitConeDiagram q ≫ F` in `Sp`.
    have hSmallA : FunctorToTypes.Small.{u + 1} (nerve (Discrete A)) := by
      have : Small.{u + 1} A := small_of_injective (f := fun a : A ↦ ULift.up.{u + 1} (equivShrink.{u} A a))
        (fun a b h ↦ (equivShrink.{u} A).injective (ULift.up.inj h))
      exact fun d ↦ LocalMorphismClasses.small_nerve_discrete _ d
    obtain ⟨q'₀, hq'Diag, hq'Col⟩ := @hPresSp.2 _ hSmallA (colimitConeDiagram q ≫ F)
    let q' : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 2}) ⟶ Sp := q'₀
    let v' : (simplicialUndercategory (colimitConeDiagram q ≫ F)) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv _).symm ⟨q', hq'Diag⟩
    let vF : (simplicialUndercategory (colimitConeDiagram q ≫ F)) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv _).symm ⟨q ≫ F, (Category.assoc _ q F).symm⟩
    have hv'Col : IsInfinityColimit (colimitConeDiagram q ≫ F) v' := by
      rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    obtain ⟨eComp⟩ := exists_colimitComparison_edge vF hv'Col
    suffices hIso : IsIso (homMk (eComp.map (simplicialUndercategoryProjection _))) by
      have hvFCol := (isIso_colimitComparison_iff hv'Col eComp).1 hIso
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply] at hvFCol
      exact hvFCol
    -- Prove `IsIso (homMk (eComp.map π))` by isomorphism detection of `{𝕊[n]}_{n : ℤ}`.
    let θ := homMk (eComp.map (simplicialUndercategoryProjection _))
    have hApexEq : ∀ (q₀ : simplicialRightCone (nerve (Discrete A)) ⟶ Sp)
        (hq₀ : simplicialRightConeDiagram.app _ ≫ q₀ = colimitConeDiagram q ≫ F),
        (simplicialUndercategoryProjection (colimitConeDiagram q ≫ F)).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv _).symm ⟨q₀, hq₀⟩) = colimitConeApex q₀ := by
      intro q₀ hq₀
      have h := simplicialUndercategoryProjection_homEquiv (colimitConeDiagram q ≫ F)
        (SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv _).symm ⟨q₀, hq₀⟩))
      have hval : (simplicialUndercategoryHomEquiv (colimitConeDiagram q ≫ F) Δ[0]
          (SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv _).symm ⟨q₀, hq₀⟩))).val =
          q₀ := by
        rw [← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
      rw [hval] at h
      have h0 := congrArg (fun f ↦ SSet.yonedaEquiv f) h
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h0
      exact h0
    have hSrcApex : (simplicialUndercategoryProjection _).app (op ⦋0⦌) v' = colimitConeApex q' :=
      hApexEq q' hq'Diag
    have hTgtApex : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vF =
        colimitConeApex (q ≫ F) :=
      hApexEq (q ≫ F) (Category.assoc _ q F).symm
    -- Reindex `c_q` and `c_{q'}` over `J : Type (u + 1)` and apply `bijective_postcomp_of_isCompactInCategory`.
    obtain ⟨hcQ⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hq
    obtain ⟨hcQ'⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hq'Col
    let Y₁ : J → C.HomotopyCategory := fun j ↦
      ulDown.obj (mk ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex (eAJ j))))
    let c₁ : Cofan Y₁ := Cofan.mk (ulDown.obj (mk (colimitConeApex q))) fun j ↦
      ulDown.map (homMk (colimitConeLeg q (discreteVertex (eAJ j))))
    have hc₁ : IsColimit c₁ := by
      let cQ_J := Cofan.mk (mk (colimitConeApex q)) fun j : J ↦
        homMk (colimitConeLeg q (discreteVertex (eAJ j)))
      have hcQ_J : IsColimit cQ_J := isColimit_cofan_reindex eAJ hcQ
      let eD₁ : Discrete.functor Y₁ ≅
          Discrete.functor (fun j : J ↦ mk ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex (eAJ j)))) ⋙
            ulDown := Discrete.natIso fun ⟨j⟩ ↦ Iso.refl _
      refine (IsColimit.precomposeInvEquiv eD₁ c₁).1 ?_
      exact IsColimit.ofIsoColimit (isColimitOfPreserves ulDown hcQ_J)
        (Cocone.ext (Iso.refl _) fun ⟨j⟩ ↦ by
          dsimp only [Functor.mapCocone_ι_app, Cocone.precompose_obj_ι, NatTrans.comp_app,
            Iso.refl_hom, Category.comp_id, eD₁, Discrete.natIso_inv_app, Iso.refl_inv,
            Category.id_comp]
          rfl)
    let Y₂ : J → Sp.HomotopyCategory := fun j ↦
      (ulUp ⋙ SSet.mapHomotopyCategory F).obj (Y₁ j)
    let hY₂Eq (j : J) : mk ((colimitConeDiagram q').app (op ⦋0⦌) (discreteVertex (eAJ j))) ≅ Y₂ j :=
      eqToIso (by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hq'Diag (op ⦋0⦌)) (discreteVertex (eAJ j))
        exact congrArg mk h1) ≪≫
        (SSet.mapHomotopyCategory F).mapIso (ulEquiv.counitIso.app _).symm
    let c₂ : Cofan Y₂ := Cofan.mk (mk ((simplicialUndercategoryProjection _).app (op ⦋0⦌) v')) fun j ↦
      (hY₂Eq j).inv ≫ homMk (colimitConeLeg q' (discreteVertex (eAJ j))) ≫
        eqToHom (congrArg mk hSrcApex.symm)
    have hc₂ : IsColimit c₂ := by
      let cQ'_J := Cofan.mk (mk (colimitConeApex q')) fun j : J ↦
        homMk (colimitConeLeg q' (discreteVertex (eAJ j)))
      have hcQ'_J : IsColimit cQ'_J := isColimit_cofan_reindex eAJ hcQ'
      let eD₂ : Discrete.functor Y₂ ≅
          Discrete.functor (fun j : J ↦ mk ((colimitConeDiagram q').app (op ⦋0⦌) (discreteVertex (eAJ j)))) :=
        Discrete.natIso fun ⟨j⟩ ↦ (hY₂Eq j).symm
      refine (IsColimit.precomposeInvEquiv eD₂ c₂).1 ?_
      exact IsColimit.ofIsoColimit hcQ'_J (Cocone.ext (eqToIso (congrArg mk hSrcApex.symm)) fun ⟨j⟩ ↦ by
        dsimp only [Cocone.precompose_obj_ι, NatTrans.comp_app, eD₂, Discrete.natIso_inv_app,
          Iso.symm_inv, eqToIso.hom]
        change homMk (colimitConeLeg q' (discreteVertex (eAJ j))) ≫ eqToHom _ =
          (hY₂Eq j).hom ≫ (hY₂Eq j).inv ≫ homMk (colimitConeLeg q' (discreteVertex (eAJ j))) ≫
            eqToHom _
        rw [Iso.hom_inv_id_assoc])
    -- Check that the comparison morphism `θ` intertwines the cofan injections.
    have hθCompat (j : J) :
        c₂.inj j ≫ θ ≫ eqToHom (congrArg mk hTgtApex) ≫
          eqToHom (congrArg mk (colimitConeApex_comp_app q F)) ≫
          (SSet.mapHomotopyCategory F).map (ulEquiv.counitIso.inv.app (mk (colimitConeApex q))) =
        (ulUp ⋙ SSet.mapHomotopyCategory F).map (c₁.inj j) := by
      have hCompTri := homMk_colimitConeLeg_comp_comparison (q₁ := q') hq'Diag
        (Category.assoc _ q F).symm eComp hSrcApex hTgtApex (discreteVertex (eAJ j))
      have hOfEq : ∀ {a₁ a₂ b₁ b₂ : Sp _⦋0⦌} (e : Edge a₁ b₁) (ha : a₁ = a₂) (hb : b₁ = b₂),
          homMk (e.ofEq ha hb) = eqToHom (congrArg mk ha.symm) ≫ homMk e ≫ eqToHom (congrArg mk hb) := by
        rintro a₁ _ b₁ _ e rfl rfl; cases e; rfl
      have hLegF : homMk (colimitConeLeg (q ≫ F) (discreteVertex (eAJ j))) ≫
          eqToHom (congrArg mk (colimitConeApex_comp_app q F)) =
          (SSet.mapHomotopyCategory F).map (homMk (colimitConeLeg q (discreteVertex (eAJ j)))) := by
        rw [SSet.mapHomotopyCategory_map_homMk]
        have hEqEdge : (colimitConeLeg (q ≫ F) (discreteVertex (eAJ j))).edge =
            ((colimitConeLeg q (discreteVertex (eAJ j))).map F).edge := by
          apply SSet.yonedaEquiv.symm.injective
          rw [colimitConeLeg_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, colimitConeLeg_edge,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          simp only [Category.assoc]
        have hE : colimitConeLeg (q ≫ F) (discreteVertex (eAJ j)) =
            ((colimitConeLeg q (discreteVertex (eAJ j))).map F).ofEq rfl
              (colimitConeApex_comp_app q F).symm := Edge.ext hEqEdge
        have hOf := hOfEq ((colimitConeLeg q (discreteVertex (eAJ j))).map F) rfl
          (colimitConeApex_comp_app q F).symm
        have hStep1 := congrArg (· ≫ eqToHom (congrArg mk (colimitConeApex_comp_app q F)))
          ((congrArg homMk hE).trans hOf)
        exact hStep1.trans (by
          rw [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans]
          exact (congrArg (homMk _ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _))
      have hCounitNat := ulEquiv.counitIso.inv.naturality
        (homMk (colimitConeLeg q (discreteVertex (eAJ j))))
      let vJ : LiftC.HomotopyCategory :=
        mk ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex (eAJ j)))
      have hCompTri' : (hY₂Eq j).inv ≫ homMk (colimitConeLeg q' (discreteVertex (eAJ j))) ≫
          eqToHom (congrArg mk hSrcApex.symm) ≫ θ =
          (SSet.mapHomotopyCategory F).map (ulEquiv.counitIso.hom.app vJ) ≫
            homMk (colimitConeLeg (q ≫ F) (discreteVertex (eAJ j))) ≫
            eqToHom (congrArg mk hTgtApex.symm) := by
        have hRHS : eqToHom (congrArg mk (ConcreteCategory.congr_hom
            (NatTrans.congr_app (Category.assoc (simplicialRightConeDiagram.app (nerve (Discrete A))) q F).symm
              (op ⦋0⦌)) (discreteVertex (eAJ j))).symm) = 𝟙 _ := eqToHom_refl _ _
        have hCompTriClean : eqToHom (congrArg mk (ConcreteCategory.congr_hom
              (NatTrans.congr_app hq'Diag (op ⦋0⦌)) (discreteVertex (eAJ j))).symm) ≫
            homMk (colimitConeLeg q' (discreteVertex (eAJ j))) ≫
            eqToHom (congrArg mk hSrcApex.symm) ≫ θ =
            homMk (colimitConeLeg (q ≫ F) (discreteVertex (eAJ j))) ≫
            eqToHom (congrArg mk hTgtApex.symm) :=
          hCompTri.trans ((congrArg (· ≫ _) hRHS).trans (Category.id_comp _))
        exact (Category.assoc _ _ _).trans
          (congrArg ((SSet.mapHomotopyCategory F).map (ulEquiv.counitIso.hom.app vJ) ≫ ·)
            hCompTriClean)
      calc
        c₂.inj j ≫ θ ≫ eqToHom (congrArg mk hTgtApex) ≫
            eqToHom (congrArg mk (colimitConeApex_comp_app q F)) ≫
            (SSet.mapHomotopyCategory F).map (ulEquiv.counitIso.inv.app (mk (colimitConeApex q)))
            = ((hY₂Eq j).inv ≫ homMk (colimitConeLeg q' (discreteVertex (eAJ j))) ≫
                eqToHom (congrArg mk hSrcApex.symm) ≫ θ) ≫
                eqToHom (congrArg mk hTgtApex) ≫
                eqToHom (congrArg mk (colimitConeApex_comp_app q F)) ≫
                (SSet.mapHomotopyCategory F).map
                  (ulEquiv.counitIso.inv.app (mk (colimitConeApex q))) := by
              change ((hY₂Eq j).inv ≫ homMk (colimitConeLeg q' (discreteVertex (eAJ j))) ≫
                eqToHom (congrArg mk hSrcApex.symm)) ≫ _ = _
              simp only [Category.assoc]
        _ = (SSet.mapHomotopyCategory F).map (ulEquiv.counitIso.hom.app vJ) ≫
              (homMk (colimitConeLeg (q ≫ F) (discreteVertex (eAJ j))) ≫
                eqToHom (congrArg mk (colimitConeApex_comp_app q F))) ≫
              (SSet.mapHomotopyCategory F).map
                (ulEquiv.counitIso.inv.app (mk (colimitConeApex q))) := by
              refine (congrArg (· ≫ _) hCompTri').trans ?_
              refine (Category.assoc _ _ _).trans
                (congrArg ((SSet.mapHomotopyCategory F).map (ulEquiv.counitIso.hom.app vJ) ≫ ·) ?_)
              refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (homMk (colimitConeLeg (q ≫ F) (discreteVertex (eAJ j))) ≫ ·)
                ((eqToHom_trans_assoc _ _ _).trans
                  ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)))).trans ?_
              exact (Category.assoc _ _ _).symm
        _ = (SSet.mapHomotopyCategory F).map
              (ulEquiv.counitIso.hom.app vJ ≫
                homMk (colimitConeLeg q (discreteVertex (eAJ j))) ≫
                ulEquiv.counitIso.inv.app (mk (colimitConeApex q))) := by
              refine (congrArg ((SSet.mapHomotopyCategory F).map (ulEquiv.counitIso.hom.app vJ) ≫ ·)
                (congrArg (· ≫ _) hLegF)).trans ?_
              rw [Functor.map_comp, Functor.map_comp]
              rfl
        _ = (ulUp ⋙ SSet.mapHomotopyCategory F).map (c₁.inj j) :=
              congrArg (SSet.mapHomotopyCategory F).map
                ((congrArg (ulEquiv.counitIso.hom.app vJ ≫ ·) hCounitNat).trans
                  (Iso.hom_inv_id_app_assoc ulEquiv.counitIso vJ _))
    -- Apply `hSDetectIso` and `bijective_postcomp_of_isCompactInCategory`!
    refine hSDetectIso θ fun n ↦ ?_
    obtain ⟨hCompXn, e, heNat⟩ := hShiftAddEquiv n
    have hCompSn : IsCompactInCategory.{u + 1} (mk ((shiftFunctor sSp tSp n).app (op ⦋0⦌) 𝕊)) :=
      IsCompactObject.isCompactInCategory (fun {K} hK p ↦ @hPresSp.2 K hK p) (hSComp n)
    let θIso : mk ((simplicialUndercategoryProjection _).app (op ⦋0⦌) vF) ≅
        (ulUp ⋙ SSet.mapHomotopyCategory F).obj c₁.pt :=
      eqToIso (congrArg mk hTgtApex) ≪≫
        eqToIso (congrArg mk (colimitConeApex_comp_app q F)) ≪≫
        (SSet.mapHomotopyCategory F).mapIso (ulEquiv.counitIso.app (mk (colimitConeApex q))).symm
    have hBijComp := bijective_postcomp_of_isCompactInCategory hCompXn hCompSn hc₁ hc₂
      (θ ≫ θIso.hom) (fun j ↦ e (Y₁ j)) (e c₁.pt) (fun j h ↦ by
        rw [heNat, ← hθCompat j]
        simp only [θIso, Iso.trans_hom, eqToIso.hom]; rfl)
    have hBijIso : Function.Bijective (fun g : mk ((shiftFunctor sSp tSp n).app (op ⦋0⦌) 𝕊) ⟶
        mk ((simplicialUndercategoryProjection _).app (op ⦋0⦌) vF) ↦ g ≫ θIso.hom) :=
      ⟨fun _ _ h ↦ (cancel_mono θIso.hom).1 h, fun k ↦ ⟨k ≫ θIso.inv, by simp⟩⟩
    exact (Function.Bijective.of_comp_iff' hBijIso _).1 (by
      change Function.Bijective (fun g : mk ((shiftFunctor sSp tSp n).app (op ⦋0⦌) 𝕊) ⟶ c₂.pt ↦
        (g ≫ θ) ≫ θIso.hom)
      have hFun : (fun g : mk ((shiftFunctor sSp tSp n).app (op ⦋0⦌) 𝕊) ⟶ c₂.pt ↦
          (g ≫ θ) ≫ θIso.hom) = fun g ↦ g ≫ θ ≫ θIso.hom :=
        funext fun g ↦ Category.assoc g θ θIso.hom
      rw [hFun]
      exact hBijComp)
  -- Step 4: `F : LiftC ⟶ Sp` preserves ALL `u`-small colimits (HTT 4.4.2.7).
  have hFSmallCol : ∀ (K : SSet.{u + 2}), FunctorToTypes.Small.{u} K →
      ∀ q : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ LiftC,
        IsColimitDiagram q → IsColimitDiagram (q ≫ F) := by
    intro K hK q hq
    have hSmallN : Small.{u} K.N := by
      have : ∀ n : ℕ, Small.{u} (K _⦋n⦌) := fun n ↦ hK (op ⦋n⦌)
      have : Small.{u} (Σ n : ℕ, K _⦋n⦌) := inferInstance
      refine small_of_injective (f := fun s : K.N ↦ (⟨s.dim, s.simplex⟩ : Σ n : ℕ, K _⦋n⦌)) ?_
      intro a b hab
      cases a with | mk d₁ s₁ =>
      cases b with | mk d₂ s₂ =>
      simp only [Sigma.mk.inj_iff] at hab
      rcases hab with ⟨rfl, h2⟩
      cases Subtype.ext (eq_of_heq h2)
      rfl
    let κ : Cardinal.{u} := Order.succ (max Cardinal.aleph0.{u} (Cardinal.mk (Shrink.{u} K.N)))
    have hκReg : κ.IsRegular :=
      Cardinal.isRegular_succ (le_max_left _ _)
    have hκK : IsKappaSmall K κ := by
      change Cardinal.lift.{u, u + 2} (Cardinal.mk K.N) < Cardinal.lift.{u + 2, u} κ
      have h1 : Cardinal.lift.{u + 2, u} (Cardinal.mk (Shrink.{u} K.N)) =
          Cardinal.lift.{u, u + 2} (Cardinal.mk K.N) :=
        Cardinal.lift_mk_eq'.2 ⟨(equivShrink.{u} K.N).symm⟩
      rw [← h1]
      exact Cardinal.lift_lt.mpr ((le_max_right _ _).trans_lt (Order.lt_succ _))
    have hLiftClosed : IsKappaClosed LiftC κ := by
      refine ⟨inferInstance, hκReg, fun {L} hL p ↦ ?_⟩
      have hSmallLN : Small.{u} L.N := by
        have hlt : Cardinal.lift.{u, u + 2} (Cardinal.mk L.N) < Cardinal.lift.{u + 2, u} κ := hL
        rw [← Cardinal.mk_out κ] at hlt
        obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp (le_of_lt hlt)
        exact small_of_injective f.injective
      have hSmallL : FunctorToTypes.Small.{u} L := fun n ↦ by
        refine small_of_surjective
          (f := fun p : Σ s : L.N, n.unop ⟶ ⦋s.dim⦌ ↦ L.map p.2.op p.1.simplex) fun x ↦ ?_
        obtain ⟨m, f, _, y, hy⟩ := L.exists_nonDegenerate x
        exact ⟨⟨SSet.N.mk' (SSet.S.mk y.1) y.2, f⟩, hy.symm⟩
      obtain ⟨qLift, hqLiftDiag, hqLiftCol⟩ :=
        @exists_colimitDiagram_ulift_of_small C _ col L hSmallL p
      refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨qLift, hqLiftDiag⟩, ?_⟩
      rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    have hFPush : PreservesPushouts F :=
      (isExcisive_iff_preservesPushouts hSpStab).1
        ((reduced_excisive_iff_preservesFiniteLimits hLiftStab).2
          ((preservesFiniteLimits_iff_isExact hLiftStab hSpStab).2 hFExact)).2
    have hFCop : PreservesKappaSmallCoproducts F κ := by
      intro A hA g hg
      have : Small.{u} A := by
        have hlt : Cardinal.lift.{u, u + 2} (Cardinal.mk A) < Cardinal.lift.{u + 2, u} κ := hA
        rw [← Cardinal.mk_out κ] at hlt
        obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp (le_of_lt hlt)
        exact small_of_injective f.injective
      exact hFSmallCop A g hg
    have hFPres := (preservesKappaSmallColimits_iff_preservesPushouts_and_preservesKappaSmallCoproducts
      hLiftClosed F).2 ⟨hFPush, hFCop⟩
    exact (preservesKappaSmallColimits_iff_isColimitDiagram F κ).1 hFPres hκK q hq
  -- Step 5: `F ≫ Ω∞` (hence `printedCovariantYonedaRestriction x`) preserves `u`-small filtered
  -- colimits, so `x` is compact in `C`.
  have hContF : IsSmallKappaContinuous.{u + 2, u, u} F Cardinal.aleph0.{u} := by
    refine ⟨?_, quasicategory_spectrumObjects spaces.{u + 1},
      fun {I} _ hI q hq ↦ hFSmallCol I inferInstance q hq⟩
    exact ⟨inferInstance, Cardinal.isRegular_aleph0, fun {I} hsm _ p ↦
      @exists_colimitDiagram_ulift_of_small C _ col I hsm p⟩
  have hContΩ : IsSmallKappaContinuous.{u + 2, 0, u + 1} (omegaInfinity spaces.{u + 1} ⟨z, hz⟩)
      Cardinal.aleph0.{0} :=
    isSmallKappaContinuous_eval_reducedExcisiveFunctors
      FunctorFilteredColimits.hasLeftExactFilteredColimits_spaces.{u + 1} z
  have hContComp : IsSmallKappaContinuous.{u + 2, u, u}
      (F ≫ omegaInfinity spaces.{u + 1} ⟨z, hz⟩) Cardinal.aleph0.{u} := by
    refine ⟨hContF.domain, inferInstance, fun {I} hsm hI q hq ↦ ?_⟩
    have hsm' : FunctorToTypes.Small.{u + 1} I := fun n ↦ by
      have := hsm n
      exact small_of_injective (f := fun a : I.obj n ↦ ULift.up.{u + 1} (equivShrink.{u} _ a))
        (fun a b h ↦ (equivShrink.{u} _).injective (ULift.up.inj h))
    have hI0 : IsKappaFiltered I Cardinal.aleph0.{0} := by
      have h := (isKappaFiltered_lift_iff.{u + 2, 0, u} I Cardinal.aleph0.{0}).1
      rw [Cardinal.lift_aleph0] at h
      exact h hI
    let : FunctorToTypes.Small.{u + 1} I := hsm'
    exact (Category.assoc q F (omegaInfinity spaces.{u + 1} ⟨z, hz⟩)).symm ▸
      hContΩ.preserves_colimit hI0 (q ≫ F) (hContF.preserves_colimit hI q hq)
  have hContYx : IsSmallKappaContinuous.{u + 2, u, u} yx Cardinal.aleph0.{u} :=
    ⟨hContComp.domain, hContComp.codomain, fun {I} _ hI q hq ↦
      (isColimitDiagram_comp_iff_of_areHomotopic hFHom q).1 (hContComp.preserves_colimit hI q hq)⟩
  rw [isCompactObject_iff_isKappaCompactObject.{u + 1, u, u},
    isKappaCompactObject_iff_isSmallKappaContinuous.{u + 1, u, u}]
  exact hContYx

/-- **Higher Algebra, Remark 1.4.4.3 (Part 1).** A stable quasicategory `C` is compactly generated
if and only if its homotopy category `hC` is locally small, admits small coproducts, and has a
small family of compact objects (in the finite subcoproduct sense of HA 1.4.4.1(3)) jointly
detecting zero objects. -/
public theorem IsStable.isCompactlyGeneratedQuasicategory_iff_homotopyCategory
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsStable C) :
    IsCompactlyGeneratedQuasicategory.{u, u + 1} C ↔
      LocallySmall.{u} C.HomotopyCategory ∧ HasCoproducts.{u} C.HomotopyCategory ∧
        ∃ (I : Type u) (G : I → C.HomotopyCategory),
          (∀ i, IsCompactInCategory.{u} (G i)) ∧
          ∀ Y : C.HomotopyCategory, (∀ i, Nonempty (Unique (G i ⟶ Y))) →
            CategoryTheory.Limits.IsZero Y := by
  constructor
  · intro hCG
    have hLoc : IsLocallySmallQuasicategory.{u} C := hCG.2.isLocallySmall
    have hCol : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C :=
      fun {K} hK p ↦ @hCG.1.2 K hK p
    refine ⟨locallySmall_homotopyCategory_of_isLocallySmall hLoc,
      hasCoproducts_homotopyCategory_of_admitsSmallColimits hCol, ?_⟩
    obtain ⟨D, _, _, j, _, _, hCompD, hDetectD⟩ :=
      (hC.isKappaCompactlyGenerated_iff_exists_detecting_model hLoc hCol
        Cardinal.isRegular_aleph0).1 hCG
    refine ⟨D _⦋0⦌, fun d ↦ mk (j.app (op ⦋0⦌) (ULift.up d)), fun d ↦ ?_, fun Y hY ↦ ?_⟩
    · exact IsCompactObject.isCompactInCategory hCol
        ((isCompactObject_iff_isKappaCompactObject.{u + 1, u, u} _).2 (hCompD d))
    · induction Y using SSet.HomotopyCategory.rec with | _ y =>
      exact hDetectD y hY
  · rintro ⟨hLocH, hCopH, I, G, hGComp, hGDetect⟩
    let _ : HasCoproducts.{u} C.HomotopyCategory := hCopH
    have hLoc : IsLocallySmallQuasicategory.{u} C :=
      hC.isLocallySmall_of_small_hom fun x y ↦ hLocH.hom_small x y
    have hCol : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C :=
      admitsSmallColimits_of_hasCoproducts_homotopyCategory
        (fun p ↦ hC.admitsFiniteColimits _ p)
        (by
          have : C.op.Quasicategory := quasicategory_op
          exact (isStable_op_iff.2 hC).admitsFiniteColimits)
    refine hC.isKappaCompactlyGenerated_of_compact_family hLoc hCol Cardinal.isRegular_aleph0
      (fun i ↦ objEquiv (G i)) (fun i ↦ ?_) (fun y hy ↦ ?_)
    · have hCompG : IsCompactInCategory.{u} (mk (objEquiv (G i))) := by
        change IsCompactInCategory.{u} (objEquiv.symm (objEquiv (G i)))
        rw [Equiv.symm_apply_apply]
        exact hGComp i
      exact (isCompactObject_iff_isKappaCompactObject.{u + 1, u, u} _).1
        (hC.isCompactObject_of_isCompactInCategory hCol (objEquiv (G i)) hCompG)
    · refine hGDetect (mk y) fun i ↦ ?_
      have h := hy i
      change Nonempty (Unique (objEquiv.symm (objEquiv (G i)) ⟶ mk y)) at h
      rwa [Equiv.symm_apply_apply] at h

end CompactObjectCriterion

end HigherAlgebra.Stable
