module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter7.PointedObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherAlgebra.Excision.Cofiber
import HigherAlgebra.Fibrations.CylinderLifting
import HigherAlgebra.Limits.ConeComparison
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.SquareComparison
import HigherAlgebra.Limits.SquareFamilies
import HigherAlgebra.Limits.SquareInvariance
import HigherAlgebra.Pointed.CofiberAdjunction
import HigherAlgebra.Pointed.CofiberChoices
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.InitialFinal
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.PointedObjects.Colimits
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.AdjunctionUnitComparison
import HigherToposTheory.Chapter5.AdjunctionUnitExchange
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.PullbackSquareProducts
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Excision along adjoining a disjoint basepoint

Higher Algebra, Lemma 1.4.2.19 (p. 146). Let `C` be an ∞-category admitting finite colimits and a
final object, `D` a stable ∞-category, and `f : C ⟶ C∗` a left adjoint to the forgetful functor
from pointed objects of `C`. Precomposition with `f` induces a categorical equivalence from reduced
excisive functors `C∗ ⟶ D` to excisive functors `C ⟶ D` sending initial objects of `C` to final
objects of `D`.

The inverse is given by `cofiberReduction` (from `HigherAlgebra.Excision.Cofiber`) for any choice
of cofiber sequences in `D`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.PointedObjects HigherAlgebra.Stable
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open HigherToposTheory.ToposShape (opHomEquiv opHomEquiv_homMk opHomEquiv_comp)
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial IsZero IsPointed IsStableQuasicategory arrowEndpoint curry_arrowEndpoint
    leftCylinderEndpoint exists_edge_of_homotopyCategory_hom
    fixedSourceArrowsInclusion fixedSourceArrowsTarget fixedSourceArrowsHomEquiv
    fixedSourceArrowsHomEquiv_uncurry
    cylinderToPrefixPointJoin cylinderToPrefixPointJoin_endpoints
    pointUndercategoryToFixedSourceArrows_computation)
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Excision

/-! ### Generic homotopy, `evalFamily`, and square-pasting helpers -/

/-- A simplicial homotopy from its cylinder and two endpoints. -/
private def mkHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
    (h₀ : SSet.ι₀ ≫ h = f) (h₁ : SSet.ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := ((SSet.Subcomplex.isInitialBot (X := X)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

private theorem ι₀_whiskerRight {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.ι₀ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem ι₁_whiskerRight {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.ι₁ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

/-- Build an `Edge.CompStruct` from a 2-simplex whose faces match the three edges. -/
private def compStructOfFaces {C : SSet.{u}} {a b c : C _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {h : Edge a c}
    (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm f.edge)
    (h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm g.edge)
    (h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm h.edge) :
    Edge.CompStruct f g h :=
  Edge.CompStruct.mk (SSet.yonedaEquiv σ)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h2, Equiv.apply_symm_apply])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h0, Equiv.apply_symm_apply])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h1, Equiv.apply_symm_apply])

/-- Any square `S : Δ[1] ⊗ Δ[1] ⟶ C` in a quasicategory commutes in `HomotopyCategory C`. -/
private theorem homMk_square_comm {C : SSet.{u}} [C.Quasicategory]
    (S : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    {a b c d : C _⦋0⦌}
    (eb : Edge a b) (er : Edge b d) (el : Edge a c) (et : Edge c d)
    (hb : SSet.ι₀ ≫ S = SSet.yonedaEquiv.symm eb.edge)
    (hr : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ S = SSet.yonedaEquiv.symm er.edge)
    (hl : leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ S = SSet.yonedaEquiv.symm el.edge)
    (ht : SSet.ι₁ ≫ S = SSet.yonedaEquiv.symm et.edge) :
    homMk eb ≫ homMk er = homMk el ≫ homMk et := by
  let sqTri₀ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let sqTri₁ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  have h0_2 : stdSimplex.δ (2 : Fin 3) ≫ sqTri₀ = SSet.ι₀ := by
    apply SSet.yonedaEquiv.injective
    refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
      fin_cases j <;> rfl
  have h0_0 : stdSimplex.δ (0 : Fin 3) ≫ sqTri₀ = leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
      fin_cases j <;> rfl
  have h0_1 : stdSimplex.δ (1 : Fin 3) ≫ sqTri₀ = lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
    apply SSet.yonedaEquiv.injective
    refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
      fin_cases j <;> rfl
  have h1_2 : stdSimplex.δ (2 : Fin 3) ≫ sqTri₁ = leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
      fin_cases j <;> rfl
  have h1_0 : stdSimplex.δ (0 : Fin 3) ≫ sqTri₁ = SSet.ι₁ := by
    apply SSet.yonedaEquiv.injective
    refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
      fin_cases j <;> rfl
  have h1_1 : stdSimplex.δ (1 : Fin 3) ≫ sqTri₁ = lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
    apply SSet.yonedaEquiv.injective
    refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
      fin_cases j <;> rfl
  let diagMap : (Δ[1] : SSet.{u}) ⟶ C := lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ S
  have hdiag_src : C.δ (1 : Fin 2) (SSet.yonedaEquiv diagMap) = a := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₀ := by
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    rw [← Category.assoc, h0, Category.assoc, hb, eb.δ_one_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
  have hdiag_tgt : C.δ (0 : Fin 2) (SSet.yonedaEquiv diagMap) = d := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁ := by
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    rw [← Category.assoc, h1, Category.assoc, ht, et.δ_zero_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
  let diag : Edge a d := ⟨SSet.yonedaEquiv diagMap, hdiag_src, hdiag_tgt⟩
  have h0 : Edge.CompStruct eb er diag :=
    compStructOfFaces (sqTri₀ ≫ S) (by rw [← Category.assoc, h0_2, hb])
      (by rw [← Category.assoc, h0_0, hr])
      (by rw [← Category.assoc, h0_1]; exact (Equiv.symm_apply_apply _ _).symm)
  have h1 : Edge.CompStruct el et diag :=
    compStructOfFaces (sqTri₁ ≫ S) (by rw [← Category.assoc, h1_2, hl])
      (by rw [← Category.assoc, h1_0, ht])
      (by rw [← Category.assoc, h1_1]; exact (Equiv.symm_apply_apply _ _).symm)
  rw [HomotopyCategory.homMk_comp_homMk h0, HomotopyCategory.homMk_comp_homMk h1]

/-- An edge between two final vertices of a quasicategory is an equivalence. -/
private theorem isEquivalenceEdge_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    {e : (Δ[1] : SSet.{u}) ⟶ C}
    (h₀ : IsFinal C (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (h₁ : IsFinal C (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsEquivalenceEdge e := by
  have hsrc : C.δ 1 (SSet.yonedaEquiv e) = e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const]
  have htgt : C.δ 0 (SSet.yonedaEquiv e) = e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const]
  obtain ⟨t₀⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (hsrc ▸ h₀)).isTerminal_homotopyCategory
  obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (htgt ▸ h₁)).isTerminal_homotopyCategory
  exact ⟨⟨t₀.from _, t₀.hom_ext _ _, t₁.hom_ext _ _⟩⟩

/-- Evaluate a functor `X ⟶ Y` on a family of `B`-diagrams `k : A ⟶ Fun(B, X)`. -/
private noncomputable def evalFamily {A B X Y : SSet.{u}} (k : A ⟶ (ihom B).obj X) :
    (ihom X).obj Y ⟶ (ihom A).obj ((ihom B).obj Y) :=
  curry (curry ((α_ B A ((ihom X).obj Y)).inv ≫
    (uncurry k ▷ (ihom X).obj Y) ≫ (ihom.ev X).app Y))

private theorem evalFamily_app {A B X Y : SSet.{u}} (k : A ⟶ (ihom B).obj X) (F : X ⟶ Y) :
    (evalFamily k).app (op ⦋0⦌) (functionSpaceVertexEquiv X Y F) =
      functionSpaceVertexEquiv A ((ihom B).obj Y) (k ≫ (ihom B).map F) := by
  have hcurry : curry' F ≫ evalFamily (Y := Y) k = curry' (k ≫ (ihom B).map F) := by
    apply uncurry_injective
    apply uncurry_injective
    rw [evalFamily, curry', curry', uncurry_natural_left, uncurry_curry, uncurry_natural_left,
      uncurry_curry, uncurry_curry, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    have hev : (X ◁ curry ((ρ_ X).hom ≫ F)) ≫ (ihom.ev X).app Y = (ρ_ X).hom ≫ F :=
      uncurry_curry ((ρ_ X).hom ≫ F)
    rw [hev]
    have hα : (α_ B A (𝟙_ SSet.{u})).inv ≫ (ρ_ (B ⊗ A)).hom = B ◁ (ρ_ A).hom := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hρ : (α_ B A (𝟙_ SSet.{u})).inv ≫ (uncurry k ▷ 𝟙_ SSet.{u}) ≫ (ρ_ X).hom =
        (B ◁ (ρ_ A).hom) ≫ uncurry k := by
      rw [rightUnitor_naturality, ← Category.assoc, hα]
    rw [← Category.assoc, ← Category.assoc, Category.assoc _ (_ ▷ _), hρ, Category.assoc,
      uncurry_natural_left, uncurry_natural_right]
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, ← SSet.yonedaEquiv_comp, Category.assoc,
    hcurry]

private theorem evalFamily_comp_pre {A B X X' Y : SSet.{u}} (k : A ⟶ (ihom B).obj X) (h : X ⟶ X') :
    (pre h).app Y ≫ evalFamily k = evalFamily (k ≫ (ihom B).map h) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [evalFamily, evalFamily, uncurry_natural_left, uncurry_curry, uncurry_natural_left,
    uncurry_curry, uncurry_curry, uncurry_curry, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]
  have hpre : (X ◁ (pre h).app Y) ≫ (ihom.ev X).app Y =
      (h ▷ (ihom X').obj Y) ≫ (ihom.ev X').app Y := by
    change uncurry ((pre h).app Y) = _
    rw [uncurry_pre]
  rw [hpre, ← comp_whiskerRight_assoc, uncurry_natural_right]

private theorem evalFamily_comp_ihom_pre {A B B' X Y : SSet.{u}} (k : A ⟶ (ihom B).obj X)
    (i : B' ⟶ B) :
    evalFamily k ≫ (ihom A).map ((pre i).app Y) = evalFamily (k ≫ (pre i).app X) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [evalFamily, evalFamily, uncurry_natural_right, uncurry_curry, uncurry_pre_app,
    uncurry_curry, uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
  have hα : (i ▷ (A ⊗ (ihom X).obj Y)) ≫ (α_ B A ((ihom X).obj Y)).inv =
      (α_ B' A ((ihom X).obj Y)).inv ≫ ((i ▷ A) ▷ (ihom X).obj Y) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hα, Category.assoc, Category.assoc, ← comp_whiskerRight_assoc, uncurry_pre_app]

private theorem evalFamily_comp_ihom_evalAtVertex {A B X Y : SSet.{u}} (k : A ⟶ (ihom B).obj X)
    (b : B _⦋0⦌) :
    evalFamily k ≫ (ihom A).map (evalAtVertex b Y) = (pre (k ≫ evalAtVertex b X)).app Y := by
  apply uncurry_injective
  rw [evalFamily, uncurry_natural_right, uncurry_curry, comp_evalAtVertex, uncurry_curry,
    uncurry_pre, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem evalFamily_comp_pre_left {A' A B X Y : SSet.{u}} (g : A' ⟶ A)
    (k : A ⟶ (ihom B).obj X) :
    evalFamily k ≫ (pre g).app ((ihom B).obj Y) = evalFamily (g ≫ k) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [evalFamily, evalFamily, uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry,
    uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
  have hα : (B ◁ (g ▷ (ihom X).obj Y)) ≫ (α_ B A ((ihom X).obj Y)).inv =
      (α_ B A' ((ihom X).obj Y)).inv ≫ ((B ◁ g) ▷ (ihom X).obj Y) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hα, Category.assoc, Category.assoc, ← comp_whiskerRight_assoc, uncurry_natural_left]

private theorem areHomotopic_evalFamily {A B X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {k₁ k₂ : A ⟶ (ihom B).obj X} (hk : AreHomotopic k₁ k₂) :
    AreHomotopic (evalFamily (Y := Y) k₁) (evalFamily (Y := Y) k₂) := by
  let : ((ihom B).obj X).Quasicategory := functorSimplicialSet_quasicategory B X
  let : ((ihom B).obj Y).Quasicategory := functorSimplicialSet_quasicategory B Y
  let : ((ihom A).obj ((ihom B).obj Y)).Quasicategory := functorSimplicialSet_quasicategory A _
  obtain ⟨H, hHiso⟩ := hk.exists_homotopy
  let m : B ⊗ (A ⊗ ((ihom X).obj Y ⊗ (Δ[1] : SSet.{u}))) ⟶ X ⊗ (ihom X).obj Y :=
    lift (lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)) ≫ uncurry H.h)
      (snd _ _ ≫ snd _ _ ≫ fst _ _)
  let cyl : (ihom X).obj Y ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom A).obj ((ihom B).obj Y) :=
    curry (curry (m ≫ (ihom.ev X).app Y))
  have hcyl₀ : SSet.ι₀ ≫ cyl = evalFamily k₁ := by
    apply uncurry_injective
    apply uncurry_injective
    dsimp only [cyl]
    rw [evalFamily, uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
      uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [m, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerRight_fst, ← H.h₀, uncurry_natural_left]
      simp only [← Category.assoc]
      refine congrArg (· ≫ uncurry H.h) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    · simp [m]
  have hcyl₁ : SSet.ι₁ ≫ cyl = evalFamily k₂ := by
    apply uncurry_injective
    apply uncurry_injective
    dsimp only [cyl]
    rw [evalFamily, uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
      uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [m, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerRight_fst, ← H.h₁, uncurry_natural_left]
      simp only [← Category.assoc]
      refine congrArg (· ≫ uncurry H.h) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    · simp [m]
  refine areHomotopic_of_forall_isIso (mkHomotopy cyl hcyl₀ hcyl₁) fun Fv => ?_
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv X Y).surjective Fv
  let e := Edge.ofSimplicialObjectHomotopy (mkHomotopy cyl hcyl₀ hcyl₁).toSimplicialObjectHomotopy
    (functionSpaceVertexEquiv X Y F)
  have he : SSet.yonedaEquiv.symm e.edge = intervalEdge (functionSpaceVertexEquiv X Y F) ≫ cyl :=
    simplicialHomotopy_component_yoneda (mkHomotopy cyl hcyl₀ hcyl₁) _
  change IsIso (homMk e)
  refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (intervalEdge _ ≫ cyl))) e
    (by rw [Edge.mk'_edge, ← he, Equiv.apply_symm_apply]) ?_
  change IsEquivalenceEdge (intervalEdge (functionSpaceVertexEquiv X Y F) ≫ cyl)
  rw [isEquivalenceEdge_iff_pointwise]
  intro a
  rw [← comp_evalAtVertex]
  have hev : (intervalEdge (functionSpaceVertexEquiv X Y F) ≫ cyl) ≫
      evalAtVertex a ((ihom B).obj Y) = (intervalEdge a ≫ H.h) ≫ (ihom B).map F := by
    apply uncurry_injective
    dsimp only [cyl]
    rw [Category.assoc, comp_evalAtVertex, uncurry_natural_left, uncurry_curry,
      uncurry_natural_right, uncurry_natural_left, uncurry_curry, ← Category.assoc,
      ← Category.assoc]
    have hF : (X ◁ (SSet.const (functionSpaceVertexEquiv X Y F) : (Δ[0] : SSet.{u}) ⟶ _)) ≫
        (ihom.ev X).app Y = fst X Δ[0] ≫ F := by
      have hc : (SSet.const (functionSpaceVertexEquiv X Y F) : (Δ[0] : SSet.{u}) ⟶ _) =
          (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
            stdSimplex.isTerminalObj₀).inv ≫ curry' F := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      rw [hc, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      change _ ≫ uncurry (curry' F) = _
      rw [curry', uncurry_curry, ← Category.assoc]
      congr 1
    have hm : (B ◁ intervalEdge (functionSpaceVertexEquiv X Y F) ≫
        B ◁ lift (SSet.const a) (𝟙 ((ihom X).obj Y ⊗ (Δ[1] : SSet.{u})))) ≫ m =
        uncurry (intervalEdge a ≫ H.h) ≫
          lift (𝟙 X) (SSet.const (functionSpaceVertexEquiv X Y F)) := by
      rw [uncurry_natural_left]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [m, Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
        simp only [← Category.assoc]
        refine congrArg (· ≫ uncurry H.h) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp [intervalEdge, SSet.comp_const]
      · simp [m, intervalEdge, SSet.comp_const]
    rw [hm, Category.assoc]
    have hF' : lift (𝟙 X) (SSet.const (functionSpaceVertexEquiv X Y F)) ≫ (ihom.ev X).app Y = F := by
      have h1 : lift (𝟙 X) (SSet.const (functionSpaceVertexEquiv X Y F)) =
          lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫
            (X ◁ (SSet.const (functionSpaceVertexEquiv X Y F) : (Δ[0] : SSet.{u}) ⟶ _)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [h1, Category.assoc, hF, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    rw [hF']
  rw [hev]
  have hHa : IsEquivalenceEdge (intervalEdge a ≫ H.h) := by
    have hcomp := simplicialHomotopy_component_yoneda H a
    exact isIso_homMk_of_edge_eq (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy a)
      (Edge.mk' (SSet.yonedaEquiv (intervalEdge a ≫ H.h)))
      (by rw [Edge.mk'_edge, ← hcomp, Equiv.apply_symm_apply]) (hHiso a)
  exact UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hHa ((ihom B).map F)

/-- Vertical pasting of two squares `T` and `B` sharing `SSet.ι₁ ≫ T = SSet.ι₀ ≫ B`. -/
private theorem exists_vertical_pushout_paste {C : SSet.{u}} [C.Quasicategory]
    {T B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hTB : SSet.ι₁ ≫ T = SSet.ι₀ ≫ B) (hT : IsPushoutSquare T) :
    ∃ (O : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
      (Q : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C),
      stdSimplex.δ (2 : Fin 3) ≫ Q = curry T ∧
      stdSimplex.δ (0 : Fin 3) ≫ Q = curry B ∧
      stdSimplex.δ (1 : Fin 3) ≫ Q = curry O ∧
      (IsPushoutSquare O ↔ IsPushoutSquare B) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hmatch : stdSimplex.δ (0 : Fin 2) ≫ curry T = stdSimplex.δ (1 : Fin 2) ≫ curry B := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
    have h0 : ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) = fst _ _ ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have h1 : ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) = fst _ _ ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [h0, h1, Category.assoc, Category.assoc, hTB]
  let h := horn₂₁.isPushout.desc (curry T) (curry B) hmatch
  obtain ⟨Q, hQ⟩ := SSet.Quasicategory.hornFilling (by decide : (0 : Fin 3) < 1)
    (by decide : (1 : Fin 3) < Fin.last 2) h
  have hQ₂ : stdSimplex.δ (2 : Fin 3) ≫ Q = curry T := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hQ, horn₂₁.isPushout.inl_desc]
  have hQ₀ : stdSimplex.δ (0 : Fin 3) ≫ Q = curry B := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hQ, horn₂₁.isPushout.inr_desc]
  let O : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := uncurry (stdSimplex.δ (1 : Fin 3) ≫ Q)
  let P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C := (β_ (Δ[2] : SSet.{u}) Δ[1]).hom ≫ uncurry Q
  have hPL : leftSquareInclusion ≫ P = (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ T := by
    change (stdSimplex.δ (2 : Fin 3) ▷ Δ[1]) ≫ (β_ _ _).hom ≫ uncurry Q = _
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← uncurry_natural_left, hQ₂, uncurry_curry]
  have hPR : rightSquareInclusion ≫ P = (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B := by
    change (stdSimplex.δ (0 : Fin 3) ▷ Δ[1]) ≫ (β_ _ _).hom ≫ uncurry Q = _
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← uncurry_natural_left, hQ₀, uncurry_curry]
  have hPO : outerSquareInclusion ≫ P = (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ O := by
    change (stdSimplex.δ (1 : Fin 3) ▷ Δ[1]) ≫ (β_ _ _).hom ≫ uncurry Q = _
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← uncurry_natural_left]
  have hPL' : IsPushoutSquare (leftSquareInclusion ≫ P) := by
    rw [hPL]
    exact (SaturatedPushoutSquares.isPushoutSquare_swap_iff T).2 hT
  have hiff := isPushoutSquare_right_iff_outer_of_left P hPL'
  rw [hPR, hPO, SaturatedPushoutSquares.isPushoutSquare_swap_iff,
    SaturatedPushoutSquares.isPushoutSquare_swap_iff] at hiff
  exact ⟨O, Q, hQ₂, hQ₀, (curry_uncurry _).symm, hiff.symm⟩

/-- Horizontal pasting of two squares `L` and `R` sharing
`leftCylinderEndpoint 1 Δ[1] ≫ L = leftCylinderEndpoint 0 Δ[1] ≫ R`. -/
private theorem exists_horizontal_pushout_paste {C : SSet.{u}} [C.Quasicategory]
    {L R : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hLR : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ L =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ R)
    (hL : IsPushoutSquare L) :
    ∃ (O : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
      (Q : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C),
      stdSimplex.δ (2 : Fin 3) ≫ Q = curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ L) ∧
      stdSimplex.δ (0 : Fin 3) ≫ Q = curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ R) ∧
      stdSimplex.δ (1 : Fin 3) ≫ Q = curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ O) ∧
      (IsPushoutSquare O ↔ IsPushoutSquare R) := by
  have hmatch : SSet.ι₁ ≫ ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ L) =
      SSet.ι₀ ≫ ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ R) := by
    rw [← Category.assoc, ← Category.assoc,
      LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint,
      LeanFormalizations.Quasicategories.ι₀_braiding_eq_leftCylinderEndpoint, hLR]
  obtain ⟨O', Q, h2, h0, h1, hiff⟩ := exists_vertical_pushout_paste hmatch
    ((SaturatedPushoutSquares.isPushoutSquare_swap_iff L).2 hL)
  refine ⟨(β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ O', Q, h2, h0, ?_, ?_⟩
  · rw [h1, SymmetricCategory.symmetry_assoc]
  · rw [SaturatedPushoutSquares.isPushoutSquare_swap_iff]
    rw [SaturatedPushoutSquares.isPushoutSquare_swap_iff] at hiff
    exact hiff

/-- In a pushout square whose initial corner `(0, 0)` is initial in `C`, morphisms out of the
pushout corner `(1, 1)` in the homotopy category are determined by their precompositions with the
right and bottom edges. -/
private theorem hom_ext_of_isPushoutSquare_initial {C : SSet.{u}} [C.Quasicategory]
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPushoutSquare σ)
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hs : IsSquareWithSides σ xa xb ac bc) (hx : IsInitial C x)
    {z : C _⦋0⦌} {u v : HomotopyCategory.mk c ⟶ HomotopyCategory.mk z}
    (h₁ : homMk ac ≫ u = homMk ac ≫ v) (h₂ : homMk bc ≫ u = homMk bc ≫ v) : u = v := by
  let : C.op.Quasicategory := quasicategory_op
  have hpb : IsPullbackSquare (oppositeSquare σ) := (isPullbackSquare_oppositeSquare_iff σ).2 hσ
  have hopSide (e : (Δ[1] : SSet.{u}) ⟶ C) {p q : C _⦋0⦌} (ed : Edge p q)
      (hed : SSet.yonedaEquiv.symm ed.edge = e) :
      SSet.yonedaEquiv.symm (opEdge ed).edge = oppositeEdge e := by
    rw [← hed]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, opEdge_edge]
    obtain ⟨g, hg⟩ := SSet.yonedaEquiv.surjective ed.edge
    rw [← hg, Equiv.symm_apply_apply, oppositeEdge, SSet.yonedaEquiv_comp]
    have h1 : SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋1⦌).inv =
        SSet.opObjEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
      apply SSet.opObjEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    rw [h1]
    change _ = SSet.opObjEquiv.symm (g.app _ (SSet.yonedaEquiv (𝟙 _)))
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  have hopSq : IsSquareWithSides (oppositeSquare σ) (opEdge ac) (opEdge bc)
      (opEdge xa) (opEdge xb) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hopSide _ ac hs.bottom).trans ?_; exact SSet.yonedaEquiv.injective rfl
    · refine (hopSide _ bc hs.right).trans ?_; exact SSet.yonedaEquiv.injective rfl
    · refine (hopSide _ xa hs.left).trans ?_; exact SSet.yonedaEquiv.injective rfl
    · refine (hopSide _ xb hs.top).trans ?_; exact SSet.yonedaEquiv.injective rfl
  have hx' : IsFinal C.op (SSet.opObjEquiv.symm x) := (isInitial_iff_isFinal_op x).1 hx
  obtain ⟨hlim⟩ := hpb.nonempty_isLimit_binaryFan hopSq hx'
  apply (opHomEquiv c z).injective
  refine BinaryFan.IsLimit.hom_ext hlim ?_ ?_
  · change opHomEquiv c z u ≫ homMk (opEdge ac) = opHomEquiv c z v ≫ homMk (opEdge ac)
    rw [← opHomEquiv_homMk, ← opHomEquiv_comp, ← opHomEquiv_comp, h₁]
  · change opHomEquiv c z u ≫ homMk (opEdge bc) = opHomEquiv c z v ≫ homMk (opEdge bc)
    rw [← opHomEquiv_homMk, ← opHomEquiv_comp, ← opHomEquiv_comp, h₂]

/-! ### Triangle retractions on `Δ[1] ⊗ Δ[1]` for pointed objects -/

/-- The upper triangle `(x, t) ↦ (max x t, x)` on `Δ[1] ⊗ Δ[1]`, interpolating from the diagonal
`(x, x)` to the right edge `(1, x)` while fixing `(1, 1)` and tracing the top edge at `x = 0`. -/
private def triTop : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] where
  app _ := ↾fun z =>
    (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => max (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i),
        fun _ _ hij => max_le_max ((stdSimplex.asOrderHom z.1).monotone hij)
          ((stdSimplex.asOrderHom z.2).monotone hij)⟩), z.1)
  naturality _ _ _ := rfl

/-- The lower triangle `(x, t) ↦ (x, max x t)` on `Δ[1] ⊗ Δ[1]`, interpolating from the diagonal
`(x, x)` to the bottom edge `(x, 1)` while fixing `(1, 1)` and tracing the left edge at `x = 0`. -/
private def triBot : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] where
  app _ := ↾fun z =>
    (z.1, stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => max (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i),
        fun _ _ hij => max_le_max ((stdSimplex.asOrderHom z.1).monotone hij)
          ((stdSimplex.asOrderHom z.2).monotone hij)⟩))
  naturality _ _ _ := rfl

/-- Given an edge `g : z ⟶ p` in `pointedObjects C` from a zero object `z`, the underlying arrow
`g ≫ pointedObjectsTarget C` is a pointed object `q` of `C` with the same target as `p` and an
isomorphism `q ≅ p` in `HomotopyCategory (pointedObjects C)` over `𝟙`. -/
private theorem exists_pointed_iso_of_zero_edge {C : SSet.{u}} [C.Quasicategory]
    {z p : (pointedObjects C : SSet.{u}) _⦋0⦌} (hz : IsZero (pointedObjects C : SSet.{u}) z)
    (g : Edge z p) :
    let e := (SSet.yonedaEquiv.symm g.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ pointedObjectsTarget C
    ∃ (q : (pointedObjects C : SSet.{u}) _⦋0⦌) (htgt : (pointedObjectsTarget C).app (op ⦋0⦌) q =
        (pointedObjectsTarget C).app (op ⦋0⦌) p)
      (i : HomotopyCategory.mk q ≅ HomotopyCategory.mk p),
      q.1 = functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C e ∧
      (mapHomotopyCategory (pointedObjectsTarget C)).map i.hom =
        eqToHom (by simp only [SSet.mapHomotopyCategory_obj_mk, htgt]) := by
  intro e
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (pointedObjects C : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory]; infer_instance
  let Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    uncurry ((SSet.yonedaEquiv.symm g.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ (pointedObjects C).ι)
  have hQ00 : IsFinal C (Q.app (op ⦋0⦌) (squareShapeVertex 0 0)) := by
    have h := PointedGroupEMDefinition.pointedObjects_source_isFinal z
    have h1 : Q.app (op ⦋0⦌) (squareShapeVertex 0 0) = (arrowEndpoint C 0).app (op ⦋0⦌) z.1 := by
      have : (SSet.const (squareShapeVertex.{u} 0 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ Q =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫
            ((SSet.yonedaEquiv.symm g.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ (pointedObjects C).ι) ≫
              arrowEndpoint C 0 := by
        rw [← curry_uncurry ((SSet.yonedaEquiv.symm g.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ (pointedObjects C).ι),
          curry_arrowEndpoint, ← Category.assoc]
        rfl
      have h' := congrArg SSet.yonedaEquiv this
      rw [SSet.const_comp, SSet.yonedaEquiv_const, ← Category.assoc, ← Category.assoc,
        ← stdSimplex.δ_one_eq_const, g.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
      exact h'
    exact h1.symm ▸ h
  have hQ10 : IsFinal C (Q.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
    have h := (isFinal_pointedObjects_iff z).1 hz.2
    have h1 : Q.app (op ⦋0⦌) (squareShapeVertex 1 0) = (pointedObjectsTarget C).app (op ⦋0⦌) z := by
      have : (SSet.const (squareShapeVertex.{u} 1 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ Q =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫
            ((SSet.yonedaEquiv.symm g.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ (pointedObjects C).ι) ≫
              arrowEndpoint C 1 := by
        rw [← curry_uncurry ((SSet.yonedaEquiv.symm g.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ (pointedObjects C).ι),
          curry_arrowEndpoint, ← Category.assoc]
        rfl
      have h' := congrArg SSet.yonedaEquiv this
      rw [SSet.const_comp, SSet.yonedaEquiv_const, ← Category.assoc, ← Category.assoc,
        ← stdSimplex.δ_one_eq_const, g.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
      exact h'
    exact h1.symm ▸ h
  have hQ01 : IsFinal C (Q.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
    have h := PointedGroupEMDefinition.pointedObjects_source_isFinal p
    have h1 : Q.app (op ⦋0⦌) (squareShapeVertex 0 1) = (arrowEndpoint C 0).app (op ⦋0⦌) p.1 := by
      have : (SSet.const (squareShapeVertex.{u} 0 1) : (Δ[0] : SSet.{u}) ⟶ _) ≫ Q =
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ _) ≫
            ((SSet.yonedaEquiv.symm g.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ (pointedObjects C).ι) ≫
              arrowEndpoint C 0 := by
        rw [← curry_uncurry ((SSet.yonedaEquiv.symm g.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ (pointedObjects C).ι),
          curry_arrowEndpoint, ← Category.assoc]
        rfl
      have h' := congrArg SSet.yonedaEquiv this
      rw [SSet.const_comp, SSet.yonedaEquiv_const, ← Category.assoc, ← Category.assoc,
        ← stdSimplex.δ_zero_eq_const, g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
      exact h'
    exact h1.symm ▸ h
  have hQ11 : Q.app (op ⦋0⦌) (squareShapeVertex 1 1) = (pointedObjectsTarget C).app (op ⦋0⦌) p := by
    have : (SSet.const (squareShapeVertex.{u} 1 1) : (Δ[0] : SSet.{u}) ⟶ _) ≫ Q =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ _) ≫
          ((SSet.yonedaEquiv.symm g.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ (pointedObjects C).ι) ≫
            arrowEndpoint C 1 := by
      rw [← curry_uncurry ((SSet.yonedaEquiv.symm g.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ (pointedObjects C).ι),
        curry_arrowEndpoint, ← Category.assoc]
      rfl
    have h' := congrArg SSet.yonedaEquiv this
    rw [SSet.const_comp, SSet.yonedaEquiv_const, ← Category.assoc, ← Category.assoc,
      ← stdSimplex.δ_zero_eq_const, g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
    exact h'
  have he_eq : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ Q = e := by
    change leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ uncurry _ = _
    rw [← curry_arrowEndpoint, curry_uncurry, Category.assoc]
    rfl
  have hp_eq : SSet.ι₁ ≫ Q = (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.1 := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).injective
    rw [Equiv.apply_symm_apply]
    have hw : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry Q) =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (SSet.ι₁ ≫ Q) := by
      change _ = SSet.yonedaEquiv
        (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.ι₁ ≫ Q))
      rw [← curry_natural_left, ← Category.assoc (fst _ _)]
      congr 3
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]
    rw [← hw, curry_uncurry, ← Category.assoc, g.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hQ0 : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      IsFinal C ((curry (triTop ≫ Q) ≫ arrowEndpoint C 0).app (op ⦋0⦌) v) := by
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hev : (curry (triTop ≫ Q) ≫ arrowEndpoint C 0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
        Q.app (op ⦋0⦌) (squareShapeVertex i 0) := by
      rw [curry_arrowEndpoint]
      fin_cases i <;> rfl
    rw [hev]
    fin_cases i
    · exact hQ00
    · exact hQ10
  have hQ0' : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      IsFinal C ((curry (triBot ≫ Q) ≫ arrowEndpoint C 0).app (op ⦋0⦌) v) := by
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hev : (curry (triBot ≫ Q) ≫ arrowEndpoint C 0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
        Q.app (op ⦋0⦌) (squareShapeVertex 0 i) := by
      rw [curry_arrowEndpoint]
      fin_cases i <;> rfl
    rw [hev]
    fin_cases i
    · exact hQ00
    · exact hQ01
  have liftMem (k : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
      (hk : ∀ v, IsFinal C ((k ≫ arrowEndpoint C 0).app (op ⦋0⦌) v)) :
      Subcomplex.range k ≤ pointedObjects C := by
    rw [pointedObjects_eq_fullSubcategory]
    refine range_le_fullSubcategory_of_vertices _ _ fun v => ?_
    exact (stronglyFinal_iff_isFinal _).2 (hk v)
  let a₁ : (Δ[1] : SSet.{u}) ⟶ (pointedObjects C : SSet.{u}) :=
    Subcomplex.lift (curry (triTop ≫ Q)) (liftMem _ hQ0)
  let a₂ : (Δ[1] : SSet.{u}) ⟶ (pointedObjects C : SSet.{u}) :=
    Subcomplex.lift (curry (triBot ≫ Q)) (liftMem _ hQ0')
  have ha₁_tgt : a₁ ≫ pointedObjectsTarget C =
      SSet.const ((pointedObjectsTarget C).app (op ⦋0⦌) p) := by
    rw [pointedObjectsTarget, ← Category.assoc, Subcomplex.lift_ι, curry_arrowEndpoint]
    have h1 : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ triTop =
        SSet.const (squareShapeVertex 1 1) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_)
      · change max (1 : Fin 2) _ = 1; exact max_eq_left (Fin.le_last _)
      · rfl
    rw [← Category.assoc, h1, SSet.const_comp, hQ11]; rfl
  have ha₂_tgt : a₂ ≫ pointedObjectsTarget C =
      SSet.const ((pointedObjectsTarget C).app (op ⦋0⦌) p) := by
    rw [pointedObjectsTarget, ← Category.assoc, Subcomplex.lift_ι, curry_arrowEndpoint]
    have h1 : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ triBot =
        SSet.const (squareShapeVertex 1 1) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_)
      · rfl
      · change max (1 : Fin 2) _ = 1; exact max_eq_left (Fin.le_last _)
    rw [← Category.assoc, h1, SSet.const_comp, hQ11]; rfl
  have ha₁_eq : IsEquivalenceEdge a₁ := by
    have ha₁_amb : IsEquivalenceEdge (a₁ ≫ (pointedObjects C).ι) := by
      rw [Subcomplex.lift_ι, isEquivalenceEdge_iff_pointwise]
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      rw [← comp_evalAtVertex]
      match i with
      | 0 => exact isEquivalenceEdge_of_isFinal (hQ0 _) (hQ0 _)
      | 1 =>
        change IsEquivalenceEdge (curry (triTop ≫ Q) ≫ arrowEndpoint C 1)
        rw [← Subcomplex.lift_ι (curry (triTop ≫ Q)) (liftMem _ hQ0), Category.assoc]
        exact ha₁_tgt.symm ▸ isEquivalenceEdge_const _
    have hff : SimplicialMap.IsFullyFaithful (pointedObjects C).ι := by
      rw [pointedObjects_eq_fullSubcategory]; exact isFullyFaithful_fullSubcategory_ι _
    obtain ⟨hff'⟩ := hff.ordinary
    have : (mapHomotopyCategory (pointedObjects C).ι).Full := hff'.full
    have : (mapHomotopyCategory (pointedObjects C).ι).Faithful := hff'.faithful
    have h1 : IsIso ((mapHomotopyCategory (pointedObjects C).ι).map
        (homMk (Edge.mk' (SSet.yonedaEquiv a₁)))) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (a₁ ≫ (pointedObjects C).ι))) _
        (by simp [Edge.map_edge, SSet.yonedaEquiv_comp]) ha₁_amb
    exact isIso_of_fully_faithful (mapHomotopyCategory (pointedObjects C).ι) _
  have ha₂_eq : IsEquivalenceEdge a₂ := by
    have ha₂_amb : IsEquivalenceEdge (a₂ ≫ (pointedObjects C).ι) := by
      rw [Subcomplex.lift_ι, isEquivalenceEdge_iff_pointwise]
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      rw [← comp_evalAtVertex]
      match i with
      | 0 => exact isEquivalenceEdge_of_isFinal (hQ0' _) (hQ0' _)
      | 1 =>
        change IsEquivalenceEdge (curry (triBot ≫ Q) ≫ arrowEndpoint C 1)
        rw [← Subcomplex.lift_ι (curry (triBot ≫ Q)) (liftMem _ hQ0'), Category.assoc]
        exact ha₂_tgt.symm ▸ isEquivalenceEdge_const _
    have hff : SimplicialMap.IsFullyFaithful (pointedObjects C).ι := by
      rw [pointedObjects_eq_fullSubcategory]; exact isFullyFaithful_fullSubcategory_ι _
    obtain ⟨hff'⟩ := hff.ordinary
    have : (mapHomotopyCategory (pointedObjects C).ι).Full := hff'.full
    have : (mapHomotopyCategory (pointedObjects C).ι).Faithful := hff'.faithful
    have h1 : IsIso ((mapHomotopyCategory (pointedObjects C).ι).map
        (homMk (Edge.mk' (SSet.yonedaEquiv a₂)))) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (a₂ ≫ (pointedObjects C).ι))) _
        (by simp [Edge.map_edge, SSet.yonedaEquiv_comp]) ha₂_amb
    exact isIso_of_fully_faithful (mapHomotopyCategory (pointedObjects C).ι) _
  let e₁ := Edge.mk' (SSet.yonedaEquiv a₁)
  let e₂ := Edge.mk' (SSet.yonedaEquiv a₂)
  have hsrc : (pointedObjects C : SSet.{u}).δ 1 (SSet.yonedaEquiv a₁) =
      (pointedObjects C : SSet.{u}).δ 1 (SSet.yonedaEquiv a₂) := by
    apply Subtype.ext
    have h1 (a : (Δ[1] : SSet.{u}) ⟶ (pointedObjects C : SSet.{u})) :
        ((pointedObjects C : SSet.{u}).δ 1 (SSet.yonedaEquiv a)).1 =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ a ≫ (pointedObjects C).ι) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]; rfl
    rw [h1, h1, Subcomplex.lift_ι, Subcomplex.lift_ι]
    congr 1
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    have h0 : ∀ j, stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app d x.2) j = 0 := fun j => by
      change Fin.succAbove (1 : Fin 2) (stdSimplex.asOrderHom x.2 j) = 0
      have hzero : stdSimplex.asOrderHom x.2 j = 0 :=
        Fin.ext (Nat.lt_one_iff.mp (stdSimplex.asOrderHom x.2 j).isLt)
      rw [hzero]
      rfl
    refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_)
    · change max (stdSimplex.asOrderHom x.1 j)
        (stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app d x.2) j) =
        stdSimplex.asOrderHom x.1 j
      rw [h0 j]
      exact max_eq_left (Fin.zero_le _)
    · change stdSimplex.asOrderHom x.1 j =
        max (stdSimplex.asOrderHom x.1 j)
          (stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app d x.2) j)
      rw [h0 j]
      exact (max_eq_left (Fin.zero_le _)).symm
  let q : (pointedObjects C : SSet.{u}) _⦋0⦌ := (pointedObjects C : SSet.{u}).δ 0 (SSet.yonedaEquiv a₁)
  have hq : q.1 = functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C e := by
    change ((pointedObjects C : SSet.{u}).δ 0 (SSet.yonedaEquiv a₁)).1 = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    change (pointedObjects C).ι.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ a₁)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Subcomplex.lift_ι]
    have hw : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry (triTop ≫ Q)) =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (SSet.ι₁ ≫ triTop ≫ Q) := by
      change _ = SSet.yonedaEquiv
        (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.ι₁ ≫ triTop ≫ Q))
      rw [← curry_natural_left, ← Category.assoc (fst _ _)]
      congr 3
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]
    rw [hw, ← Category.assoc]
    have htri : SSet.ι₁ ≫ triTop.{u} = leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) rfl
      change max (stdSimplex.asOrderHom x j) (1 : Fin 2) = 1
      exact max_eq_right (Fin.le_last _)
    rw [htri, he_eq]
  have hp_tgt : (pointedObjects C : SSet.{u}).δ 0 (SSet.yonedaEquiv a₂) = p := by
    apply Subtype.ext
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    change (pointedObjects C).ι.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ a₂)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Subcomplex.lift_ι]
    have hw : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry (triBot ≫ Q)) =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (SSet.ι₁ ≫ triBot ≫ Q) := by
      change _ = SSet.yonedaEquiv
        (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.ι₁ ≫ triBot ≫ Q))
      rw [← curry_natural_left, ← Category.assoc (fst _ _)]
      congr 3
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]
    rw [hw, ← Category.assoc]
    have htri : SSet.ι₁ ≫ triBot.{u} = SSet.ι₁ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      refine Prod.ext rfl (stdSimplex.ext _ _ fun j => ?_)
      change max (stdSimplex.asOrderHom x j) (1 : Fin 2) = 1
      exact max_eq_right (Fin.le_last _)
    rw [htri, hp_eq, Equiv.apply_symm_apply]
  have htgt : (pointedObjectsTarget C).app (op ⦋0⦌) q = (pointedObjectsTarget C).app (op ⦋0⦌) p := by
    dsimp only [q]
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, ha₁_tgt,
      SSet.comp_const, SSet.yonedaEquiv_const]
  have : IsIso (homMk e₁) := ha₁_eq
  have : IsIso (homMk e₂) := ha₂_eq
  let i : HomotopyCategory.mk q ≅ HomotopyCategory.mk p :=
    (asIso (homMk e₁)).symm ≪≫ eqToIso (congrArg HomotopyCategory.mk hsrc) ≪≫
      asIso (homMk e₂) ≪≫ eqToIso (congrArg HomotopyCategory.mk hp_tgt)
  refine ⟨q, htgt, i, hq, ?_⟩
  have hmap_const (a : (Δ[1] : SSet.{u}) ⟶ (pointedObjects C : SSet.{u}))
      (ha : a ≫ pointedObjectsTarget C = SSet.const ((pointedObjectsTarget C).app (op ⦋0⦌) p)) :
      (mapHomotopyCategory (pointedObjectsTarget C)).map (homMk (Edge.mk' (SSet.yonedaEquiv a))) =
        eqToHom (by
          rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk,
            ← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
            ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
            ha, SSet.comp_const, SSet.comp_const]) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    have haux {u v : C _⦋0⦌} (ed : Edge u v)
        (hu : u = (pointedObjectsTarget C).app (op ⦋0⦌) p)
        (hv : v = (pointedObjectsTarget C).app (op ⦋0⦌) p)
        (hed : ed.edge = (Edge.id ((pointedObjectsTarget C).app (op ⦋0⦌) p)).edge) :
        homMk ed = eqToHom (congrArg HomotopyCategory.mk (hu.trans hv.symm)) := by
      subst hu hv
      have : ed = Edge.id _ := Edge.ext hed
      rw [this, HomotopyCategory.homMk_id, eqToHom_refl]
    refine haux ((Edge.mk' (SSet.yonedaEquiv a)).map (pointedObjectsTarget C)) ?_ ?_ ?_
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, ha,
        SSet.comp_const, SSet.yonedaEquiv_const]
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, ha,
        SSet.comp_const, SSet.yonedaEquiv_const]
    · change (pointedObjectsTarget C).app (op ⦋1⦌) (SSet.yonedaEquiv a) = _
      rw [← SSet.yonedaEquiv_comp, ha]
      change SSet.yonedaEquiv (SSet.const _) = C.σ 0 _
      have h0 : (pointedObjectsTarget C).app (op ⦋0⦌) p =
          SSet.yonedaEquiv (SSet.const ((pointedObjectsTarget C).app (op ⦋0⦌) p) :
            (Δ[0] : SSet.{u}) ⟶ C) := (SSet.yonedaEquiv_const _).symm
      conv_rhs => rw [h0]
      rw [← SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.comp_const]
  dsimp only [i]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Functor.map_comp,
    Functor.map_inv, eqToIso.hom, eqToHom_map]
  rw [IsIso.inv_comp_eq, hmap_const a₁ ha₁_tgt, hmap_const a₂ ha₂_tgt]
  rw [eqToHom_trans, eqToHom_trans]
  exact (eqToHom_trans _ _).symm

/-- For any section `j` of the target on `pointedObjects C` landing in `arrowsFromZero`,
postcomposing `j` with `pointedObjectsTarget C` is homotopic to `(pointedObjects C).ι`. -/
private theorem areHomotopic_zeroSection_comp_target {C : SSet.{u}} [C.Quasicategory]
    (j : (pointedObjects C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (pointedObjects C : SSet.{u}))
    (hj₀ : ∀ p : (pointedObjects C : SSet.{u}) _⦋0⦌,
      IsZero (pointedObjects C : SSet.{u}) ((j ≫ arrowEndpoint _ 0).app (op ⦋0⦌) p))
    (hj₁ : j ≫ arrowEndpoint (pointedObjects C : SSet.{u}) 1 = 𝟙 (pointedObjects C : SSet.{u})) :
    AreHomotopic (j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjectsTarget C))
      (pointedObjects C).ι := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let Q : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (pointedObjects C : SSet.{u}) ⟶ C :=
    (α_ (Δ[1] : SSet.{u}) Δ[1] (pointedObjects C : SSet.{u})).hom ≫
      uncurry (uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι))
  let H₁ : (pointedObjects C : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    curry ((Δ[1] : SSet.{u}) ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫ (triTop ▷ _) ≫ Q)
  let H₂ : (pointedObjects C : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    curry ((Δ[1] : SSet.{u}) ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫ (triBot ▷ _) ≫ Q)
  let diag : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] := lift (𝟙 _) (𝟙 _)
  let d : (pointedObjects C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    curry ((diag ▷ _) ≫ Q)
  have h1₀ : SSet.ι₀ ≫ H₁ = d := by
    apply uncurry_injective
    dsimp only [H₁, d]
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x, p⟩
    refine Prod.ext (Prod.ext (stdSimplex.ext _ _ fun k => ?_) rfl) rfl
    change max (stdSimplex.asOrderHom x k) (0 : Fin 2) = stdSimplex.asOrderHom x k
    exact max_eq_left (Fin.zero_le _)
  have h2₀ : SSet.ι₀ ≫ H₂ = d := by
    apply uncurry_injective
    dsimp only [H₂, d]
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x, p⟩
    refine Prod.ext (Prod.ext rfl (stdSimplex.ext _ _ fun k => ?_)) rfl
    change max (stdSimplex.asOrderHom x k) (0 : Fin 2) = stdSimplex.asOrderHom x k
    exact max_eq_left (Fin.zero_le _)
  have h1₁ : SSet.ι₁ ≫ H₁ = j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjectsTarget C) := by
    apply uncurry_injective
    dsimp only [H₁]
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
    have hpt : uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι) ≫
        arrowEndpoint C 1 = uncurry j ≫ pointedObjectsTarget C := by
      rw [uncurry_natural_right, Category.assoc]; rfl
    rw [← hpt]
    have hcomp : ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫ ((Δ[1] : SSet.{u}) ◁ (β_ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (triTop ▷ _) ≫ (α_ _ _ _).hom =
        leftCylinderEndpoint 1 ((Δ[1] : SSet.{u}) ⊗ (pointedObjects C : SSet.{u})) := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x, p⟩
      refine Prod.ext (stdSimplex.ext _ _ fun k => ?_) (Prod.ext rfl rfl)
      change max (stdSimplex.asOrderHom x k) (1 : Fin 2) = 1
      exact max_eq_right (Fin.le_last _)
    dsimp only [Q]
    have hcomp' := congrArg (· ≫ uncurry (uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι))) hcomp
    simp only [Category.assoc] at hcomp' ⊢
    rw [hcomp', ← curry_arrowEndpoint, curry_uncurry]
  have ihom_map_arrowEndpoint {X Y : SSet.{u}} (f : X ⟶ Y) (i : Fin 2) :
      (ihom (Δ[1] : SSet.{u})).map f ≫ arrowEndpoint Y i = arrowEndpoint X i ≫ f := by
    rw [← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map f),
      ← curry_uncurry (𝟙 _ ≫ (ihom (Δ[1] : SSet.{u})).map f), curry_arrowEndpoint,
      uncurry_natural_right, ← Category.assoc, ← curry_arrowEndpoint, curry_uncurry,
      Category.id_comp]
  have h2₁ : SSet.ι₁ ≫ H₂ = (pointedObjects C).ι := by
    apply uncurry_injective
    dsimp only [H₂]
    rw [uncurry_natural_left, uncurry_curry]
    have hcomp : ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫ ((Δ[1] : SSet.{u}) ◁ (β_ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (triBot ▷ _) ≫ (α_ _ _ _).hom =
        (Δ[1] : SSet.{u}) ◁ leftCylinderEndpoint 1 (pointedObjects C : SSet.{u}) := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x, p⟩
      refine Prod.ext rfl (Prod.ext (stdSimplex.ext _ _ fun k => ?_) rfl)
      change max (stdSimplex.asOrderHom x k) (1 : Fin 2) = 1
      exact max_eq_right (Fin.le_last _)
    dsimp only [Q]
    have hcomp' := congrArg (· ≫ uncurry (uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι))) hcomp
    simp only [Category.assoc] at hcomp' ⊢
    rw [hcomp', ← uncurry_natural_left, ← curry_arrowEndpoint, curry_uncurry,
      Category.assoc, ihom_map_arrowEndpoint, ← Category.assoc, hj₁, Category.id_comp]
  have hH1_e1 : H₁ ≫ arrowEndpoint C 1 = fst _ _ ≫ pointedObjectsTarget C := by
    dsimp only [H₁]
    rw [curry_arrowEndpoint]
    have hcomp : leftCylinderEndpoint 1 _ ≫ ((Δ[1] : SSet.{u}) ◁ (β_ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (triTop ▷ _) ≫ (α_ _ _ _).hom =
        fst _ _ ≫ leftCylinderEndpoint 1 _ ≫
          ((Δ[1] : SSet.{u}) ◁ leftCylinderEndpoint 1 (pointedObjects C : SSet.{u})) := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨p, t⟩
      refine Prod.ext (stdSimplex.ext _ _ fun k => ?_) (Prod.ext rfl rfl)
      change max (1 : Fin 2) _ = 1; exact max_eq_left (Fin.le_last _)
    dsimp only [Q]
    have hcomp' := congrArg (· ≫ uncurry (uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι))) hcomp
    simp only [Category.assoc] at hcomp' ⊢
    rw [hcomp', ← uncurry_natural_left, ← curry_arrowEndpoint, curry_uncurry,
      ← curry_arrowEndpoint, curry_uncurry,
      Category.assoc, Category.assoc, ← Category.assoc ((ihom (Δ[1] : SSet.{u})).map _),
      ihom_map_arrowEndpoint, Category.assoc (arrowEndpoint _ 1), reassoc_of% hj₁]
    rfl
  have hH2_e1 : H₂ ≫ arrowEndpoint C 1 = fst _ _ ≫ pointedObjectsTarget C := by
    dsimp only [H₂]
    rw [curry_arrowEndpoint]
    have hcomp : leftCylinderEndpoint 1 _ ≫ ((Δ[1] : SSet.{u}) ◁ (β_ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (triBot ▷ _) ≫ (α_ _ _ _).hom =
        fst _ _ ≫ leftCylinderEndpoint 1 _ ≫
          ((Δ[1] : SSet.{u}) ◁ leftCylinderEndpoint 1 (pointedObjects C : SSet.{u})) := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨p, t⟩
      refine Prod.ext rfl (Prod.ext (stdSimplex.ext _ _ fun k => ?_) rfl)
      change max (1 : Fin 2) _ = 1; exact max_eq_left (Fin.le_last _)
    dsimp only [Q]
    have hcomp' := congrArg (· ≫ uncurry (uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι))) hcomp
    simp only [Category.assoc] at hcomp' ⊢
    rw [hcomp', ← uncurry_natural_left, ← curry_arrowEndpoint, curry_uncurry,
      ← curry_arrowEndpoint, curry_uncurry,
      Category.assoc, Category.assoc, ← Category.assoc ((ihom (Δ[1] : SSet.{u})).map _),
      ihom_map_arrowEndpoint, Category.assoc (arrowEndpoint _ 1), reassoc_of% hj₁]
    rfl
  have hH1_e0 : H₁ ≫ arrowEndpoint C 0 =
      (β_ _ _).hom ≫ uncurry (j ≫ arrowEndpoint _ 0 ≫ (pointedObjects C).ι) := by
    dsimp only [H₁]
    rw [curry_arrowEndpoint]
    have hcomp : leftCylinderEndpoint 0 _ ≫ ((Δ[1] : SSet.{u}) ◁ (β_ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (triTop ▷ _) ≫ (α_ _ _ _).hom =
        (β_ _ _).hom ≫ ((Δ[1] : SSet.{u}) ◁ leftCylinderEndpoint 0 (pointedObjects C : SSet.{u})) := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨p, t⟩
      refine Prod.ext (stdSimplex.ext _ _ fun k => ?_) (Prod.ext rfl rfl)
      change max (0 : Fin 2) _ = _; exact max_eq_right (Fin.zero_le _)
    dsimp only [Q]
    have hcomp' := congrArg (· ≫ uncurry (uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι))) hcomp
    simp only [Category.assoc] at hcomp' ⊢
    rw [hcomp', ← uncurry_natural_left, ← curry_arrowEndpoint, curry_uncurry,
      Category.assoc, ihom_map_arrowEndpoint]
  have hH2_e0 : H₂ ≫ arrowEndpoint C 0 =
      (β_ _ _).hom ≫ uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map ((pointedObjects C).ι ≫
        arrowEndpoint C 0)) := by
    dsimp only [H₂]
    rw [curry_arrowEndpoint]
    have hcomp : leftCylinderEndpoint 0 ((pointedObjects C : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ≫
        ((Δ[1] : SSet.{u}) ◁ (β_ (pointedObjects C : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
        (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u})).inv ≫
        (triBot ▷ (pointedObjects C : SSet.{u})) ≫
        (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u})).hom =
        (β_ (pointedObjects C : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
          leftCylinderEndpoint 0 ((Δ[1] : SSet.{u}) ⊗ (pointedObjects C : SSet.{u})) := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨p, t⟩
      refine Prod.ext rfl (Prod.ext (stdSimplex.ext _ _ fun k => ?_) rfl)
      change max (0 : Fin 2) _ = _; exact max_eq_right (Fin.zero_le _)
    dsimp only [Q]
    have hcomp' := congrArg (· ≫ uncurry (uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι))) hcomp
    simp only [Category.assoc] at hcomp' ⊢
    rw [hcomp', ← curry_arrowEndpoint, curry_uncurry, uncurry_natural_right,
      uncurry_natural_right, Category.assoc]
  have hiso (H : (pointedObjects C : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
      (h₀ : ∀ p : (pointedObjects C : SSet.{u}) _⦋0⦌,
        IsEquivalenceEdge (intervalEdge p ≫ H ≫ arrowEndpoint C 0))
      (h₁ : ∀ p : (pointedObjects C : SSet.{u}) _⦋0⦌,
        IsEquivalenceEdge (intervalEdge p ≫ H ≫ arrowEndpoint C 1))
      {f g : (pointedObjects C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
      (hf : SSet.ι₀ ≫ H = f) (hg : SSet.ι₁ ≫ H = g) : AreHomotopic f g := by
    refine areHomotopic_of_forall_isIso (mkHomotopy H hf hg) fun p => ?_
    let e := Edge.ofSimplicialObjectHomotopy (mkHomotopy H hf hg).toSimplicialObjectHomotopy p
    have he := simplicialHomotopy_component_yoneda (mkHomotopy H hf hg) p
    refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (intervalEdge p ≫ H))) e
      (by
        rw [Edge.mk'_edge]
        change SSet.yonedaEquiv (lift (SSet.const p) (𝟙 (Δ[1] : SSet.{u})) ≫ (mkHomotopy H hf hg).h) = e.edge
        rw [← he, Equiv.apply_symm_apply]) ?_
    change IsEquivalenceEdge (intervalEdge p ≫ H)
    rw [isEquivalenceEdge_iff_pointwise]
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    rw [← comp_evalAtVertex]
    match i with
    | 0 => exact h₀ p
    | 1 => exact h₁ p
  have hH1 : AreHomotopic d (j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjectsTarget C)) := by
    refine hiso H₁ (fun p => ?_) (fun p => ?_) h1₀ h1₁
    · rw [hH1_e0]
      refine isEquivalenceEdge_of_isFinal ?_ ?_
      · have h0 : (intervalEdge p ≫ (β_ _ _).hom ≫
            uncurry (j ≫ arrowEndpoint _ 0 ≫ (pointedObjects C).ι)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) =
            (arrowEndpoint C 0).app (op ⦋0⦌) ((j ≫ arrowEndpoint _ 0).app (op ⦋0⦌) p).1 := by
          have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ≫
              intervalEdge p ≫ (β_ _ _).hom =
              (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫ leftCylinderEndpoint 0 (pointedObjects C : SSet.{u}) := by
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [intervalEdge, leftCylinderEndpoint, SSet.comp_const]
          have hmap : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ≫
              intervalEdge p ≫ (β_ _ _).hom ≫
              uncurry (j ≫ arrowEndpoint _ 0 ≫ (pointedObjects C).ι) =
              (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫ (j ≫ arrowEndpoint _ 0) ≫
                (pointedObjects C).ι ≫ arrowEndpoint C 0 := by
            rw [← Category.assoc (intervalEdge p), ← Category.assoc (SSet.const _), hpt,
              Category.assoc, ← curry_arrowEndpoint, curry_uncurry]
            simp only [Category.assoc]
          have h' := congrArg SSet.yonedaEquiv hmap
          rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.const_comp, SSet.yonedaEquiv_const] at h'
          exact h'
        rw [h0]
        exact PointedGroupEMDefinition.pointedObjects_source_isFinal _
      · have h1 : (intervalEdge p ≫ (β_ _ _).hom ≫
            uncurry (j ≫ arrowEndpoint _ 0 ≫ (pointedObjects C).ι)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 1) =
            (pointedObjectsTarget C).app (op ⦋0⦌) ((j ≫ arrowEndpoint _ 0).app (op ⦋0⦌) p) := by
          have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ≫
              intervalEdge p ≫ (β_ _ _).hom =
              (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫ leftCylinderEndpoint 1 (pointedObjects C : SSet.{u}) := by
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [intervalEdge, leftCylinderEndpoint, SSet.comp_const]
          have hmap : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ≫
              intervalEdge p ≫ (β_ _ _).hom ≫
              uncurry (j ≫ arrowEndpoint _ 0 ≫ (pointedObjects C).ι) =
              (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫ (j ≫ arrowEndpoint _ 0) ≫
                (pointedObjects C).ι ≫ arrowEndpoint C 1 := by
            rw [← Category.assoc (intervalEdge p), ← Category.assoc (SSet.const _), hpt,
              Category.assoc, ← curry_arrowEndpoint, curry_uncurry]
            simp only [Category.assoc]
          have h' := congrArg SSet.yonedaEquiv hmap
          rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.const_comp, SSet.yonedaEquiv_const] at h'
          exact h'
        rw [h1]
        exact (isFinal_pointedObjects_iff _).1 (hj₀ p).2
    · rw [hH1_e1, ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
      exact isEquivalenceEdge_const _
  have hH2 : AreHomotopic d (pointedObjects C).ι := by
    refine hiso H₂ (fun p => ?_) (fun p => ?_) h2₀ h2₁
    · rw [hH2_e0]
      refine isEquivalenceEdge_of_isFinal ?_ ?_
      · have h0 : (intervalEdge p ≫ (β_ _ _).hom ≫
            uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map ((pointedObjects C).ι ≫
              arrowEndpoint C 0))).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            (arrowEndpoint C 0).app (op ⦋0⦌) ((j ≫ arrowEndpoint _ 0).app (op ⦋0⦌) p).1 := by
          have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ≫
              intervalEdge p ≫ (β_ _ _).hom =
              (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫ leftCylinderEndpoint 0 (pointedObjects C : SSet.{u}) := by
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [intervalEdge, leftCylinderEndpoint, SSet.comp_const]
          have hmap : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ≫
              intervalEdge p ≫ (β_ _ _).hom ≫
              uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map ((pointedObjects C).ι ≫
                arrowEndpoint C 0)) =
              (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫ (j ≫ arrowEndpoint _ 0) ≫
                (pointedObjects C).ι ≫ arrowEndpoint C 0 := by
            rw [← Category.assoc (intervalEdge p), ← Category.assoc (SSet.const _), hpt,
              Category.assoc, ← curry_arrowEndpoint, curry_uncurry, Category.assoc,
              ihom_map_arrowEndpoint, Category.assoc]
          have h' := congrArg SSet.yonedaEquiv hmap
          rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.const_comp, SSet.yonedaEquiv_const] at h'
          exact h'
        rw [h0]
        exact PointedGroupEMDefinition.pointedObjects_source_isFinal _
      · have h1 : (intervalEdge p ≫ (β_ _ _).hom ≫
            uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map ((pointedObjects C).ι ≫
              arrowEndpoint C 0))).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            (arrowEndpoint C 0).app (op ⦋0⦌) p.1 := by
          have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ≫
              intervalEdge p ≫ (β_ _ _).hom =
              (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫ leftCylinderEndpoint 1 (pointedObjects C : SSet.{u}) := by
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [intervalEdge, leftCylinderEndpoint, SSet.comp_const]
          have hmap : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ≫
              intervalEdge p ≫ (β_ _ _).hom ≫
              uncurry (j ≫ (ihom (Δ[1] : SSet.{u})).map ((pointedObjects C).ι ≫
                arrowEndpoint C 0)) =
              (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0 := by
            rw [← Category.assoc (intervalEdge p), ← Category.assoc (SSet.const _), hpt,
              Category.assoc, ← curry_arrowEndpoint, curry_uncurry, Category.assoc,
              ihom_map_arrowEndpoint, reassoc_of% hj₁]
          have h' := congrArg SSet.yonedaEquiv hmap
          rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.const_comp, SSet.yonedaEquiv_const] at h'
          exact h'
        rw [h1]
        exact PointedGroupEMDefinition.pointedObjects_source_isFinal p
    · rw [hH2_e1, ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
      exact isEquivalenceEdge_const _
  exact hH1.symm.trans hH2

/-! ### Unit coproduct pushout squares -/

/-- Evaluating `arrowEndpoint` on a vertex of `(ihom Δ[1]).obj C` recovers the corresponding
endpoint of the underlying 1-simplex. -/
private theorem arrowEndpoint_app_eq_symm_app {C : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) (i : Fin 2) :
    (arrowEndpoint C i).app (op ⦋0⦌) v =
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm v).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i) := by
  change (evalAtVertex (stdSimplex.obj₀Equiv.symm i) C).app (op ⦋0⦌) v = _
  have h := evalAtVertex_app_functionSpaceVertexEquiv
    ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm v) (stdSimplex.obj₀Equiv.symm i)
  rwa [Equiv.apply_symm_apply] at h

private theorem horn20_inl_top :
    SSet.horn₂₀.ι₀₁.{u} ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom = SSet.ι₀ := by
  have h1 := HigherAlgebra.Limits.squareTopEdge (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]))
  have hcoc : LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.inv ≫
      horn22LeftConeIsoSquare.hom ≫ 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) =
      horn20RightConeIsoSquare.hom ≫ 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) := by
    have h := StronglySaturatedClasses.arrowCoherentPushoutSquare_eq_horn20RightConeIsoSquare
      (curry (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])))
    rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq_horn22LeftConeIsoSquare,
      uncurry_curry] at h
    exact h
  have hspan : (LeanFormalizations.Quasicategories.squareCoconeEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1])
      (horn22LeftConeIsoSquare.hom ≫ 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]))).1 =
      simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        horn20RightConeIsoSquare.hom ≫ 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
    congrArg (simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ ·) hcoc
  rw [hspan, Category.comp_id] at h1
  refine h1.trans ?_
  dsimp only [StronglySaturatedClasses.squareTopEdge]
  rw [Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem horn20_vertex_00 :
    (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₀.ι₀₁) ≫
      simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom = SSet.const (squareShapeVertex.{u} 0 0) := by
  rw [Category.assoc, horn20_inl_top]
  apply SSet.yonedaEquiv.injective
  refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
    fin_cases j <;> rfl

private theorem horn20_vertex_10 :
    (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₁) ≫
      simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom = SSet.const (squareShapeVertex.{u} 1 0) := by
  rw [Category.assoc, horn20_inl_top]
  apply SSet.yonedaEquiv.injective
  refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
    fin_cases j <;> rfl

private theorem horn20_vertex_01 :
    (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₂) ≫
      simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom = SSet.const (squareShapeVertex.{u} 0 1) := by
  have h1 := (HigherAlgebra.Limits.squareComparison (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]))).2.2.2
  have hcoc : LeanFormalizations.Quasicategories.fiberCofiberSquareShapeIso.inv ≫
      horn22LeftConeIsoSquare.hom ≫ 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) =
      horn20RightConeIsoSquare.hom ≫ 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) := by
    have h := StronglySaturatedClasses.arrowCoherentPushoutSquare_eq_horn20RightConeIsoSquare
      (curry (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])))
    rw [arrowCoherentPushoutSquare, arrowCoherentSquare_eq_horn22LeftConeIsoSquare,
      uncurry_curry] at h
    exact h
  have hspan : (LeanFormalizations.Quasicategories.squareCoconeEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1])
      (horn22LeftConeIsoSquare.hom ≫ 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]))).1 =
      simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        horn20RightConeIsoSquare.hom ≫ 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
    congrArg (simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ ·) hcoc
  change ((LeanFormalizations.Quasicategories.squareCoconeEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1])
      (horn22LeftConeIsoSquare.hom ≫ 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]))).1.app (op ⦋0⦌))
      (SSet.horn₂₀.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _ at h1
  rw [hspan, Category.comp_id] at h1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, Category.assoc, SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const,
    SSet.yonedaEquiv_const]
  exact h1

private theorem horn20_vertex_11 :
    simplicialJoinInr (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom = SSet.const (squareShapeVertex.{u} 1 1) := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, horn20RightConeIsoSquare_hom_inr]
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₀
  rfl

/-- For any morphism `u : mk z ⟶ mk p` in `ho (pointedObjects C)` where `U z` is final in `C`
and equals the source of the pointed arrow `p`, `U(u)` equals the pointed arrow `p` in `ho C`. -/
private theorem map_pointedObjectsTarget_of_isFinal_eq_source {C : SSet.{u}} [C.Quasicategory]
    {z p : (pointedObjects C : SSet.{u}) _⦋0⦌}
    (hz : IsFinal C ((pointedObjectsTarget C).app (op ⦋0⦌) z))
    (hp : (arrowEndpoint C 0).app (op ⦋0⦌) p.1 = (pointedObjectsTarget C).app (op ⦋0⦌) z)
    (u : HomotopyCategory.mk z ⟶ HomotopyCategory.mk p) :
    let ep := Edge.mk' (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.1))
    (mapHomotopyCategory (pointedObjectsTarget C)).map u =
      eqToHom (by
        rw [SSet.mapHomotopyCategory_obj_mk, ← hp]
        congr 1
        rw [arrowEndpoint_app_eq_symm_app, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
          stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]) ≫
      homMk ep ≫
      eqToHom (by
        rw [SSet.mapHomotopyCategory_obj_mk]
        congr 1
        change C.δ 0 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.1)) =
          (arrowEndpoint C 1).app (op ⦋0⦌) p.1
        rw [arrowEndpoint_app_eq_symm_app, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
          stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]) := by
  intro ep
  let : (pointedObjects C : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory]; infer_instance
  obtain ⟨k₀, hk₀⟩ := exists_edge_of_homotopyCategory_hom u
  let k : Edge z p := k₀
  have hk : homMk k = u := hk₀
  rw [← hk]
  let Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    uncurry ((SSet.yonedaEquiv.symm k.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ (pointedObjects C).ι)
  have htop : SSet.ι₀ ≫ Q = (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm z.1 := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).injective
    rw [Equiv.apply_symm_apply]
    have hw : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry Q) =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (SSet.ι₀ ≫ Q) := by
      change _ = SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.ι₀ ≫ Q))
      rw [← curry_natural_left, ← Category.assoc (fst _ _)]
      congr 3
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
    rw [← hw, curry_uncurry, ← Category.assoc, k.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hbot : SSet.ι₁ ≫ Q = (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.1 := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).injective
    rw [Equiv.apply_symm_apply]
    have hw : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry Q) =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (SSet.ι₁ ≫ Q) := by
      change _ = SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.ι₁ ≫ Q))
      rw [← curry_natural_left, ← Category.assoc (fst _ _)]
      congr 3
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]
    rw [← hw, curry_uncurry, ← Category.assoc, k.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hright : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ Q =
      SSet.yonedaEquiv.symm (k.map (pointedObjectsTarget C)).edge := by
    change leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ uncurry _ = _
    rw [← curry_arrowEndpoint, curry_uncurry, Category.assoc]
    change (SSet.yonedaEquiv.symm k.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ pointedObjectsTarget C = _
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  let etop := Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ Q))
  let eleft := Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ Q))
  have hsrc_top : C.δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ Q)) =
      C.δ 1 (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ Q)) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc]
    congr 2
    apply SSet.yonedaEquiv.injective
    refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
      fin_cases j <;> rfl
  have htgt_top : C.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ Q)) =
      (pointedObjectsTarget C).app (op ⦋0⦌) z := by
    rw [htop, ← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
    exact (arrowEndpoint_app_eq_symm_app z.1 1).symm
  have htgt_left : C.δ 0 (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ Q)) =
      C.δ 1 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.1)) := by
    rw [← hbot, ← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc]
    congr 2
    apply SSet.yonedaEquiv.injective
    refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
      fin_cases j <;> rfl
  have htop_iso : IsIso (homMk etop) := by
    refine isEquivalenceEdge_of_isFinal (e := SSet.ι₀ ≫ Q) ?_ ?_
    · rw [htop, ← arrowEndpoint_app_eq_symm_app z.1 0]
      exact PointedGroupEMDefinition.pointedObjects_source_isFinal z
    · rw [htop, ← arrowEndpoint_app_eq_symm_app z.1 1]
      exact hz
  let er : Edge (C.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ Q)))
      (C.δ 0 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.1))) :=
    (k.map (pointedObjectsTarget C)).ofEq htgt_top.symm (by
      change (arrowEndpoint C 1).app (op ⦋0⦌) p.1 = _
      rw [arrowEndpoint_app_eq_symm_app, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const])
  let el' : Edge (C.δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ Q)))
      (C.δ 1 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.1))) :=
    eleft.ofEq hsrc_top.symm htgt_left
  have hsq : homMk etop ≫ homMk er = homMk el' ≫ homMk ep :=
    homMk_square_comm Q etop er el' ep
      (Equiv.symm_apply_apply _ _).symm hright
      (Equiv.symm_apply_apply _ _).symm (hbot.trans (Equiv.symm_apply_apply _ _).symm)
  have hfin : IsFinal C (C.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ Q))) := htgt_top.symm ▸ hz
  obtain ⟨hT⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hfin).isTerminal_homotopyCategory
  have hleft_eq : homMk el' = homMk etop ≫ eqToHom (by
      congr 1
      rw [htgt_top, ← hp, arrowEndpoint_app_eq_symm_app, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]) := by
    have h1 := hT.hom_ext (homMk el' ≫ eqToHom (by
      congr 1
      rw [htgt_top, ← hp, arrowEndpoint_app_eq_symm_app, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const])) (homMk etop)
    rw [← h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hleft_eq, Category.assoc] at hsq
  have her : homMk er = eqToHom _ ≫ homMk ep := (cancel_epi (homMk etop)).1 hsq
  rw [SSet.mapHomotopyCategory_map_homMk]
  have hrel : homMk (k.map (pointedObjectsTarget C)) =
      eqToHom (by rw [htgt_top]) ≫ homMk er ≫
        eqToHom (by
          congr 1
          change C.δ 0 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.1)) =
            (arrowEndpoint C 1).app (op ⦋0⦌) p.1
          rw [arrowEndpoint_app_eq_symm_app, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
            stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]) := by
    have haux {a b a' b' : C _⦋0⦌} (e₁ : Edge a b) (ha : a = a') (hb : b = b') :
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫
          homMk (e₁.ofEq ha hb) ≫ eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      subst ha hb; simp; rfl
    exact haux (k.map (pointedObjectsTarget C)) htgt_top.symm _
  rw [hrel, her, Category.assoc, eqToHom_trans_assoc]
  rfl

/-- Two maps `Δ[1] ⟶ Δ[1] ⊗ Δ[1]` that agree on the two vertices `0, 1` are equal. -/
private theorem hom_stdSimplex_one_square_ext {g₁ g₂ : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ g₁ = stdSimplex.δ (1 : Fin 2) ≫ g₂)
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ g₁ = stdSimplex.δ (0 : Fin 2) ≫ g₂) : g₁ = g₂ := by
  apply SSet.yonedaEquiv.injective
  have hv0 := congrArg SSet.yonedaEquiv h0
  have hv1 := congrArg SSet.yonedaEquiv h1
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hv0 hv1
  refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_)
  · fin_cases j
    · exact congrArg (fun p => stdSimplex.asOrderHom p.1 0) hv0
    · exact congrArg (fun p => stdSimplex.asOrderHom p.1 0) hv1
  · fin_cases j
    · exact congrArg (fun p => stdSimplex.asOrderHom p.2 0) hv0
    · exact congrArg (fun p => stdSimplex.asOrderHom p.2 0) hv1

/-- Restricting a cocone vertex `c` of a square `σ` along vertex `1` or `2` of `Λ[2,0]` and mapping
into `fixedSourceArrows` recovers the right edge (`leftCylinderEndpoint 1 ≫ σ`) or bottom edge
(`SSet.ι₁ ≫ σ`) of `σ`. -/
private theorem undercategoryToFixedSource_square_edges {C : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    let p_span : (Λ[2, 0] : SSet.{u}) ⟶ C :=
      simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ horn20RightConeIsoSquare.hom ≫ σ
    let v₁ : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u}) :=
      stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₁
    let v₂ : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u}) :=
      stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₂
    let c : (simplicialUndercategory p_span) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv p_span).symm ⟨horn20RightConeIsoSquare.hom ≫ σ, rfl⟩
    let ch₁ := simplicialUndercategoryChange (r := v₁ ≫ p_span) p_span v₁ (𝟙 C) (by rw [Category.comp_id])
    let ch₂ := simplicialUndercategoryChange (r := v₂ ≫ p_span) p_span v₂ (𝟙 C) (by rw [Category.comp_id])
    let x₁ := σ.app (op ⦋0⦌) (squareShapeVertex 1 0)
    let x₂ := σ.app (op ⦋0⦌) (squareShapeVertex 0 1)
    ∃ (hv₁ : v₁ ≫ p_span = SSet.const x₁) (hv₂ : v₂ ≫ p_span = SSet.const x₂),
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
        ((ch₁ ≫ undercategoryToFixedSource hv₁ ≫ fixedSourceArrowsInclusion x₁).app (op ⦋0⦌) c) =
        leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ ∧
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
        ((ch₂ ≫ undercategoryToFixedSource hv₂ ≫ fixedSourceArrowsInclusion x₂).app (op ⦋0⦌) c) =
        SSet.ι₁ ≫ σ := by
  intro p_span v₁ v₂ c ch₁ ch₂ x₁ x₂
  have h1_sq : v₁ ≫ simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ horn20RightConeIsoSquare.hom =
      SSet.const (squareShapeVertex.{u} 1 0) := horn20_vertex_10
  have h2_sq : v₂ ≫ simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ horn20RightConeIsoSquare.hom =
      SSet.const (squareShapeVertex.{u} 0 1) := horn20_vertex_01
  have hv₁ : v₁ ≫ p_span = SSet.const x₁ := by
    have h := congrArg (· ≫ σ) h1_sq
    simpa only [p_span, x₁, Category.assoc, SSet.const_comp] using h
  have hv₂ : v₂ ≫ p_span = SSet.const x₂ := by
    have h := congrArg (· ≫ σ) h2_sq
    simpa only [p_span, x₂, Category.assoc, SSet.const_comp] using h
  have hcomp (v : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u})) (x : C _⦋0⦌)
      (hv : v ≫ p_span = SSet.const x) :
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
        ((simplicialUndercategoryChange (r := v ≫ p_span) p_span v (𝟙 C) (by rw [Category.comp_id]) ≫
          undercategoryToFixedSource hv ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌) c) =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
        cylinderToPrefixPointJoin 0 ≫
        simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        horn20RightConeIsoSquare.hom ≫ σ := by
    have hsub : ∀ (r : (Δ[0] : SSet.{u}) ⟶ C) (hr : r = SSet.const x)
        (w : (simplicialUndercategory r) _⦋0⦌),
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
          ((undercategoryToFixedSource hr ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌) w) =
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
          cylinderToPrefixPointJoin 0 ≫ (simplicialUndercategoryVertexEquiv r w).val := by
      rintro _ rfl w
      have hpt := pointUndercategoryToFixedSourceArrows_computation x
        (SSet.yonedaEquiv.symm w ≫ (simplicialUndercategoryIsoShared _).hom)
      have hval : (fixedSourceArrowsHomEquiv x
          (SSet.yonedaEquiv.symm w ≫ undercategoryToFixedSource rfl)).val =
          uncurry (SSet.yonedaEquiv.symm w ≫ undercategoryToFixedSource rfl ≫
            fixedSourceArrowsInclusion x) := by
        rw [fixedSourceArrowsHomEquiv_uncurry, Category.assoc]
      have hleft : (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
          ((undercategoryToFixedSource rfl ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌) w) =
          lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
            uncurry (SSet.yonedaEquiv.symm w ≫ undercategoryToFixedSource rfl ≫
              fixedSourceArrowsInclusion x) := by
        apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).injective
        rw [Equiv.apply_symm_apply]
        have hlhs : (undercategoryToFixedSource rfl ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌) w =
            SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫ undercategoryToFixedSource rfl ≫
              fixedSourceArrowsInclusion x) := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [hlhs]
        change _ = SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
          uncurry (SSet.yonedaEquiv.symm w ≫ undercategoryToFixedSource rfl ≫
            fixedSourceArrowsInclusion x)))
        have hid : fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) =
            𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[0]) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})), hid, Category.id_comp,
          curry_uncurry]
      rw [hleft, ← hval]
      have hu : SSet.yonedaEquiv.symm w ≫ undercategoryToFixedSource (a := x) rfl =
          (SSet.yonedaEquiv.symm w ≫ (simplicialUndercategoryIsoShared (SSet.const x)).hom) ≫
            LeanFormalizations.Quasicategories.pointUndercategoryToFixedSourceArrows x := by
        rw [undercategoryToFixedSource, Category.assoc]
      rw [hu, hpt]
      congr 2
      let a_map := SSet.yonedaEquiv.symm w ≫ (simplicialUndercategoryIsoShared (SSet.const x)).hom
      let f_adj := ((LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv
        (Δ[0] : SSet.{u}) (Under.mk (SSet.const x))).symm a_map
      have h1 := LeanFormalizations.Quasicategories.simplicialJoinUnderLeft_homEquiv_app_right
        f_adj (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
      have happ : ((LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv
          (Δ[0] : SSet.{u}) (Under.mk (SSet.const x))) f_adj = a_map :=
        ((LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv
          (Δ[0] : SSet.{u}) (Under.mk (SSet.const x))).apply_symm_apply a_map
      rw [happ, Equiv.symm_apply_apply] at h1
      have hidj : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
          𝟙 (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.obj (Δ[0], Δ[0])) :=
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
      rw [hidj] at h1
      have h1' : f_adj.right = (a_map.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right :=
        (Category.id_comp f_adj.right).symm.trans h1.symm
      rw [h1']
      have ha_app : a_map.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) =
          (simplicialUndercategoryIsoShared (SSet.const x)).hom.app (op ⦋0⦌) w := by
        dsimp only [a_map]
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
        congr 1
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
      rw [ha_app, simplicialUndercategoryIsoShared_hom_app_right]
      have hs := simplicialUndercategoryHomEquiv_stdSimplex_right (SSet.const x) ⦋0⦌
        (SSet.yonedaEquiv.symm w)
      rw [Equiv.apply_symm_apply] at hs
      rw [simplicialUndercategoryVertexEquiv_apply_val]
      exact hs.symm
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hsub (v ≫ p_span) hv]
    have hch : (simplicialUndercategoryVertexEquiv (v ≫ p_span)
        ((simplicialUndercategoryChange (r := v ≫ p_span) p_span v (𝟙 C) (by rw [Category.comp_id])).app (op ⦋0⦌) c)).val =
        simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          horn20RightConeIsoSquare.hom ≫ σ := by
      have hmem : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          (simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (horn20RightConeIsoSquare.hom ≫ σ) ≫ 𝟙 C) = v ≫ p_span := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, Category.comp_id]
      have hce : (simplicialUndercategoryChange (r := v ≫ p_span) p_span v (𝟙 C) (by rw [Category.comp_id])).app (op ⦋0⦌) c =
          (simplicialUndercategoryVertexEquiv (v ≫ p_span)).symm ⟨_, hmem⟩ := by
        rw [simplicialUndercategoryVertexEquiv_symm_apply]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply (simplicialUndercategoryHomEquiv (v ≫ p_span) Δ[0]).injective
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        have hcomp0 : SSet.yonedaEquiv.symm ((simplicialUndercategoryChange (r := v ≫ p_span) p_span v (𝟙 C) (by rw [Category.comp_id])).app (op ⦋0⦌) c) =
            SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryChange (r := v ≫ p_span) p_span v (𝟙 C) (by rw [Category.comp_id]) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [hcomp0, simplicialUndercategoryHomEquiv_change]
        have hval : (simplicialUndercategoryHomEquiv p_span Δ[0] (SSet.yonedaEquiv.symm c)).val =
            horn20RightConeIsoSquare.hom ≫ σ := by
          dsimp only [c]
          rw [simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
            Equiv.apply_symm_apply]
        rw [hval]
      rw [hce, Equiv.apply_symm_apply]
      change simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (horn20RightConeIsoSquare.hom ≫ σ) ≫ 𝟙 C = _
      rw [Category.comp_id]
    rw [hch]
    rfl
  refine ⟨hv₁, hv₂, ?_, ?_⟩
  · rw [hcomp v₁ x₁ hv₁]
    have hkey : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
        cylinderToPrefixPointJoin 0 ≫
        simplicialJoinBifunctor.map (v₁ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        horn20RightConeIsoSquare.hom = leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) := by
      apply hom_stdSimplex_one_square_ext
      · have h0 : stdSimplex.δ (1 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) =
            leftCylinderEndpoint 0 (Δ[0] : SSet.{u}) := by
          apply SSet.yonedaEquiv.injective
          refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
            fin_cases j <;> rfl
        have h1 : stdSimplex.δ (1 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
            cylinderToPrefixPointJoin 0 ≫
            simplicialJoinBifunctor.map (v₁ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            horn20RightConeIsoSquare.hom = SSet.const (squareShapeVertex.{u} 1 0) := by
          have hid0 : stdSimplex.map (⦋0⦌.const ⦋0⦌ 0) = 𝟙 (Δ[0] : SSet.{u}) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [← Category.assoc, h0, ← Category.assoc (leftCylinderEndpoint 0 _),
            (cylinderToPrefixPointJoin_endpoints 0).1, hid0, Category.id_comp]
          change (simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (v₁ ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
            horn20RightConeIsoSquare.hom = _
          rw [simplicialJoinInl_naturality, Category.assoc, h1_sq]
        rw [h1]
        apply SSet.yonedaEquiv.injective
        refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
          fin_cases j <;> rfl
      · have h1 : stdSimplex.δ (0 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) =
            leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) := by
          apply SSet.yonedaEquiv.injective
          refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
            fin_cases j <;> rfl
        have h2 : stdSimplex.δ (0 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
            cylinderToPrefixPointJoin 0 ≫
            simplicialJoinBifunctor.map (v₁ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            horn20RightConeIsoSquare.hom = SSet.const (squareShapeVertex.{u} 1 1) := by
          rw [← Category.assoc, h1, ← Category.assoc (leftCylinderEndpoint 1 _),
            (cylinderToPrefixPointJoin_endpoints 0).2]
          change (simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (v₁ ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
            horn20RightConeIsoSquare.hom = _
          rw [simplicialJoinInr_naturality, Category.id_comp, horn20_vertex_11]
        rw [h2]
        apply SSet.yonedaEquiv.injective
        refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
          fin_cases j <;> rfl
    have hkey' := congrArg (· ≫ σ) hkey
    rw [Category.assoc, Category.assoc] at hkey'
    exact hkey'
  · rw [hcomp v₂ x₂ hv₂]
    have hkey : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
        cylinderToPrefixPointJoin 0 ≫
        simplicialJoinBifunctor.map (v₂ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        horn20RightConeIsoSquare.hom = SSet.ι₁ := by
      apply hom_stdSimplex_one_square_ext
      · have h0 : stdSimplex.δ (1 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) =
            leftCylinderEndpoint 0 (Δ[0] : SSet.{u}) := by
          apply SSet.yonedaEquiv.injective
          refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
            fin_cases j <;> rfl
        have h1 : stdSimplex.δ (1 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
            cylinderToPrefixPointJoin 0 ≫
            simplicialJoinBifunctor.map (v₂ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            horn20RightConeIsoSquare.hom = SSet.const (squareShapeVertex.{u} 0 1) := by
          have hid0 : stdSimplex.map (⦋0⦌.const ⦋0⦌ 0) = 𝟙 (Δ[0] : SSet.{u}) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [← Category.assoc, h0, ← Category.assoc (leftCylinderEndpoint 0 _),
            (cylinderToPrefixPointJoin_endpoints 0).1, hid0, Category.id_comp]
          change (simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (v₂ ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
            horn20RightConeIsoSquare.hom = _
          rw [simplicialJoinInl_naturality, Category.assoc, h2_sq]
        rw [h1]
        apply SSet.yonedaEquiv.injective
        refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
          fin_cases j <;> rfl
      · have h1 : stdSimplex.δ (0 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) =
            leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) := by
          apply SSet.yonedaEquiv.injective
          refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
            fin_cases j <;> rfl
        have h2 : stdSimplex.δ (0 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
            cylinderToPrefixPointJoin 0 ≫
            simplicialJoinBifunctor.map (v₂ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            horn20RightConeIsoSquare.hom = SSet.const (squareShapeVertex.{u} 1 1) := by
          rw [← Category.assoc, h1, ← Category.assoc (leftCylinderEndpoint 1 _),
            (cylinderToPrefixPointJoin_endpoints 0).2]
          change (simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (v₂ ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
            horn20RightConeIsoSquare.hom = _
          rw [simplicialJoinInr_naturality, Category.id_comp, horn20_vertex_11]
        rw [h2]
        apply SSet.yonedaEquiv.injective
        refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
          fin_cases j <;> rfl
    have hkey' := congrArg (· ≫ σ) hkey
    rw [Category.assoc, Category.assoc] at hkey'
    exact hkey'

/-- An edge in `simplicialUndercategory (SSet.const a)` gives a commuting triangle in `ho C`. -/
private theorem undercategory_edge_comm {C : SSet.{u}} [C.Quasicategory] {a : C _⦋0⦌}
    {r : (Δ[0] : SSet.{u}) ⟶ C} (hr : r = SSet.const a)
    {w₁ w₂ : (simplicialUndercategory r) _⦋0⦌} (e : Edge w₁ w₂) :
    let u := undercategoryToFixedSource hr ≫ fixedSourceArrowsInclusion a
    let e₁ := Edge.mk' (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w₁)))
    let e₂ := Edge.mk' (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w₂)))
    let ep := e.map (simplicialUndercategoryProjection r)
    homMk e₁ ≫ eqToHom (by
      congr 1
      change C.δ 0 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w₁))) = _
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const, ← arrowEndpoint_app_eq_symm_app]
      change ((undercategoryToFixedSource hr ≫ fixedSourceArrowsTarget a).app (op ⦋0⦌)) w₁ = _
      rw [undercategoryToFixedSource_projection hr]) ≫
    homMk ep =
    eqToHom (by
      congr 1
      have hsrc (w : (simplicialUndercategory r) _⦋0⦌) :
          C.δ 1 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w))) = a := by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const, ← arrowEndpoint_app_eq_symm_app]
        have h0 : u ≫ arrowEndpoint C 0 = SSet.const a := by
          dsimp only [u]; rw [Category.assoc]
          have : fixedSourceArrowsInclusion a ≫ arrowEndpoint C 0 = SSet.const a :=
            pullback.condition.trans (SSet.comp_const _ _)
          rw [this, SSet.comp_const]
        have h1 : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ _) ≫ u ≫ arrowEndpoint C 0 =
            SSet.const a := by
          rw [h0, SSet.comp_const]
        have h2 := congrArg SSet.yonedaEquiv h1
        simpa only [← Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const] using h2
      rw [hsrc w₁, hsrc w₂]) ≫
    homMk e₂ ≫ eqToHom (by
      congr 1
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const, ← arrowEndpoint_app_eq_symm_app]
      change ((undercategoryToFixedSource hr ≫ fixedSourceArrowsTarget a).app (op ⦋0⦌)) w₂ = _
      rw [undercategoryToFixedSource_projection hr]) := by
  intro u e₁ e₂ ep
  let Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := uncurry ((SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ u)
  have htop : SSet.ι₀ ≫ Q = (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w₁) := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).injective
    rw [Equiv.apply_symm_apply]
    have hw : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry Q) =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (SSet.ι₀ ≫ Q) := by
      change _ = SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.ι₀ ≫ Q))
      rw [← curry_natural_left, ← Category.assoc (fst _ _)]
      congr 3
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
    rw [← hw, curry_uncurry, ← Category.assoc, e.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hbot : SSet.ι₁ ≫ Q = (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w₂) := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).injective
    rw [Equiv.apply_symm_apply]
    have hw : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry Q) =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (SSet.ι₁ ≫ Q) := by
      change _ = SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.ι₁ ≫ Q))
      rw [← curry_natural_left, ← Category.assoc (fst _ _)]
      congr 3
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]
    rw [← hw, curry_uncurry, ← Category.assoc, e.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hleft : leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ Q = SSet.const a := by
    change leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ uncurry _ = _
    rw [← curry_arrowEndpoint, curry_uncurry, Category.assoc]
    have h0 : u ≫ arrowEndpoint C 0 = SSet.const a := by
      dsimp only [u]; rw [Category.assoc]
      have : fixedSourceArrowsInclusion a ≫ arrowEndpoint C 0 = SSet.const a :=
        pullback.condition.trans (SSet.comp_const _ _)
      rw [this, SSet.comp_const]
    rw [h0, SSet.comp_const]
  have hright : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ Q = SSet.yonedaEquiv.symm ep.edge := by
    change leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ uncurry _ = _
    rw [← curry_arrowEndpoint, curry_uncurry, Category.assoc]
    have h1 : u ≫ arrowEndpoint C 1 = simplicialUndercategoryProjection r :=
      undercategoryToFixedSource_projection hr
    rw [h1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hsrc (w : (simplicialUndercategory r) _⦋0⦌) :
      C.δ 1 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w))) = a := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const, ← arrowEndpoint_app_eq_symm_app]
    have h0 : u ≫ arrowEndpoint C 0 = SSet.const a := by
      dsimp only [u]; rw [Category.assoc]
      have : fixedSourceArrowsInclusion a ≫ arrowEndpoint C 0 = SSet.const a :=
        pullback.condition.trans (SSet.comp_const _ _)
      rw [this, SSet.comp_const]
    have h1 : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ _) ≫ u ≫ arrowEndpoint C 0 = SSet.const a := by
      rw [h0, SSet.comp_const]
    have h2 := congrArg SSet.yonedaEquiv h1
    simpa only [← Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const] using h2
  have htgt (w : (simplicialUndercategory r) _⦋0⦌) :
      C.δ 0 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w))) =
        (simplicialUndercategoryProjection r).app (op ⦋0⦌) w := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const, ← arrowEndpoint_app_eq_symm_app]
    change ((undercategoryToFixedSource hr ≫ fixedSourceArrowsTarget a).app (op ⦋0⦌)) w = _
    rw [undercategoryToFixedSource_projection hr]
  let er : Edge (C.δ 0 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w₁))))
      (C.δ 0 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w₂)))) :=
    ep.ofEq (htgt w₁).symm (htgt w₂).symm
  let el : Edge (C.δ 1 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w₁))))
      (C.δ 1 (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (u.app (op ⦋0⦌) w₂)))) :=
    (Edge.id a).ofEq (hsrc w₁).symm (hsrc w₂).symm
  have hsq : homMk e₁ ≫ homMk er = homMk el ≫ homMk e₂ :=
    homMk_square_comm Q e₁ er el e₂
      (htop.trans (Equiv.symm_apply_apply _ _).symm) hright
      (hleft.trans (by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        change SSet.yonedaEquiv (SSet.const a) = C.σ 0 a
        have h0 : a = SSet.yonedaEquiv (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C) :=
          (SSet.yonedaEquiv_const _).symm
        conv_rhs => rw [h0]
        rw [← SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.comp_const]))
      (hbot.trans (Equiv.symm_apply_apply _ _).symm)
  have hel : homMk el = eqToHom (congrArg HomotopyCategory.mk ((hsrc w₁).trans (hsrc w₂).symm)) := by
    have haux {u' v' : C _⦋0⦌} (hu : u' = a) (hv : v' = a) :
        homMk ((Edge.id a).ofEq hu.symm hv.symm) = eqToHom (congrArg HomotopyCategory.mk (hu.trans hv.symm)) := by
      subst hu hv; exact HomotopyCategory.homMk_id _
    exact haux (hsrc w₁) (hsrc w₂)
  have her : homMk er = eqToHom (congrArg HomotopyCategory.mk (htgt w₁)) ≫ homMk ep ≫
      eqToHom (congrArg HomotopyCategory.mk (htgt w₂).symm) := by
    have haux {u₁ v₁ u₂ v₂ : C _⦋0⦌} (ed : Edge u₂ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) :
        homMk (ed.ofEq hu.symm hv.symm) =
          eqToHom (congrArg HomotopyCategory.mk hu) ≫ homMk ed ≫
            eqToHom (congrArg HomotopyCategory.mk hv.symm) := by
      subst hu hv; simp; rfl
    exact haux ep (htgt w₁) (htgt w₂)
  rw [hel, her, ← Category.assoc, ← Category.assoc] at hsq
  have := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk (htgt w₂))) hsq
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this

/-- Helper: `homMk` of two edges with equal underlying 1-simplices agree up to `eqToHom`. -/
private theorem homMk_eq_of_edge_eq {C : SSet.{u}} [C.Quasicategory]
    {u₁ v₁ u₂ v₂ : C _⦋0⦌} (ed₁ : Edge u₁ v₁) (ed₂ : Edge u₂ v₂) (hed : ed₁.edge = ed₂.edge) :
    homMk ed₁ =
      eqToHom (congrArg HomotopyCategory.mk (ed₁.src_eq.symm.trans ((congrArg (C.δ 1) hed).trans ed₂.src_eq))) ≫
      homMk ed₂ ≫
      eqToHom (congrArg HomotopyCategory.mk (ed₂.tgt_eq.symm.trans ((congrArg (C.δ 0) hed.symm).trans ed₁.tgt_eq))) := by
  have hu : u₁ = u₂ := ed₁.src_eq.symm.trans ((congrArg (C.δ 1) hed).trans ed₂.src_eq)
  have hv : v₁ = v₂ := ed₁.tgt_eq.symm.trans ((congrArg (C.δ 0) hed).trans ed₂.tgt_eq)
  subst hu hv
  have : ed₁ = ed₂ := Edge.ext hed
  subst this; simp

/-- Restricting an edge `e_cmp : Edge l c` in `simplicialUndercategory p_span` along a vertex
`v : Δ[0] ⟶ Λ[2, 0]` yields a commuting triangle in `ho C`. -/
private theorem undercategory_change_triangle {C : SSet.{u}} [C.Quasicategory]
    {p_span : (Λ[2, 0] : SSet.{u}) ⟶ C} {v : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u})}
    {a_v z : C _⦋0⦌} (hv : v ≫ p_span = SSet.const a_v)
    {l c : (simplicialUndercategory p_span) _⦋0⦌} (e_cmp : Edge l c)
    (hπ_c : (simplicialUndercategoryProjection p_span).app (op ⦋0⦌) c = z)
    {u_l v_l : C _⦋0⦌} (el : Edge u_l v_l) (hel_src : u_l = a_v)
    (hel_tgt : v_l = (simplicialUndercategoryProjection p_span).app (op ⦋0⦌) l)
    (ec : Edge a_v z)
    (he1 : (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
      ((simplicialUndercategoryChange (r := v ≫ p_span) p_span v (𝟙 C) (by rw [Category.comp_id]) ≫
        undercategoryToFixedSource hv ≫ fixedSourceArrowsInclusion a_v).app (op ⦋0⦌) l) =
      SSet.yonedaEquiv.symm el.edge)
    (he2 : (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
      ((simplicialUndercategoryChange (r := v ≫ p_span) p_span v (𝟙 C) (by rw [Category.comp_id]) ≫
        undercategoryToFixedSource hv ≫ fixedSourceArrowsInclusion a_v).app (op ⦋0⦌) c) =
      SSet.yonedaEquiv.symm ec.edge) :
    (eqToHom (congrArg HomotopyCategory.mk hel_src.symm) ≫ homMk el ≫
      eqToHom (congrArg HomotopyCategory.mk hel_tgt)) ≫
      (homMk (e_cmp.map (simplicialUndercategoryProjection p_span)) ≫
        eqToHom (congrArg HomotopyCategory.mk hπ_c)) =
      homMk ec := by
  let ch := simplicialUndercategoryChange (r := v ≫ p_span) p_span v (𝟙 C) (by rw [Category.comp_id])
  let π := simplicialUndercategoryProjection p_span
  have hcomm := undercategory_edge_comm hv (e_cmp.map ch)
  have hproj_edge : ((e_cmp.map ch).map (simplicialUndercategoryProjection (v ≫ p_span))).edge =
      (e_cmp.map π).edge := by
    change (ch ≫ simplicialUndercategoryProjection (v ≫ p_span)).app (op ⦋1⦌) e_cmp.edge = _
    rw [simplicialUndercategoryChange_projection, Category.comp_id]; rfl
  have h1a := homMk_eq_of_edge_eq
    (Edge.mk' (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
      ((undercategoryToFixedSource hv ≫ fixedSourceArrowsInclusion a_v).app (op ⦋0⦌) (ch.app (op ⦋0⦌) l)))))
    el (by rw [Edge.mk'_edge]; exact (congrArg SSet.yonedaEquiv he1).trans (Equiv.apply_symm_apply _ _))
  have h1b := homMk_eq_of_edge_eq
    (Edge.mk' (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
      ((undercategoryToFixedSource hv ≫ fixedSourceArrowsInclusion a_v).app (op ⦋0⦌) (ch.app (op ⦋0⦌) c)))))
    ec (by rw [Edge.mk'_edge]; exact (congrArg SSet.yonedaEquiv he2).trans (Equiv.apply_symm_apply _ _))
  have h1p := homMk_eq_of_edge_eq
    ((e_cmp.map ch).map (simplicialUndercategoryProjection (v ≫ p_span))) (e_cmp.map π) hproj_edge
  dsimp only at hcomm
  rw [h1a, h1b, h1p] at hcomm
  have hcomm' := congrArg (fun k =>
    eqToHom (congrArg HomotopyCategory.mk hel_src.symm) ≫
    eqToHom (by
      congr 1
      exact ((Edge.mk' _).src_eq.symm.trans ((congrArg (C.δ 1)
        ((congrArg SSet.yonedaEquiv he1).trans (Equiv.apply_symm_apply _ _))).trans el.src_eq)).symm) ≫
    k ≫ eqToHom (by
      congr 1
      exact ((e_cmp.map π).tgt_eq.symm.trans ((congrArg (C.δ 0) hproj_edge.symm).trans
        ((e_cmp.map ch).map (simplicialUndercategoryProjection (v ≫ p_span))).tgt_eq)).symm) ≫
    eqToHom (congrArg HomotopyCategory.mk hπ_c)) hcomm
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id, Category.id_comp] using hcomm'

/-- For an initial vertex `i₀` of `C` and an edge `a : Edge i₀ x`, the naturality square of the
adjunction unit `η : 𝟙 C ⟶ f ≫ U` along `a` is a pushout square in `C`. -/
private theorem isPushoutSquare_unit_naturality_initial {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C) (ht : ∃ t, IsFinal C t)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (hf : IsQuasicategoryLeftAdjoint f (pointedObjectsTarget C))
    (η : AdjunctionUnitTransformation f (pointedObjectsTarget C)) (hη : η.IsUnit)
    {i₀ x : C _⦋0⦌} (hi₀ : IsInitial C i₀) (a : Edge i₀ x) :
    IsPushoutSquare ((SSet.yonedaEquiv.symm a.edge ▷ (Δ[1] : SSet.{u})) ≫ η.h) := by
  let U := pointedObjectsTarget C
  let : (pointedObjects C : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory]; infer_instance
  let sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    (SSet.yonedaEquiv.symm a.edge ▷ (Δ[1] : SSet.{u})) ≫ η.h
  have hfi₀_init : IsInitial (pointedObjects C : SSet.{u}) (f.app (op ⦋0⦌) i₀) := by
    rw [isInitial_iff_isColimitDiagram_empty]
    have h0 := hf.isColimitDiagram_comp _ ((isInitial_iff_isColimitDiagram_empty i₀).1 hi₀)
    have hEq : ((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
        SSet.const i₀) ≫ f =
        (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
          SSet.const (f.app (op ⦋0⦌) i₀) := by
      rw [Category.assoc, SSet.const_comp]
    exact hEq ▸ h0
  have hfi₀_zero : IsZero (pointedObjects C : SSet.{u}) (f.app (op ⦋0⦌) i₀) :=
    isZero_of_isInitial (exists_isZeroObject_pointedObjects ht) hfi₀_init
  have ht_fin : IsFinal C (U.app (op ⦋0⦌) (f.app (op ⦋0⦌) i₀)) :=
    (isFinal_pointedObjects_iff _).1 hfi₀_zero.2
  have hsq_top : SSet.ι₀ ≫ sq = SSet.yonedaEquiv.symm a.edge := by
    dsimp only [sq]
    rw [← Category.assoc, ι₀_whiskerRight, Category.assoc, η.h₀, Category.comp_id]
  have hsq_bot : SSet.ι₁ ≫ sq = SSet.yonedaEquiv.symm a.edge ≫ f ≫ U := by
    dsimp only [sq]
    rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, η.h₁]
  have hsq_right : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ sq =
      SSet.yonedaEquiv.symm (η.component x).edge := by
    have h1 : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫
        (SSet.yonedaEquiv.symm a.edge ▷ (Δ[1] : SSet.{u})) = intervalEdge x := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [leftCylinderEndpoint, intervalEdge, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc,
          CartesianMonoidalCategory.lift_fst]
        rw [SSet.const_comp]
        congr 1
        have := congrArg SSet.yonedaEquiv (a.δ_zero_yonedaEquiv_symm)
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
          Equiv.apply_symm_apply] at this
        exact this
      · simp [leftCylinderEndpoint, intervalEdge]
    dsimp only [sq]
    rw [← Category.assoc, h1]
    exact (η.component_yoneda x).symm
  have hsq_00 : sq.app (op ⦋0⦌) (squareShapeVertex 0 0) = i₀ := by
    have : (SSet.const (squareShapeVertex.{u} 0 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ sq =
        SSet.const i₀ := by
      have h0 : (SSet.const (squareShapeVertex.{u} 0 0) : (Δ[0] : SSet.{u}) ⟶ _) =
          stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₀ := by
        apply SSet.yonedaEquiv.injective
        refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
          fin_cases j <;> rfl
      rw [h0, Category.assoc, hsq_top, a.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    simpa [SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv this
  have hsq_10 : sq.app (op ⦋0⦌) (squareShapeVertex 1 0) = x := by
    have : (SSet.const (squareShapeVertex.{u} 1 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ sq =
        SSet.const x := by
      have h0 : (SSet.const (squareShapeVertex.{u} 1 0) : (Δ[0] : SSet.{u}) ⟶ _) =
          stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₀ := by
        apply SSet.yonedaEquiv.injective
        refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
          fin_cases j <;> rfl
      rw [h0, Category.assoc, hsq_top, a.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    simpa [SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv this
  have hsq_01 : sq.app (op ⦋0⦌) (squareShapeVertex 0 1) = U.app (op ⦋0⦌) (f.app (op ⦋0⦌) i₀) := by
    have : (SSet.const (squareShapeVertex.{u} 0 1) : (Δ[0] : SSet.{u}) ⟶ _) ≫ sq =
        SSet.const (U.app (op ⦋0⦌) (f.app (op ⦋0⦌) i₀)) := by
      have h0 : (SSet.const (squareShapeVertex.{u} 0 1) : (Δ[0] : SSet.{u}) ⟶ _) =
          stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ := by
        apply SSet.yonedaEquiv.injective
        refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
          fin_cases j <;> rfl
      rw [h0, Category.assoc, hsq_bot, ← Category.assoc, a.δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, ← Category.assoc, SSet.const_comp, SSet.const_comp]
    simpa [SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv this
  have hsq_11 : sq.app (op ⦋0⦌) (squareShapeVertex 1 1) = U.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) := by
    have : (SSet.const (squareShapeVertex.{u} 1 1) : (Δ[0] : SSet.{u}) ⟶ _) ≫ sq =
        SSet.const (U.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) := by
      have h0 : (SSet.const (squareShapeVertex.{u} 1 1) : (Δ[0] : SSet.{u}) ⟶ _) =
          stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁ := by
        apply SSet.yonedaEquiv.injective
        refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
          fin_cases j <;> rfl
      rw [h0, Category.assoc, hsq_bot, ← Category.assoc, a.δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, ← Category.assoc, SSet.const_comp, SSet.const_comp]
    simpa [SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv this
  let p_span : (Λ[2, 0] : SSet.{u}) ⟶ C :=
    simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ horn20RightConeIsoSquare.hom ≫ sq
  have hpush : AdmitsPushouts C :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).1 hC).2
  obtain ⟨q_col, hq_base, hq_colim⟩ := hpush p_span
  let τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := horn20RightConeIsoSquare.inv ≫ q_col
  have hτ_cone : horn20RightConeIsoSquare.hom ≫ τ = q_col := Iso.hom_inv_id_assoc _ _
  have hτ_push : IsPushoutSquare τ := by
    unfold IsPushoutSquare; rw [hτ_cone]; exact hq_colim
  have hτ_base : simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom ≫ τ = p_span := by
    rw [hτ_cone]; exact hq_base
  let l : (simplicialUndercategory p_span) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p_span).symm ⟨horn20RightConeIsoSquare.hom ≫ τ, hτ_base⟩
  let c : (simplicialUndercategory p_span) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p_span).symm ⟨horn20RightConeIsoSquare.hom ≫ sq, rfl⟩
  have hl : IsInfinityColimit p_span l := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    simpa only [l, Equiv.apply_symm_apply] using (show IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ τ) from hτ_push)
  obtain ⟨e_cmp⟩ := exists_colimitComparison_edge c hl
  suffices hiso : IsIso (homMk (e_cmp.map (simplicialUndercategoryProjection p_span))) by
    have hc := (isIso_colimitComparison_iff hl e_cmp).1 hiso
    rw [isInfinityColimit_iff_isColimitDiagram] at hc
    change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ sq)
    simpa only [c, Equiv.apply_symm_apply] using hc
  let v₁ : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u}) := stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₁
  let v₂ : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u}) := stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₂
  let ch₁ := simplicialUndercategoryChange (r := v₁ ≫ p_span) p_span v₁ (𝟙 C) (by rw [Category.comp_id])
  let ch₂ := simplicialUndercategoryChange (r := v₂ ≫ p_span) p_span v₂ (𝟙 C) (by rw [Category.comp_id])
  obtain ⟨hv₁_sq, hv₂_sq, hsq_e1, hsq_e2⟩ := undercategoryToFixedSource_square_edges sq
  obtain ⟨hv₁_τ, hv₂_τ, hτ_e1, hτ_e2⟩ := undercategoryToFixedSource_square_edges τ
  have hτ_00 : τ.app (op ⦋0⦌) (squareShapeVertex 0 0) = i₀ := by
    rw [← hsq_00]
    have h1 := congrArg ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₀.ι₀₁) ≫ ·) hτ_base
    dsimp only [p_span] at h1
    have h2 : (SSet.const (squareShapeVertex.{u} 0 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ τ =
        (SSet.const (squareShapeVertex.{u} 0 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ sq := by
      rw [← horn20_vertex_00]
      simpa only [Category.assoc] using h1
    simpa [SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h2
  have hτ_10 : τ.app (op ⦋0⦌) (squareShapeVertex 1 0) = x := by
    rw [← hsq_10]
    have h1 := congrArg (v₁ ≫ ·) hτ_base
    rw [hv₁_τ, hv₁_sq] at h1
    simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h1
  have hτ_01 : τ.app (op ⦋0⦌) (squareShapeVertex 0 1) = U.app (op ⦋0⦌) (f.app (op ⦋0⦌) i₀) := by
    rw [← hsq_01]
    have h1 := congrArg (v₂ ≫ ·) hτ_base
    rw [hv₂_τ, hv₂_sq] at h1
    simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h1
  let t := U.app (op ⦋0⦌) (f.app (op ⦋0⦌) i₀)
  have hv₁ : v₁ ≫ p_span = SSet.const x := hv₁_sq.trans (congrArg SSet.const hsq_10)
  have hv₂ : v₂ ≫ p_span = SSet.const t := hv₂_sq.trans (congrArg SSet.const hsq_01)
  let π := simplicialUndercategoryProjection p_span
  have hproj_sq (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
      (hσ : simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        horn20RightConeIsoSquare.hom ≫ σ = p_span) :
      π.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv p_span).symm
        ⟨horn20RightConeIsoSquare.hom ≫ σ, hσ⟩) = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    let w := (simplicialUndercategoryVertexEquiv p_span).symm ⟨horn20RightConeIsoSquare.hom ≫ σ, hσ⟩
    have h1 := simplicialUndercategoryProjection_homEquiv p_span (SSet.yonedaEquiv.symm w)
    have hval : (simplicialUndercategoryHomEquiv p_span Δ[0] (SSet.yonedaEquiv.symm w)).val =
        horn20RightConeIsoSquare.hom ≫ σ := by
      dsimp only [w]
      rw [simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
    rw [hval, ← Category.assoc, horn20_vertex_11, SSet.const_comp] at h1
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h2
  have hπ_c : π.app (op ⦋0⦌) c = U.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) :=
    (hproj_sq sq rfl).trans hsq_11
  let y := π.app (op ⦋0⦌) l
  have hπ_l : τ.app (op ⦋0⦌) (squareShapeVertex 1 1) = y := (hproj_sq τ hτ_base).symm
  let F_obj : (HomotopyCategory C) :=
    (mapHomotopyCategory (pointedObjectsTarget C)).obj (HomotopyCategory.mk (f.app (op ⦋0⦌) x))
  have hπ_c_obj : HomotopyCategory.mk (π.app (op ⦋0⦌) c) = F_obj := by
    dsimp only [F_obj]; rw [SSet.mapHomotopyCategory_obj_mk, hπ_c]
  let φ_C : HomotopyCategory.mk y ⟶ F_obj :=
    homMk (e_cmp.map π) ≫ eqToHom hπ_c_obj
  -- Pointed object `y_*` for `τ` and comparison morphism `φ_* : mk y_* ⟶ mk (f x)` over `φ_C`.
  let toPt : simplicialUndercategory p_span ⟶ (pointedObjects C : SSet.{u}) :=
    ch₂ ≫ (eqToIso (congrArg simplicialUndercategory hv₂)).hom ≫ finalUndercategoryToPointed ht_fin
  have htoPt_tgt : toPt ≫ U = π := by
    have hproj : ∀ {r : (Δ[0] : SSet.{u}) ⟶ C} (hr : r = SSet.const t),
        (eqToIso (congrArg simplicialUndercategory hr)).hom ≫
          finalUndercategoryToPointed ht_fin ≫ pointedObjectsTarget C =
        simplicialUndercategoryProjection r := by
      rintro _ rfl
      rw [eqToIso_refl, Iso.refl_hom, Category.id_comp, finalUndercategoryToPointed_target ht_fin]
    calc
      toPt ≫ U = ch₂ ≫ (eqToIso (congrArg simplicialUndercategory hv₂)).hom ≫
          finalUndercategoryToPointed ht_fin ≫ pointedObjectsTarget C := by
        dsimp only [toPt, U]
        exact (Category.assoc ch₂ _ _).trans (congrArg (ch₂ ≫ ·) (Category.assoc _ _ _))
      _ = ch₂ ≫ simplicialUndercategoryProjection (v₂ ≫ p_span) := by rw [hproj hv₂]
      _ = π := by dsimp only [ch₂, π]; rw [simplicialUndercategoryChange_projection, Category.comp_id]
  let y_pt : (pointedObjects C : SSet.{u}) _⦋0⦌ := toPt.app (op ⦋0⦌) l
  let q_pt : (pointedObjects C : SSet.{u}) _⦋0⦌ := toPt.app (op ⦋0⦌) c
  have hy_pt_tgt : U.app (op ⦋0⦌) y_pt = y := by
    change (toPt ≫ U).app (op ⦋0⦌) l = _; rw [htoPt_tgt]
  have htoPt_val : ∀ (w : (simplicialUndercategory p_span) _⦋0⦌),
      (toPt.app (op ⦋0⦌) w).1 =
        (ch₂ ≫ undercategoryToFixedSource hv₂ ≫ fixedSourceArrowsInclusion t).app (op ⦋0⦌) w := by
    intro w
    change (toPt ≫ (pointedObjects C).ι).app (op ⦋0⦌) w = _
    have hsub : ∀ {r : (Δ[0] : SSet.{u}) ⟶ C} (hr : r = SSet.const t),
        (eqToIso (congrArg simplicialUndercategory hr)).hom ≫
          finalUndercategoryToPointed ht_fin ≫ (pointedObjects C).ι =
        undercategoryToFixedSource hr ≫ fixedSourceArrowsInclusion t := by
      rintro _ rfl
      rw [eqToIso_refl, Iso.refl_hom, Category.id_comp, finalUndercategoryToPointed_ι]
    have hmap : toPt ≫ (pointedObjects C).ι =
        ch₂ ≫ undercategoryToFixedSource hv₂ ≫ fixedSourceArrowsInclusion t := by
      calc
        toPt ≫ (pointedObjects C).ι = ch₂ ≫ (eqToIso (congrArg simplicialUndercategory hv₂)).hom ≫
            finalUndercategoryToPointed ht_fin ≫ (pointedObjects C).ι := by
          dsimp only [toPt]
          exact (Category.assoc ch₂ _ _).trans (congrArg (ch₂ ≫ ·) (Category.assoc _ _ _))
        _ = ch₂ ≫ undercategoryToFixedSource hv₂ ≫ fixedSourceArrowsInclusion t := by rw [hsub hv₂]
    rw [hmap]
  have hq_pt_val : q_pt.1 = functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C
      (SSet.yonedaEquiv.symm (a.map f).edge ≫ U) := by
    have h1 : (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm q_pt.1 = SSet.ι₁ ≫ sq := by
      rw [htoPt_val c]
      have hsub_eq : ∀ {x' : C _⦋0⦌} (hx' : x' = t) (hr' : v₂ ≫ p_span = SSet.const x'),
          undercategoryToFixedSource hv₂ ≫ fixedSourceArrowsInclusion t =
          undercategoryToFixedSource hr' ≫ fixedSourceArrowsInclusion x' := by
        rintro _ rfl _; rfl
      rw [hsub_eq hsq_01 hv₂_sq]
      exact hsq_e2
    rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C) q_pt.1, h1, hsq_bot]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  obtain ⟨q', hq'_tgt, i_q', hq'_val, hi_q'_tgt⟩ :=
    exists_pointed_iso_of_zero_edge hfi₀_zero (a.map f)
  have hq_eq : q_pt = q' := Subtype.ext (hq_pt_val.trans hq'_val.symm)
  let φ_pt : HomotopyCategory.mk y_pt ⟶ HomotopyCategory.mk (f.app (op ⦋0⦌) x) :=
    homMk (e_cmp.map toPt) ≫ eqToHom (congrArg HomotopyCategory.mk hq_eq) ≫ i_q'.hom
  have hφ_pt_tgt : (mapHomotopyCategory (pointedObjectsTarget C)).map φ_pt =
      eqToHom (by rw [SSet.mapHomotopyCategory_obj_mk, hy_pt_tgt]) ≫ φ_C := by
    dsimp only [φ_pt, φ_C]
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hi_q'_tgt,
      SSet.mapHomotopyCategory_map_homMk]
    have hm : ((e_cmp.map toPt).map (pointedObjectsTarget C)).edge = (e_cmp.map π).edge := by
      change (toPt ≫ U).app (op ⦋1⦌) e_cmp.edge = π.app (op ⦋1⦌) e_cmp.edge
      rw [htoPt_tgt]
    have hcomp_eq (h : HomotopyCategory.mk (U.app (op ⦋0⦌) y_pt) ⟶
          HomotopyCategory.mk (U.app (op ⦋0⦌) q_pt))
        {e1 : HomotopyCategory.mk (U.app (op ⦋0⦌) y_pt) = HomotopyCategory.mk y}
        {e2 : HomotopyCategory.mk (π.app (op ⦋0⦌) c) = HomotopyCategory.mk (U.app (op ⦋0⦌) q_pt)}
        {e3 : HomotopyCategory.mk (U.app (op ⦋0⦌) q_pt) =
          HomotopyCategory.mk (U.app (op ⦋0⦌) q')}
        {e4 : HomotopyCategory.mk (U.app (op ⦋0⦌) q') = F_obj}
        (hh : h = eqToHom e1 ≫ homMk (e_cmp.map π) ≫ eqToHom e2) :
        h ≫ eqToHom e3 ≫ eqToHom e4 =
        eqToHom e1 ≫ homMk (e_cmp.map π) ≫ eqToHom hπ_c_obj := by
      rw [hh, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans]
    rw [eqToHom_map]
    exact hcomp_eq (homMk ((e_cmp.map toPt).map (pointedObjectsTarget C)))
      (homMk_eq_of_edge_eq ((e_cmp.map toPt).map (pointedObjectsTarget C)) (e_cmp.map π) hm)
  -- Extract triangles from `undercategory_edge_comm` for `ch₁` and `ch₂`.
  let l_x_edge := Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ τ))
  let l_t_edge := Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ τ))
  have hl_x_src : C.δ 1 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ τ)) = x := by
    rw [← hτ_10, ← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
      ← Category.assoc]
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) = SSet.const (squareShapeVertex.{u} 1 0) := by
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    rw [h0, SSet.const_comp, SSet.yonedaEquiv_const]
  have hl_x_tgt : C.δ 0 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ τ)) = y := by
    rw [← hπ_l, ← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc]
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) = SSet.const (squareShapeVertex.{u} 1 1) := by
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    rw [h0, SSet.const_comp, SSet.yonedaEquiv_const]
  have hl_t_src : C.δ 1 (SSet.yonedaEquiv (SSet.ι₁ ≫ τ)) = t := by
    dsimp only [t]
    rw [← hτ_01, ← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← Category.assoc]
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ SSet.ι₁ =
        SSet.const (squareShapeVertex.{u} 0 1) := by
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    rw [h0, SSet.const_comp, SSet.yonedaEquiv_const]
  have hl_t_tgt : C.δ 0 (SSet.yonedaEquiv (SSet.ι₁ ≫ τ)) = y := by
    rw [← hπ_l, ← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc]
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ _) ≫ SSet.ι₁ =
        SSet.const (squareShapeVertex.{u} 1 1) := by
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    rw [h0, SSet.const_comp, SSet.yonedaEquiv_const]
  let l_x : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y :=
    eqToHom (congrArg HomotopyCategory.mk hl_x_src.symm) ≫ homMk l_x_edge ≫
      eqToHom (congrArg HomotopyCategory.mk hl_x_tgt)
  let l_t : HomotopyCategory.mk t ⟶ HomotopyCategory.mk y :=
    eqToHom (congrArg HomotopyCategory.mk hl_t_src.symm) ≫ homMk l_t_edge ≫
      eqToHom (congrArg HomotopyCategory.mk hl_t_tgt)
  -- Helper to transport `undercategoryToFixedSource_square_edges τ` across `hτ_base : p_τ = p_span`.
  have hτ_ch (v : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u})) (a_v : C _⦋0⦌)
      (hv : v ≫ p_span = SSet.const a_v)
      {a_v' : C _⦋0⦌} (ha_eq : a_v' = a_v)
      (hv' : v ≫ (simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        horn20RightConeIsoSquare.hom ≫ τ) = SSet.const a_v') :
      ((simplicialUndercategoryChange (r := v ≫ p_span) p_span v (𝟙 C) (by rw [Category.comp_id]) ≫
          undercategoryToFixedSource hv ≫ fixedSourceArrowsInclusion a_v).app (op ⦋0⦌) l) =
      ((simplicialUndercategoryChange (r := v ≫ (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ τ))
          (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ τ) v (𝟙 C) (by rw [Category.comp_id]) ≫
          undercategoryToFixedSource hv' ≫ fixedSourceArrowsInclusion a_v').app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv _).symm ⟨horn20RightConeIsoSquare.hom ≫ τ, rfl⟩)) := by
    have hgen : ∀ (p₁ p₂ : (Λ[2, 0] : SSet.{u}) ⟶ C) (hp : p₁ = p₂)
        (a₁ a₂ : C _⦋0⦌) (ha : a₁ = a₂)
        (hv₁' : v ≫ p₁ = SSet.const a₁) (hv₂' : v ≫ p₂ = SSet.const a₂)
        (f₁ : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C)
        (hf₁ : simplicialJoinInl _ _ ≫ f₁ = p₁) (hf₂ : simplicialJoinInl _ _ ≫ f₁ = p₂),
        ((simplicialUndercategoryChange (r := v ≫ p₂) p₂ v (𝟙 C) (by rw [Category.comp_id]) ≫
            undercategoryToFixedSource hv₂' ≫ fixedSourceArrowsInclusion a₂).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv p₂).symm ⟨f₁, hf₂⟩)) =
        ((simplicialUndercategoryChange (r := v ≫ p₁) p₁ v (𝟙 C) (by rw [Category.comp_id]) ≫
            undercategoryToFixedSource hv₁' ≫ fixedSourceArrowsInclusion a₁).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv p₁).symm ⟨f₁, hf₁⟩)) := by
      rintro _ _ rfl _ _ rfl _ _ _ _ _; rfl
    exact hgen _ p_span hτ_base a_v' a_v ha_eq hv' hv (horn20RightConeIsoSquare.hom ≫ τ) rfl hτ_base
  -- Commutativity `l_x ≫ φ_C = homMk (η.component x)`.
  let η_x : HomotopyCategory.mk x ⟶ F_obj :=
    homMk (η.component x) ≫ eqToHom (SSet.mapHomotopyCategory_obj_mk (pointedObjectsTarget C) (f.app (op ⦋0⦌) x)).symm
  let af_U : HomotopyCategory.mk t ⟶ F_obj :=
    homMk ((a.map f).map (pointedObjectsTarget C)) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk (pointedObjectsTarget C) (f.app (op ⦋0⦌) x)).symm
  have htri_x : l_x ≫ φ_C = η_x := by
    have hsub_eq : ∀ {x' : C _⦋0⦌} (hx' : x' = x) (hr' : v₁ ≫ p_span = SSet.const x'),
        undercategoryToFixedSource hv₁ ≫ fixedSourceArrowsInclusion x =
        undercategoryToFixedSource hr' ≫ fixedSourceArrowsInclusion x' := by
      rintro _ rfl _; rfl
    have hbase := undercategory_change_triangle hv₁ e_cmp hπ_c l_x_edge hl_x_src hl_x_tgt (η.component x)
      (by rw [hτ_ch v₁ x hv₁ hτ_10 hv₁_τ, hτ_e1]; exact (Equiv.symm_apply_apply _ _).symm)
      (by rw [hsub_eq hsq_10 hv₁_sq]; exact hsq_e1.trans hsq_right)
    have h := congrArg (· ≫ eqToHom (SSet.mapHomotopyCategory_obj_mk (pointedObjectsTarget C) (f.app (op ⦋0⦌) x)).symm) hbase
    dsimp only [l_x, φ_C, η_x]
    simpa only [Category.assoc, eqToHom_trans] using h
  -- Commutativity `l_t ≫ φ_C = af_U`.
  have htri_t : l_t ≫ φ_C = af_U := by
    have hsub_eq : ∀ {x' : C _⦋0⦌} (hx' : x' = t) (hr' : v₂ ≫ p_span = SSet.const x'),
        undercategoryToFixedSource hv₂ ≫ fixedSourceArrowsInclusion t =
        undercategoryToFixedSource hr' ≫ fixedSourceArrowsInclusion x' := by
      rintro _ rfl _; rfl
    have hbase := undercategory_change_triangle hv₂ e_cmp hπ_c l_t_edge hl_t_src hl_t_tgt
      ((a.map f).map (pointedObjectsTarget C))
      (by rw [hτ_ch v₂ t hv₂ hτ_01 hv₂_τ, hτ_e2]; exact (Equiv.symm_apply_apply _ _).symm)
      (by
        rw [hsub_eq hsq_01 hv₂_sq]
        refine hsq_e2.trans (hsq_bot.trans ?_)
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl)
    have h := congrArg (· ≫ eqToHom (SSet.mapHomotopyCategory_obj_mk (pointedObjectsTarget C) (f.app (op ⦋0⦌) x)).symm) hbase
    dsimp only [l_t, φ_C, af_U]
    simpa only [Category.assoc, eqToHom_trans] using h
  -- Now construct the inverse `ψ_C : F_obj ⟶ mk y` via the unit universal property.
  have hy_obj : (mapHomotopyCategory (pointedObjectsTarget C)).obj (HomotopyCategory.mk y_pt) =
      HomotopyCategory.mk y := by
    rw [SSet.mapHomotopyCategory_obj_mk, hy_pt_tgt]
  obtain ⟨g, hg⟩ := (η.bijective_component_comp hη x y_pt).2 (l_x ≫ eqToHom hy_obj.symm)
  have hg_raw : η_x ≫ (mapHomotopyCategory (pointedObjectsTarget C)).map g =
      l_x ≫ eqToHom hy_obj.symm := by
    dsimp only [η_x]; exact hg
  let ψ_C : F_obj ⟶ HomotopyCategory.mk y :=
    (mapHomotopyCategory (pointedObjectsTarget C)).map g ≫ eqToHom hy_obj
  have hg' : η_x ≫ ψ_C = l_x := by
    dsimp only [ψ_C]
    rw [← Category.assoc, hg_raw, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hg_comp : g ≫ φ_pt = 𝟙 (HomotopyCategory.mk (f.app (op ⦋0⦌) x)) := by
    refine (η.bijective_component_comp hη x (f.app (op ⦋0⦌) x)).1 ?_
    change η_x ≫ (mapHomotopyCategory (pointedObjectsTarget C)).map (g ≫ φ_pt) =
      η_x ≫ (mapHomotopyCategory (pointedObjectsTarget C)).map (𝟙 _)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.comp_id,
      ← Category.assoc, hg_raw, Category.assoc, hφ_pt_tgt]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, htri_x]
  have hψφ : ψ_C ≫ φ_C = 𝟙 F_obj := by
    have h := congrArg (mapHomotopyCategory (pointedObjectsTarget C)).map hg_comp
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hφ_pt_tgt] at h
    dsimp only [ψ_C]
    simpa only [Category.assoc] using h
  have hφψ : φ_C ≫ ψ_C = 𝟙 _ := by
    have hτ_00_init : IsInitial C (τ.app (op ⦋0⦌) (squareShapeVertex 0 0)) := hτ_00.symm ▸ hi₀
    have hcomp_t : l_t ≫ φ_C ≫ ψ_C = l_t := by
      rw [← Category.assoc, htri_t]
      have hy_pt_src : (arrowEndpoint C 0).app (op ⦋0⦌) y_pt.1 = t := by
        have hsrc0 : ∀ {r : (Δ[0] : SSet.{u}) ⟶ C} (hr : r = SSet.const t),
            (eqToIso (congrArg simplicialUndercategory hr)).hom ≫
              finalUndercategoryToPointed ht_fin ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0 =
            SSet.const t := by
          rintro _ rfl
          rw [eqToIso_refl, Iso.refl_hom, Category.id_comp, finalUndercategoryToPointed_source ht_fin]
        have hmap : toPt ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0 = SSet.const t := by
          calc
            toPt ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0 =
                ch₂ ≫ (eqToIso (congrArg simplicialUndercategory hv₂)).hom ≫
                  finalUndercategoryToPointed ht_fin ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0 := by
              dsimp only [toPt]
              exact (Category.assoc ch₂ _ _).trans (congrArg (ch₂ ≫ ·) (Category.assoc _ _ _))
            _ = ch₂ ≫ SSet.const t := by rw [hsrc0 hv₂]
            _ = SSet.const t := SSet.comp_const _ _
        have h1 : (SSet.const l : (Δ[0] : SSet.{u}) ⟶ _) ≫
            toPt ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0 = SSet.const t := by
          rw [hmap, SSet.comp_const]
        have h2 := congrArg SSet.yonedaEquiv h1
        rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
        exact h2
      have hmap_u := map_pointedObjectsTarget_of_isFinal_eq_source ht_fin hy_pt_src
        (homMk (a.map f) ≫ g)
      rw [CategoryTheory.Functor.map_comp] at hmap_u
      have hmap_af : (mapHomotopyCategory (pointedObjectsTarget C)).map (homMk (a.map f)) =
          eqToHom (SSet.mapHomotopyCategory_obj_mk (pointedObjectsTarget C) (f.app (op ⦋0⦌) i₀)) ≫
            af_U := by
        dsimp only [af_U]
        rw [SSet.mapHomotopyCategory_map_homMk]
        rfl
      rw [hmap_af] at hmap_u
      have hy_pt_edge : (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm y_pt.1 = SSet.ι₁ ≫ τ := by
        rw [htoPt_val l, hτ_ch v₂ t hv₂ hτ_01 hv₂_τ]
        exact hτ_e2
      have hmap_u' := congrArg (fun k =>
        eqToHom (SSet.mapHomotopyCategory_obj_mk (pointedObjectsTarget C) (f.app (op ⦋0⦌) i₀)).symm ≫
          k ≫ eqToHom hy_obj) hmap_u
      have hed := homMk_eq_of_edge_eq
        (Edge.mk' (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm y_pt.1)))
        l_t_edge (congrArg SSet.yonedaEquiv hy_pt_edge)
      rw [hed] at hmap_u'
      dsimp only [ψ_C, l_t]
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.comp_id, Category.id_comp] using hmap_u'
    have hcomp_x : l_x ≫ φ_C ≫ ψ_C = l_x := by
      rw [← Category.assoc, htri_x]
      exact hg'
    have h00_eq : C.δ 1 (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ τ)) =
        C.δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ τ)) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc _ _ τ, ← Category.assoc _ _ τ]
      refine congrArg (fun k => SSet.yonedaEquiv (k ≫ τ)) ?_
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    have h10_eq : C.δ 1 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ τ)) =
        C.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ τ)) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc _ _ τ, ← Category.assoc _ _ τ]
      refine congrArg (fun k => SSet.yonedaEquiv (k ≫ τ)) ?_
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    have h01_eq : C.δ 1 (SSet.yonedaEquiv (SSet.ι₁ ≫ τ)) =
        C.δ 0 (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ τ)) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc _ _ τ, ← Category.assoc _ _ τ]
      refine congrArg (fun k => SSet.yonedaEquiv (k ≫ τ)) ?_
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    have hι₀_eq : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hι₁_eq : (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ _) =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hext := hom_ext_of_isPushoutSquare_initial hτ_push
      (xa := Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ τ)))
      (xb := (Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ τ))).ofEq h00_eq rfl)
      (ac := l_x_edge.ofEq h10_eq hl_x_tgt)
      (bc := l_t_edge.ofEq h01_eq hl_t_tgt)
      ⟨(Equiv.symm_apply_apply _ _).trans (congrArg (· ≫ τ) hι₀_eq),
        Equiv.symm_apply_apply _ _,
        Equiv.symm_apply_apply _ _,
        (Equiv.symm_apply_apply _ _).trans (congrArg (· ≫ τ) hι₁_eq)⟩
      (by
        have h0 : C.δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ τ)) = τ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
          rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← Category.assoc]
          have h00 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫
              SSet.ι₀ = SSet.const (squareShapeVertex.{u} 0 0) := by
            apply SSet.yonedaEquiv.injective
            refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
              fin_cases j <;> rfl
          rw [h00, SSet.const_comp, SSet.yonedaEquiv_const]
        exact h0.symm ▸ hτ_00_init)
      (u := φ_C ≫ ψ_C) (v := 𝟙 _)
      (by
        have haux {u₁ v₁ u₂ v₂ : C _⦋0⦌} (ed : Edge u₁ v₁) (hu : u₁ = u₂) (hv : v₁ = v₂) :
            homMk (ed.ofEq hu hv) = eqToHom (congrArg HomotopyCategory.mk hu.symm) ≫ homMk ed ≫
              eqToHom (congrArg HomotopyCategory.mk hv) := by
          subst hu hv; simp; rfl
        rw [haux l_x_edge h10_eq hl_x_tgt]
        have h := congrArg (eqToHom (congrArg HomotopyCategory.mk (h10_eq.symm.trans hl_x_src)) ≫ ·) hcomp_x
        simpa only [l_x, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.comp_id, Category.id_comp] using h)
      (by
        have haux {u₁ v₁ u₂ v₂ : C _⦋0⦌} (ed : Edge u₁ v₁) (hu : u₁ = u₂) (hv : v₁ = v₂) :
            homMk (ed.ofEq hu hv) = eqToHom (congrArg HomotopyCategory.mk hu.symm) ≫ homMk ed ≫
              eqToHom (congrArg HomotopyCategory.mk hv) := by
          subst hu hv; simp; rfl
        rw [haux l_t_edge h01_eq hl_t_tgt]
        have h := congrArg (eqToHom (congrArg HomotopyCategory.mk (h01_eq.symm.trans hl_t_src)) ≫ ·) hcomp_t
        simpa only [l_t, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.comp_id, Category.id_comp] using h)
    exact hext
  have hφ_iso : IsIso φ_C := ⟨⟨ψ_C, hφψ, hψφ⟩⟩
  have hhom : homMk (e_cmp.map π) = φ_C ≫ eqToHom hπ_c_obj.symm := by
    dsimp only [φ_C]; rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hhom]
  infer_instance

/-- For ANY edge `e : Δ[1] ⟶ C`, the naturality square `(e ▷ Δ[1]) ≫ η.h` is a pushout square
in `C`. -/
private theorem isPushoutSquare_unit_naturality_edge {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C) (ht : ∃ t, IsFinal C t)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (hf : IsQuasicategoryLeftAdjoint f (pointedObjectsTarget C))
    (η : AdjunctionUnitTransformation f (pointedObjectsTarget C)) (hη : η.IsUnit)
    (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPushoutSquare ((e ▷ (Δ[1] : SSet.{u})) ≫ η.h) := by
  obtain ⟨i₀, hi₀⟩ := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).1 hC).1
  let e_edge := Edge.mk' (SSet.yonedaEquiv e)
  obtain ⟨hI⟩ := ((SimplicialMap.isHInitial_iff_isInitial i₀).2 hi₀).isInitial_homotopyCategory
  obtain ⟨a₀', _⟩ := exists_edge_of_homotopyCategory_hom
    (hI.to (HomotopyCategory.mk (C.δ 1 (SSet.yonedaEquiv e))))
  let a₀ : Edge i₀ (C.δ 1 (SSet.yonedaEquiv e)) := a₀'
  have he_eq : SSet.yonedaEquiv.symm e_edge.edge = e := Equiv.symm_apply_apply _ _
  have hmatch : stdSimplex.δ (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm a₀.edge : (Δ[1] : SSet.{u}) ⟶ C) =
      stdSimplex.δ (1 : Fin 2) ≫ e := by
    rw [a₀.δ_zero_yonedaEquiv_symm, ← he_eq, e_edge.δ_one_yonedaEquiv_symm, he_eq]
  let hmap : (Λ[2, 1] : SSet.{u}) ⟶ C :=
    horn₂₁.isPushout.desc (SSet.yonedaEquiv.symm a₀.edge) e hmatch
  obtain ⟨τ₂, hτ₂⟩ := SSet.Quasicategory.hornFilling (i := (1 : Fin 3)) (by decide) (by decide) hmap
  have hτ₂_2 : stdSimplex.δ (2 : Fin 3) ≫ τ₂ = SSet.yonedaEquiv.symm a₀.edge := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hτ₂, horn₂₁.isPushout.inl_desc]
  have hτ₂_0 : stdSimplex.δ (0 : Fin 3) ≫ τ₂ = e := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hτ₂, horn₂₁.isPushout.inr_desc]
  let a₁_edge : Edge i₀ (C.δ 0 (SSet.yonedaEquiv e)) :=
    Edge.mk (C.δ 1 (SSet.yonedaEquiv τ₂)) (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← Category.assoc, h0, Category.assoc, hτ₂_2,
        a₀.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
      (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← Category.assoc, h0, Category.assoc, hτ₂_0,
        ← he_eq, e_edge.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply, he_eq])
  let P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C := (τ₂ ▷ (Δ[1] : SSet.{u})) ≫ η.h
  have hPL : leftSquareInclusion ≫ P = (SSet.yonedaEquiv.symm a₀.edge ▷ (Δ[1] : SSet.{u})) ≫ η.h := by
    change (stdSimplex.δ (2 : Fin 3) ▷ Δ[1]) ≫ (τ₂ ▷ Δ[1]) ≫ η.h = _
    rw [← Category.assoc, ← comp_whiskerRight, hτ₂_2]
  have hPR : rightSquareInclusion ≫ P = (e ▷ (Δ[1] : SSet.{u})) ≫ η.h := by
    change (stdSimplex.δ (0 : Fin 3) ▷ Δ[1]) ≫ (τ₂ ▷ Δ[1]) ≫ η.h = _
    rw [← Category.assoc, ← comp_whiskerRight, hτ₂_0]
  have hPO : outerSquareInclusion ≫ P = (SSet.yonedaEquiv.symm a₁_edge.edge ▷ (Δ[1] : SSet.{u})) ≫ η.h := by
    change (stdSimplex.δ (1 : Fin 3) ▷ Δ[1]) ≫ (τ₂ ▷ Δ[1]) ≫ η.h = _
    rw [← Category.assoc, ← comp_whiskerRight]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ τ₂ = SSet.yonedaEquiv.symm a₁_edge.edge := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
      rfl
    rw [h1]
  have hL : IsPushoutSquare (leftSquareInclusion ≫ P) := by
    rw [hPL]; exact isPushoutSquare_unit_naturality_initial hC ht hf η hη hi₀ a₀
  have hO : IsPushoutSquare (outerSquareInclusion ≫ P) := by
    rw [hPO]; exact isPushoutSquare_unit_naturality_initial hC ht hf η hη hi₀ a₁_edge
  rw [← hPR]
  exact (isPushoutSquare_right_iff_outer_of_left P hL).2 hO

/-! ### Counit cofiber sequences in `pointedObjects C` -/

/-- The right triangle identity at every vertex `p : pointedObjects C`. -/
private theorem right_triangle_component {C : SSet.{u}} [C.Quasicategory]
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (η : AdjunctionUnitTransformation f (pointedObjectsTarget C)) (hη : η.IsUnit)
    (ε : SSet.Homotopy (pointedObjectsTarget C ≫ f) (𝟙 (pointedObjects C : SSet.{u})))
    (hε : natTransHom ε = hη.counit) (p : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    let U := pointedObjectsTarget C
    homMk (η.component (U.app (op ⦋0⦌) p)) ≫
      homMk ((SliceClassification.homEdge ε p).map U) =
      𝟙 (HomotopyCategory.mk (U.app (op ⦋0⦌) p)) := by
  intro U
  let : (pointedObjects C : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory]; infer_instance
  let H_left : SSet.Homotopy U (U ≫ f ≫ U) :=
    mkHomotopy (U ▷ (Δ[1] : SSet.{u}) ≫ η.h)
      (by rw [← Category.assoc, ι₀_whiskerRight, Category.assoc, η.h₀, Category.comp_id])
      (by rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, η.h₁])
  let H_right : SSet.Homotopy (U ≫ f ≫ U) U :=
    mkHomotopy (ε.h ≫ U)
      (by rw [← Category.assoc, ε.h₀, Category.assoc])
      (by rw [← Category.assoc, ε.h₁, Category.id_comp])
  obtain ⟨H_id, hH_id⟩ := exists_natTransHom_eq (𝟙 (functorHomotopyObj U))
  have h1 : natTransWhiskerLeft U (Category.comp_id U) (Category.assoc U f U).symm (natTransHom η) =
      natTransHom H_left :=
    natTransWhiskerLeft_natTransHom U (Category.comp_id U) (Category.assoc U f U).symm η H_left rfl
  have h2 : natTransWhiskerRight U rfl (Category.id_comp U) hη.counit =
      natTransHom H_right := by
    rw [← hε]
    exact natTransWhiskerRight_natTransHom U rfl (Category.id_comp U) ε H_right rfl
  have htri : natTransHom H_left ≫ natTransHom H_right = natTransHom H_id := by
    rw [← h1, ← h2, hη.right_triangle, hH_id]
  have hcomp := homMk_homEdge_comp_of_natTransHom_comp htri p
  have hL : SliceClassification.homEdge H_left p = η.component (U.app (op ⦋0⦌) p) := by
    apply Edge.ext
    have hL' := simplicialHomotopy_component_yoneda H_left p
    have hη' := η.component_yoneda (U.app (op ⦋0⦌) p)
    have hEdge_eq : (SliceClassification.homEdge H_left p).edge =
        (Edge.ofSimplicialObjectHomotopy H_left.toSimplicialObjectHomotopy p).edge := rfl
    rw [hEdge_eq]
    apply SSet.yonedaEquiv.symm.injective
    rw [hL']
    change intervalEdge p ≫ U ▷ (Δ[1] : SSet.{u}) ≫ η.h = _
    have hU : intervalEdge p ≫ U ▷ (Δ[1] : SSet.{u}) = intervalEdge (U.app (op ⦋0⦌) p) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [intervalEdge, SSet.const_comp]
    rw [← Category.assoc, hU]
    exact hη'.symm
  have hR : SliceClassification.homEdge H_right p = (SliceClassification.homEdge ε p).map U := by
    apply Edge.ext
    have hR' := simplicialHomotopy_component_yoneda H_right p
    have hε' := simplicialHomotopy_component_yoneda ε p
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy H_right.toSimplicialObjectHomotopy p).edge = _
    rw [hR']
    change intervalEdge p ≫ ε.h ≫ U = SSet.yonedaEquiv.symm (U.app (op ⦋1⦌) (SliceClassification.homEdge ε p).edge)
    rw [← Category.assoc, ← hε']
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hId_eq : homMk (SliceClassification.homEdge H_id p) =
      𝟙 (HomotopyCategory.mk (U.app (op ⦋0⦌) p)) := by
    let H_refl : SSet.Homotopy U U :=
      mkHomotopy (fst (pointedObjects C : SSet.{u}) (Δ[1] : SSet.{u}) ≫ U)
        (by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp])
        (by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp])
    have hmul : natTransHom H_id ≫ natTransHom H_refl = natTransHom H_refl := by
      rw [hH_id, Category.id_comp]
    have hcomp_refl := homMk_homEdge_comp_of_natTransHom_comp hmul p
    have hrefl_edge : SliceClassification.homEdge H_refl p = Edge.id (U.app (op ⦋0⦌) p) := by
      apply Edge.ext
      have hr' := simplicialHomotopy_component_yoneda H_refl p
      apply SSet.yonedaEquiv.symm.injective
      change SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy H_refl.toSimplicialObjectHomotopy p).edge = _
      rw [hr']
      change intervalEdge p ≫ fst _ _ ≫ U = SSet.yonedaEquiv.symm (C.σ 0 (U.app (op ⦋0⦌) p))
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have h0 : U.app (op ⦋0⦌) p = SSet.yonedaEquiv (SSet.const (U.app (op ⦋0⦌) p) : (Δ[0] : SSet.{u}) ⟶ C) :=
        (SSet.yonedaEquiv_const _).symm
      conv_rhs => rw [h0]
      rw [← SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.comp_const]
    rw [hrefl_edge, HomotopyCategory.homMk_id, Category.comp_id] at hcomp_refl
    exact hcomp_refl
  rw [hL, hR, hId_eq] at hcomp
  exact hcomp

/-- For any edge `e : Δ[1] ⟶ pointedObjects C`, the counit naturality square `(e ▷ Δ[1]) ≫ ε.h`
is a pushout square in `pointedObjects C`. -/
private theorem isPushoutSquare_counit_naturality_edge {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C) (ht : ∃ t, IsFinal C t)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (hf : IsQuasicategoryLeftAdjoint f (pointedObjectsTarget C))
    (η : AdjunctionUnitTransformation f (pointedObjectsTarget C)) (hη : η.IsUnit)
    (ε : SSet.Homotopy (pointedObjectsTarget C ≫ f) (𝟙 (pointedObjects C : SSet.{u})))
    (hε : natTransHom ε = hη.counit)
    (e : (Δ[1] : SSet.{u}) ⟶ (pointedObjects C : SSet.{u})) :
    IsPushoutSquare ((e ▷ (Δ[1] : SSet.{u})) ≫ ε.h) := by
  let U := pointedObjectsTarget C
  let : (pointedObjects C : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory]; infer_instance
  rw [isPushoutSquare_iff_pointedObjectsTarget ht]
  let T : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := ((e ≫ U) ▷ (Δ[1] : SSet.{u})) ≫ η.h
  let B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := ((e ▷ (Δ[1] : SSet.{u})) ≫ ε.h) ≫ U
  have hTB : SSet.ι₁ ≫ T = SSet.ι₀ ≫ B := by
    have hT1 : SSet.ι₁ ≫ T = e ≫ U ≫ f ≫ U := by
      dsimp only [T]
      rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, η.h₁, Category.assoc]
    have hB0 : SSet.ι₀ ≫ B = e ≫ U ≫ f ≫ U := by
      dsimp only [B]
      rw [← Category.assoc, ← Category.assoc, ι₀_whiskerRight, Category.assoc, Category.assoc,
        ← Category.assoc SSet.ι₀ ε.h U, ε.h₀, Category.assoc]
    exact hT1.trans hB0.symm
  have hT : IsPushoutSquare T := isPushoutSquare_unit_naturality_edge hC ht hf η hη (e ≫ U)
  obtain ⟨O, Q, hQ2, hQ0, hQ1, hOiff⟩ := exists_vertical_pushout_paste hTB hT
  rw [← hOiff]
  have hcomp : ∀ i : Fin 2, IsEquivalenceEdge (leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ O) := by
    intro i
    let p : (pointedObjects C : SSet.{u}) _⦋0⦌ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)
    let σ₂ : (Δ[2] : SSet.{u}) ⟶ C := Q ≫ arrowEndpoint C i
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm (η.component (U.app (op ⦋0⦌) p)).edge := by
      dsimp only [σ₂]
      rw [← Category.assoc, hQ2, curry_arrowEndpoint]
      have h1 : leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ T = intervalEdge (U.app (op ⦋0⦌) p) ≫ η.h := by
        dsimp only [T]
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp only [leftCylinderEndpoint, intervalEdge, Category.assoc,
            CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc,
            SSet.const_comp]
          rfl
        · simp [leftCylinderEndpoint, intervalEdge]
      rw [h1]
      exact (η.component_yoneda (U.app (op ⦋0⦌) p)).symm
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm ((SliceClassification.homEdge ε p).map U).edge := by
      dsimp only [σ₂]
      rw [← Category.assoc, hQ0, curry_arrowEndpoint]
      have h1 : leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ B = (intervalEdge p ≫ ε.h) ≫ U := by
        dsimp only [B]
        rw [← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ U) (congrArg (· ≫ ε.h) ?_)
        apply CartesianMonoidalCategory.hom_ext
        · simp only [leftCylinderEndpoint, intervalEdge, Category.assoc,
            CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc,
            SSet.const_comp]
          rfl
        · simp [leftCylinderEndpoint, intervalEdge]
      rw [h1]
      have hε' := simplicialHomotopy_component_yoneda ε p
      rw [← hε']
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ₂ = leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ O := by
      dsimp only [σ₂]
      rw [← Category.assoc, hQ1, curry_arrowEndpoint]
    let eO : Edge (U.app (op ⦋0⦌) p) (U.app (op ⦋0⦌) p) :=
      Edge.mk (SSet.yonedaEquiv (leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ O))
        (by
          rw [← h1, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
          have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
              stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
          rw [← Category.assoc, hδ, Category.assoc, h2,
            (η.component _).δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
        (by
          rw [← h1, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
          have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
          rw [← Category.assoc, hδ, Category.assoc, h0,
            ((SliceClassification.homEdge ε p).map U).δ_zero_yonedaEquiv_symm,
            Equiv.apply_symm_apply]; rfl)
    have hcs : Edge.CompStruct (η.component (U.app (op ⦋0⦌) p))
        ((SliceClassification.homEdge ε p).map U) eO :=
      compStructOfFaces σ₂ h2 h0 (h1.trans (Equiv.symm_apply_apply _ _).symm)
    have heq : homMk eO = 𝟙 (HomotopyCategory.mk (U.app (op ⦋0⦌) p)) := by
      rw [← HomotopyCategory.homMk_comp_homMk hcs]
      exact right_triangle_component η hη ε hε p
    exact isIso_homMk_of_edge_eq eO (Edge.mk' _) rfl (heq.symm ▸ inferInstance)
  exact isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint O (hcomp 0) (hcomp 1)

/-! ### Direction 1: `φ ≫ θ ≃ 𝟙 E` via the counit cofiber sequence family -/

private theorem inf_fullSubcategory_eq_fullSubcategory {X : SSet.{u}}
    (P Q : ObjectProperty X.HomotopyCategory) :
    fullSubcategory X P ⊓ fullSubcategory X Q = fullSubcategory X (fun x => P x ∧ Q x) := by
  ext ⟨n⟩ σ
  constructor
  · rintro ⟨hP, hQ⟩ v
    exact ⟨hP v, hQ v⟩
  · intro hPQ
    exact ⟨fun v => (hPQ v).1, fun v => (hPQ v).2⟩

/-- The family of counit naturality squares on `pointedObjects C` determined by a section
`j : pointedObjects C ⟶ Fun(Δ¹, pointedObjects C)` of target evaluation. -/
private noncomputable def counitSquareFamily {C : SSet.{u}}
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (ε : SSet.Homotopy (pointedObjectsTarget C ≫ f) (𝟙 (pointedObjects C : SSet.{u})))
    (j : (pointedObjects C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (pointedObjects C : SSet.{u})) :
    (pointedObjects C : SSet.{u}) ⟶
      (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj (pointedObjects C : SSet.{u}) :=
  curry (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ uncurry j) (fst _ _ ≫ snd _ _) ≫ ε.h)

private theorem counitSquareFamily_top {C : SSet.{u}}
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (ε : SSet.Homotopy (pointedObjectsTarget C ≫ f) (𝟙 (pointedObjects C : SSet.{u})))
    (j : (pointedObjects C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (pointedObjects C : SSet.{u})) :
    counitSquareFamily ε j ≫ (pre SSet.ι₀).app (pointedObjects C : SSet.{u}) =
      j ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjectsTarget C ≫ f) := by
  apply uncurry_injective
  rw [counitSquareFamily, uncurry_pre_app, uncurry_curry, uncurry_natural_right, ← Category.assoc]
  have h1 : (SSet.ι₀ ▷ (pointedObjects C : SSet.{u})) ≫
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ uncurry j) (fst _ _ ≫ snd _ _) =
      uncurry j ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
      have hid : (SSet.ι₀ ▷ (pointedObjects C : SSet.{u})) ≫
          lift (fst ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (pointedObjects C : SSet.{u}) ≫ fst (Δ[1] : SSet.{u}) Δ[1])
            (snd ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (pointedObjects C : SSet.{u})) =
          𝟙 ((Δ[1] : SSet.{u}) ⊗ (pointedObjects C : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc, hid, Category.id_comp, Category.assoc, SSet.ι₀_fst, Category.comp_id]
    · simp [SSet.comp_const]
  rw [h1, Category.assoc, ε.h₀]

private theorem counitSquareFamily_11 {C : SSet.{u}}
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (ε : SSet.Homotopy (pointedObjectsTarget C ≫ f) (𝟙 (pointedObjects C : SSet.{u})))
    (j : (pointedObjects C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (pointedObjects C : SSet.{u}))
    (hj₁ : j ≫ arrowEndpoint (pointedObjects C : SSet.{u}) 1 = 𝟙 (pointedObjects C : SSet.{u})) :
    counitSquareFamily ε j ≫ evalAtVertex (squareShapeVertex 1 1) (pointedObjects C : SSet.{u}) =
      𝟙 (pointedObjects C : SSet.{u}) := by
  rw [counitSquareFamily, comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  have h1 : lift (SSet.const (squareShapeVertex.{u} 1 1)) (𝟙 (pointedObjects C : SSet.{u})) ≫
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ uncurry j) (fst _ _ ≫ snd _ _) =
      (leftCylinderEndpoint 1 (pointedObjects C : SSet.{u}) ≫ uncurry j) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
        Category.assoc _ SSet.ι₁, SSet.ι₁_fst, Category.comp_id]
      refine congrArg (· ≫ uncurry j) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint]
        congr 1
      · simp [leftCylinderEndpoint]
    · simp [SSet.comp_const]; rfl
  rw [h1, Category.assoc, ε.h₁, Category.comp_id, ← curry_arrowEndpoint, curry_uncurry, hj₁]

private theorem counitSquareFamily_app_symm {C : SSet.{u}}
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (ε : SSet.Homotopy (pointedObjectsTarget C ≫ f) (𝟙 (pointedObjects C : SSet.{u})))
    (j : (pointedObjects C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (pointedObjects C : SSet.{u}))
    (p : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    (functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (pointedObjects C : SSet.{u})).symm
      ((counitSquareFamily ε j).app (op ⦋0⦌) p) =
      (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u})).symm
        (j.app (op ⦋0⦌) p)) ▷ (Δ[1] : SSet.{u})) ≫ ε.h := by
  let ep := (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u})).symm
    (j.app (op ⦋0⦌) p)
  apply (functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (pointedObjects C : SSet.{u})).injective
  rw [Equiv.apply_symm_apply]
  have hp : SSet.yonedaEquiv.symm ((counitSquareFamily ε j).app (op ⦋0⦌) p) =
      (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫ counitSquareFamily ε j := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.const_comp, SSet.yonedaEquiv_const]
  have hjp : SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) p) =
      (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫ j := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.const_comp, SSet.yonedaEquiv_const]
  have hep : fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ ep =
      uncurry ((SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫ j) := by
    rw [← hjp]
    apply curry_injective
    rw [curry_uncurry]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change functionSpaceVertexEquiv _ _ ep = j.app (op ⦋0⦌) p
    exact Equiv.apply_symm_apply _ _
  apply SSet.yonedaEquiv.symm.injective
  rw [hp]
  apply uncurry_injective
  rw [counitSquareFamily, uncurry_natural_left, uncurry_curry]
  have hrhs_eq : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv
      ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (pointedObjects C : SSet.{u}) ((ep ▷ (Δ[1] : SSet.{u})) ≫ ε.h))) =
      fst ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (Δ[0] : SSet.{u}) ≫ (ep ▷ (Δ[1] : SSet.{u})) ≫ ε.h := by
    apply curry_injective
    rw [curry_uncurry]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hrhs_eq, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerRight_fst]
    have hl : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ◁ (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _) ≫
        lift (fst _ _ ≫ fst _ _) (snd _ _) =
        (fst ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (Δ[0] : SSet.{u}) ≫ fst (Δ[1] : SSet.{u}) Δ[1]) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const p) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hr : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const p) =
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
          ((Δ[1] : SSet.{u}) ◁ (SSet.const p : (Δ[0] : SSet.{u}) ⟶ _)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, hl, Category.assoc, hr, Category.assoc, Category.assoc,
      ← uncurry_natural_left, ← hep, ← Category.assoc (lift (𝟙 (Δ[1] : SSet.{u})) _),
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  · simp

private theorem direction1_areHomotopic {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C) (ht : ∃ t, IsFinal C t) (hD : IsStableQuasicategory D)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (hf : IsQuasicategoryLeftAdjoint f (pointedObjectsTarget C))
    (η : AdjunctionUnitTransformation f (pointedObjectsTarget C)) (hη : η.IsUnit)
    (ε : SSet.Homotopy (pointedObjectsTarget C ≫ f) (𝟙 (pointedObjects C : SSet.{u})))
    (hε : natTransHom ε = hη.counit)
    (s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u}))
    (hs : s ≫ topEdge D = 𝟙 _)
    {Exc₀ : ((ihom C).obj D).Subcomplex}
    (hExc₀_le : Exc₀ ≤ excisiveFunctors C D)
    {φ : (reducedExcisiveFunctors (pointedObjects C) D : SSet.{u}) ⟶ (Exc₀ : SSet.{u})}
    (hφ : φ ≫ Exc₀.ι =
      (reducedExcisiveFunctors (pointedObjects C) D).ι ≫ (pre f).app D) :
    AreHomotopic (φ ≫ Subcomplex.homOfLE hExc₀_le ≫ cofiberReduction C hD s hs)
      (𝟙 (reducedExcisiveFunctors (pointedObjects C) D : SSet.{u})) := by
  let U := pointedObjectsTarget C
  let E := reducedExcisiveFunctors (pointedObjects C) D
  let θ : (Exc₀ : SSet.{u}) ⟶ (E : SSet.{u}) := Subcomplex.homOfLE hExc₀_le ≫ cofiberReduction C hD s hs
  let : (pointedObjects C : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory]; infer_instance
  let : ((ihom (pointedObjects C : SSet.{u})).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hDs : IsStable D := .of_isStableQuasicategory hD
  obtain ⟨zD, hzD⟩ := hDs.1
  obtain ⟨j₀, hj₀_sec⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_arrowsFromZero (exists_isZeroObject_pointedObjects ht))
  let j : (pointedObjects C : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj (pointedObjects C : SSet.{u}) :=
    j₀ ≫ (arrowsFromZero (pointedObjects C : SSet.{u})).ι
  have hj₁ : j ≫ arrowEndpoint (pointedObjects C : SSet.{u}) 1 = 𝟙 (pointedObjects C : SSet.{u}) := by
    dsimp only [j]; rw [Category.assoc]; exact hj₀_sec
  have hj₀ : ∀ p : (pointedObjects C : SSet.{u}) _⦋0⦌,
      IsZero (pointedObjects C : SSet.{u})
        ((j ≫ arrowEndpoint (pointedObjects C : SSet.{u}) 0).app (op ⦋0⦌) p) := by
    intro p
    have hkan := (mem_fullSubcategory_obj_zero _ _).1 (j₀.app (op ⦋0⦌) p).2
    have hz := (isPointwiseLeftKan_targetVertex_iff_isZero
      (exists_isZeroObject_pointedObjects ht) _).1 hkan
    change IsZero (pointedObjects C : SSet.{u})
      (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u})).symm
        (j.app (op ⦋0⦌) p)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) at hz
    rwa [← arrowEndpoint_app_eq_symm_app (j.app (op ⦋0⦌) p) 0] at hz
  let S_ε := counitSquareFamily ε j
  -- Lift `E.ι ≫ evalFamily S_ε` through `(ihom (pointedObjects C)).map (cofiberSequences D).ι`.
  have hrange : Subcomplex.range (uncurry (E.ι ≫ evalFamily (Y := D) S_ε)) ≤ cofiberSequences D := by
    refine range_le_fullSubcategory_of_vertices _ _ fun v => ?_
    let p : (pointedObjects C : SSet.{u}) _⦋0⦌ :=
      (fst (pointedObjects C : SSet.{u}) (E : SSet.{u})).app (op ⦋0⦌) v
    let Gv : (E : SSet.{u}) _⦋0⦌ :=
      (snd (pointedObjects C : SSet.{u}) (E : SSet.{u})).app (op ⦋0⦌) v
    let G : (pointedObjects C : SSet.{u}) ⟶ D :=
      (functionSpaceVertexEquiv (pointedObjects C : SSet.{u}) D).symm Gv.1
    have hGe : IsExcisive G := by
      have h := (mem_fullSubcategory_obj_zero _ _).1 Gv.2.1
      exact h
    have hGr : IsReduced G := by
      have h := (mem_fullSubcategory_obj_zero _ _).1 Gv.2.2
      exact h
    have hv_eq : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) = lift (SSet.const p) (SSet.const Gv) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst]; exact SSet.const_comp v (fst _ _)
      · rw [CartesianMonoidalCategory.lift_snd]; exact SSet.const_comp v (snd _ _)
    have hval : (uncurry (E.ι ≫ evalFamily (Y := D) S_ε)).app (op ⦋0⦌) v =
        functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) D
          ((functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (pointedObjects C : SSet.{u})).symm
            (S_ε.app (op ⦋0⦌) p) ≫ G) := by
      have h1 : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ≫ uncurry (E.ι ≫ evalFamily (Y := D) S_ε) =
          (SSet.const Gv : (Δ[0] : SSet.{u}) ⟶ _) ≫ E.ι ≫ evalFamily (Y := D) S_ε ≫
            evalAtVertex p _ := by
        have hl : lift (SSet.const p) (SSet.const Gv) =
            (SSet.const Gv : (Δ[0] : SSet.{u}) ⟶ _) ≫ lift (SSet.const p) (𝟙 (E : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [hv_eq, hl, Category.assoc, ← comp_evalAtVertex]
        simp only [Category.assoc]
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.const_comp, SSet.yonedaEquiv_const] at h2
      rw [h2]
      have hGv : (E.ι).app (op ⦋0⦌) Gv = functionSpaceVertexEquiv _ D G :=
        (Equiv.apply_symm_apply _ _).symm
      have h3 : (SSet.const Gv : (Δ[0] : SSet.{u}) ⟶ _) ≫ E.ι ≫ evalFamily (Y := D) S_ε ≫
          evalAtVertex p _ =
          SSet.const ((evalAtVertex p _).app (op ⦋0⦌)
            ((evalFamily (Y := D) S_ε).app (op ⦋0⦌) (functionSpaceVertexEquiv _ D G))) := by
        rw [← Category.assoc, ← Category.assoc, SSet.const_comp, hGv, SSet.const_comp, SSet.const_comp]
      rw [h3, SSet.yonedaEquiv_const, evalFamily_app, evalAtVertex_app_functionSpaceVertexEquiv,
        NatTrans.comp_app, ConcreteCategory.comp_apply, ← functionSpaceVertexEquiv_post,
        Equiv.apply_symm_apply]
    change IsCofiberSequence ((functionSpaceVertexEquiv _ D).symm
      ((uncurry (E.ι ≫ evalFamily (Y := D) S_ε)).app (op ⦋0⦌) v))
    rw [hval, Equiv.symm_apply_apply]
    let σp := (functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (pointedObjects C : SSet.{u})).symm
      (S_ε.app (op ⦋0⦌) p)
    have hσp_eq : σp = (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u})).symm
        (j.app (op ⦋0⦌) p)) ▷ (Δ[1] : SSet.{u})) ≫ ε.h :=
      counitSquareFamily_app_symm ε j p
    have hσp_push : IsPushoutSquare σp := by
      rw [hσp_eq]
      exact isPushoutSquare_counit_naturality_edge hC ht hf η hη ε hε _
    have hσp_01 : σp.app (op ⦋0⦌) (squareShapeVertex 0 1) =
        (j ≫ arrowEndpoint (pointedObjects C : SSet.{u}) 0).app (op ⦋0⦌) p := by
      rw [hσp_eq]
      have h0 : (SSet.const (squareShapeVertex.{u} 0 1) : (Δ[0] : SSet.{u}) ⟶ _) ≫
          ((((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u})).symm
            (j.app (op ⦋0⦌) p)) ▷ (Δ[1] : SSet.{u})) ≫ ε.h) =
          SSet.const (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u})).symm
            (j.app (op ⦋0⦌) p)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
        have hpt : (SSet.const (squareShapeVertex.{u} 0 1) : (Δ[0] : SSet.{u}) ⟶ _) =
            (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ≫
              SSet.ι₁ := by
          apply SSet.yonedaEquiv.injective
          refine Prod.ext (stdSimplex.ext _ _ fun k => ?_) (stdSimplex.ext _ _ fun k => ?_) <;>
            fin_cases k <;> rfl
        rw [hpt, ← Category.assoc, Category.assoc _ SSet.ι₁, ι₁_whiskerRight,
          Category.assoc, Category.assoc, ε.h₁, Category.comp_id, SSet.const_comp]
      have h1 := congrArg SSet.yonedaEquiv h0
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h1
      rw [h1, ← arrowEndpoint_app_eq_symm_app (j.app (op ⦋0⦌) p) 0]
      rfl
    refine ⟨?_, (hDs.isPushoutSquare_iff_isPullbackSquare _).2 (hGe σp hσp_push)⟩
    refine isZero_of_isFinal hzD ?_
    change IsFinal D (G.app (op ⦋0⦌) (σp.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    rw [hσp_01]
    exact hGr _ (hj₀ p).2
  let Lift₂ : (E : SSet.{u}) ⟶ (ihom (pointedObjects C : SSet.{u})).obj (cofiberSequences D : SSet.{u}) :=
    curry (Subcomplex.lift (uncurry (E.ι ≫ evalFamily (Y := D) S_ε)) hrange)
  have hLift₂_ι : Lift₂ ≫ (ihom (pointedObjects C : SSet.{u})).map (cofiberSequences D).ι =
      E.ι ≫ evalFamily (Y := D) S_ε := by
    apply uncurry_injective
    dsimp only [Lift₂]
    rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
  let Lift₁ : (E : SSet.{u}) ⟶ (ihom (pointedObjects C : SSet.{u})).obj (cofiberSequences D : SSet.{u}) :=
    E.ι ≫ (pre f).app D ≫ evalFamily (Y := D) (j ≫ (ihom (Δ[1] : SSet.{u})).map U) ≫
      (ihom (pointedObjects C : SSet.{u})).map s
  have htop_eq : Lift₁ ≫ (ihom (pointedObjects C : SSet.{u})).map (topEdge D) =
      Lift₂ ≫ (ihom (pointedObjects C : SSet.{u})).map (topEdge D) := by
    have hL1 : Lift₁ ≫ (ihom (pointedObjects C : SSet.{u})).map (topEdge D) =
        E.ι ≫ evalFamily (Y := D) (j ≫ (ihom (Δ[1] : SSet.{u})).map (U ≫ f)) := by
      dsimp only [Lift₁]
      rw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp, hs,
        CategoryTheory.Functor.map_id, Category.comp_id, evalFamily_comp_pre, Category.assoc,
        ← Functor.map_comp]
    have hL2 : Lift₂ ≫ (ihom (pointedObjects C : SSet.{u})).map (topEdge D) =
        E.ι ≫ evalFamily (Y := D) (j ≫ (ihom (Δ[1] : SSet.{u})).map (U ≫ f)) := by
      rw [topEdge, Functor.map_comp, ← Category.assoc, hLift₂_ι, Category.assoc,
        evalFamily_comp_ihom_pre, counitSquareFamily_top]
    exact hL1.trans hL2.symm
  have htriv : trivialKanFibrations ((ihom (pointedObjects C : SSet.{u})).map (topEdge D)) := by
    have htop_rlp : (MorphismProperty.monomorphisms SSet).rlp (topEdge D) :=
      trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_topEdge hDs.1 hDs.hasCofiber
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    intro A B i hi
    let : Mono i := hi
    exact (Adjunction.hasLiftingProperty_iff (ihom.adjunction _) i (topEdge D)).1
      (htop_rlp _ (inferInstance : Mono ((tensorLeft _).map i)))
  have hLift : AreHomotopic Lift₁ Lift₂ :=
    areHomotopic_of_comp_trivialKanFibration htriv htop_eq
  have hstep1 : AreHomotopic
      (E.ι ≫ (pre f).app D ≫ evalFamily (Y := D) (j ≫ (ihom (Δ[1] : SSet.{u})).map U) ≫
        (ihom (pointedObjects C : SSet.{u})).map (cofiberFunctor s)) E.ι := by
    have h := hLift.comp_right
      ((ihom (pointedObjects C : SSet.{u})).map
        ((cofiberSequences D).ι ≫ evalAtVertex (squareShapeVertex 1 1) D))
    have hlhs : Lift₁ ≫ (ihom (pointedObjects C : SSet.{u})).map
        ((cofiberSequences D).ι ≫ evalAtVertex (squareShapeVertex 1 1) D) =
        E.ι ≫ (pre f).app D ≫ evalFamily (Y := D) (j ≫ (ihom (Δ[1] : SSet.{u})).map U) ≫
          (ihom (pointedObjects C : SSet.{u})).map (cofiberFunctor s) := by
      dsimp only [Lift₁]
      rw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp]
      rfl
    have hrhs : Lift₂ ≫ (ihom (pointedObjects C : SSet.{u})).map
        ((cofiberSequences D).ι ≫ evalAtVertex (squareShapeVertex 1 1) D) = E.ι := by
      rw [Functor.map_comp, ← Category.assoc, hLift₂_ι, Category.assoc,
        evalFamily_comp_ihom_evalAtVertex, counitSquareFamily_11 ε j hj₁, pre_id,
        NatTrans.id_app, Category.comp_id]
    rwa [hlhs, hrhs] at h
  have hstep2 : AreHomotopic
      (E.ι ≫ (pre f).app D ≫ evalFamily (Y := D) (j ≫ (ihom (Δ[1] : SSet.{u})).map U) ≫
        (ihom (pointedObjects C : SSet.{u})).map (cofiberFunctor s))
      ((φ ≫ θ) ≫ E.ι) := by
    have hj_hom : AreHomotopic (evalFamily (Y := D) (j ≫ (ihom (Δ[1] : SSet.{u})).map U))
        (evalFamily (Y := D) (pointedObjects C).ι) :=
      areHomotopic_evalFamily (areHomotopic_zeroSection_comp_target j hj₀ hj₁)
    have h := (hj_hom.comp_left (E.ι ≫ (pre f).app D)).comp_right
      ((ihom (pointedObjects C : SSet.{u})).map (cofiberFunctor s))
    have hlhs : (E.ι ≫ (pre f).app D) ≫ evalFamily (Y := D) (j ≫ (ihom (Δ[1] : SSet.{u})).map U) ≫
        (ihom (pointedObjects C : SSet.{u})).map (cofiberFunctor s) =
        E.ι ≫ (pre f).app D ≫ evalFamily (Y := D) (j ≫ (ihom (Δ[1] : SSet.{u})).map U) ≫
          (ihom (pointedObjects C : SSet.{u})).map (cofiberFunctor s) := by
      simp only [Category.assoc]
    have hrhs : ((E.ι ≫ (pre f).app D) ≫ evalFamily (Y := D) (pointedObjects C).ι) ≫
        (ihom (pointedObjects C : SSet.{u})).map (cofiberFunctor s) = (φ ≫ θ) ≫ E.ι := by
      have hθ : θ ≫ E.ι = Exc₀.ι ≫ cofiberOnPointedObjects C s := by
        dsimp only [θ, E]
        rw [Category.assoc, cofiberReduction_ι, Subcomplex.homOfLE_ι_assoc]
      calc
        ((E.ι ≫ (pre f).app D) ≫ evalFamily (Y := D) (pointedObjects C).ι) ≫
            (ihom (pointedObjects C : SSet.{u})).map (cofiberFunctor s) =
            (E.ι ≫ (pre f).app D) ≫ cofiberOnPointedObjects C s := by
          rw [Category.assoc]; rfl
        _ = (φ ≫ Exc₀.ι) ≫ cofiberOnPointedObjects C s := by rw [← hφ]
        _ = φ ≫ θ ≫ E.ι := by rw [Category.assoc, hθ]
        _ = (φ ≫ θ) ≫ E.ι := (Category.assoc _ _ _).symm
    have h' : AreHomotopic
        ((E.ι ≫ (pre f).app D) ≫ evalFamily (Y := D) (j ≫ (ihom (Δ[1] : SSet.{u})).map U) ≫
          (ihom (pointedObjects C : SSet.{u})).map (cofiberFunctor s))
        (((E.ι ≫ (pre f).app D) ≫ evalFamily (Y := D) (pointedObjects C).ι) ≫
          (ihom (pointedObjects C : SSet.{u})).map (cofiberFunctor s)) := by
      simpa only [Category.assoc] using h
    rwa [hlhs, hrhs] at h'
  have hE_full : ∃ P, E = fullSubcategory ((ihom (pointedObjects C : SSet.{u})).obj D) P :=
    ⟨_, inf_fullSubcategory_eq_fullSubcategory _ _⟩
  exact SliceClassification.areHomotopic_of_comp_fullSubcategory_ι hE_full
    (hstep2.symm.trans (by simpa only [Category.id_comp] using hstep1))

/-! ### Direction 2: `𝟙 Exc₀ ≃ θ ≫ φ` via vertical pushout pasting -/

/-- The right-edge restriction of a square `Δ[1] ⊗ Δ[1] ⟶ D` along `leftCylinderEndpoint 1 Δ[1]`. -/
private noncomputable def squareRightEdgeMap (D : SSet.{u}) :
    (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D ⟶ (ihom (Δ[1] : SSet.{u})).obj D :=
  (pre (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}))).app D

private theorem pre_comp_evalAtVertex {A B D : SSet.{u}} (k : A ⟶ B) (a : A _⦋0⦌) :
    (pre k).app D ≫ evalAtVertex a D = evalAtVertex (k.app (op ⦋0⦌) a) D := by
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc]
  have h1 : lift (SSet.const a) (𝟙 ((ihom B).obj D)) ≫ (k ▷ (ihom B).obj D) =
      lift (SSet.const (k.app (op ⦋0⦌) a)) (𝟙 ((ihom B).obj D)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  rw [h1]
  rfl

private theorem squareRightEdgeMap_arrowEndpoint_zero (D : SSet.{u}) :
    squareRightEdgeMap D ≫ arrowEndpoint D 0 = (pre SSet.ι₀).app D ≫ arrowEndpoint D 1 := by
  change (pre (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}))).app D ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D =
    (pre SSet.ι₀).app D ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D
  rw [pre_comp_evalAtVertex, pre_comp_evalAtVertex]
  congr 1

private theorem squareRightEdgeMap_arrowEndpoint_one (D : SSet.{u}) :
    squareRightEdgeMap D ≫ arrowEndpoint D 1 = evalAtVertex (squareShapeVertex 1 1) D := by
  change (pre (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}))).app D ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D =
    evalAtVertex (squareShapeVertex 1 1) D
  rw [pre_comp_evalAtVertex]
  congr 1

/-- Pointwise invertibility for Direction 2: for an excisive functor `F : C ⟶ D` sending initial
objects of `C` to final objects of `D`, the composite of `F(η_x)` and the right edge of the chosen
cofiber sequence `s(F(f x))` is an isomorphism in `ho D`. -/
private theorem direction2_component_isIso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C) (ht : ∃ t, IsFinal C t) (hD : IsStableQuasicategory D)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (hf : IsQuasicategoryLeftAdjoint f (pointedObjectsTarget C))
    (η : AdjunctionUnitTransformation f (pointedObjectsTarget C)) (hη : η.IsUnit)
    (s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u}))
    (hs : s ≫ topEdge D = 𝟙 _)
    {F : C ⟶ D} (hFe : IsExcisive F) (hF0 : ∀ i, IsInitial C i → IsFinal D (F.app (op ⦋0⦌) i))
    (x : C _⦋0⦌) :
    let σ_fx := (functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) D).symm
      ((s ≫ (cofiberSequences D).ι).app (op ⦋0⦌)
        (((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) (f.app (op ⦋0⦌) x)))
    let r_fx := Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ_fx))
    IsIso (homMk ((η.component x).map F) ≫
      eqToHom (by
        congr 1
        have htop : SSet.ι₀ ≫ σ_fx =
            (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (f.app (op ⦋0⦌) x).1 ≫ F := by
          apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D).injective
          rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
          change (s ≫ topEdge D).app (op ⦋0⦌)
            (((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) = _
          rw [hs, NatTrans.id_app, ConcreteCategory.id_apply, NatTrans.comp_app,
            ConcreteCategory.comp_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
          rfl
        have h0 : D.δ 1 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ_fx)) =
            D.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ σ_fx)) := by
          rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
            ← Category.assoc _ _ σ_fx, ← Category.assoc _ _ σ_fx]
          refine congrArg (fun k => SSet.yonedaEquiv (k ≫ σ_fx)) ?_
          apply SSet.yonedaEquiv.injective
          refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
            fin_cases j <;> rfl
        rw [h0, htop, ← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
          ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const,
          ← arrowEndpoint_app_eq_symm_app (f.app (op ⦋0⦌) x).1 1]
        rfl) ≫
      homMk r_fx) := by
  intro σ_fx r_fx
  let U := pointedObjectsTarget C
  let : (pointedObjects C : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory]; infer_instance
  have hDs : IsStable D := .of_isStableQuasicategory hD
  -- Helper: top edge of `s` applied to `p ≫ F`.
  let σOf (p : (pointedObjects C : SSet.{u}) _⦋0⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D :=
    (functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) D).symm
      ((s ≫ (cofiberSequences D).ι).app (op ⦋0⦌)
        (((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) p))
  have hσ_top (p : (pointedObjects C : SSet.{u}) _⦋0⦌) :
      SSet.ι₀ ≫ σOf p = (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.1 ≫ F := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    change (s ≫ topEdge D).app (op ⦋0⦌)
      (((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) p) = _
    rw [hs, NatTrans.id_app, ConcreteCategory.id_apply, NatTrans.comp_app,
      ConcreteCategory.comp_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    rfl
  have hσ_cof (p : (pointedObjects C : SSet.{u}) _⦋0⦌) : IsCofiberSequence (σOf p) :=
    (mem_fullSubcategory_obj_zero _ _).1
      (s.app (op ⦋0⦌) (((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) p)).2
  have hσ_rsrc (p : (pointedObjects C : SSet.{u}) _⦋0⦌) :
      D.δ 1 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σOf p)) =
        F.app (op ⦋0⦌) (U.app (op ⦋0⦌) p) := by
    have h0 : D.δ 1 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σOf p)) =
        D.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ σOf p)) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc _ _ (σOf p), ← Category.assoc _ _ (σOf p)]
      refine congrArg (fun k => SSet.yonedaEquiv (k ≫ σOf p)) ?_
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    rw [h0, hσ_top p, ← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
      ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const,
      ← arrowEndpoint_app_eq_symm_app p.1 1]
    rfl
  -- Choose an initial object `i₀` in `C` and an edge `a : Edge i₀ x`.
  obtain ⟨i₀, hi₀⟩ := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).1 hC).1
  obtain ⟨hI⟩ := ((SimplicialMap.isHInitial_iff_isInitial i₀).2 hi₀).isInitial_homotopyCategory
  obtain ⟨a₀, _⟩ := exists_edge_of_homotopyCategory_hom (hI.to (HomotopyCategory.mk x))
  let a : Edge i₀ x := a₀
  have hfi₀_init : IsInitial (pointedObjects C : SSet.{u}) (f.app (op ⦋0⦌) i₀) := by
    rw [isInitial_iff_isColimitDiagram_empty]
    have h0 := hf.isColimitDiagram_comp _ ((isInitial_iff_isColimitDiagram_empty i₀).1 hi₀)
    have hEq : ((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
        SSet.const i₀) ≫ f =
        (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
          SSet.const (f.app (op ⦋0⦌) i₀) := by
      rw [Category.assoc, SSet.const_comp]
    exact hEq ▸ h0
  have hfi₀_zero : IsZero (pointedObjects C : SSet.{u}) (f.app (op ⦋0⦌) i₀) :=
    isZero_of_isInitial (exists_isZeroObject_pointedObjects ht) hfi₀_init
  obtain ⟨q, hq_tgt, i_q, hq_val, hi_q_tgt⟩ :=
    exists_pointed_iso_of_zero_edge hfi₀_zero (a.map f)
  -- Step 1: By vertical pushout pasting, `F(η_x) ≫ rightEdge(σOf q)` is an isomorphism.
  let T : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D := ((SSet.yonedaEquiv.symm a.edge ▷ (Δ[1] : SSet.{u})) ≫ η.h) ≫ F
  let B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D := σOf q
  have hT_push : IsPushoutSquare T :=
    (hDs.isPushoutSquare_iff_isPullbackSquare T).2
      (hFe _ (isPushoutSquare_unit_naturality_initial hC ht hf η hη hi₀ a))
  have hTB : SSet.ι₁ ≫ T = SSet.ι₀ ≫ B := by
    rw [hσ_top q, hq_val, Equiv.symm_apply_apply]
    dsimp only [T]
    rw [← Category.assoc, ← Category.assoc, ι₁_whiskerRight, Category.assoc, Category.assoc,
      ← Category.assoc SSet.ι₁ η.h F, η.h₁, ← Category.assoc (SSet.yonedaEquiv.symm a.edge)]
    refine congrArg (· ≫ F) ?_
    rw [← Category.assoc]
    refine congrArg (· ≫ pointedObjectsTarget C) ?_
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  obtain ⟨O, Q, hQ2, hQ0, hQ1, hOiff⟩ := exists_vertical_pushout_paste hTB hT_push
  have hO_push : IsPushoutSquare O := hOiff.2 (hσ_cof q).2
  have hO_left : IsEquivalenceEdge (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ O) := by
    have hO_00 : (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ O).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = F.app (op ⦋0⦌) i₀ := by
      have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫
          leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ O = SSet.const (F.app (op ⦋0⦌) i₀) := by
        have hδ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        rw [← stdSimplex.δ_one_eq_const, ← curry_arrowEndpoint, ← hQ1,
          ← Category.assoc, ← Category.assoc, hδ, Category.assoc, Category.assoc,
          ← Category.assoc (stdSimplex.δ (2 : Fin 3)), hQ2, curry_arrowEndpoint,
          stdSimplex.δ_one_eq_const, ← Category.assoc]
        have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫
            leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) =
            (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ≫
              SSet.ι₀ := by
          apply SSet.yonedaEquiv.injective
          refine Prod.ext (stdSimplex.ext _ _ fun k => ?_) (stdSimplex.ext _ _ fun k => ?_) <;>
            fin_cases k <;> rfl
        dsimp only [T]
        rw [hpt, Category.assoc (SSet.const _), ← Category.assoc SSet.ι₀ _ F,
          ← Category.assoc SSet.ι₀ _ η.h, ι₀_whiskerRight,
          Category.assoc (SSet.yonedaEquiv.symm a.edge) SSet.ι₀ η.h, η.h₀,
          Category.comp_id, ← Category.assoc, ← stdSimplex.δ_one_eq_const,
          a.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      simpa [SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h1
    have hO_01 : (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ O).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1) = B.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
      have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ _) ≫
          leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ O =
          (SSet.const (squareShapeVertex.{u} 0 1) : (Δ[0] : SSet.{u}) ⟶ _) ≫ B := by
        have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        rw [← stdSimplex.δ_zero_eq_const, ← curry_arrowEndpoint, ← hQ1,
          ← Category.assoc, ← Category.assoc, hδ, Category.assoc, Category.assoc,
          ← Category.assoc (stdSimplex.δ (0 : Fin 3)), hQ0, curry_arrowEndpoint,
          stdSimplex.δ_zero_eq_const, ← Category.assoc]
        congr 1
      simpa [SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h1
    refine isEquivalenceEdge_of_isFinal ?_ ?_
    · rw [hO_00]; exact hF0 i₀ hi₀
    · rw [hO_01]; exact (hσ_cof q).1.2
  have hO_right : IsEquivalenceEdge (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ O) :=
    (isPushoutSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_one O hO_left).1 hO_push
  -- Evaluate `Q` at vertex `1` to see `leftCylinderEndpoint 1 ≫ O` is the composite `F(η_x) ≫ rightEdge(B)`.
  let σ₂ : (Δ[2] : SSet.{u}) ⟶ D := Q ≫ arrowEndpoint D 1
  have hσ₂_2 : stdSimplex.δ (2 : Fin 3) ≫ σ₂ = SSet.yonedaEquiv.symm ((η.component x).map F).edge := by
    dsimp only [σ₂]
    rw [← Category.assoc, hQ2, curry_arrowEndpoint]
    have h1 : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ T =
        SSet.yonedaEquiv.symm (η.component x).edge ≫ F := by
      dsimp only [T]
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ F) ?_
      have h2 : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫
          (SSet.yonedaEquiv.symm a.edge ▷ (Δ[1] : SSet.{u})) = intervalEdge x := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [leftCylinderEndpoint, intervalEdge, Category.assoc,
            CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc,
            CartesianMonoidalCategory.lift_fst]
          rw [SSet.const_comp]
          congr 1
          have := congrArg SSet.yonedaEquiv a.δ_zero_yonedaEquiv_symm
          rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
            Equiv.apply_symm_apply] at this
          exact this
        · simp [leftCylinderEndpoint, intervalEdge]
      rw [h2]
      exact (η.component_yoneda x).symm
    rw [h1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hσ₂_0 : stdSimplex.δ (0 : Fin 3) ≫ σ₂ = leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ B := by
    dsimp only [σ₂]; rw [← Category.assoc, hQ0, curry_arrowEndpoint]
  have hσ₂_1 : stdSimplex.δ (1 : Fin 3) ≫ σ₂ = leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ O := by
    dsimp only [σ₂]; rw [← Category.assoc, hQ1, curry_arrowEndpoint]
  let r_q := Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ B))
  let r_q' : Edge (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)))
      (D.δ 0 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ B))) :=
    r_q.ofEq ((hσ_rsrc q).trans (congrArg (F.app (op ⦋0⦌)) hq_tgt)) rfl
  let e_O : Edge (F.app (op ⦋0⦌) x)
      (D.δ 0 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ B))) :=
    Edge.mk (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ O))
      (by
        rw [← hσ₂_1, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
        have hδ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        rw [← Category.assoc, hδ, Category.assoc, hσ₂_2,
          ((η.component x).map F).δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
      (by
        rw [← hσ₂_1, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
        have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
        rw [← Category.assoc, hδ, Category.assoc, hσ₂_0, SSet.stdSimplex.yonedaEquiv_δ_comp])
  have hcs_O : Edge.CompStruct ((η.component x).map F) r_q' e_O :=
    compStructOfFaces σ₂ hσ₂_2 (hσ₂_0.trans (Equiv.symm_apply_apply _ _).symm)
      (hσ₂_1.trans (Equiv.symm_apply_apply _ _).symm)
  have hcomp_q_iso : IsIso (homMk ((η.component x).map F) ≫ homMk r_q') := by
    rw [HomotopyCategory.homMk_comp_homMk hcs_O]
    exact isIso_homMk_of_edge_eq (Edge.mk' _) e_O rfl hO_right
  -- Step 2: Naturality of `R_F` along `i_q : mk q ≅ mk (f x)` transfers invertibility from `r_q'` to `r_fx`.
  obtain ⟨kq₀, hkq₀⟩ := exists_edge_of_homotopyCategory_hom i_q.hom
  let kq : Edge q (f.app (op ⦋0⦌) x) := kq₀
  have hkq : homMk kq = i_q.hom := hkq₀
  let R_F : (pointedObjects C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D :=
    (pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F ≫ s ≫
      (cofiberSequences D).ι ≫ squareRightEdgeMap D
  let Sq_k : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D :=
    uncurry ((SSet.yonedaEquiv.symm kq.edge : (Δ[1] : SSet.{u}) ⟶ _) ≫ R_F)
  have hSq_top : SSet.ι₀ ≫ Sq_k = leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ B := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D).injective
    have hw : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry Sq_k) =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D (SSet.ι₀ ≫ Sq_k) := by
      change _ = SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.ι₀ ≫ Sq_k))
      rw [← curry_natural_left, ← Category.assoc (fst _ _)]
      congr 3
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
    rw [← hw, curry_uncurry, ← Category.assoc, kq.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre,
      Equiv.apply_symm_apply]
    rfl
  have hSq_bot : SSet.ι₁ ≫ Sq_k = leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ_fx := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D).injective
    have hw : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry Sq_k) =
        functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D (SSet.ι₁ ≫ Sq_k) := by
      change _ = SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.ι₁ ≫ Sq_k))
      rw [← curry_natural_left, ← Category.assoc (fst _ _)]
      congr 3
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]
    rw [← hw, curry_uncurry, ← Category.assoc, kq.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre,
      Equiv.apply_symm_apply]
    rfl
  have hRF_0 : R_F ≫ arrowEndpoint D 0 = U ≫ F := by
    dsimp only [R_F, U]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      squareRightEdgeMap_arrowEndpoint_zero, ← Category.assoc (cofiberSequences D).ι,
      ← topEdge, ← Category.assoc s, hs, Category.id_comp]
    change (pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = _
    rw [ihom_map_comp_evalAtVertex, ← Category.assoc]
    rfl
  have hRF_1 : R_F ≫ arrowEndpoint D 1 =
      (pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F ≫ cofiberFunctor s := by
    dsimp only [R_F]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      squareRightEdgeMap_arrowEndpoint_one]
    rfl
  have hSq_left : leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ Sq_k =
      SSet.yonedaEquiv.symm ((kq.map U).map F).edge := by
    dsimp only [Sq_k]
    rw [← curry_arrowEndpoint, curry_uncurry, Category.assoc, hRF_0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hSq_right : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ Sq_k =
      SSet.yonedaEquiv.symm (kq.map ((pointedObjects C).ι ≫
        (ihom (Δ[1] : SSet.{u})).map F ≫ cofiberFunctor s)).edge := by
    dsimp only [Sq_k]
    rw [← curry_arrowEndpoint, curry_uncurry, Category.assoc, hRF_1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hkq_U_eq : homMk ((kq.map U).map F) =
      eqToHom (congrArg HomotopyCategory.mk (congrArg (F.app (op ⦋0⦌)) hq_tgt)) := by
    have h0 : homMk (kq.map U) = eqToHom (congrArg HomotopyCategory.mk hq_tgt) := by
      rw [← SSet.mapHomotopyCategory_map_homMk, hkq]
      exact hi_q_tgt
    have h1 := congrArg (mapHomotopyCategory F).map h0
    rw [SSet.mapHomotopyCategory_map_homMk, eqToHom_map] at h1
    exact h1
  let cofF := (pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F ≫ cofiberFunctor s
  have hkq_cof_iso : IsIso (homMk (kq.map cofF)) := by
    have h1 : (mapHomotopyCategory cofF).map i_q.hom = homMk (kq.map cofF) := by
      rw [← hkq, SSet.mapHomotopyCategory_map_homMk]
    rw [← h1]
    exact (mapHomotopyCategory cofF).map_isIso i_q.hom
  have hB_tgt : D.δ 0 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ B)) =
      cofF.app (op ⦋0⦌) q := by
    have h1 := congrArg (fun k => D.δ 0 (SSet.yonedaEquiv k)) hSq_top
    have h2 : D.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ Sq_k)) =
        D.δ 1 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ Sq_k)) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc _ _ Sq_k, ← Category.assoc _ _ Sq_k]
      refine congrArg (fun k => SSet.yonedaEquiv (k ≫ Sq_k)) ?_
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    rw [← h1, h2, hSq_right, Equiv.apply_symm_apply]
    exact (kq.map cofF).src_eq
  have hfx_tgt : D.δ 0 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ_fx)) =
      cofF.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) := by
    have h1 := congrArg (fun k => D.δ 0 (SSet.yonedaEquiv k)) hSq_bot
    have h2 : D.δ 0 (SSet.yonedaEquiv (SSet.ι₁ ≫ Sq_k)) =
        D.δ 0 (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ Sq_k)) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc _ _ Sq_k, ← Category.assoc _ _ Sq_k]
      refine congrArg (fun k => SSet.yonedaEquiv (k ≫ Sq_k)) ?_
      apply SSet.yonedaEquiv.injective
      refine Prod.ext (stdSimplex.ext _ _ fun j => ?_) (stdSimplex.ext _ _ fun j => ?_) <;>
        fin_cases j <;> rfl
    rw [← h1, h2, hSq_right, Equiv.apply_symm_apply]
    exact (kq.map cofF).tgt_eq
  let eb_k := r_q.ofEq (hσ_rsrc q) hB_tgt
  let et_k := r_fx.ofEq (hσ_rsrc (f.app (op ⦋0⦌) x)) hfx_tgt
  have hcomm_k : homMk eb_k ≫ homMk (kq.map cofF) = homMk ((kq.map U).map F) ≫ homMk et_k :=
    homMk_square_comm Sq_k eb_k (kq.map cofF) ((kq.map U).map F) et_k
      (hSq_top.trans (Equiv.symm_apply_apply _ _).symm) hSq_right hSq_left
      (hSq_bot.trans (Equiv.symm_apply_apply _ _).symm)
  rw [hkq_U_eq] at hcomm_k
  have haux {u₁ v₁ u₂ v₂ : D _⦋0⦌} (ed : Edge u₁ v₁) (hu : u₁ = u₂) (hv : v₁ = v₂) :
      homMk (ed.ofEq hu hv) = eqToHom (congrArg HomotopyCategory.mk hu.symm) ≫ homMk ed ≫
        eqToHom (congrArg HomotopyCategory.mk hv) := by
    subst hu hv; simp; rfl
  have hrel_q : homMk r_q' =
      eqToHom (congrArg HomotopyCategory.mk (congrArg (F.app (op ⦋0⦌)) hq_tgt)).symm ≫
        homMk eb_k ≫ eqToHom (congrArg HomotopyCategory.mk hB_tgt.symm) := by
    rw [haux r_q, haux r_q]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id]
  have hrel_fx : eqToHom (congrArg HomotopyCategory.mk (hσ_rsrc (f.app (op ⦋0⦌) x)).symm) ≫
      homMk r_fx = homMk et_k ≫ eqToHom (congrArg HomotopyCategory.mk hfx_tgt.symm) := by
    rw [haux r_fx]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hfinal : homMk ((η.component x).map F) ≫
      eqToHom (congrArg HomotopyCategory.mk (hσ_rsrc (f.app (op ⦋0⦌) x)).symm) ≫ homMk r_fx =
      (homMk ((η.component x).map F) ≫ homMk r_q') ≫
        eqToHom (congrArg HomotopyCategory.mk hB_tgt) ≫ homMk (kq.map cofF) ≫
        eqToHom (congrArg HomotopyCategory.mk hfx_tgt.symm) := by
    rw [hrel_fx, hrel_q]
    have h1 := congrArg (fun m => eqToHom (congrArg HomotopyCategory.mk (congrArg (F.app (op ⦋0⦌)) hq_tgt)).symm ≫
      m ≫ eqToHom (congrArg HomotopyCategory.mk hfx_tgt.symm)) hcomm_k
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h1
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [h1]
  rw [hfinal]
  infer_instance

private theorem eval_uncurry_uncurry {C E D : SSet.{u}}
    (M : E ⟶ (ihom C).obj ((ihom (Δ[1] : SSet.{u})).obj D))
    (Fv : E _⦋0⦌) (x : C _⦋0⦌) :
    ((intervalEdge Fv ≫ lift (SSet.const x) (𝟙 _)) ≫
        lift (snd C _ ≫ snd _ _) (lift (fst C _) (snd C _ ≫ fst _ _))) ≫
        uncurry (uncurry M) =
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D).symm
        (((functionSpaceVertexEquiv C ((ihom (Δ[1] : SSet.{u})).obj D)).symm
          (M.app (op ⦋0⦌) Fv)).app (op ⦋0⦌) x) := by
  apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D).injective
  rw [Equiv.apply_symm_apply]
  have hcomp0 : (SSet.const Fv : (Δ[0] : SSet.{u}) ⟶ _) ≫ M ≫ evalAtVertex x _ =
      SSet.const (((functionSpaceVertexEquiv C ((ihom (Δ[1] : SSet.{u})).obj D)).symm
        (M.app (op ⦋0⦌) Fv)).app (op ⦋0⦌) x) := by
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
    congr 1
    have := evalAtVertex_app_functionSpaceVertexEquiv
      ((functionSpaceVertexEquiv C ((ihom (Δ[1] : SSet.{u})).obj D)).symm (M.app (op ⦋0⦌) Fv)) x
    rwa [Equiv.apply_symm_apply] at this
  have h1 : SSet.yonedaEquiv ((SSet.const Fv : (Δ[0] : SSet.{u}) ⟶ _) ≫ M ≫ evalAtVertex x _) =
      ((functionSpaceVertexEquiv C ((ihom (Δ[1] : SSet.{u})).obj D)).symm
        (M.app (op ⦋0⦌) Fv)).app (op ⦋0⦌) x := by
    rw [hcomp0, SSet.yonedaEquiv_const]
  rw [← h1]
  change SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ _)) = _
  congr 1
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, ← Category.assoc (fst _ _) _ (uncurry (uncurry M)),
    comp_evalAtVertex, uncurry_natural_left,
    ← Category.assoc ((Δ[1] : SSet.{u}) ◁ SSet.const Fv) _ (uncurry (uncurry M))]
  refine congrArg (· ≫ uncurry (uncurry M)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp [intervalEdge]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [intervalEdge, SSet.comp_const]

private theorem direction2_areHomotopic {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C) (ht : ∃ t, IsFinal C t) (hD : IsStableQuasicategory D)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (hf : IsQuasicategoryLeftAdjoint f (pointedObjectsTarget C))
    (η : AdjunctionUnitTransformation f (pointedObjectsTarget C)) (hη : η.IsUnit)
    (s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u}))
    (hs : s ≫ topEdge D = 𝟙 _)
    {Exc₀ : ((ihom C).obj D).Subcomplex}
    (hExc₀_eq : Exc₀ = excisiveFunctors C D ⊓ fullSubcategory ((ihom C).obj D) fun x =>
      let F := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)
      ∀ i, IsInitial C i → IsFinal D (F.app (op ⦋0⦌) i))
    {φ : (reducedExcisiveFunctors (pointedObjects C) D : SSet.{u}) ⟶ (Exc₀ : SSet.{u})}
    (hφ : φ ≫ Exc₀.ι =
      (reducedExcisiveFunctors (pointedObjects C) D).ι ≫ (pre f).app D) :
    AreHomotopic (𝟙 (Exc₀ : SSet.{u}))
      (Subcomplex.homOfLE (hExc₀_eq ▸ inf_le_left) ≫ cofiberReduction C hD s hs ≫ φ) := by
  let U := pointedObjectsTarget C
  let E := reducedExcisiveFunctors (pointedObjects C) D
  let θ : (Exc₀ : SSet.{u}) ⟶ (E : SSet.{u}) :=
    Subcomplex.homOfLE (hExc₀_eq ▸ inf_le_left) ≫ cofiberReduction C hD s hs
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  have hExc₀_full : ∃ P, Exc₀ = fullSubcategory ((ihom C).obj D) P := by
    rw [hExc₀_eq]
    exact ⟨_, inf_fullSubcategory_eq_fullSubcategory _ _⟩
  have hθφ_ι : (θ ≫ φ) ≫ Exc₀.ι = Exc₀.ι ≫ cofiberOnPointedObjects C s ≫ (pre f).app D := by
    rw [Category.assoc, hφ]
    dsimp only [θ, E]
    rw [Category.assoc, ← Category.assoc (cofiberReduction C hD s hs), cofiberReduction_ι,
      ← Category.assoc, Subcomplex.homOfLE_ι_assoc, Category.assoc]
  -- Homotopy 1: `Exc₀.ι ⟶ Exc₀.ι ≫ (pre (f ≫ U)).app D` via the adjunction unit `η`.
  let h₁ : (Exc₀ : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom C).obj D :=
    curry (lift (lift (fst C _) (snd C _ ≫ snd _ _) ≫ η.h) (snd C _ ≫ fst _ _ ≫ Exc₀.ι) ≫
      (ihom.ev C).app D)
  have hh₁_0 : SSet.ι₀ ≫ h₁ = Exc₀.ι := by
    apply uncurry_injective
    dsimp only [h₁]
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have hl : (C ◁ SSet.ι₀) ≫ lift (lift (fst C _) (snd C _ ≫ snd _ _) ≫ η.h)
        (snd C _ ≫ fst _ _ ≫ Exc₀.ι) = C ◁ Exc₀.ι := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
        have h0 : (C ◁ (SSet.ι₀ : (Exc₀ : SSet.{u}) ⟶ _)) ≫
            lift (fst C ((Exc₀ : SSet.{u}) ⊗ (Δ[1] : SSet.{u})))
              (snd C ((Exc₀ : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ≫ snd (Exc₀ : SSet.{u}) (Δ[1] : SSet.{u})) =
            fst C (Exc₀ : SSet.{u}) ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, h0, Category.assoc, η.h₀, Category.comp_id,
          CartesianMonoidalCategory.whiskerLeft_fst]
      · simp
    rw [hl]
    rfl
  have hh₁_1 : SSet.ι₁ ≫ h₁ = Exc₀.ι ≫ (pre (f ≫ U)).app D := by
    apply uncurry_injective
    dsimp only [h₁]
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_pre,
      ← Category.assoc, ← Category.assoc, ← Category.assoc (C ◁ Exc₀.ι)]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
      have h1 : (C ◁ (SSet.ι₁ : (Exc₀ : SSet.{u}) ⟶ _)) ≫
          lift (fst C ((Exc₀ : SSet.{u}) ⊗ (Δ[1] : SSet.{u})))
            (snd C ((Exc₀ : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ≫ snd (Exc₀ : SSet.{u}) (Δ[1] : SSet.{u})) =
          fst C (Exc₀ : SSet.{u}) ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, h1, Category.assoc, η.h₁]
      simp
      rfl
    · simp
  let H₁ : SSet.Homotopy Exc₀.ι (Exc₀.ι ≫ (pre (f ≫ U)).app D) := mkHomotopy h₁ hh₁_0 hh₁_1
  -- Homotopy 2: `Exc₀.ι ≫ (pre (f ≫ U)).app D ⟶ (θ ≫ φ) ≫ Exc₀.ι` via right edges of `s`.
  let M : (Exc₀ : SSet.{u}) ⟶ (ihom C).obj ((ihom (Δ[1] : SSet.{u})).obj D) :=
    Exc₀.ι ≫ evalFamily (Y := D) (f ≫ (pointedObjects C).ι) ≫
      (ihom C).map (s ≫ (cofiberSequences D).ι ≫ squareRightEdgeMap D)
  let h₂ : (Exc₀ : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom C).obj D :=
    curry (lift (snd C _ ≫ snd _ _) (lift (fst C _) (snd C _ ≫ fst _ _)) ≫ uncurry (uncurry M))
  have hh₂_0 : SSet.ι₀ ≫ h₂ = Exc₀.ι ≫ (pre (f ≫ U)).app D := by
    apply uncurry_injective
    dsimp only [h₂]
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have h0 : (C ◁ SSet.ι₀) ≫ lift (snd C _ ≫ snd _ _) (lift (fst C _) (snd C _ ≫ fst _ _)) =
        leftCylinderEndpoint 0 (C ⊗ (Exc₀ : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint, SSet.comp_const]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    rw [h0, ← curry_arrowEndpoint, curry_uncurry, ← uncurry_natural_right]
    congr 1
    dsimp only [M]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, Category.assoc, Category.assoc,
      squareRightEdgeMap_arrowEndpoint_zero, ← Category.assoc (cofiberSequences D).ι,
      ← topEdge, ← Category.assoc s, hs, Category.id_comp]
    change Exc₀.ι ≫ evalFamily (Y := D) (f ≫ (pointedObjects C).ι) ≫
      (ihom C).map (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D) = _
    rw [evalFamily_comp_ihom_evalAtVertex]
    rfl
  have hh₂_1 : SSet.ι₁ ≫ h₂ = (θ ≫ φ) ≫ Exc₀.ι := by
    apply uncurry_injective
    dsimp only [h₂]
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have h1 : (C ◁ SSet.ι₁) ≫ lift (snd C _ ≫ snd _ _) (lift (fst C _) (snd C _ ≫ fst _ _)) =
        leftCylinderEndpoint 1 (C ⊗ (Exc₀ : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint, SSet.comp_const]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    rw [h1, ← curry_arrowEndpoint, curry_uncurry, ← uncurry_natural_right]
    congr 1
    rw [hθφ_ι]
    dsimp only [M]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, Category.assoc, Category.assoc,
      squareRightEdgeMap_arrowEndpoint_one]
    change Exc₀.ι ≫ evalFamily (Y := D) (f ≫ (pointedObjects C).ι) ≫
      (ihom C).map (cofiberFunctor s) = _
    rw [← evalFamily_comp_pre_left, Category.assoc, ← (pre f).naturality (cofiberFunctor s),
      ← Category.assoc]
    rfl
  let H₂ : SSet.Homotopy (Exc₀.ι ≫ (pre (f ≫ U)).app D) ((θ ≫ φ) ≫ Exc₀.ι) :=
    mkHomotopy h₂ hh₂_0 hh₂_1
  obtain ⟨H, hH⟩ := exists_natTransHom_eq (natTransHom H₁ ≫ natTransHom H₂)
  have hAre : AreHomotopic Exc₀.ι ((θ ≫ φ) ≫ Exc₀.ι) := by
    refine areHomotopic_of_forall_isIso H fun Fv => ?_
    let eH := SliceClassification.homEdge H Fv
    have heH := simplicialHomotopy_component_yoneda H Fv
    refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (intervalEdge Fv ≫ H.h))) eH
      (by rw [Edge.mk'_edge, ← heH, Equiv.apply_symm_apply]) ?_
    change IsEquivalenceEdge (intervalEdge Fv ≫ H.h)
    rw [isEquivalenceEdge_iff_pointwise]
    intro x
    rw [← comp_evalAtVertex]
    have hcomp_v := homMk_homEdge_comp_of_natTransHom_comp hH.symm Fv
    have hcomp_x := congrArg (mapHomotopyCategory (evalAtVertex x D)).map hcomp_v
    rw [CategoryTheory.Functor.map_comp, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hcomp_x
    have hHev : ((SliceClassification.homEdge H Fv).map (evalAtVertex x D)).edge =
        SSet.yonedaEquiv ((intervalEdge Fv ≫ H.h) ≫ evalAtVertex x D) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact congrArg (· ≫ evalAtVertex x D) heH
    refine isIso_homMk_of_edge_eq ((SliceClassification.homEdge H Fv).map (evalAtVertex x D))
      (Edge.mk' _) hHev ?_
    rw [← hcomp_x]
    let F : C ⟶ D := (functionSpaceVertexEquiv C D).symm Fv.1
    have hFv_mem : Fv.1 ∈ (excisiveFunctors C D ⊓ fullSubcategory ((ihom C).obj D) fun z =>
        let G := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv z)
        ∀ i, IsInitial C i → IsFinal D (G.app (op ⦋0⦌) i)).obj (op ⦋0⦌) := hExc₀_eq ▸ Fv.2
    have hFe : IsExcisive F := (mem_fullSubcategory_obj_zero _ _).1 hFv_mem.1
    have hF0 : ∀ i, IsInitial C i → IsFinal D (F.app (op ⦋0⦌) i) :=
      (mem_fullSubcategory_obj_zero _ _).1 hFv_mem.2
    have hEvF : lift (𝟙 C) (SSet.const Fv.1) ≫ (ihom.ev C).app D = F := by
      have h1 : lift (𝟙 C) (SSet.const Fv.1) =
          lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫
            (C ◁ (SSet.const Fv.1 : (Δ[0] : SSet.{u}) ⟶ _)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      have h2 : (SSet.const Fv.1 : (Δ[0] : SSet.{u}) ⟶ _) =
          (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
            stdSimplex.isTerminalObj₀).inv ≫ curry' F := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        exact (Equiv.apply_symm_apply (functionSpaceVertexEquiv C D) Fv.1).symm
      rw [h1, Category.assoc, h2, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have hev : (C ◁ curry' F) ≫ (ihom.ev C).app D = (ρ_ C).hom ≫ F :=
        uncurry_curry ((ρ_ C).hom ≫ F)
      rw [hev, ← Category.assoc]
      have h3 : (lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫
          (C ◁ (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
            stdSimplex.isTerminalObj₀).inv)) ≫ (ρ_ C).hom = 𝟙 C := by
        have hinv : lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫
            (C ◁ (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
              stdSimplex.isTerminalObj₀).inv) = (ρ_ C).inv := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
        rw [hinv, Iso.inv_hom_id]
      rw [← Category.assoc _ (ρ_ C).hom F, h3, Category.id_comp]
    have hH1_edge : ((SliceClassification.homEdge H₁ Fv).map (evalAtVertex x D)).edge =
        ((η.component x).map F).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda H₁ Fv]
      change (intervalEdge Fv ≫ h₁) ≫ evalAtVertex x D = _
      rw [Category.assoc, comp_evalAtVertex, uncurry_curry, ← Category.assoc]
      have hl : (intervalEdge Fv ≫ lift (SSet.const x) (𝟙 _)) ≫
          lift (lift (fst C _) (snd C _ ≫ snd _ _) ≫ η.h) (snd C _ ≫ fst _ _ ≫ Exc₀.ι) =
          (intervalEdge x ≫ η.h) ≫ lift (𝟙 C) (SSet.const Fv.1) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
          rw [← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ η.h) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp [intervalEdge, SSet.comp_const]
        · simp [intervalEdge, SSet.comp_const]
      rw [← Category.assoc _ _ ((ihom.ev C).app D), hl, Category.assoc, hEvF, ← η.component_yoneda x]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    let σ_fx := (functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) D).symm
      ((s ≫ (cofiberSequences D).ι).app (op ⦋0⦌)
        (((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) (f.app (op ⦋0⦌) x)))
    let r_fx := Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ_fx))
    have hH2_edge : ((SliceClassification.homEdge H₂ Fv).map (evalAtVertex x D)).edge = r_fx.edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda H₂ Fv]
      change (intervalEdge Fv ≫ h₂) ≫ evalAtVertex x D =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ_fx))
      rw [Equiv.symm_apply_apply, Category.assoc, comp_evalAtVertex, uncurry_curry, ← Category.assoc]
      have hM_app : (M.app (op ⦋0⦌) Fv) = functionSpaceVertexEquiv C ((ihom (Δ[1] : SSet.{u})).obj D)
          ((f ≫ (pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F) ≫
            s ≫ (cofiberSequences D).ι ≫ squareRightEdgeMap D) := by
        dsimp only [M]
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
          ConcreteCategory.comp_apply]
        have hF_eq : Exc₀.ι.app (op ⦋0⦌) Fv = functionSpaceVertexEquiv C D F :=
          (Equiv.apply_symm_apply _ _).symm
        rw [hF_eq, evalFamily_app, functionSpaceVertexEquiv_post]
        simp only [Category.assoc]
      have hMx : ((functionSpaceVertexEquiv C ((ihom (Δ[1] : SSet.{u})).obj D)).symm
          (M.app (op ⦋0⦌) Fv)).app (op ⦋0⦌) x =
          functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D
            (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ σ_fx) := by
        rw [hM_app, Equiv.symm_apply_apply]
        rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
        rfl
      rw [← Category.assoc _ _ (uncurry (uncurry M)), eval_uncurry_uncurry M Fv x, hMx,
        Equiv.symm_apply_apply]
    have h1 := homMk_eq_of_edge_eq ((SliceClassification.homEdge H₁ Fv).map (evalAtVertex x D))
      ((η.component x).map F) hH1_edge
    have h2 := homMk_eq_of_edge_eq ((SliceClassification.homEdge H₂ Fv).map (evalAtVertex x D))
      r_fx hH2_edge
    change IsIso (homMk ((SliceClassification.homEdge H₁ Fv).map (evalAtVertex x D)) ≫
      homMk ((SliceClassification.homEdge H₂ Fv).map (evalAtVertex x D)))
    rw [h1, h2]
    have hiso := direction2_component_isIso hC ht hD hf η hη s hs hFe hF0 x
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [← Category.assoc (eqToHom _) (homMk r_fx) (eqToHom _),
      ← Category.assoc (homMk ((η.component x).map F)) (eqToHom _ ≫ homMk r_fx) (eqToHom _)]
    infer_instance
  refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι hExc₀_full ?_
  change AreHomotopic (𝟙 (Exc₀ : SSet.{u}) ≫ Exc₀.ι) ((θ ≫ φ) ≫ Exc₀.ι)
  simpa only [Category.id_comp] using hAre

/-! ### Higher Algebra, Lemma 1.4.2.19 -/

/-- Higher Algebra, Lemma 1.4.2.19 (p. 146). Suppose that `C` admits finite colimits and has a
final object, and that `D` is stable. Precomposition with a left adjoint `f : C ⟶ C∗` to the
forgetful functor from pointed objects of `C` induces a categorical equivalence from reduced
excisive functors on `C∗` to excisive functors on `C` taking initial objects to final objects of
`D`. -/
theorem excisionAlongFreePointing :
    ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
      AdmitsFiniteColimits C → (∃ t, IsFinal C t) → IsStableQuasicategory D →
      ∀ f : C ⟶ (pointedObjects C : SSet.{u}), IsQuasicategoryLeftAdjoint f (pointedObjectsTarget C) →
        let Exc₀ := excisiveFunctors C D ⊓ fullSubcategory ((ihom C).obj D) fun x =>
          let F := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)
          ∀ i, IsInitial C i → IsFinal D (F.app (op ⦋0⦌) i)
        let E := reducedExcisiveFunctors (pointedObjects C) D
        ∃ φ : (E : SSet.{u}) ⟶ (Exc₀ : SSet.{u}),
          φ ≫ Exc₀.ι = E.ι ≫ (pre f).app D ∧ SimplicialMap.IsCategoricalEquivalence φ := by
  intro C D _ _ hC ht hD f hf Exc₀ E
  let : (pointedObjects C : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory]; infer_instance
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : ((ihom (pointedObjects C : SSet.{u})).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hExc₀_eq : Exc₀ = fullSubcategory ((ihom C).obj D) _ :=
    inf_fullSubcategory_eq_fullSubcategory _ _
  have hE_eq : E = fullSubcategory ((ihom (pointedObjects C : SSet.{u})).obj D) _ :=
    inf_fullSubcategory_eq_fullSubcategory _ _
  let : (Exc₀ : SSet.{u}).Quasicategory := by rw [hExc₀_eq]; infer_instance
  let : (E : SSet.{u}).Quasicategory := by rw [hE_eq]; infer_instance
  -- Step 1: Lift `E.ι ≫ (pre f).app D` to `φ : E ⟶ Exc₀`.
  have hφ_range : Subcomplex.range (E.ι ≫ (pre f).app D) ≤ Exc₀ := by
    refine le_inf ?_ ?_
    · refine range_le_fullSubcategory_of_vertices _ _ fun Gv => ?_
      obtain ⟨G, hG⟩ := (functionSpaceVertexEquiv (pointedObjects C : SSet.{u}) D).surjective Gv.1
      have hGe : IsExcisive G := by
        have h := (mem_fullSubcategory_obj_zero _ _).1 Gv.2.1
        change IsExcisive ((functionSpaceVertexEquiv _ D).symm Gv.1) at h
        rwa [← hG, Equiv.symm_apply_apply] at h
      change IsExcisive ((functionSpaceVertexEquiv C D).symm (((pre f).app D).app (op ⦋0⦌) Gv.1))
      rw [← hG, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      intro σ hσ
      have hσf : IsPushoutSquare (σ ≫ f) := by
        unfold IsPushoutSquare at hσ ⊢
        simpa only [Category.assoc] using hf.isColimitDiagram_comp _ hσ
      simpa only [Category.assoc] using hGe (σ ≫ f) hσf
    · refine range_le_fullSubcategory_of_vertices _ _ fun Gv => ?_
      obtain ⟨G, hG⟩ := (functionSpaceVertexEquiv (pointedObjects C : SSet.{u}) D).surjective Gv.1
      have hGr : IsReduced G := by
        have h := (mem_fullSubcategory_obj_zero _ _).1 Gv.2.2
        change IsReduced ((functionSpaceVertexEquiv _ D).symm Gv.1) at h
        rwa [← hG, Equiv.symm_apply_apply] at h
      change ∀ i, IsInitial C i →
        IsFinal D (((functionSpaceVertexEquiv C D).symm (((pre f).app D).app (op ⦋0⦌) Gv.1)).app (op ⦋0⦌) i)
      rw [← hG, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      intro i hi
      have hfi_init : IsInitial (pointedObjects C : SSet.{u}) (f.app (op ⦋0⦌) i) := by
        rw [isInitial_iff_isColimitDiagram_empty]
        have h0 := hf.isColimitDiagram_comp _ ((isInitial_iff_isColimitDiagram_empty i).1 hi)
        have hEq : ((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
            SSet.const i) ≫ f =
            (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
              SSet.const (f.app (op ⦋0⦌) i) := by
          rw [Category.assoc, SSet.const_comp]
        exact hEq ▸ h0
      have hfi_zero : IsZero (pointedObjects C : SSet.{u}) (f.app (op ⦋0⦌) i) :=
        isZero_of_isInitial (exists_isZeroObject_pointedObjects ht) hfi_init
      exact hGr _ hfi_zero.2
  let φ : (E : SSet.{u}) ⟶ (Exc₀ : SSet.{u}) := Subcomplex.lift (E.ι ≫ (pre f).app D) hφ_range
  have hφ : φ ≫ Exc₀.ι = E.ι ≫ (pre f).app D := Subcomplex.lift_ι _ _
  -- Step 2: Construct the homotopy inverse `θ` using `cofiberReduction`.
  have hDs : IsStable D := .of_isStableQuasicategory hD
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_topEdge hDs.1 hDs.hasCofiber)
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f
    (pointedObjectsTarget C)).1 hf
  obtain ⟨ε, hε⟩ := exists_natTransHom_eq hη.counit
  let θ : (Exc₀ : SSet.{u}) ⟶ (E : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left ≫ cofiberReduction C hD s hs
  have h1 : AreHomotopic (φ ≫ θ) (𝟙 (E : SSet.{u})) :=
    direction1_areHomotopic hC ht hD hf η hη ε hε s hs inf_le_left hφ
  have h2 : AreHomotopic (θ ≫ φ) (𝟙 (Exc₀ : SSet.{u})) :=
    (direction2_areHomotopic hC ht hD hf η hη s hs rfl hφ).symm
  refine ⟨φ, hφ, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences φ ?_⟩
  rw [SSet.categoricalEquivalences_iff_exists_inverse]
  exact ⟨θ, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h2⟩

end HigherAlgebra.Excision
