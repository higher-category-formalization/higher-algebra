module

public import HigherAlgebra.FiniteSpaces.Defs
public import HigherAlgebra.Spectra.Defs
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Spectra.Stability
public import HigherAlgebra.Stable.ShiftFunctors
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.PresheafPresentability
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Excision.ConstantFinal
import HigherAlgebra.Excision.Evaluation
import HigherAlgebra.Excision.FilteredColimits
import HigherAlgebra.Excision.Reflective
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.FiniteSpaces.CompactObjects
import HigherAlgebra.FiniteSpaces.Smallness
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.PushoutCoproduct
import HigherAlgebra.Limits.Rectangles
import HigherAlgebra.Limits.SquareCancellation
import HigherAlgebra.Limits.SquareInvariance
import HigherAlgebra.Pointed.CofiberChoices
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.TriangleRectangles
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.PointedObjects.Colimits
import HigherAlgebra.PointedObjects.Free
import HigherAlgebra.Quasicategories.ContractibleMappingSpaces
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Spectra.ExactLift
import HigherAlgebra.Spectra.ShiftedEvaluation
import HigherAlgebra.Stable.AdditiveHomotopyCategory
import HigherAlgebra.Stable.FiberSequences
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HomExactness
import HigherAlgebra.Stable.OrthogonalObjects
import HigherAlgebra.Stable.SuspensionEquivalence
import HigherAlgebra.Stable.SuspensionObjects
import HigherAlgebra.Stable.Triangulated
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ColimitClosure
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.FreeCocompletionProperty
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherToposTheory.Chapter6.InfinityConnectiveFiniteLimits
import HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.PointedObjectsFibration
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter7.ClosedComplementSubtopos
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.EilenbergMacLaneGroupObjects
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PointedObjects
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.ToposShape.PointInitiality
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Detection of zero objects and isomorphisms in spectra by the sphere spectrum

We establish two detection results for spectrum objects:

1. A spectrum object `E : pointedFiniteSpaces ⟶ D` is zero if its values on all
   iterated suspensions `Σ^m S^0` (`m : ℕ`) of the zero-sphere are final in `D`.
2. In the presentable stable quasicategory `Sp = spectrumObjects spaces`, the sphere
   spectrum `𝕊 = L(*)` (where `L ⊣ Ω∞`) and all of its integer shifts `𝕊[n]` are compact
   objects that jointly detect zero objects and isomorphisms in the homotopy category.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Limits
open HigherAlgebra.Pointed HigherAlgebra.PointedObjects HigherAlgebra.Quasicategories
open HigherAlgebra.Stable
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial IsKappaSmall IsPointed IsZero arrowEndpoint
    exists_edge_of_homotopyCategory_hom leftCylinderEndpoint leftMappingSpace)
open SSet.HomotopyCategory (mk homMk objEquiv)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Spectra

section PullbackFinalHelpers

/-- In a pullback square, if the corners `(0,0)`, `(1,0)`, and `(1,1)` are final, then `(0,1)`
is also final. -/
private theorem isFinal_zero_one_of_isPullbackSquare {D : SSet.{u}} [D.Quasicategory]
    {τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D} (hτ : IsPullbackSquare τ)
    (h00 : IsFinal D (τ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
    (h10 : IsFinal D (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h11 : IsFinal D (τ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsFinal D (τ.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
  obtain ⟨_, p, g, _, hSq⟩ := exists_isSquareWithSides τ
  obtain ⟨t10⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 h10).isTerminal_homotopyCategory
  obtain ⟨t11⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 h11).isTerminal_homotopyCategory
  have hgIso : IsIso (homMk g) := by
    have hEq : homMk g = (t10.uniqueUpToIso t11).hom := t11.hom_ext _ _
    rw [hEq]
    exact (t10.uniqueUpToIso t11).isIso_hom
  have hBottom : IsEquivalenceEdge (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ τ) := by
    refine isIso_homMk_of_edge_eq g _ ?_ hgIso
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.mk'_edge, Equiv.symm_apply_apply]
    exact hSq.bottom
  have hTop : IsEquivalenceEdge (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ τ) :=
    (isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero τ hBottom).1 hτ
  have hpIso : IsIso (homMk p) := by
    refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv
      (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ τ))) p ?_ hTop
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.mk'_edge, Equiv.symm_apply_apply]
    exact hSq.top.symm
  exact isFinal_of_nonempty_iso h00 ⟨asIso (homMk p)⟩

/-- Iterated suspensions preserve pushout squares in `pointedFiniteSpaces`. -/
private theorem isPushoutSquare_comp_functorPow_suspension
    {a : (pointedFiniteSpaces.{v} : SSet.{v + 1}) ⟶
      (ihom ((Δ[1] : SSet.{v + 1}) ⊗ Δ[1])).obj (pointedFiniteSpaces.{v} : SSet.{v + 1})}
    (ha : IsSuspensionSection a)
    {σ : (Δ[1] : SSet.{v + 1}) ⊗ Δ[1] ⟶ (pointedFiniteSpaces.{v} : SSet.{v + 1})}
    (hσ : IsPushoutSquare σ) (m : ℕ) :
    IsPushoutSquare (σ ≫ functorPow (suspension a) m) := by
  let : (pointedFiniteSpaces.{v} : SSet.{v + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  have hPushP : AdmitsPushouts (pointedFiniteSpaces.{v} : SSet.{v + 1}) :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).1
      admitsFiniteColimits_pointedFiniteSpaces).2
  have hCof := hasCofiber_of_admitsPushouts isPointed_pointedFiniteSpaces hPushP
  induction m with
  | zero =>
    change IsPushoutSquare (σ ≫ 𝟙 _)
    rwa [Category.comp_id]
  | succ m ih =>
    have hsucc : functorPow (suspension a) (m + 1) = functorPow (suspension a) m ≫ suspension a :=
      Function.iterate_succ_apply' (fun G ↦ G ≫ suspension a) m (𝟙 _)
    rw [hsucc, ← Category.assoc]
    unfold IsPushoutSquare at ih ⊢
    rw [← Category.assoc]
    exact ha.isColimitDiagram_comp isPointed_pointedFiniteSpaces hCof _ ih

/-- Iterated suspensions preserve zero objects in `pointedFiniteSpaces`. -/
private theorem isZero_app_functorPow_suspension
    {a : (pointedFiniteSpaces.{v} : SSet.{v + 1}) ⟶
      (ihom ((Δ[1] : SSet.{v + 1}) ⊗ Δ[1])).obj (pointedFiniteSpaces.{v} : SSet.{v + 1})}
    (ha : IsSuspensionSection a)
    {x : (pointedFiniteSpaces.{v} : SSet.{v + 1}) _⦋0⦌}
    (hx : IsZero (pointedFiniteSpaces.{v} : SSet.{v + 1}) x) (m : ℕ) :
    IsZero (pointedFiniteSpaces.{v} : SSet.{v + 1})
      ((functorPow (suspension a) m).app (op ⦋0⦌) x) := by
  let : (pointedFiniteSpaces.{v} : SSet.{v + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  have hPushP : AdmitsPushouts (pointedFiniteSpaces.{v} : SSet.{v + 1}) :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).1
      admitsFiniteColimits_pointedFiniteSpaces).2
  have hCof := hasCofiber_of_admitsPushouts isPointed_pointedFiniteSpaces hPushP
  induction m with
  | zero => exact hx
  | succ m ih =>
    have hsucc : functorPow (suspension a) (m + 1) = functorPow (suspension a) m ≫ suspension a :=
      Function.iterate_succ_apply' (fun G ↦ G ≫ suspension a) m (𝟙 _)
    rw [hsucc]
    exact ha.isZero_app isPointed_pointedFiniteSpaces hCof ih

private theorem exists_edge_mk {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : mk x ⟶ mk y) : ∃ e : Edge x y, homMk e = f := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom f
  exact ⟨Edge.mk e.edge e.src_eq e.tgt_eq, he⟩

private theorem homMk_eq_of_edge_eq {C : SSet.{u}} [C.Quasicategory]
    {x₁ y₁ x₂ y₂ : C _⦋0⦌} (u : Edge x₁ y₁) (v : Edge x₂ y₂)
    (hx : x₁ = x₂) (hy : y₁ = y₂) (he : u.edge = v.edge) :
    homMk u = eqToHom (congrArg mk hx) ≫ homMk v ≫ eqToHom (congrArg mk hy.symm) := by
  subst hx; subst hy; cases Edge.ext he; simp

private theorem homMk_ofEq {C : SSet.{u}} [C.Quasicategory]
    {x₁ y₁ x₂ y₂ : C _⦋0⦌} (e : Edge x₁ y₁) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    homMk (e.ofEq hx hy) = eqToHom (congrArg mk hx.symm) ≫ homMk e ≫ eqToHom (congrArg mk hy) := by
  subst hx; subst hy; cases e; simp [Edge.ofEq]; rfl

private theorem yonedaEquiv_symm_edge_app_zero {S : SSet.{u}} {x y : S _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
  have h := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e.edge) (1 : Fin 2)
  rw [Equiv.apply_symm_apply, e.src_eq] at h
  exact (congrArg ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)) (by
    apply stdSimplex.obj₀Equiv.injective; decide)).trans h

private theorem yonedaEquiv_symm_edge_app_one {S : SSet.{u}} {x y : S _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
  have h := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e.edge) (0 : Fin 2)
  rw [Equiv.apply_symm_apply, e.tgt_eq] at h
  exact (congrArg ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)) (by
    apply stdSimplex.obj₀Equiv.injective; decide)).trans h

private theorem δ₁_yonedaEquiv {S : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ S) :
    S.δ 1 (SSet.yonedaEquiv f) = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg (f.app (op ⦋0⦌)) (by apply stdSimplex.obj₀Equiv.injective; decide)

private theorem δ₀_yonedaEquiv {S : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ S) :
    S.δ 0 (SSet.yonedaEquiv f) = f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg (f.app (op ⦋0⦌)) (by apply stdSimplex.obj₀Equiv.injective; decide)

private noncomputable def mapHomotopyCategory_mk {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) {x y : C _⦋0⦌} (f : mk x ⟶ mk y) :
    mk (F.app (op ⦋0⦌) x) ⟶ mk (F.app (op ⦋0⦌) y) :=
  (SSet.mapHomotopyCategory F).map f

private theorem adj_homEquiv_unit_mk {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (adj : SSet.mapHomotopyCategory F ⊣ SSet.mapHomotopyCategory G)
    (X : C _⦋0⦌) (Y : D _⦋0⦌) (f : mk (F.app (op ⦋0⦌) X) ⟶ mk Y) :
    (adj.homEquiv (mk X) (mk Y) f : mk X ⟶ mk (G.app (op ⦋0⦌) Y)) =
      (adj.unit.app (mk X) : mk X ⟶ mk (G.app (op ⦋0⦌) (F.app (op ⦋0⦌) X))) ≫
        (SSet.mapHomotopyCategory G).map f :=
  adj.homEquiv_unit (mk X) (mk Y) f

/-- If an object property on a quasicategory with finite colimits is closed under isomorphisms,
contains initial objects, and is stable under pushouts, then it is stable under all finite
colimits. -/
private theorem stableUnderColimitsOfShape_finite_of_initial_pushouts
    {C : SSet.{u}} [C.Quasicategory] (hFin : AdmitsFiniteColimits C)
    (T : ObjectProperty C.HomotopyCategory) [T.IsClosedUnderIsomorphisms]
    (hInit : ∀ x : C _⦋0⦌, IsInitial C x → T (mk x))
    (hPush : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ →
      T (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      T (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      T (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
      T (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    ∀ (K : SSet.{u}), K.Finite → StableUnderColimitsOfShape T K := by
  have hSpan : StableUnderColimitsOfShape T (Λ[2, 0] : SSet.{u}) := by
    refine stableUnderColimitsOfShape_iff.2 fun q hq hv ↦ ?_
    let q' : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C := q
    let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := horn20RightConeIsoSquare.inv ≫ q'
    have hσ : IsPushoutSquare σ := by
      unfold IsPushoutSquare
      change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ horn20RightConeIsoSquare.inv ≫ q')
      rwa [Iso.hom_inv_id_assoc]
    have hEdge01 : horn₂₀.ι₀₁.{u} ≫
        simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ q' =
        LocalMorphismClasses.squareHorizontal 0 ≫ σ := by
      dsimp only [σ]
      rw [← LocalMorphismClasses.horn20_base_edges.1, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc]
    have hEdge02 : horn₂₀.ι₀₂.{u} ≫
        simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ q' =
        LocalMorphismClasses.squareVertical 0 ≫ σ := by
      dsimp only [σ]
      rw [← LocalMorphismClasses.horn20_base_edges.2, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc]
    let k0 : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
      horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let k1 : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
      horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    let k2 : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
      horn₂₀.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    have h00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) =
        (simplicialRightConeDiagram.app Λ[2, 0] ≫ q).app (op ⦋0⦌) k0 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hEdge01 (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)).symm
    have h10 : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) =
        (simplicialRightConeDiagram.app Λ[2, 0] ≫ q).app (op ⦋0⦌) k1 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hEdge01 (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1)).symm
    have h01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) =
        (simplicialRightConeDiagram.app Λ[2, 0] ≫ q).app (op ⦋0⦌) k2 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hEdge02 (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1)).symm
    have hApex : colimitConeApex q = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
      have hInv := ConcreteCategory.congr_hom
        (NatTrans.congr_app (Iso.hom_inv_id horn20RightConeIsoSquare.{u}) (op ⦋0⦌))
        (simplicialRightConeVertex (Λ[2, 0] : SSet.{u}))
      have hInv' : horn20RightConeIsoSquare.{u}.inv.app (op ⦋0⦌) (squareShapeVertex 1 1) =
          simplicialRightConeVertex (Λ[2, 0] : SSet.{u}) := by
        rw [← LocalMorphismClasses.horn20RightConeIsoSquare_vertex]
        exact hInv
      change q'.app (op ⦋0⦌) (simplicialRightConeVertex (Λ[2, 0] : SSet.{u})) =
        q'.app (op ⦋0⦌) (horn20RightConeIsoSquare.{u}.inv.app (op ⦋0⦌) (squareShapeVertex 1 1))
      rw [hInv']
    rw [hApex]
    exact hPush σ hσ (h00 ▸ hv k0) (h10 ▸ hv k1) (h01 ▸ hv k2)
  intro K hK
  exact @stableUnderColimitsOfShape_of_finite C _ hFin T
    (fun {x y} e hx ↦ T.prop_of_iso e hx) hInit hSpan K hK

end PullbackFinalHelpers

section PointedBasepointHelpers

/-- Evaluating `arrowEndpoint S i` on a vertex `functionSpaceVertexEquiv Δ[1] S e` evaluates `e`
at vertex `i`. -/
private theorem arrowEndpoint_app_functionSpaceVertexEquiv {S : SSet.{u}} (i : Fin 2)
    (e : (Δ[1] : SSet.{u}) ⟶ S) :
    (arrowEndpoint S i).app (op ⦋0⦌) (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S e) =
      e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
  have h : arrowEndpoint S i = evalAtVertex (stdSimplex.obj₀Equiv.symm i) S := rfl
  rw [h, evalAtVertex_app_functionSpaceVertexEquiv]

/-- For a pointed object `Z` of `S` and a fixed final object `pt` of `S`, the basepoint morphism
`mk pt ⟶ mk (U Z)` in `S.HomotopyCategory`. -/
private noncomputable def baseptHom {S : SSet.{u}} [S.Quasicategory] {pt : S _⦋0⦌}
    (hpt : IsFinal S pt) (Z : (pointedObjects S : SSet.{u}) _⦋0⦌) :
    mk pt ⟶ mk ((pointedObjectsTarget S).app (op ⦋0⦌) Z) :=
  let e : (Δ[1] : SSet.{u}) ⟶ S := (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z.val
  let s : S _⦋0⦌ := (arrowEndpoint S 0).app (op ⦋0⦌) Z.val
  let t : S _⦋0⦌ := (pointedObjectsTarget S).app (op ⦋0⦌) Z
  have hs : IsFinal S s := isFinal_of_mem_pointedObjects Z.property
  let tPt := ((SimplicialMap.isHFinal_iff_isFinal pt).2 hpt).isTerminal_homotopyCategory.some
  let tS := ((SimplicialMap.isHFinal_iff_isFinal s).2 hs).isTerminal_homotopyCategory.some
  let eEdge : Edge s t := Edge.mk (SSet.yonedaEquiv e)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have h1 : (arrowEndpoint S 0).app (op ⦋0⦌) (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S e) =
          e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
        arrowEndpoint_app_functionSpaceVertexEquiv 0 e
      rw [Equiv.apply_symm_apply] at h1
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) = (arrowEndpoint S 0).app (op ⦋0⦌) Z.val
      rw [h1]
      exact congrArg (e.app (op ⦋0⦌)) (by apply stdSimplex.obj₀Equiv.injective; decide))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have h1 : (arrowEndpoint S 1).app (op ⦋0⦌) (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S e) =
          e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
        arrowEndpoint_app_functionSpaceVertexEquiv 1 e
      rw [Equiv.apply_symm_apply] at h1
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) = (arrowEndpoint S 1).app (op ⦋0⦌) Z.val
      rw [h1]
      exact congrArg (e.app (op ⦋0⦌)) (by apply stdSimplex.obj₀Equiv.injective; decide))
  (tPt.uniqueUpToIso tS).hom ≫ homMk eEdge

/-- Every morphism of pointed objects preserves the basepoint morphism in the homotopy category. -/
private theorem baseptHom_comp {S : SSet.{u}} [S.Quasicategory] {pt : S _⦋0⦌}
    (hpt : IsFinal S pt) {Z₁ Z₂ : (pointedObjects S : SSet.{u}) _⦋0⦌}
    (f : mk Z₁ ⟶ mk Z₂) :
    baseptHom hpt Z₁ ≫ (SSet.mapHomotopyCategory (pointedObjectsTarget S)).map f =
      baseptHom hpt Z₂ := by
  let : (pointedObjects S : SSet.{u}).Quasicategory := pointedObjects_quasicategory S
  obtain ⟨e, rfl⟩ := exists_edge_mk f
  let eArr : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj S :=
    SSet.yonedaEquiv.symm e.edge ≫ (pointedObjects S).ι
  let sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S := uncurry eArr
  obtain ⟨a, b, c, d, hSq⟩ := exists_isSquareWithSides sq
  have hComm := hSq.homMk_comp_eq
  have hs₁ : IsFinal S ((arrowEndpoint S 0).app (op ⦋0⦌) Z₁.val) :=
    isFinal_of_mem_pointedObjects Z₁.property
  have hs₂ : IsFinal S ((arrowEndpoint S 0).app (op ⦋0⦌) Z₂.val) :=
    isFinal_of_mem_pointedObjects Z₂.property
  have hLeft : SSet.yonedaEquiv.symm a.edge =
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₁.val := by
    rw [hSq.left]
    have h1 : SSet.ι₀ ≫ uncurry eArr =
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm (eArr.app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) := by
      apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).injective
      rw [Equiv.apply_symm_apply]
      exact (PresheafToposCotensors.curry_app_vertex (uncurry eArr) _).symm.trans (by
        rw [curry_uncurry])
    have h0 : eArr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = Z₁.val := by
      change ((pointedObjects S).ι.app (op ⦋0⦌)) ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = Z₁.val
      have hsrc : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = Z₁ := by
        have h2 := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e.edge) (1 : Fin 2)
        rw [show SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge) = e.edge from
          Equiv.apply_symm_apply _ _, e.src_eq] at h2
        exact (congrArg ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)) (by
          apply stdSimplex.obj₀Equiv.injective; decide)).trans h2
      rw [hsrc]
      rfl
    change SSet.ι₀ ≫ uncurry eArr = _
    rw [h1, h0]
  have hRight : SSet.yonedaEquiv.symm d.edge =
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₂.val := by
    rw [hSq.right]
    have h1 : SSet.ι₁ ≫ uncurry eArr =
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm (eArr.app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1)) := by
      apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).injective
      rw [Equiv.apply_symm_apply]
      exact (PresheafToposCotensors.curry_app_vertex (uncurry eArr) _).symm.trans (by
        rw [curry_uncurry])
    have h0 : eArr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = Z₂.val := by
      change ((pointedObjects S).ι.app (op ⦋0⦌)) ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1)) = Z₂.val
      have htgt : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = Z₂ := by
        have h2 := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e.edge) (0 : Fin 2)
        rw [show SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge) = e.edge from
          Equiv.apply_symm_apply _ _, e.tgt_eq] at h2
        exact (congrArg ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)) (by
          apply stdSimplex.obj₀Equiv.injective; decide)).trans h2
      rw [htgt]
      rfl
    change SSet.ι₁ ≫ uncurry eArr = _
    rw [h1, h0]
  have hBot : SSet.yonedaEquiv.symm c.edge = SSet.yonedaEquiv.symm (e.map (pointedObjectsTarget S)).edge := by
    rw [hSq.bottom, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    have hCur := LeanFormalizations.Quasicategories.curry_arrowEndpoint 1 (uncurry eArr)
    rw [curry_uncurry] at hCur
    exact hCur.symm
  let tPt := ((SimplicialMap.isHFinal_iff_isFinal pt).2 hpt).isTerminal_homotopyCategory.some
  let tS1 := ((SimplicialMap.isHFinal_iff_isFinal _).2 hs₁).isTerminal_homotopyCategory.some
  let tS2 := ((SimplicialMap.isHFinal_iff_isFinal _).2 hs₂).isTerminal_homotopyCategory.some
  have haEq : a.edge = SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₁.val) :=
    SSet.yonedaEquiv.symm.injective (hLeft.trans (Equiv.symm_apply_apply _ _).symm)
  have hdEq : d.edge = SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₂.val) :=
    SSet.yonedaEquiv.symm.injective (hRight.trans (Equiv.symm_apply_apply _ _).symm)
  have hcEq : c.edge = (e.map (pointedObjectsTarget S)).edge := SSet.yonedaEquiv.symm.injective hBot
  -- Deduce commutativity in `S.HomotopyCategory` using terminality of the source vertices.
  have hUmap : (SSet.mapHomotopyCategory (pointedObjectsTarget S)).map (homMk e) =
      homMk (e.map (pointedObjectsTarget S)) :=
    SSet.mapHomotopyCategory_map_homMk (pointedObjectsTarget S) e
  rw [hUmap]
  dsimp only [baseptHom]
  have haS : sq.app (op ⦋0⦌) (squareShapeVertex 0 0) = (arrowEndpoint S 0).app (op ⦋0⦌) Z₁.val := by
    have h1 := a.src_eq.symm.trans (congrArg (S.δ 1) haEq)
    refine h1.trans ?_
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h2 := arrowEndpoint_app_functionSpaceVertexEquiv 0
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₁.val)
    rw [Equiv.apply_symm_apply] at h2
    rw [h2]
    exact congrArg (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₁.val).app (op ⦋0⦌))
      (by apply stdSimplex.obj₀Equiv.injective; decide)
  have haT : sq.app (op ⦋0⦌) (squareShapeVertex 1 0) = (pointedObjectsTarget S).app (op ⦋0⦌) Z₁ := by
    have h1 := a.tgt_eq.symm.trans (congrArg (S.δ 0) haEq)
    refine h1.trans ?_
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h2 := arrowEndpoint_app_functionSpaceVertexEquiv 1
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₁.val)
    rw [Equiv.apply_symm_apply] at h2
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ _) = (arrowEndpoint S 1).app (op ⦋0⦌) Z₁.val
    rw [h2]
    exact congrArg (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₁.val).app (op ⦋0⦌))
      (by apply stdSimplex.obj₀Equiv.injective; decide)
  have hdS : sq.app (op ⦋0⦌) (squareShapeVertex 0 1) = (arrowEndpoint S 0).app (op ⦋0⦌) Z₂.val := by
    have h1 := d.src_eq.symm.trans (congrArg (S.δ 1) hdEq)
    refine h1.trans ?_
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h2 := arrowEndpoint_app_functionSpaceVertexEquiv 0
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₂.val)
    rw [Equiv.apply_symm_apply] at h2
    rw [h2]
    exact congrArg (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₂.val).app (op ⦋0⦌))
      (by apply stdSimplex.obj₀Equiv.injective; decide)
  have hdT : sq.app (op ⦋0⦌) (squareShapeVertex 1 1) = (pointedObjectsTarget S).app (op ⦋0⦌) Z₂ := by
    have h1 := d.tgt_eq.symm.trans (congrArg (S.δ 0) hdEq)
    refine h1.trans ?_
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h2 := arrowEndpoint_app_functionSpaceVertexEquiv 1
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₂.val)
    rw [Equiv.apply_symm_apply] at h2
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ _) = (arrowEndpoint S 1).app (op ⦋0⦌) Z₂.val
    rw [h2]
    exact congrArg (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₂.val).app (op ⦋0⦌))
      (by apply stdSimplex.obj₀Equiv.injective; decide)
  let eZ1 : Edge ((arrowEndpoint S 0).app (op ⦋0⦌) Z₁.val) ((pointedObjectsTarget S).app (op ⦋0⦌) Z₁) :=
    Edge.mk (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₁.val))
      (by
        rw [δ₁_yonedaEquiv]
        have h2 := arrowEndpoint_app_functionSpaceVertexEquiv 0
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₁.val)
        rw [Equiv.apply_symm_apply] at h2; exact h2.symm)
      (by
        rw [δ₀_yonedaEquiv]
        have h2 := arrowEndpoint_app_functionSpaceVertexEquiv 1
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₁.val)
        rw [Equiv.apply_symm_apply] at h2; exact h2.symm)
  let eZ2 : Edge ((arrowEndpoint S 0).app (op ⦋0⦌) Z₂.val) ((pointedObjectsTarget S).app (op ⦋0⦌) Z₂) :=
    Edge.mk (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₂.val))
      (by
        rw [δ₁_yonedaEquiv]
        have h2 := arrowEndpoint_app_functionSpaceVertexEquiv 0
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₂.val)
        rw [Equiv.apply_symm_apply] at h2; exact h2.symm)
      (by
        rw [δ₀_yonedaEquiv]
        have h2 := arrowEndpoint_app_functionSpaceVertexEquiv 1
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z₂.val)
        rw [Equiv.apply_symm_apply] at h2; exact h2.symm)
  have h1 := homMk_eq_of_edge_eq a eZ1 haS haT haEq
  have h2 := homMk_eq_of_edge_eq d eZ2 hdS hdT hdEq
  have h3 := homMk_eq_of_edge_eq c (e.map (pointedObjectsTarget S)) haT hdT hcEq
  rw [h1, h2, h3] at hComm
  have hFinalEq : (tPt.uniqueUpToIso tS1).hom ≫ eqToHom (congrArg mk haS.symm) ≫ homMk b ≫
      eqToHom (congrArg mk hdS) = (tPt.uniqueUpToIso tS2).hom :=
    tS2.hom_ext _ _
  change ((tPt.uniqueUpToIso tS1).hom ≫ homMk eZ1) ≫ homMk (e.map (pointedObjectsTarget S)) =
    (tPt.uniqueUpToIso tS2).hom ≫ homMk eZ2
  calc
    ((tPt.uniqueUpToIso tS1).hom ≫ homMk eZ1) ≫ homMk (e.map (pointedObjectsTarget S))
        = (tPt.uniqueUpToIso tS1).hom ≫ eqToHom (congrArg mk haS.symm) ≫
            ((eqToHom (congrArg mk haS) ≫ homMk eZ1 ≫ eqToHom (congrArg mk haT.symm)) ≫
              (eqToHom (congrArg mk haT) ≫ homMk (e.map (pointedObjectsTarget S)) ≫
                eqToHom (congrArg mk hdT.symm))) ≫ eqToHom (congrArg mk hdT) := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id]
    _ = (tPt.uniqueUpToIso tS1).hom ≫ eqToHom (congrArg mk haS.symm) ≫
          (homMk b ≫ (eqToHom (congrArg mk hdS) ≫ homMk eZ2 ≫ eqToHom (congrArg mk hdT.symm))) ≫
            eqToHom (congrArg mk hdT) := by rw [hComm]
    _ = ((tPt.uniqueUpToIso tS1).hom ≫ eqToHom (congrArg mk haS.symm) ≫ homMk b ≫
          eqToHom (congrArg mk hdS)) ≫ homMk eZ2 := by
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    _ = (tPt.uniqueUpToIso tS2).hom ≫ homMk eZ2 := by rw [hFinalEq]

/-- The sides of the opposite of a square are the reversed sides of the square. -/
private theorem isSquareWithSides_oppositeSquare {C : SSet.{u}} {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides σ xa xb ac bc) :
    IsSquareWithSides (oppositeSquare σ) (opEdge ac) (opEdge bc) (opEdge xa) (opEdge xb) := by
  have key {e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]} {y z : C _⦋0⦌} {f : Edge y z}
      (hf : SSet.yonedaEquiv.symm f.edge = e ≫ σ) :
      SSet.yonedaEquiv.symm (opEdge f).edge = oppositeEdge (e ≫ σ) := by
    rw [← hf]
    exact SSet.yonedaEquiv.injective rfl
  exact ⟨(key h.bottom).trans (SSet.yonedaEquiv.injective rfl),
    (key h.right).trans (SSet.yonedaEquiv.injective rfl),
    (key h.left).trans (SSet.yonedaEquiv.injective rfl),
    (key h.top).trans (SSet.yonedaEquiv.injective rfl)⟩

/-- A square whose left and right edges are isomorphisms in the homotopy category is a pullback
square. -/
private theorem isPullbackSquare_of_isIso_left_right {C : SSet.{u}} [C.Quasicategory]
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides σ xa xb ac bc) (hl : IsIso (homMk xa)) (hr : IsIso (homMk bc)) :
    IsPullbackSquare σ := by
  have hL : IsEquivalenceEdge (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ (β_ _ _).hom ≫ σ) := by
    refine isIso_homMk_of_edge_eq xa _ ?_ hl
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, h.left, ← Category.assoc]
    congr 1
  have hR : IsEquivalenceEdge (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ (β_ _ _).hom ≫ σ) := by
    refine isIso_homMk_of_edge_eq bc _ ?_ hr
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, h.right, ← Category.assoc]
    congr 1
  have hPbSwap : IsPullbackSquare ((β_ _ _).hom ≫ σ) :=
    (isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero _ hR).2 hL
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hPushSwap : IsPushoutSquare (oppositeSquare ((β_ _ _).hom ≫ σ)) :=
    (isPushoutSquare_oppositeSquare_iff ((β_ _ _).hom ≫ σ)).2 hPbSwap
  have hOpSwap : oppositeSquare ((β_ _ _).hom ≫ σ) = (β_ _ _).hom ≫ oppositeSquare σ := by
    ext n ⟨a, b⟩; rfl
  rw [hOpSwap, StronglySaturatedClasses.isPushoutSquare_braiding_iff] at hPushSwap
  exact (isPushoutSquare_oppositeSquare_iff σ).1 hPushSwap

/-- Lifting a morphism out of a pointed object `(pt → W)` to a pointed morphism when it respects
basepoints in the homotopy category. -/
private theorem exists_pointed_lift_of_basept_comm {S : SSet.{u}} [S.Quasicategory]
    {pt W : S _⦋0⦌} (hpt : IsFinal S pt) (inrPt : Edge pt W)
    (Z : (pointedObjects S : SSet.{u}) _⦋0⦌)
    (rMap : mk W ⟶ mk ((pointedObjectsTarget S).app (op ⦋0⦌) Z))
    (hBase : homMk inrPt ≫ rMap = baseptHom hpt Z) :
    let Wp : (pointedObjects S : SSet.{u}) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S (SSet.yonedaEquiv.symm inrPt.edge), by
        rw [PointedGroupEMDefinition.mem_pointedObjects_obj_zero_iff]
        change IsFinal S ((arrowEndpoint S 0).app (op ⦋0⦌)
          (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S (SSet.yonedaEquiv.symm inrPt.edge)))
        rw [arrowEndpoint_app_functionSpaceVertexEquiv, yonedaEquiv_symm_edge_app_zero]
        exact hpt⟩
    ∃ (hUWp : (pointedObjectsTarget S).app (op ⦋0⦌) Wp = W) (eK : Edge Wp Z),
      (SSet.mapHomotopyCategory (pointedObjectsTarget S)).map (homMk eK) =
        eqToHom (congrArg mk hUWp) ≫ rMap := by
  let P : SSet.{u} := (pointedObjects S : SSet.{u})
  let : P.Quasicategory := pointedObjects_quasicategory S
  let U : P ⟶ S := pointedObjectsTarget S
  let Wp : P _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S (SSet.yonedaEquiv.symm inrPt.edge), by
      rw [PointedGroupEMDefinition.mem_pointedObjects_obj_zero_iff]
      change IsFinal S ((arrowEndpoint S 0).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S (SSet.yonedaEquiv.symm inrPt.edge)))
      rw [arrowEndpoint_app_functionSpaceVertexEquiv, yonedaEquiv_symm_edge_app_zero]
      exact hpt⟩
  have hUWp : U.app (op ⦋0⦌) Wp = W := by
    change (arrowEndpoint S 1).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S (SSet.yonedaEquiv.symm inrPt.edge)) = W
    rw [arrowEndpoint_app_functionSpaceVertexEquiv, yonedaEquiv_symm_edge_app_one]
  let sZ := (arrowEndpoint S 0).app (op ⦋0⦌) Z.val
  have hsZ : IsFinal S sZ := isFinal_of_mem_pointedObjects Z.property
  obtain ⟨tPt⟩ := ((SimplicialMap.isHFinal_iff_isFinal pt).2 hpt).isTerminal_homotopyCategory
  obtain ⟨tSZ⟩ := ((SimplicialMap.isHFinal_iff_isFinal sZ).2 hsZ).isTerminal_homotopyCategory
  obtain ⟨eTop, heTop⟩ := exists_edge_mk (tPt.uniqueUpToIso tSZ).hom
  obtain ⟨eR, heR⟩ := exists_edge_mk rMap
  let eZ : Edge sZ (U.app (op ⦋0⦌) Z) :=
    Edge.mk (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z.val))
      (by
        rw [δ₁_yonedaEquiv]
        have h1 := arrowEndpoint_app_functionSpaceVertexEquiv 0
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z.val)
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm)
      (by
        rw [δ₀_yonedaEquiv]
        have h1 := arrowEndpoint_app_functionSpaceVertexEquiv 1
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Z.val)
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm)
  have hCommK : homMk inrPt ≫ homMk eR = homMk eTop ≫ homMk eZ := by
    rw [heR, heTop, hBase]
    dsimp only [baseptHom]
    have hT : (((SimplicialMap.isHFinal_iff_isFinal pt).2 hpt).isTerminal_homotopyCategory.some.uniqueUpToIso
        ((SimplicialMap.isHFinal_iff_isFinal sZ).2 hsZ).isTerminal_homotopyCategory.some).hom =
        (tPt.uniqueUpToIso tSZ).hom := tSZ.hom_ext _ _
    rw [hT]
  obtain ⟨sqK, hSqK⟩ := SliceClassification.exists_square_of_comp_eq inrPt eTop eR eZ hCommK
  have hLiftMem : SSet.Subcomplex.range (curry sqK) ≤ pointedObjects S := by
    rw [PointedGroupEMDefinition.pointedObjects_eq_fullSubcategory_isPointedObject S]
    refine range_le_fullSubcategory_of_vertices _ (curry sqK) fun v ↦ ?_
    have hv01 : v = stdSimplex.obj₀Equiv.symm 0 ∨ v = stdSimplex.obj₀Equiv.symm 1 := by
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hv01 with rfl | rfl
    · rw [PresheafToposCotensors.curry_app_vertex]
      have h0 : SSet.ι₀ ≫ sqK = SSet.yonedaEquiv.symm inrPt.edge := hSqK.left.symm
      change IsFinal S ((arrowEndpoint S 0).app (op ⦋0⦌) (functionSpaceVertexEquiv _ S (SSet.ι₀ ≫ sqK)))
      rw [h0]; exact isFinal_of_mem_pointedObjects Wp.property
    · rw [PresheafToposCotensors.curry_app_vertex]
      have h1 : SSet.ι₁ ≫ sqK = (functionSpaceVertexEquiv _ S).symm Z.val := by
        change CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sqK = _
        rw [← hSqK.right]
        exact Equiv.symm_apply_apply SSet.yonedaEquiv _
      change IsFinal S ((arrowEndpoint S 0).app (op ⦋0⦌) (functionSpaceVertexEquiv _ S (SSet.ι₁ ≫ sqK)))
      rw [h1, Equiv.apply_symm_apply]; exact hsZ
  let kMap : (Δ[1] : SSet.{u}) ⟶ P := SSet.Subcomplex.lift (curry sqK) hLiftMem
  have hkSrc : kMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = Wp := by
    apply Subtype.ext
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.Subcomplex.lift_ι (curry sqK) hLiftMem) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    change (kMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val =
      (curry sqK).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) at h1
    rw [h1, PresheafToposCotensors.curry_app_vertex]
    exact congrArg (functionSpaceVertexEquiv _ S) hSqK.left.symm
  have hkTgt : kMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = Z := by
    apply Subtype.ext
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.Subcomplex.lift_ι (curry sqK) hLiftMem) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 1)
    change (kMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).val =
      (curry sqK).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) at h1
    rw [h1, PresheafToposCotensors.curry_app_vertex]
    have hEq1 : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sqK =
        (functionSpaceVertexEquiv _ S).symm Z.val := by
      rw [← hSqK.right]
      exact Equiv.symm_apply_apply SSet.yonedaEquiv _
    change functionSpaceVertexEquiv _ S
      (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sqK) = Z.val
    rw [hEq1, Equiv.apply_symm_apply]
  let eK : Edge Wp Z := Edge.mk (SSet.yonedaEquiv kMap)
    ((δ₁_yonedaEquiv kMap).trans hkSrc)
    ((δ₀_yonedaEquiv kMap).trans hkTgt)
  refine ⟨hUWp, eK, ?_⟩
  rw [SSet.mapHomotopyCategory_map_homMk, ← heR]
  have hEqEdge : (eK.map U).edge = eR.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    have hSymmK : SSet.yonedaEquiv.symm eK.edge = kMap := Equiv.symm_apply_apply SSet.yonedaEquiv kMap
    rw [hSymmK,
      show kMap ≫ U = curry sqK ≫ LeanFormalizations.Quasicategories.arrowEndpoint S 1 by
        dsimp only [U, pointedObjectsTarget, kMap]
        exact SSet.Subcomplex.lift_ι_assoc (curry sqK) hLiftMem _,
      LeanFormalizations.Quasicategories.curry_arrowEndpoint 1 sqK, hSqK.bottom]
    rfl
  have h1 : homMk (eK.map U) = eqToHom (congrArg mk hUWp) ≫ homMk eR := by
    simpa only [eqToHom_refl, Category.comp_id] using homMk_eq_of_edge_eq (eK.map U) eR hUWp rfl hEqEdge
  exact h1

/-- If two squares `σ₀` and `β` share the same initial span `emp → Y, emp → pt`, `β` is a
pushout square, and the induced comparison map from the pushout vertex `W` of `β` to the target
vertex `V` of `σ₀` is an isomorphism in the homotopy category, then `σ₀` is also a pushout
square. -/
private theorem isPushoutSquare_of_isIso_coproduct_comparison {S : SSet.{u}} [S.Quasicategory]
    {emp Y pt W V : S _⦋0⦌} (hemp : IsInitial S emp)
    {eY : Edge emp Y} {ePt : Edge emp pt}
    {uY : Edge Y V} {bY : Edge pt V} {inlW : Edge Y W} {inrW : Edge pt W}
    {σ₀ β : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S}
    (hσ₀ : IsSquareWithSides σ₀ eY ePt uY bY)
    (hβ : IsPushoutSquare β)
    (hβSides : IsSquareWithSides β eY ePt inlW inrW)
    (rMap : mk W ⟶ mk V) (hIsoR : IsIso rMap)
    (hrInl : homMk inlW ≫ rMap = homMk uY) (hrInr : homMk inrW ≫ rMap = homMk bY) :
    IsPushoutSquare σ₀ := by
  let : S.op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨hcβ⟩ := nonempty_isColimit_binaryCofan hβ hβSides hemp
  have hO := isSquareWithSides_oppositeSquare hσ₀
  have hR := isSquareWithSides_oppositeSquare hβSides
  have hR' : IsPullbackSquare (oppositeSquare β) := (isPullbackSquare_oppositeSquare_iff β).2 hβ
  obtain ⟨xy, L, hL, hxy, hPbIff⟩ := exists_isSquareWithSides_of_paste hO hR hR' (by
    rw [SSet.HomotopyCategory.homMk_id, Category.id_comp])
  obtain ⟨xyS, hxyS⟩ := (ToposShape.opHomEquiv W V).surjective (homMk xy)
  have hxyEq : xyS = rMap := by
    apply BinaryCofan.IsColimit.hom_ext hcβ
    · change homMk inlW ≫ xyS = homMk inlW ≫ rMap
      rw [hrInl]
      apply (ToposShape.opHomEquiv Y V).injective
      rw [ToposShape.opHomEquiv_comp, hxyS, ToposShape.opHomEquiv_homMk, ToposShape.opHomEquiv_homMk]
      exact hxy
    · change homMk inrW ≫ xyS = homMk inrW ≫ rMap
      rw [hrInr]
      have hCommL := hL.homMk_comp_eq
      rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hCommL
      apply (ToposShape.opHomEquiv pt V).injective
      rw [ToposShape.opHomEquiv_comp, hxyS, ToposShape.opHomEquiv_homMk, ToposShape.opHomEquiv_homMk]
      exact hCommL
  have hxyIso : IsIso (homMk xy) := by
    rw [← hxyS, hxyEq]
    exact ⟨⟨ToposShape.opHomEquiv _ _ (inv rMap),
      by rw [← ToposShape.opHomEquiv_comp, IsIso.inv_hom_id]; exact ToposShape.opHomEquiv_id _,
      by rw [← ToposShape.opHomEquiv_comp, IsIso.hom_inv_id]; exact ToposShape.opHomEquiv_id _⟩⟩
  have hLPb : IsPullbackSquare L :=
    isPullbackSquare_of_isIso_left_right hL hxyIso (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
  exact (isPullbackSquare_oppositeSquare_iff σ₀).1 (hPbIff.1 hLPb)

/-- For any object `Y` of a quasicategory `S` with pushouts, initial object, and final object, the
free pointed object `F(Y)` has underlying object `Y ⊔ pt` witnessed by a pushout square
`emp → Y, pt → U(F Y)` whose legs represent the adjunction unit and basepoint. -/
private theorem exists_freePointed_unit_pushout {S : SSet.{u}} [S.Quasicategory]
    (hPushS : AdmitsPushouts S)
    {F : S ⟶ (pointedObjects S : SSet.{u})}
    (adj : SSet.mapHomotopyCategory F ⊣ SSet.mapHomotopyCategory (pointedObjectsTarget S))
    {pt emp : S _⦋0⦌} (hpt : IsFinal S pt) (hemp : IsInitial S emp)
    (ePt : Edge emp pt) (Y : S _⦋0⦌) :
    let U : (pointedObjects S : SSet.{u}) ⟶ S := pointedObjectsTarget S
    ∃ (α : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S)
      (eY : Edge emp Y)
      (uY : Edge Y (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) Y)))
      (bY : Edge pt (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) Y))),
      IsPushoutSquare α ∧ IsSquareWithSides α eY ePt uY bY ∧
      homMk uY = adj.unit.app (mk Y) ∧ homMk bY = baseptHom hpt (F.app (op ⦋0⦌) Y) := by
  let P : SSet.{u} := (pointedObjects S : SSet.{u})
  let : P.Quasicategory := pointedObjects_quasicategory S
  obtain ⟨eY0, hY1, hY0⟩ := hemp.exists_hom Y
  let eY : Edge emp Y := Edge.mk eY0 hY1 hY0
  obtain ⟨hInitEmp⟩ := ((SimplicialMap.isHInitial_iff_isInitial emp).2 hemp).isInitial_homotopyCategory
  let ηY : mk Y ⟶ mk ((pointedObjectsTarget S).app (op ⦋0⦌) (F.app (op ⦋0⦌) Y)) :=
    adj.unit.app (mk Y)
  obtain ⟨uY, huY⟩ := exists_edge_mk ηY
  obtain ⟨bY, hbY⟩ := exists_edge_mk (baseptHom hpt (F.app (op ⦋0⦌) Y))
  obtain ⟨σ₀, hσ₀⟩ := SliceClassification.exists_square_of_comp_eq eY ePt uY bY (hInitEmp.hom_ext _ _)
  obtain ⟨r, hrDiag, _⟩ := hPushS (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
    horn20RightConeIsoSquare.hom ≫ σ₀)
  let β : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S := horn20RightConeIsoSquare.inv ≫ r
  have hβ : IsPushoutSquare β := by unfold IsPushoutSquare; rwa [Iso.hom_inv_id_assoc]
  obtain ⟨fβ, gβ, inlβ, inrβ, hβSides⟩ := exists_isSquareWithSides β
  have hHorn : simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ β =
      simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ σ₀ := by
    dsimp only [β]
    rw [Iso.hom_inv_id_assoc]
    exact hrDiag
  have hβSpan : SSet.ι₀ ≫ β = SSet.ι₀ ≫ σ₀ ∧
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ β =
        leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ σ₀ := by
    have hH0 : LocalMorphismClasses.squareHorizontal 0 = SSet.ι₀.{u} := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [LocalMorphismClasses.squareHorizontal, SSet.ι₀]
    have hV0 : LocalMorphismClasses.squareVertical 0 = leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [LocalMorphismClasses.squareVertical, leftCylinderEndpoint]
    refine ⟨?_, ?_⟩
    · calc
        SSet.ι₀ ≫ β = (horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom) ≫ β := by
          rw [LocalMorphismClasses.horn20_base_edges.1, hH0]
        _ = horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ β := by
          simp only [Category.assoc]
        _ = horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ σ₀ := by
          rw [hHorn]
        _ = (horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom) ≫ σ₀ := by
          simp only [Category.assoc]
        _ = SSet.ι₀ ≫ σ₀ := by rw [LocalMorphismClasses.horn20_base_edges.1, hH0]
    · calc
        leftCylinderEndpoint 0 Δ[1] ≫ β
            = (horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom) ≫ β := by
          rw [LocalMorphismClasses.horn20_base_edges.2, hV0]
        _ = horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ β := by
          simp only [Category.assoc]
        _ = horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ σ₀ := by
          rw [hHorn]
        _ = (horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom) ≫ σ₀ := by
          simp only [Category.assoc]
        _ = leftCylinderEndpoint 0 Δ[1] ≫ σ₀ := by rw [LocalMorphismClasses.horn20_base_edges.2, hV0]
  have hβC : β.app (op ⦋0⦌) (squareShapeVertex 0 0) = emp ∧
      β.app (op ⦋0⦌) (squareShapeVertex 1 0) = Y ∧
      β.app (op ⦋0⦌) (squareShapeVertex 0 1) = pt := by
    have h00 := ConcreteCategory.congr_hom (NatTrans.congr_app hβSpan.1 (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    have h10 := ConcreteCategory.congr_hom (NatTrans.congr_app hβSpan.1 (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 1)
    have h01 := ConcreteCategory.congr_hom (NatTrans.congr_app hβSpan.2 (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 1)
    exact ⟨h00.trans hσ₀.corners.1, h10.trans hσ₀.corners.2.1, h01.trans hσ₀.corners.2.2.1⟩
  let W := β.app (op ⦋0⦌) (squareShapeVertex 1 1)
  let inlY : Edge Y W := inlβ.ofEq hβC.2.1 rfl
  let inrPt : Edge pt W := inrβ.ofEq hβC.2.2 rfl
  have hβSides' : IsSquareWithSides β eY ePt inlY inrPt :=
    ⟨hσ₀.left.trans hβSpan.1.symm, hσ₀.top.trans hβSpan.2.symm, hβSides.bottom, hβSides.right⟩
  obtain ⟨hcβ⟩ := nonempty_isColimit_binaryCofan hβ hβSides' hemp
  let Wp : P _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S (SSet.yonedaEquiv.symm inrPt.edge), by
      rw [PointedGroupEMDefinition.mem_pointedObjects_obj_zero_iff]
      change IsFinal S ((arrowEndpoint S 0).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S (SSet.yonedaEquiv.symm inrPt.edge)))
      rw [arrowEndpoint_app_functionSpaceVertexEquiv, yonedaEquiv_symm_edge_app_zero]
      exact hpt⟩
  have hUWp : (pointedObjectsTarget S).app (op ⦋0⦌) Wp = W := by
    change (arrowEndpoint S 1).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S (SSet.yonedaEquiv.symm inrPt.edge)) = W
    rw [arrowEndpoint_app_functionSpaceVertexEquiv, yonedaEquiv_symm_edge_app_one]
  let j : mk (F.app (op ⦋0⦌) Y) ⟶ mk Wp :=
    (adj.homEquiv (mk Y) (mk Wp)).symm (homMk inlY ≫ eqToHom (congrArg mk hUWp.symm))
  let Uj0 : mk ((pointedObjectsTarget S).app (op ⦋0⦌) (F.app (op ⦋0⦌) Y)) ⟶
      mk ((pointedObjectsTarget S).app (op ⦋0⦌) Wp) :=
    mapHomotopyCategory_mk (pointedObjectsTarget S) j
  let Uj : mk ((pointedObjectsTarget S).app (op ⦋0⦌) (F.app (op ⦋0⦌) Y)) ⟶ mk W :=
    Uj0 ≫ eqToHom (congrArg mk hUWp)
  have hjUnit : homMk uY ≫ Uj = homMk inlY := by
    have h1 : homMk uY ≫ Uj0 = homMk inlY ≫ eqToHom (congrArg mk hUWp.symm) := by
      have h0 : ηY ≫ Uj0 = homMk inlY ≫ eqToHom (congrArg mk hUWp.symm) := by
        change (adj.unit.app (mk Y) : mk Y ⟶ mk ((pointedObjectsTarget S).app (op ⦋0⦌) (F.app (op ⦋0⦌) Y))) ≫
          (SSet.mapHomotopyCategory (pointedObjectsTarget S)).map j = _
        rw [← adj_homEquiv_unit_mk adj Y Wp j]
        exact (adj.homEquiv (mk Y) (mk Wp)).apply_symm_apply _
      rwa [← huY] at h0
    dsimp only [Uj]
    rw [← Category.assoc, h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hBaseWp : baseptHom hpt Wp ≫ eqToHom (congrArg mk hUWp) = homMk inrPt := by
    have hsrcWp : (arrowEndpoint S 0).app (op ⦋0⦌) Wp.val = pt := by
      change (arrowEndpoint S 0).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S (SSet.yonedaEquiv.symm inrPt.edge)) = pt
      rw [arrowEndpoint_app_functionSpaceVertexEquiv, yonedaEquiv_symm_edge_app_zero]
    dsimp only [baseptHom]
    let eWp : Edge ((arrowEndpoint S 0).app (op ⦋0⦌) Wp.val)
        ((pointedObjectsTarget S).app (op ⦋0⦌) Wp) :=
      Edge.mk (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Wp.val))
        (by
          rw [δ₁_yonedaEquiv]
          have h2 := arrowEndpoint_app_functionSpaceVertexEquiv 0
            ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Wp.val)
          rw [Equiv.apply_symm_apply] at h2; exact h2.symm)
        (by
          rw [δ₀_yonedaEquiv]
          have h2 := arrowEndpoint_app_functionSpaceVertexEquiv 1
            ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Wp.val)
          rw [Equiv.apply_symm_apply] at h2; exact h2.symm)
    have hE1 : homMk eWp = eqToHom (congrArg mk hsrcWp) ≫ homMk inrPt ≫ eqToHom (congrArg mk hUWp.symm) :=
      homMk_eq_of_edge_eq eWp inrPt hsrcWp hUWp (by
        change SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Wp.val) = inrPt.edge
        have hSymm : (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) S).symm Wp.val =
            SSet.yonedaEquiv.symm inrPt.edge := Equiv.symm_apply_apply _ _
        rw [hSymm, Equiv.apply_symm_apply])
    have hTermEq : (((SimplicialMap.isHFinal_iff_isFinal pt).2 hpt).isTerminal_homotopyCategory.some.uniqueUpToIso
        ((SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_of_mem_pointedObjects Wp.property)).isTerminal_homotopyCategory.some).hom =
        eqToHom (congrArg mk hsrcWp.symm) :=
      ((SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_of_mem_pointedObjects Wp.property)).isTerminal_homotopyCategory.some.hom_ext _ _
    change ((((SimplicialMap.isHFinal_iff_isFinal pt).2 hpt).isTerminal_homotopyCategory.some.uniqueUpToIso
        ((SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_of_mem_pointedObjects Wp.property)).isTerminal_homotopyCategory.some).hom ≫
      homMk eWp) ≫ eqToHom (congrArg mk hUWp) = homMk inrPt
    rw [hTermEq, Category.assoc, hE1]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id]
  have hjBase : homMk bY ≫ Uj = homMk inrPt := by
    have hComp : homMk bY ≫ Uj0 = baseptHom hpt Wp := by
      have h0 : baseptHom hpt (F.app (op ⦋0⦌) Y) ≫ Uj0 = baseptHom hpt Wp :=
        baseptHom_comp hpt j
      rwa [← hbY] at h0
    dsimp only [Uj]
    rw [← Category.assoc, hComp]
    exact hBaseWp
  let rMap : mk W ⟶ mk ((pointedObjectsTarget S).app (op ⦋0⦌) (F.app (op ⦋0⦌) Y)) :=
    BinaryCofan.IsColimit.desc hcβ (homMk uY) (homMk bY)
  have hrInl : homMk inlY ≫ rMap = homMk uY :=
    hcβ.fac (BinaryCofan.mk _ _) ⟨WalkingPair.left⟩
  have hrInr : homMk inrPt ≫ rMap = homMk bY :=
    hcβ.fac (BinaryCofan.mk _ _) ⟨WalkingPair.right⟩
  have hIsoR : IsIso rMap := by
    have hLeftInv : rMap ≫ Uj = 𝟙 (mk W) := by
      apply BinaryCofan.IsColimit.hom_ext hcβ
      · change homMk inlY ≫ rMap ≫ Uj = homMk inlY ≫ 𝟙 (mk W)
        rw [← Category.assoc, hrInl, hjUnit, Category.comp_id]
      · change homMk inrPt ≫ rMap ≫ Uj = homMk inrPt ≫ 𝟙 (mk W)
        rw [← Category.assoc, hrInr, hjBase, Category.comp_id]
    obtain ⟨_, eK, hUk⟩ := exists_pointed_lift_of_basept_comm hpt inrPt (F.app (op ⦋0⦌) Y) rMap
      (hrInr.trans hbY)
    have hjk : j ≫ homMk eK = 𝟙 (mk (F.app (op ⦋0⦌) Y)) := by
      apply (adj.homEquiv (mk Y) (mk (F.app (op ⦋0⦌) Y))).injective
      have h1 := adj_homEquiv_unit_mk adj Y (F.app (op ⦋0⦌) Y) (j ≫ homMk eK)
      have h2 := adj_homEquiv_unit_mk adj Y (F.app (op ⦋0⦌) Y) (𝟙 (mk (F.app (op ⦋0⦌) Y)))
      refine h1.trans (Eq.trans ?_ h2.symm)
      have hMapComp : mapHomotopyCategory_mk (pointedObjectsTarget S) (j ≫ homMk eK) =
          Uj0 ≫ (eqToHom (congrArg mk hUWp) ≫ rMap) := by
        dsimp only [mapHomotopyCategory_mk, Uj0]
        rw [CategoryTheory.Functor.map_comp, hUk]
        rfl
      have hMapId : mapHomotopyCategory_mk (pointedObjectsTarget S)
          (𝟙 (mk (F.app (op ⦋0⦌) Y))) =
          𝟙 (mk ((pointedObjectsTarget S).app (op ⦋0⦌) (F.app (op ⦋0⦌) Y))) :=
        CategoryTheory.Functor.map_id _ _
      change ηY ≫ mapHomotopyCategory_mk (pointedObjectsTarget S) (j ≫ homMk eK) =
        ηY ≫ mapHomotopyCategory_mk (pointedObjectsTarget S) (𝟙 (mk (F.app (op ⦋0⦌) Y)))
      rw [hMapComp, hMapId, Category.comp_id, ← huY]
      calc
        homMk uY ≫ Uj0 ≫ eqToHom (congrArg mk hUWp) ≫ rMap
            = (homMk uY ≫ Uj) ≫ rMap := by simp only [Uj, Category.assoc]
        _ = homMk inlY ≫ rMap := by rw [hjUnit]
        _ = homMk uY := hrInl
    have hRightInv : Uj ≫ rMap =
        𝟙 (mk ((pointedObjectsTarget S).app (op ⦋0⦌) (F.app (op ⦋0⦌) Y))) := by
      dsimp only [Uj]
      rw [Category.assoc]
      have h0 : Uj0 ≫ eqToHom (congrArg mk hUWp) ≫ rMap =
          mapHomotopyCategory_mk (pointedObjectsTarget S) (j ≫ homMk eK) := by
        dsimp only [mapHomotopyCategory_mk, Uj0]
        rw [CategoryTheory.Functor.map_comp, hUk]
        rfl
      rw [h0, hjk]
      exact CategoryTheory.Functor.map_id _ _
    exact ⟨⟨Uj, hLeftInv, hRightInv⟩⟩
  have hPushσ₀ : IsPushoutSquare σ₀ :=
    isPushoutSquare_of_isIso_coproduct_comparison hemp hσ₀ hβ hβSides' rMap hIsoR hrInl hrInr
  exact ⟨σ₀, eY, uY, bY, hPushσ₀, hσ₀, huY, hbY⟩

/-- For a morphism `eP : zP → X` of pointed objects of `S`, pasting the free-pointed coproduct
squares at `U zP` and `U X` yields a pullback square `L` in `S.op` whose top edge is `U(F(eP))`. -/
private theorem exists_freePointed_map_pullback {S : SSet.{u}} [S.Quasicategory]
    (hPushS : AdmitsPushouts S)
    {F : S ⟶ (pointedObjects S : SSet.{u})}
    (adj : SSet.mapHomotopyCategory F ⊣ SSet.mapHomotopyCategory (pointedObjectsTarget S))
    {pt emp : S _⦋0⦌} (hpt : IsFinal S pt) (hemp : IsInitial S emp)
    {zP X : (pointedObjects S : SSet.{u}) _⦋0⦌} (eP : Edge zP X) :
    let U : (pointedObjects S : SSet.{u}) ⟶ S := pointedObjectsTarget S
    ∃ (uZ0 : Edge (U.app (op ⦋0⦌) zP) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) zP))))
      (bZ0 : Edge pt (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) zP))))
      (uX1 : Edge (U.app (op ⦋0⦌) X) (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X))))
      (bX1 : Edge pt (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X))))
      (α₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S) (eX1 : Edge emp (U.app (op ⦋0⦌) X)) (ePt : Edge emp pt)
      (xy₁ : Edge (SSet.opObjEquiv.symm (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X))))
        (SSet.opObjEquiv.symm (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) zP)))))
      (L : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S.op),
      IsPushoutSquare α₁ ∧ IsSquareWithSides α₁ eX1 ePt uX1 bX1 ∧
      homMk uX1 = adj.unit.app (mk (U.app (op ⦋0⦌) X)) ∧
      homMk bX1 = baseptHom hpt (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X)) ∧
      IsPullbackSquare L ∧
      IsSquareWithSides L xy₁ (opEdge uX1) (opEdge uZ0) (opEdge (eP.map U)) ∧
      homMk xy₁ ≫ homMk (opEdge bZ0) = homMk (opEdge bX1) ∧
      homMk xy₁ = ToposShape.opHomEquiv _ _ (homMk (eP.map (U ≫ F ≫ U))) := by
  let P₀ : SSet.{u} := (pointedObjects S : SSet.{u})
  let : P₀.Quasicategory := pointedObjects_quasicategory S
  let : S.op.Quasicategory := HigherToposTheory.quasicategory_op
  let U : P₀ ⟶ S := pointedObjectsTarget S
  obtain ⟨ePt0, hPt1, hPt0⟩ := hemp.exists_hom pt
  let ePt : Edge emp pt := Edge.mk ePt0 hPt1 hPt0
  obtain ⟨α₀, eZ0, uZ0, bZ0, hα₀Push, hα₀Sides, huZ0, hbZ0⟩ :=
    exists_freePointed_unit_pushout hPushS adj hpt hemp ePt (U.app (op ⦋0⦌) zP)
  obtain ⟨α₁, eX1, uX1, bX1, hα₁Push, hα₁Sides, huX1, hbX1⟩ :=
    exists_freePointed_unit_pushout hPushS adj hpt hemp ePt (U.app (op ⦋0⦌) X)
  have hα₀Pb : IsPullbackSquare ((β_ _ _).hom ≫ oppositeSquare α₀) := by
    have hOp : (β_ _ _).hom ≫ oppositeSquare α₀ = oppositeSquare ((β_ _ _).hom ≫ α₀) := by
      ext n ⟨a, b⟩; rfl
    rw [hOp]
    exact (isPullbackSquare_oppositeSquare_iff ((β_ _ _).hom ≫ α₀)).2
      ((StronglySaturatedClasses.isPushoutSquare_braiding_iff α₀).2 hα₀Push)
  have hα₁Pb : IsPullbackSquare ((β_ _ _).hom ≫ oppositeSquare α₁) := by
    have hOp : (β_ _ _).hom ≫ oppositeSquare α₁ = oppositeSquare ((β_ _ _).hom ≫ α₁) := by
      ext n ⟨a, b⟩; rfl
    rw [hOp]
    exact (isPullbackSquare_oppositeSquare_iff ((β_ _ _).hom ≫ α₁)).2
      ((StronglySaturatedClasses.isPushoutSquare_braiding_iff α₁).2 hα₁Push)
  obtain ⟨hEmpInit⟩ := ((SimplicialMap.isHInitial_iff_isInitial emp).2 hemp).isInitial_homotopyCategory
  have hO₁ := (isSquareWithSides_oppositeSquare hα₁Sides).swap
  have hR₀ := (isSquareWithSides_oppositeSquare hα₀Sides).swap
  obtain ⟨xy₁, L, hLSides, hxy₁, hLPbIff⟩ := exists_isSquareWithSides_of_paste hO₁ hR₀ hα₀Pb
    (bc := opEdge (eP.map U)) (by
      rw [← ToposShape.opHomEquiv_homMk, ← ToposShape.opHomEquiv_homMk,
        ← ToposShape.opHomEquiv_homMk, ← ToposShape.opHomEquiv_comp]
      exact congrArg (ToposShape.opHomEquiv emp (U.app (op ⦋0⦌) X)) (hEmpInit.hom_ext _ _))
  have hLPb : IsPullbackSquare L := hLPbIff.2 hα₁Pb
  obtain ⟨hcα₀⟩ := nonempty_isColimit_binaryCofan hα₀Push hα₀Sides hemp
  obtain ⟨xy₁S, hxy₁S⟩ := (ToposShape.opHomEquiv _ _).surjective (homMk xy₁)
  have hxy₁Eq : xy₁S = homMk (eP.map (U ≫ F ≫ U)) := by
    apply BinaryCofan.IsColimit.hom_ext hcα₀
    · change homMk uZ0 ≫ xy₁S = homMk uZ0 ≫ homMk (eP.map (U ≫ F ≫ U))
      have h1 : homMk uZ0 ≫ xy₁S = homMk (eP.map U) ≫ homMk uX1 := by
        apply (ToposShape.opHomEquiv _ _).injective
        rw [ToposShape.opHomEquiv_comp, ToposShape.opHomEquiv_comp, hxy₁S,
          ToposShape.opHomEquiv_homMk, ToposShape.opHomEquiv_homMk, ToposShape.opHomEquiv_homMk]
        exact hLSides.homMk_comp_eq
      rw [h1, huZ0, huX1, ← SSet.mapHomotopyCategory_map_homMk U eP,
        ← SSet.mapHomotopyCategory_map_homMk (U ≫ F ≫ U) eP]
      exact adj.unit.naturality ((SSet.mapHomotopyCategory U).map (homMk eP))
    · change homMk bZ0 ≫ xy₁S = homMk bZ0 ≫ homMk (eP.map (U ≫ F ≫ U))
      have h1 : homMk bZ0 ≫ xy₁S = homMk bX1 := by
        apply (ToposShape.opHomEquiv _ _).injective
        rw [ToposShape.opHomEquiv_comp, hxy₁S, ToposShape.opHomEquiv_homMk,
          ToposShape.opHomEquiv_homMk]
        exact hxy₁
      rw [h1, hbZ0, hbX1, ← SSet.mapHomotopyCategory_map_homMk (U ≫ F ≫ U) eP]
      exact (baseptHom_comp hpt ((SSet.mapHomotopyCategory (U ≫ F)).map (homMk eP))).symm
  exact ⟨uZ0, bZ0, uX1, bX1, α₁, eX1, ePt, xy₁, L, hα₁Push, hα₁Sides, huX1, hbX1,
    hLPb, hLSides, hxy₁, hxy₁S.symm.trans (congrArg (ToposShape.opHomEquiv _ _) hxy₁Eq)⟩

/-- For any pointed object `X` of a quasicategory `S` with pushouts, initial object, and final
object (with free pointed adjunction `F ⊣ U`), the cofiber of `F(U zP) → F(U X)` is isomorphic to
`X` in the homotopy category of `pointedObjects S`. -/
private theorem nonempty_iso_cofiber_freePointed {S : SSet.{u}} [S.Quasicategory]
    (hFinS : ∃ t, IsFinal S t) (hInitS : ∃ emp, IsInitial S emp) (hPushS : AdmitsPushouts S)
    {F : S ⟶ (pointedObjects S : SSet.{u})}
    (adj : SSet.mapHomotopyCategory F ⊣ SSet.mapHomotopyCategory (pointedObjectsTarget S))
    {zP X : (pointedObjects S : SSet.{u}) _⦋0⦌}
    (hzP : IsZero (pointedObjects S : SSet.{u}) zP) (eP : Edge zP X)
    {c : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (pointedObjects S : SSet.{u})}
    (hcCof : IsCofiberSequence c)
    (hcTop : SSet.ι₀ ≫ c = SSet.yonedaEquiv.symm (eP.map (pointedObjectsTarget S ≫ F)).edge) :
    Nonempty (mk (c.app (op ⦋0⦌) (squareShapeVertex 1 1)) ≅ mk X) := by
  let P₀ : SSet.{u} := (pointedObjects S : SSet.{u})
  let : P₀.Quasicategory := pointedObjects_quasicategory S
  let : P₀.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : S.op.Quasicategory := HigherToposTheory.quasicategory_op
  let U : P₀ ⟶ S := pointedObjectsTarget S
  obtain ⟨fC, pC, qC, rC, hSqC⟩ := exists_isSquareWithSides c
  have hfCedge : fC.edge = (eP.map (U ≫ F)).edge :=
    SSet.yonedaEquiv.symm.injective (hSqC.left.trans hcTop)
  have hc00 : c.app (op ⦋0⦌) (squareShapeVertex 0 0) = F.app (op ⦋0⦌) (U.app (op ⦋0⦌) zP) :=
    fC.src_eq.symm.trans ((congrArg (P₀.δ 1) hfCedge).trans (eP.map (U ≫ F)).src_eq)
  have hc10 : c.app (op ⦋0⦌) (squareShapeVertex 1 0) = F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X) :=
    fC.tgt_eq.symm.trans ((congrArg (P₀.δ 0) hfCedge).trans (eP.map (U ≫ F)).tgt_eq)
  have hPbOp : IsPullbackSquare (oppositeSquare c) :=
    (isPullbackSquare_oppositeSquare_iff c).2 hcCof.2
  have hCSidesOp := isSquareWithSides_oppositeSquare hSqC
  obtain ⟨isoZ0⟩ := nonempty_iso_of_isZero hcCof.1 hzP
  let counitX : mk (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X)) ⟶ mk X := adj.counit.app (mk X)
  let counitZ : mk (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) zP)) ⟶ mk zP := adj.counit.app (mk zP)
  let epsX : mk (c.app (op ⦋0⦌) (squareShapeVertex 1 0)) ⟶ mk X :=
    eqToHom (congrArg mk hc10) ≫ counitX
  let zeroX : mk (c.app (op ⦋0⦌) (squareShapeVertex 0 1)) ⟶ mk X :=
    isoZ0.hom ≫ homMk eP
  have hfEq : homMk fC = eqToHom (congrArg mk hc00) ≫
      homMk (eP.map (U ≫ F)) ≫ eqToHom (congrArg mk hc10.symm) :=
    homMk_eq_of_edge_eq fC (eP.map (U ≫ F)) hc00 hc10 hfCedge
  have hSqComm : homMk fC ≫ epsX = homMk pC ≫ zeroX := by
    rw [hfEq]
    dsimp only [epsX]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hnat : homMk (eP.map (U ≫ F)) ≫ counitX = counitZ ≫ homMk eP := by
      have h0 := adj.counit.naturality (homMk eP)
      change (SSet.mapHomotopyCategory (U ≫ F)).map (homMk eP) ≫ counitX = counitZ ≫ homMk eP at h0
      rwa [SSet.mapHomotopyCategory_map_homMk] at h0
    rw [hnat]
    have hEqZ : eqToHom (congrArg mk hc00) ≫ counitZ =
        homMk pC ≫ isoZ0.hom := hom_ext_of_isZero_right hzP _ _
    rw [← Category.assoc, hEqZ, Category.assoc]
  obtain ⟨φOp, hφ1, hφ2⟩ := hPbOp.exists_hom
    hCSidesOp.left hCSidesOp.top hCSidesOp.bottom hCSidesOp.right
    (ToposShape.opHomEquiv _ _ epsX) (ToposShape.opHomEquiv _ _ zeroX) (by
      rw [← ToposShape.opHomEquiv_homMk, ← ToposShape.opHomEquiv_homMk,
        ← ToposShape.opHomEquiv_comp, ← ToposShape.opHomEquiv_comp, hSqComm])
  obtain ⟨φ, hφ⟩ := (ToposShape.opHomEquiv _ _).surjective φOp
  rw [← hφ] at hφ1
  have hqφ : homMk qC ≫ φ = epsX := by
    apply (ToposShape.opHomEquiv _ _).injective
    rw [ToposShape.opHomEquiv_comp, ToposShape.opHomEquiv_homMk]
    exact hφ1
  obtain ⟨pt, hpt⟩ := hFinS
  obtain ⟨emp, hemp⟩ := hInitS
  obtain ⟨uZ0, _, uX1, _, _, _, _, xy₁, L, _, _, huX1, _,
    hLPb, hLSides, _, hxy₁S'⟩ :=
    exists_freePointed_map_pullback hPushS adj hpt hemp eP
  let xy₁S : mk (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) zP))) ⟶
      mk (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X))) := homMk (eP.map (U ≫ F ≫ U))
  have hxy₁S : ToposShape.opHomEquiv _ _ xy₁S = homMk xy₁ := hxy₁S'.symm
  have hUzPFin : IsFinal S (U.app (op ⦋0⦌) zP) := (isFinal_pointedObjects_iff zP).1 hzP.2
  have hUc01Fin : IsFinal S (U.app (op ⦋0⦌) (c.app (op ⦋0⦌) (squareShapeVertex 0 1))) :=
    (isFinal_pointedObjects_iff _).1 hcCof.1.2
  have hIsIsoUφ : IsIso ((SSet.mapHomotopyCategory U).map φ) := by
    let UepsX : mk (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X))) ⟶
        mk (U.app (op ⦋0⦌) X) := mapHomotopyCategory_mk U counitX
    let Uφ : mk (U.app (op ⦋0⦌) (c.app (op ⦋0⦌) (squareShapeVertex 1 1))) ⟶
        mk (U.app (op ⦋0⦌) X) := mapHomotopyCategory_mk U φ
    -- Show `uX1 ≫ qCU : U X ⟶ U K` is an isomorphism by pasting `oppositeSquare (c ≫ U)`,
    -- an identity-top-and-bottom comparison square `D`, and `(β_ _ _).hom ≫ L` in `S.op`.
    have hCU_push : IsPushoutSquare (c ≫ U) :=
      (isPushoutSquare_iff_pointedObjectsTarget ⟨pt, hpt⟩ c).1 hcCof.2
    have hCU_pb : IsPullbackSquare (oppositeSquare (c ≫ U)) :=
      (isPullbackSquare_oppositeSquare_iff (c ≫ U)).2 hCU_push
    have hSqCU : IsSquareWithSides (c ≫ U) (fC.map U) (pC.map U) (qC.map U) (rC.map U) :=
      ⟨by rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hSqC.left, Category.assoc],
       by rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hSqC.top, Category.assoc],
       by rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hSqC.bottom, Category.assoc],
       by rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hSqC.right, Category.assoc]⟩
    have hCUSides := isSquareWithSides_oppositeSquare hSqCU
    let qCU : Edge (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X)))
        (U.app (op ⦋0⦌) (c.app (op ⦋0⦌) (squareShapeVertex 1 1))) :=
      (qC.map U).ofEq (congrArg (U.app (op ⦋0⦌)) hc10) rfl
    let fCU : Edge (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) zP)))
        (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X))) :=
      (fC.map U).ofEq (congrArg (U.app (op ⦋0⦌)) hc00) (congrArg (U.app (op ⦋0⦌)) hc10)
    have hfCU_eq : fCU.edge = (eP.map (U ≫ F ≫ U)).edge := by
      change (fC.map U).edge = _
      rw [Edge.map_edge, hfCedge]
      rfl
    have hOpfCU_xy₁ : homMk (opEdge fCU) = homMk xy₁ := by
      rw [← hxy₁S, ← ToposShape.opHomEquiv_homMk fCU]
      congr 1
      simpa only [xy₁S, eqToHom_refl, Category.id_comp, Category.comp_id] using
        homMk_eq_of_edge_eq fCU (eP.map (U ≫ F ≫ U)) rfl rfl hfCU_eq
    -- Build the vertical-side-switching pullback square `D` between `opEdge fCU` and `xy₁`.
    let aOp := SSet.opObjEquiv.symm (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X)))
    let bOp := SSet.opObjEquiv.symm (U.app (op ⦋0⦌) (F.app (op ⦋0⦌) (U.app (op ⦋0⦌) zP)))
    obtain ⟨D, hDSides⟩ := SliceClassification.exists_square_of_comp_eq
      (Edge.id aOp) (opEdge fCU) xy₁ (Edge.id bOp) (by
        rw [SSet.HomotopyCategory.homMk_id, SSet.HomotopyCategory.homMk_id, Category.id_comp,
          Category.comp_id, hOpfCU_xy₁])
    have hDPb : IsPullbackSquare D := isPullbackSquare_of_isIso_left_right hDSides
      (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
      (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
    -- Paste `oppositeSquare (c ≫ U)` and `D`.
    have hAD_edge : StronglySaturatedClasses.squareRightEdge (oppositeSquare (c ≫ U)) =
        StronglySaturatedClasses.squareLeftEdge D := by
      have h1 : StronglySaturatedClasses.squareRightEdge (oppositeSquare (c ≫ U)) =
          SSet.yonedaEquiv.symm (opEdge (fC.map U)).edge := hCUSides.bottom.symm
      have h2 : StronglySaturatedClasses.squareLeftEdge D =
          SSet.yonedaEquiv.symm (opEdge fCU).edge := hDSides.top.symm
      rw [h1, h2]
      rfl
    obtain ⟨P₁, hP₁L, hP₁R⟩ := exists_rectangle (oppositeSquare (c ≫ U)) D hAD_edge
    let AD := outerSquareInclusion ≫ P₁
    have hAD_pb : IsPullbackSquare AD :=
      (isPullbackSquare_left_iff_outer_of_right P₁ (hP₁R ▸ hDPb)).1 (hP₁L ▸ hCU_pb)
    -- Paste `AD` and `L' := (β_ _ _).hom ≫ L`.
    let L' := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ L
    have hL'Pb : IsPullbackSquare L' := by
      have h1 : IsPushoutSquare (oppositeSquare L) := (isPushoutSquare_oppositeSquare_iff L).2 hLPb
      have hOp : oppositeSquare L' = (β_ _ _).hom ≫ oppositeSquare L := by
        ext n ⟨a, b⟩; rfl
      exact (isPushoutSquare_oppositeSquare_iff L').1
        (by rw [hOp, StronglySaturatedClasses.isPushoutSquare_braiding_iff]; exact h1)
    have hADL_edge : StronglySaturatedClasses.squareRightEdge AD =
        StronglySaturatedClasses.squareLeftEdge L' := by
      have h1 : StronglySaturatedClasses.squareRightEdge AD =
          StronglySaturatedClasses.squareRightEdge D := by
        rw [← hP₁R]
        dsimp only [AD, StronglySaturatedClasses.squareRightEdge]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
      rw [h1]
      exact hDSides.bottom.symm.trans hLSides.swap.top
    obtain ⟨P₂, hP₂L, hP₂R⟩ := exists_rectangle AD L' hADL_edge
    let ADL := outerSquareInclusion ≫ P₂
    have hADL_pb : IsPullbackSquare ADL :=
      (isPullbackSquare_left_iff_outer_of_right P₂ (hP₂R ▸ hL'Pb)).1 (hP₂L ▸ hAD_pb)
    -- Bottom edge of `ADL` is a map between two initial objects of `S.op`, hence an equivalence edge.
    have hADL_bot_iso : IsEquivalenceEdge (StronglySaturatedClasses.squareBottomEdge ADL) := by
      let bEdge := Edge.mk' (SSet.yonedaEquiv (StronglySaturatedClasses.squareBottomEdge ADL))
      let bSrc := S.op.δ 1 (SSet.yonedaEquiv (StronglySaturatedClasses.squareBottomEdge ADL))
      let bTgt := S.op.δ 0 (SSet.yonedaEquiv (StronglySaturatedClasses.squareBottomEdge ADL))
      have hSrc : bSrc = SSet.opObjEquiv.symm (U.app (op ⦋0⦌) (c.app (op ⦋0⦌) (squareShapeVertex 0 1))) := by
        change S.op.δ 1 (SSet.yonedaEquiv (SSet.ι₁ ≫ ADL)) = _
        rw [δ₁_yonedaEquiv]
        have hEq0 : (SSet.ι₁ ≫ outerSquareInclusion ≫ P₂).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            (SSet.ι₁ ≫ leftSquareInclusion ≫ P₂).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := rfl
        have hEq1 : (SSet.ι₁ ≫ outerSquareInclusion ≫ P₁).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            (SSet.ι₁ ≫ leftSquareInclusion ≫ P₁).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := rfl
        change (SSet.ι₁ ≫ outerSquareInclusion ≫ P₂).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
        rw [hEq0, hP₂L]
        change (SSet.ι₁ ≫ outerSquareInclusion ≫ P₁).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
        rw [hEq1, hP₁L]
        rfl
      have hTgt : bTgt = SSet.opObjEquiv.symm (U.app (op ⦋0⦌) zP) := by
        change S.op.δ 0 (SSet.yonedaEquiv (SSet.ι₁ ≫ ADL)) = _
        rw [δ₀_yonedaEquiv]
        have hEq0 : (SSet.ι₁ ≫ outerSquareInclusion ≫ P₂).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            (SSet.ι₁ ≫ rightSquareInclusion ≫ P₂).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := rfl
        change (SSet.ι₁ ≫ outerSquareInclusion ≫ P₂).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = _
        rw [hEq0, hP₂R]
        have hL'11 : (SSet.ι₁ ≫ L').app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            SSet.opObjEquiv.symm (U.app (op ⦋0⦌) zP) := by
          have h1 := congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hLSides.swap.right
          exact h1.symm.trans (yonedaEquiv_symm_edge_app_one (opEdge uZ0))
        exact hL'11
      have hInitSrc : IsInitial S.op bSrc := hSrc ▸ (isFinal_iff_isInitial_op _).1 hUc01Fin
      have hInitTgt : IsInitial S.op bTgt := hTgt ▸ (isFinal_iff_isInitial_op _).1 hUzPFin
      obtain ⟨iS⟩ := ((SimplicialMap.isHInitial_iff_isInitial bSrc).2 hInitSrc).isInitial_homotopyCategory
      obtain ⟨iT⟩ := ((SimplicialMap.isHInitial_iff_isInitial bTgt).2 hInitTgt).isInitial_homotopyCategory
      have hIsoB : IsIso (homMk bEdge) := by
        have hEq : homMk bEdge = (iS.uniqueUpToIso iT).hom := iS.hom_ext _ _
        rw [hEq]; exact (iS.uniqueUpToIso iT).isIso_hom
      exact hIsoB
    -- Since `ADL` is a pullback square in `S.op` and its bottom edge is an iso, its top edge is an iso.
    have hADL_top_iso : IsEquivalenceEdge (StronglySaturatedClasses.squareTopEdge ADL) := by
      have hPbSwap : IsPullbackSquare ((β_ _ _).hom ≫ ADL) := by
        have h1 : IsPushoutSquare (oppositeSquare ADL) :=
          (isPushoutSquare_oppositeSquare_iff ADL).2 hADL_pb
        have hOp : oppositeSquare ((β_ _ _).hom ≫ ADL) = (β_ _ _).hom ≫ oppositeSquare ADL := by
          ext n ⟨a, b⟩; rfl
        exact (isPushoutSquare_oppositeSquare_iff _).1
          (by rw [hOp, StronglySaturatedClasses.isPushoutSquare_braiding_iff]; exact h1)
      have hBotEq : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ (β_ _ _).hom ≫ ADL =
          StronglySaturatedClasses.squareBottomEdge ADL := by
        dsimp only [StronglySaturatedClasses.squareBottomEdge]
        rw [← Category.assoc]
        congr 1
      have hTopEq : leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ (β_ _ _).hom ≫ ADL =
          StronglySaturatedClasses.squareTopEdge ADL := by
        dsimp only [StronglySaturatedClasses.squareTopEdge]
        rw [← Category.assoc]
        congr 1
      rw [← hTopEq]
      exact (isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero _ (hBotEq ▸ hADL_bot_iso)).1 hPbSwap
    -- Identify the top edge of `ADL` in `h(S.op)` with `homMk (opEdge qCU) ≫ homMk (opEdge uX1)`.
    have hTopComp (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ S.op) :
        let vL := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (leftSquareInclusion ≫ P))
        let vR := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (rightSquareInclusion ≫ P))
        let vO := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (outerSquareInclusion ≫ P))
        ∃ (h0 : S.op.δ 0 vL = S.op.δ 1 vR) (h1 : S.op.δ 1 vO = S.op.δ 1 vL)
          (h2 : S.op.δ 0 vO = S.op.δ 0 vR),
          homMk (Edge.mk' vO) = eqToHom (congrArg mk h1) ≫ homMk (Edge.mk' vL) ≫
            eqToHom (congrArg mk h0) ≫ homMk (Edge.mk' vR) ≫ eqToHom (congrArg mk h2.symm) := by
      let jTop : (Δ[2] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1] :=
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      let T : S.op _⦋2⦌ := SSet.yonedaEquiv (jTop ≫ P)
      have hδ (i : Fin 3) (f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1])
          (hf : f = stdSimplex.δ i ⊗ₘ 𝟙 _) :
          S.op.δ i T = SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (f ≫ P)) := by
        subst hf
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        dsimp only [StronglySaturatedClasses.squareTopEdge]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
      let vL := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (leftSquareInclusion ≫ P))
      let vR := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (rightSquareInclusion ≫ P))
      let vO := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (outerSquareInclusion ≫ P))
      have hδ2 : S.op.δ 2 T = vL := hδ 2 leftSquareInclusion rfl
      have hδ0 : S.op.δ 0 T = vR := hδ 0 rightSquareInclusion rfl
      have hδ1 : S.op.δ 1 T = vO := hδ 1 outerSquareInclusion rfl
      have h0 : S.op.δ 0 vL = S.op.δ 1 vR := by
        have h := SSet.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) T
        change S.op.δ 0 (S.op.δ 2 T) = S.op.δ 1 (S.op.δ 0 T) at h
        rwa [hδ2, hδ0] at h
      have h1 : S.op.δ 1 vO = S.op.δ 1 vL := by
        have h := SSet.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by decide) T
        change S.op.δ 1 (S.op.δ 2 T) = S.op.δ 1 (S.op.δ 1 T) at h
        rw [hδ2, hδ1] at h
        exact h.symm
      have h2 : S.op.δ 0 vO = S.op.δ 0 vR := by
        have h := SSet.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by decide) T
        change S.op.δ 0 (S.op.δ 1 T) = S.op.δ 0 (S.op.δ 0 T) at h
        rwa [hδ1, hδ0] at h
      refine ⟨h0, h1, h2, ?_⟩
      let eL' : Edge (S.op.δ 1 vL) (S.op.δ 1 vR) := (Edge.mk' vL).ofEq rfl h0
      let eO' : Edge (S.op.δ 1 vL) (S.op.δ 0 vR) := (Edge.mk' vO).ofEq h1 h2
      have hComp := SSet.HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk T hδ2 hδ0 hδ1 : Edge.CompStruct eL' (Edge.mk' vR) eO')
      have hL'eq : homMk eL' = homMk (Edge.mk' vL) ≫ eqToHom (congrArg mk h0) := by
        simpa only [eqToHom_refl, Category.id_comp] using homMk_ofEq (Edge.mk' vL) rfl h0
      have hO'eq : homMk eO' = eqToHom (congrArg mk h1.symm) ≫ homMk (Edge.mk' vO) ≫ eqToHom (congrArg mk h2) :=
        homMk_ofEq (Edge.mk' vO) h1 h2
      rw [hL'eq, hO'eq] at hComp
      have h3 := congrArg (fun f ↦ eqToHom (congrArg mk h1) ≫ f ≫ eqToHom (congrArg mk h2.symm)) hComp
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h3.symm
    obtain ⟨h10, h11, h12, hComp1⟩ := hTopComp P₁
    obtain ⟨h20, h21, h22, hComp2⟩ := hTopComp P₂
    -- Deduce `IsIso (homMk (opEdge qCU) ≫ homMk (opEdge uX1))` in `h(S.op)`.
    have hOpCompIso : IsIso (homMk (opEdge qCU) ≫ homMk (opEdge uX1)) := by
      let vA := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (leftSquareInclusion ≫ P₁))
      let vD := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (rightSquareInclusion ≫ P₁))
      let vAD := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (outerSquareInclusion ≫ P₁))
      let vAD2 := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (leftSquareInclusion ≫ P₂))
      let vL' := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (rightSquareInclusion ≫ P₂))
      let vADL := SSet.yonedaEquiv (StronglySaturatedClasses.squareTopEdge (outerSquareInclusion ≫ P₂))
      have heA_edge : vA = (opEdge qCU).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply, hP₁L]
        exact hCUSides.left.symm
      have heD_edge : vD = (Edge.id aOp).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply, hP₁R]
        exact hDSides.left.symm
      have heL'_edge : vL' = (opEdge uX1).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply, hP₂R]
        exact hLSides.swap.left.symm
      have heAD_eq : vAD2 = vAD := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hP₂L]
      have heA_s : S.op.δ 1 vA = SSet.opObjEquiv.symm (U.app (op ⦋0⦌) (c.app (op ⦋0⦌) (squareShapeVertex 1 1))) :=
        (congrArg (S.op.δ 1) heA_edge).trans (opEdge qCU).src_eq
      have heA_t : S.op.δ 0 vA = aOp := (congrArg (S.op.δ 0) heA_edge).trans (opEdge qCU).tgt_eq
      have heD_s : S.op.δ 1 vD = aOp := (congrArg (S.op.δ 1) heD_edge).trans (Edge.id aOp).src_eq
      have heD_t : S.op.δ 0 vD = aOp := (congrArg (S.op.δ 0) heD_edge).trans (Edge.id aOp).tgt_eq
      have heL'_s : S.op.δ 1 vL' = aOp := (congrArg (S.op.δ 1) heL'_edge).trans (opEdge uX1).src_eq
      have heL'_t : S.op.δ 0 vL' = SSet.opObjEquiv.symm (U.app (op ⦋0⦌) X) :=
        (congrArg (S.op.δ 0) heL'_edge).trans (opEdge uX1).tgt_eq
      have heAD_s : S.op.δ 1 vAD2 = S.op.δ 1 vAD := congrArg (S.op.δ 1) heAD_eq
      have heAD_t : S.op.δ 0 vAD2 = S.op.δ 0 vAD := congrArg (S.op.δ 0) heAD_eq
      have hEA : homMk (Edge.mk' vA) =
          eqToHom (congrArg mk heA_s) ≫ homMk (opEdge qCU) ≫ eqToHom (congrArg mk heA_t.symm) :=
        homMk_eq_of_edge_eq (Edge.mk' vA) (opEdge qCU) heA_s heA_t heA_edge
      have hED : homMk (Edge.mk' vD) =
          eqToHom (congrArg mk heD_s) ≫ 𝟙 (mk aOp) ≫ eqToHom (congrArg mk heD_t.symm) := by
        rw [← SSet.HomotopyCategory.homMk_id]
        exact homMk_eq_of_edge_eq (Edge.mk' vD) (Edge.id aOp) heD_s heD_t heD_edge
      have hEL' : homMk (Edge.mk' vL') =
          eqToHom (congrArg mk heL'_s) ≫ homMk (opEdge uX1) ≫ eqToHom (congrArg mk heL'_t.symm) :=
        homMk_eq_of_edge_eq (Edge.mk' vL') (opEdge uX1) heL'_s heL'_t heL'_edge
      have hEAD : homMk (Edge.mk' vAD2) =
          eqToHom (congrArg mk heAD_s) ≫ homMk (Edge.mk' vAD) ≫ eqToHom (congrArg mk heAD_t.symm) :=
        homMk_eq_of_edge_eq (Edge.mk' vAD2) (Edge.mk' vAD) heAD_s heAD_t heAD_eq
      have hTotal : homMk (Edge.mk' vADL) =
          eqToHom (congrArg mk (h21.trans (heAD_s.trans (h11.trans heA_s)))) ≫
            (homMk (opEdge qCU) ≫ homMk (opEdge uX1)) ≫
            eqToHom (congrArg mk (h22.trans heL'_t).symm) := by
        rw [hComp2, hEAD, hComp1, hEA, hED, hEL']
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp]
      have hIsoE : IsIso (homMk (Edge.mk' vADL)) := hADL_top_iso
      have hIsoMid : homMk (opEdge qCU) ≫ homMk (opEdge uX1) =
          eqToHom (congrArg mk (h21.trans (heAD_s.trans (h11.trans heA_s))).symm) ≫
            homMk (Edge.mk' vADL) ≫ eqToHom (congrArg mk (h22.trans heL'_t)) := by
        rw [hTotal]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      rw [hIsoMid]
      infer_instance
    -- Transfer `IsIso` back to `S.HomotopyCategory`: `g := homMk uX1 ≫ homMk qCU` is an iso.
    let g : mk (U.app (op ⦋0⦌) X) ⟶ mk (U.app (op ⦋0⦌) (c.app (op ⦋0⦌) (squareShapeVertex 1 1))) :=
      homMk uX1 ≫ homMk qCU
    have hIsoG : IsIso g := by
      have hOpG : ToposShape.opHomEquiv _ _ g = homMk (opEdge qCU) ≫ homMk (opEdge uX1) := by
        dsimp only [g]
        rw [ToposShape.opHomEquiv_comp, ToposShape.opHomEquiv_homMk, ToposShape.opHomEquiv_homMk]
      obtain ⟨ginv, hginv⟩ := (ToposShape.opHomEquiv _ _).surjective (inv (homMk (opEdge qCU) ≫ homMk (opEdge uX1)))
      refine ⟨⟨ginv, ?_, ?_⟩⟩
      · apply (ToposShape.opHomEquiv _ _).injective
        rw [ToposShape.opHomEquiv_comp, ToposShape.opHomEquiv_id, hOpG, hginv, IsIso.inv_hom_id]
      · apply (ToposShape.opHomEquiv _ _).injective
        rw [ToposShape.opHomEquiv_comp, ToposShape.opHomEquiv_id, hOpG, hginv, IsIso.hom_inv_id]
    -- Show `g ≫ Uφ = 𝟙 (mk (U X))`, hence `Uφ = inv g` is an isomorphism!
    have hqCU_Uφ : homMk qCU ≫ Uφ = UepsX := by
      have h0 : homMk (qC.map U) ≫ Uφ =
          eqToHom (congrArg (fun a ↦ mk (U.app (op ⦋0⦌) a)) hc10) ≫ UepsX := by
        have h' : (SSet.mapHomotopyCategory U).map (homMk qC ≫ φ) =
            (SSet.mapHomotopyCategory U).map epsX := congrArg (SSet.mapHomotopyCategory U).map hqφ
        rw [CategoryTheory.Functor.map_comp, SSet.mapHomotopyCategory_map_homMk] at h'
        dsimp only [epsX] at h'
        rw [CategoryTheory.Functor.map_comp, eqToHom_map] at h'
        exact h'
      have h1 : homMk qCU = eqToHom (congrArg (fun a ↦ mk (U.app (op ⦋0⦌) a)) hc10.symm) ≫
          homMk (qC.map U) := by
        simpa only [eqToHom_refl, Category.comp_id] using
          homMk_ofEq (qC.map U) (congrArg (U.app (op ⦋0⦌)) hc10) rfl
      rw [h1, Category.assoc, h0]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hgUφ : g ≫ Uφ = 𝟙 (mk (U.app (op ⦋0⦌) X)) := by
      dsimp only [g]
      rw [Category.assoc, hqCU_Uφ, huX1]
      exact adj.right_triangle_components (mk X)
    have hUφEq : Uφ = inv g := by
      calc
        Uφ = (inv g ≫ g) ≫ Uφ := by rw [IsIso.inv_hom_id, Category.id_comp]
        _ = inv g ≫ (g ≫ Uφ) := Category.assoc _ _ _
        _ = inv g := by rw [hgUφ, Category.comp_id]
    change IsIso Uφ
    rw [hUφEq]
    infer_instance
  obtain ⟨eφ, heφ⟩ := exists_edge_mk φ
  have hIsIsoφ : IsIso φ := by
    rw [← heφ]
    exact isIso_homMk_of_isLeftFibration U
      (isLeftFibration_pointedObjectsTarget ⟨pt, hpt⟩) eφ
      (by rwa [← SSet.mapHomotopyCategory_map_homMk, heφ])
  exact ⟨asIso φ⟩

end PointedBasepointHelpers

section SpectrumZeroDetection

/-- A spectrum object `E : pointedFiniteSpaces ⟶ D` is zero if its values on all iterated
suspensions `Σ^m S^0` (`m : ℕ`) of the zero-sphere are final in `D`. -/
theorem isZero_of_forall_isFinal_spheres {D : SSet.{v + 1}} [D.Quasicategory]
    (ht : ∃ t, IsFinal D t)
    {a : (pointedFiniteSpaces.{v} : SSet.{v + 1}) ⟶
      (ihom ((Δ[1] : SSet.{v + 1}) ⊗ Δ[1])).obj (pointedFiniteSpaces.{v} : SSet.{v + 1})}
    (ha : IsSuspensionSection a)
    (z : {x : (pointedFiniteSpaces.{v} : SSet.{v + 1}) _⦋0⦌ // IsZeroSphere x})
    (E : (spectrumObjects D : SSet.{v + 1}) _⦋0⦌)
    (hE : ∀ m : ℕ, IsFinal D (((functionSpaceVertexEquiv _ D).symm E.val).app (op ⦋0⦌)
      ((functorPow (suspension a) m).app (op ⦋0⦌) z.val))) :
    IsZero (spectrumObjects D : SSet.{v + 1}) E := by
  let S : SSet.{v + 1} := finiteSpaces.{v}
  let P : SSet.{v + 1} := pointedFiniteSpaces.{v}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let : P.Quasicategory := pointedFiniteSpaces_quasicategory
  let : (spectrumObjects D : SSet.{v + 1}).Quasicategory := quasicategory_spectrumObjects D
  let Efun : P ⟶ D := (functionSpaceVertexEquiv P D).symm E.val
  have hEExc : IsExcisive Efun := (mem_fullSubcategory_obj_zero _ _).1 E.property.1
  have hERed : IsReduced Efun := (mem_fullSubcategory_obj_zero _ _).1 E.property.2
  have hPushP : AdmitsPushouts P :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts P).1
      admitsFiniteColimits_pointedFiniteSpaces).2
  have hCofP := hasCofiber_of_admitsPushouts isPointed_pointedFiniteSpaces hPushP
  -- Define `Q(X) : ∀ m, IsFinal D (Efun (Σ^m X))`.
  let Q : ObjectProperty P.HomotopyCategory := fun X ↦
    ∀ m : ℕ, IsFinal D (Efun.app (op ⦋0⦌) ((functorPow (suspension a) m).app (op ⦋0⦌) (objEquiv X)))
  have hQmk (X : P _⦋0⦌) : Q (mk X) ↔
      ∀ m : ℕ, IsFinal D (Efun.app (op ⦋0⦌) ((functorPow (suspension a) m).app (op ⦋0⦌) X)) := by
    rfl
  have : Q.IsClosedUnderIsomorphisms := by
    refine ⟨fun {X Y} e hX m ↦ ?_⟩
    have hIso := (SSet.mapHomotopyCategory (functorPow (suspension a) m ≫ Efun)).mapIso e
    exact isFinal_of_nonempty_iso (hX m) ⟨hIso⟩
  have hQZero : ∀ x : P _⦋0⦌, IsZero P x → Q (mk x) := by
    intro x hx
    refine (hQmk x).2 fun m ↦ hERed _ (isZero_app_functorPow_suspension ha hx m).2
  have hQInit : ∀ x : P _⦋0⦌, IsInitial P x → Q (mk x) :=
    fun x hx ↦ hQZero x (isZero_of_isInitial isPointed_pointedFiniteSpaces hx)
  -- `Q` is closed under pushouts via two cofiber rectangles.
  have hQPush : ∀ σ : (Δ[1] : SSet.{v + 1}) ⊗ Δ[1] ⟶ P, IsPushoutSquare σ →
      Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
      Q (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
    intro σ hσ hA hB hC
    -- Step 1: paste cofiber of `squareRightEdge σ : B → X` on the right of `σ`.
    obtain ⟨B₁, hB₁, hB₁Edge⟩ := hCofP (StronglySaturatedClasses.squareRightEdge σ)
    obtain ⟨P₁, hP₁L, hP₁R⟩ := exists_rectangle σ ((β_ _ _).hom ≫ B₁) hB₁Edge.symm
    let ρ₁ := rightSquareInclusion ≫ P₁
    let τ₁ := outerSquareInclusion ≫ P₁
    have hρ₁Push : IsPushoutSquare ρ₁ := by
      dsimp only [ρ₁]; rw [hP₁R]
      exact (StronglySaturatedClasses.isPushoutSquare_braiding_iff B₁).2 hB₁.2
    have hρ₁10 : IsZero P (ρ₁.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
      dsimp only [ρ₁]; rw [hP₁R]; exact hB₁.1
    have hτ₁Push : IsPushoutSquare τ₁ :=
      (isPushoutSquare_right_iff_outer_of_left P₁ (hP₁L ▸ hσ)).1 hρ₁Push
    have hτ₁Cof : IsCofiberSequence ((β_ _ _).hom ≫ τ₁) :=
      ⟨hρ₁10, (StronglySaturatedClasses.isPushoutSquare_braiding_iff τ₁).2 hτ₁Push⟩
    -- Step 2: paste cofiber of `squareRightEdge ((β_ _ _).hom ≫ τ₁) : C → K` on the right.
    obtain ⟨B₂, hB₂, hB₂Edge⟩ :=
      hCofP (StronglySaturatedClasses.squareRightEdge ((β_ _ _).hom ≫ τ₁))
    obtain ⟨P₂, hP₂L, hP₂R⟩ := exists_rectangle ((β_ _ _).hom ≫ τ₁) ((β_ _ _).hom ≫ B₂) hB₂Edge.symm
    let ρ₂ := rightSquareInclusion ≫ P₂
    have hρ₂Push : IsPushoutSquare ρ₂ := by
      dsimp only [ρ₂]; rw [hP₂R]
      exact (StronglySaturatedClasses.isPushoutSquare_braiding_iff B₂).2 hB₂.2
    have hρ₂10 : IsZero P (ρ₂.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
      dsimp only [ρ₂]; rw [hP₂R]; exact hB₂.1
    have hOuterSusp : IsSuspensionSquare (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
        (ρ₂.app (op ⦋0⦌) (squareShapeVertex 1 1))
        (functionSpaceVertexEquiv _ P (outerSquareInclusion ≫ P₂)) :=
      isSuspensionSquare_outer hρ₂10 (hP₂L ▸ hτ₁Cof.1) (hP₂L ▸ hτ₁Cof.2) hρ₂Push
        (by
          rw [hP₂L]
          change (outerSquareInclusion ≫ P₁).app (op ⦋0⦌) (squareShapeVertex 0 0) = _
          rw [← hP₁L]; rfl) rfl
    obtain ⟨θ, hθ, -⟩ := (ha.isSuspensionSquare (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))).existsUnique
      hOuterSusp.toIsZeroSquare (𝟙 _)
    have : IsIso θ :=
      isIso_of_hasSquareMap (ha.isSuspensionSquare _) hOuterSusp hθ
    have hQW : Q (mk (ρ₂.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
      refine Q.prop_of_iso (asIso θ) ((hQmk _).2 fun m ↦ ?_)
      have hsucc : functorPow (suspension a) (m + 1) = suspension a ≫ functorPow (suspension a) m := by
        induction m with
        | zero =>
          change 𝟙 P ≫ suspension a = suspension a ≫ 𝟙 P
          rw [Category.id_comp, Category.comp_id]
        | succ k ih =>
          have h1 : functorPow (suspension a) (k + 1 + 1) =
              functorPow (suspension a) (k + 1) ≫ suspension a :=
            Function.iterate_succ_apply' (fun G ↦ G ≫ suspension a) (k + 1) (𝟙 P)
          have h2 : functorPow (suspension a) (k + 1) =
              functorPow (suspension a) k ≫ suspension a :=
            Function.iterate_succ_apply' (fun G ↦ G ≫ suspension a) k (𝟙 P)
          calc
            functorPow (suspension a) (k + 1 + 1)
                = functorPow (suspension a) (k + 1) ≫ suspension a := h1
            _ = (suspension a ≫ functorPow (suspension a) k) ≫ suspension a := by rw [ih]
            _ = suspension a ≫ functorPow (suspension a) k ≫ suspension a := Category.assoc _ _ _
            _ = suspension a ≫ functorPow (suspension a) (k + 1) := by rw [← h2]
      have hAm := (hQmk _).1 hA (m + 1)
      rw [hsucc] at hAm
      exact hAm
    -- Deduce `Q(K)` from `ρ₂`.
    have hQK : Q (mk (ρ₂.app (op ⦋0⦌) (squareShapeVertex 0 1))) := by
      refine (hQmk _).2 fun m ↦ ?_
      have hPb : IsPullbackSquare (ρ₂ ≫ functorPow (suspension a) m ≫ Efun) := by
        rw [← Category.assoc]
        exact hEExc _ (isPushoutSquare_comp_functorPow_suspension ha hρ₂Push m)
      have h00eq : ρ₂.app (op ⦋0⦌) (squareShapeVertex 0 0) =
          σ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
        change (rightSquareInclusion ≫ P₂).app (op ⦋0⦌) (squareShapeVertex 0 0) = _
        have h1 : (rightSquareInclusion ≫ P₂).app (op ⦋0⦌) (squareShapeVertex 0 0) =
            (leftSquareInclusion ≫ P₂).app (op ⦋0⦌) (squareShapeVertex 1 0) := rfl
        rw [h1, hP₂L]
        change (outerSquareInclusion ≫ P₁).app (op ⦋0⦌) (squareShapeVertex 0 1) = _
        rw [← hP₁L]; rfl
      refine isFinal_zero_one_of_isPullbackSquare hPb ?_ ?_ ?_
      · change IsFinal D (Efun.app (op ⦋0⦌) ((functorPow (suspension a) m).app (op ⦋0⦌)
          (ρ₂.app (op ⦋0⦌) (squareShapeVertex 0 0))))
        rw [h00eq]; exact (hQmk _).1 hC m
      · exact (hQmk _).1 (hQZero _ hρ₂10) m
      · exact (hQmk _).1 hQW m
    -- Deduce `Q(X)` from `ρ₁`.
    have h01eq : ρ₁.app (op ⦋0⦌) (squareShapeVertex 0 1) =
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
      change (rightSquareInclusion ≫ P₁).app (op ⦋0⦌) (squareShapeVertex 0 1) = _
      rw [← hP₁L]; rfl
    have h00eq : ρ₁.app (op ⦋0⦌) (squareShapeVertex 0 0) =
        σ.app (op ⦋0⦌) (squareShapeVertex 1 0) := by
      change (rightSquareInclusion ≫ P₁).app (op ⦋0⦌) (squareShapeVertex 0 0) = _
      rw [← hP₁L]; rfl
    have h11eq : ρ₁.app (op ⦋0⦌) (squareShapeVertex 1 1) =
        ρ₂.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
      have h1 : (rightSquareInclusion ≫ P₂).app (op ⦋0⦌) (squareShapeVertex 0 1) =
          (leftSquareInclusion ≫ P₂).app (op ⦋0⦌) (squareShapeVertex 1 1) := rfl
      rw [h1, hP₂L]; rfl
    rw [← h01eq]
    refine (hQmk _).2 fun m ↦ ?_
    have hPb : IsPullbackSquare (ρ₁ ≫ functorPow (suspension a) m ≫ Efun) := by
      rw [← Category.assoc]
      exact hEExc _ (isPushoutSquare_comp_functorPow_suspension ha hρ₁Push m)
    refine isFinal_zero_one_of_isPullbackSquare hPb ?_ ?_ ?_
    · change IsFinal D (Efun.app (op ⦋0⦌) ((functorPow (suspension a) m).app (op ⦋0⦌)
        (ρ₁.app (op ⦋0⦌) (squareShapeVertex 0 0))))
      rw [h00eq]; exact (hQmk _).1 hB m
    · exact (hQmk _).1 (hQZero _ hρ₁10) m
    · change IsFinal D (Efun.app (op ⦋0⦌) ((functorPow (suspension a) m).app (op ⦋0⦌)
        (ρ₁.app (op ⦋0⦌) (squareShapeVertex 1 1))))
      rw [h11eq]; exact (hQmk _).1 hQK m
  -- `Q` is closed under all finite colimits in `P`.
  have hQFin : ∀ K : SSet.{v + 1}, K.Finite → StableUnderColimitsOfShape Q K :=
    stableUnderColimitsOfShape_finite_of_initial_pushouts admitsFiniteColimits_pointedFiniteSpaces
      Q hQInit hQPush
  -- Obtain the free pointed object adjunction `F_+ ⊣ U` on `finiteSpaces`.
  -- Work uniformly in `P₀ := (pointedObjects S).toSSet` to avoid definitional mismatches.
  let P₀ : SSet.{v + 1} := (pointedObjects S : SSet.{v + 1})
  let : P₀.Quasicategory := pointedFiniteSpaces_quasicategory
  let Q₀ : ObjectProperty P₀.HomotopyCategory := Q
  let : Q₀.IsClosedUnderIsomorphisms := inferInstanceAs Q.IsClosedUnderIsomorphisms
  have hQ₀Zero : ∀ x : P₀ _⦋0⦌, IsZero P₀ x → Q₀ (mk x) := hQZero
  have hQ₀Push : ∀ σ : (Δ[1] : SSet.{v + 1}) ⊗ Δ[1] ⟶ P₀, IsPushoutSquare σ →
      Q₀ (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
      Q₀ (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      Q₀ (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
      Q₀ (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := hQPush
  have hQ₀Fin : ∀ K : SSet.{v + 1}, K.Finite → StableUnderColimitsOfShape Q₀ K := hQFin
  have hCofP₀ : ∀ f : (Δ[1] : SSet.{v + 1}) ⟶ P₀, HasCofiber f := hCofP
  have hPointedP₀ : IsPointed P₀ := isPointed_pointedFiniteSpaces.{v}
  obtain ⟨F, hFadj⟩ := exists_leftAdjoint_pointedObjectsTarget exists_isFinal_finiteSpaces
    admitsFiniteColimits_finiteSpaces
  let U : P₀ ⟶ S := pointedObjectsTarget S
  obtain ⟨adj⟩ := hFadj.nonempty_adjunction
  -- Show `Q₀ (mk (F Y))` holds for every finite space `Y`.
  have hQFree : ∀ Y : S _⦋0⦌, Q₀ (mk (F.app (op ⦋0⦌) Y)) := by
    let Q' : ObjectProperty S.HomotopyCategory := Q₀.inverseImage (SSet.mapHomotopyCategory F)
    let : Q'.IsClosedUnderIsomorphisms :=
      ⟨fun e h ↦ Q₀.prop_of_iso ((SSet.mapHomotopyCategory F).mapIso e) h⟩
    have hQ'Pt : Q' (mk finitePt) := by
      have hFinPt : IsFinal (finiteSpaces.{v} : SSet.{v + 1}) finitePt :=
        isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι IsFiniteSpace)
          (by
            have h := ConcreteCategory.congr_hom
              (NatTrans.congr_app (toColimitClosure_ι (fun K ↦ K.Finite) onePointSpaceVertex)
                (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
            exact h.symm ▸ isFinal_onePointSpace.{v})
      let qB : ULift.{v + 1} Bool → ((Δ[0] : SSet.{v + 1}) ⟶ (finiteSpaces.{v} : SSet.{v + 1})) :=
        fun _ ↦ SSet.const finitePt
      obtain ⟨c, hc⟩ :=
        (admitsFiniteColimits_iff_exists_isInfinityColimit _).1 admitsFiniteColimits_finiteSpaces
          (∐ fun _ : ULift.{v + 1} Bool ↦ (Δ[0] : SSet.{v + 1})) (Sigma.desc qB)
      have hqB : (fun i : ULift.{v + 1} Bool ↦
          (SSet.const (if i.down then finitePt else finitePt) :
            (Δ[0] : SSet.{v + 1}) ⟶ (finiteSpaces.{v} : SSet.{v + 1}))) = qB :=
        funext fun i ↦ by cases i.down <;> rfl
      have hIsoF : ∀ (q : ULift.{v + 1} Bool → ((Δ[0] : SSet.{v + 1}) ⟶ (finiteSpaces.{v} : SSet.{v + 1})))
          (hqtrue : q ⟨true⟩ = SSet.const finitePt),
          q = (fun i ↦ SSet.const (if i.down then finitePt else finitePt)) →
          ∀ c (hc : IsInfinityColimit (Sigma.desc q) c),
            let leg := simplicialUndercategoryChange (r := SSet.const finitePt) (Sigma.desc q)
              (Sigma.ι (fun _ : ULift.{v + 1} Bool ↦ (Δ[0] : SSet.{v + 1})) ⟨true⟩) (𝟙 _)
              (by rw [Category.comp_id, Sigma.ι_comp_desc, hqtrue])
            Nonempty (mk (F.app (op ⦋0⦌) finitePt) ≅
              mk ((leg ≫ finalUndercategoryToPointed hFinPt).app (op ⦋0⦌) c)) := by
        rintro _ _ rfl c' hc'
        exact nonempty_iso_leftAdjoint_coproductPointing hFinPt hFadj finitePt c' hc'
      obtain ⟨isoF⟩ := hIsoF qB rfl hqB.symm c hc
      let leg := simplicialUndercategoryChange (r := qB ⟨true⟩) (Sigma.desc qB)
        (Sigma.ι (fun _ : ULift.{v + 1} Bool ↦ (Δ[0] : SSet.{v + 1})) ⟨true⟩)
        (𝟙 (finiteSpaces.{v} : SSet.{v + 1})) (by rw [Category.comp_id, Sigma.ι_comp_desc])
      let s₀ : (pointedFiniteSpaces.{v} : SSet.{v + 1}) _⦋0⦌ :=
        (leg ≫ finalUndercategoryToPointed hFinPt).app (op ⦋0⦌) c
      have hz₀ : IsZeroSphere s₀ := by
        refine ⟨hFinPt, c, hc, ⟨Iso.refl _⟩⟩
      obtain ⟨isoZ⟩ := nonempty_iso_of_isZeroSphere z.2 hz₀
      exact Q₀.prop_of_iso (isoZ ≪≫ isoF.symm) ((hQmk z.val).2 hE)
    have hGen := isColimitGenerated_toColimitClosure (𝒦 := fun K : SSet.{v + 1} ↦ K.Finite)
      onePointSpaceVertex.{v}
    intro Y
    exact @hGen Q' ⟨fun e h ↦ Q₀.prop_of_iso ((SSet.mapHomotopyCategory F).mapIso e) h⟩ (fun a ↦ by
      have ha0 : a = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      subst ha0
      exact hQ'Pt) (fun K hK ↦ stableUnderColimitsOfShape_iff.2 fun q hq hv ↦
        stableUnderColimitsOfShape_iff.1 (hQ₀Fin K hK) (q ≫ F) (hFadj.isColimitDiagram_comp q hq) hv)
      (mk Y)
  -- For any `X : P₀ _⦋0⦌`, show `Q₀ (mk X)` via the cofiber of `F(U zP) → F(U X)`.
  have hQAll : ∀ X : P₀ _⦋0⦌, Q₀ (mk X) := by
    intro X
    obtain ⟨zP, hzP⟩ := hPointedP₀
    obtain ⟨eP⟩ := nonempty_edge_of_isZero_left hzP X
    obtain ⟨c, hcCof, hcTop⟩ := hCofP₀ (SSet.yonedaEquiv.symm (eP.map (U ≫ F)).edge)
    obtain ⟨fC, pC, qC, rC, hSqC⟩ := exists_isSquareWithSides c
    have hfCedge : fC.edge = (eP.map (U ≫ F)).edge :=
      SSet.yonedaEquiv.symm.injective (hSqC.left.trans hcTop)
    have hc00 : c.app (op ⦋0⦌) (squareShapeVertex 0 0) = F.app (op ⦋0⦌) (U.app (op ⦋0⦌) zP) :=
      fC.src_eq.symm.trans ((congrArg (P₀.δ 1) hfCedge).trans (eP.map (U ≫ F)).src_eq)
    have hc10 : c.app (op ⦋0⦌) (squareShapeVertex 1 0) = F.app (op ⦋0⦌) (U.app (op ⦋0⦌) X) :=
      fC.tgt_eq.symm.trans ((congrArg (P₀.δ 0) hfCedge).trans (eP.map (U ≫ F)).tgt_eq)
    have hK : Q₀ (mk (c.app (op ⦋0⦌) (squareShapeVertex 1 1))) :=
      hQ₀Push c hcCof.2 (hc00 ▸ hQFree _) (hc10 ▸ hQFree _) (hQ₀Zero _ hcCof.1)
    have hInitPushS := (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts S).1
      admitsFiniteColimits_finiteSpaces
    obtain ⟨isoKX⟩ := nonempty_iso_cofiber_freePointed exists_isFinal_finiteSpaces
      hInitPushS.1 hInitPushS.2 adj hzP eP hcCof hcTop
    exact Q₀.prop_of_iso isoKX hK
  -- Every vertex of `P` is sent to a final object of `D`, so `E` is final and hence zero in `Sp(D)`.
  have hFinalE : IsFinal (spectrumObjects D : SSet.{v + 1}) E := by
    have hFF : SimplicialMap.IsFullyFaithful (spectrumObjects D).ι := by
      have : ((ihom P).obj D).Quasicategory := functorSimplicialSet_quasicategory P D
      have hEq : spectrumObjects D = fullSubcategory ((ihom P).obj D)
          (fun x ↦ IsExcisive ((functionSpaceVertexEquiv P D).symm (objEquiv x)) ∧
            IsReduced ((functionSpaceVertexEquiv P D).symm (objEquiv x))) := by
        ext n σ; exact forall_and.symm
      rw [hEq]
      exact isFullyFaithful_fullSubcategory_ι _
    refine isFinal_of_isFullyFaithful hFF ?_
    rw [isFinal_iff_isProductDiagram_emptyProductCone]
    refine isLimitDiagram_functor_of_pointwise _ fun X ↦ ?_
    have hEComp : emptyProductCone ((spectrumObjects D).ι.app (op ⦋0⦌) E) ≫ evalAtVertex X D =
        emptyProductCone ((evalAtVertex X D).app (op ⦋0⦌) E.val) :=
      emptyProductCone_comp _ _
    have hVal : (evalAtVertex X D).app (op ⦋0⦌) E.val = Efun.app (op ⦋0⦌) X := by
      have h1 := evalAtVertex_app_functionSpaceVertexEquiv Efun X
      rwa [Equiv.apply_symm_apply] at h1
    have hLim : IsLimitDiagram (emptyProductCone ((evalAtVertex X D).app (op ⦋0⦌) E.val)) := by
      change IsProductDiagram (emptyProductCone ((evalAtVertex X D).app (op ⦋0⦌) E.val))
      rw [← isFinal_iff_isProductDiagram_emptyProductCone, hVal]
      exact (hQmk X).1 (hQAll X) 0
    exact hEComp.symm ▸ hLim
  obtain ⟨d, hd⟩ := ht
  obtain ⟨zSp, -, hzSp⟩ := isZero_const_reducedExcisive (C := P) isPointed_pointedFiniteSpaces hd
  exact isZero_of_isFinal hzSp hFinalE

end SpectrumZeroDetection

section SphereSpectrumDetection

/-- In the stable presentable quasicategory `Sp = spectrumObjects spaces.{v}`, the sphere
spectrum `𝕊 = L(*)` (where `L ⊣ Ω∞`) and all its integer shifts `𝕊[n]` are compact objects that
jointly detect zero objects and isomorphisms in the homotopy category. -/
theorem exists_sphere_spectrum_detection
    (z : {x : (pointedFiniteSpaces.{v} : SSet.{v + 1}) _⦋0⦌ // IsZeroSphere x})
    {s t : (spectrumObjects spaces.{v} : SSet.{v + 1}) ⟶
      (ihom ((Δ[1] : SSet.{v + 1}) ⊗ Δ[1])).obj (spectrumObjects spaces.{v} : SSet.{v + 1})}
    (hs : IsSuspensionSection s) (htLoop : IsLoopSection t) :
    let Sp : SSet.{v + 1} := spectrumObjects spaces.{v}
    let : Sp.Quasicategory := quasicategory_spectrumObjects spaces.{v}
    IsPresentableQuasicategory.{v, v + 1} Sp ∧
    ∃ L : spaces.{v} ⟶ Sp,
      IsQuasicategoryLeftAdjoint L (omegaInfinity spaces.{v} z) ∧
      let 𝕊 : Sp _⦋0⦌ := L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{v})
      (∀ n : ℤ, IsCompactObject.{v + 1, v} ((shiftFunctor s t n).app (op ⦋0⦌) 𝕊)) ∧
      (∀ E : Sp _⦋0⦌,
        (∀ n : ℤ, Nonempty (Unique (mk ((shiftFunctor s t n).app (op ⦋0⦌) 𝕊) ⟶ mk E))) →
        IsZero Sp E) ∧
      (∀ {A B : Sp _⦋0⦌} (θ : mk A ⟶ mk B),
        (∀ n : ℤ, Function.Bijective
          (fun g : mk ((shiftFunctor s t n).app (op ⦋0⦌) 𝕊) ⟶ mk A ↦ g ≫ θ)) →
        IsIso θ) := by
  let Sp : SSet.{v + 1} := spectrumObjects spaces.{v}
  let : Sp.Quasicategory := quasicategory_spectrumObjects spaces.{v}
  let : (pointedFiniteSpaces.{v} : SSet.{v + 1}).Quasicategory := pointedFiniteSpaces_quasicategory
  have hSpacesFin : ∃ t, IsFinal spaces.{v} t := ⟨_, isFinal_onePointSpace.{v}⟩
  have hSpacesPb : AdmitsPullbacks spaces.{v} := fun p ↦
    let ⟨q, h1, _, h2⟩ := exists_limitDiagram_spaces p
    ⟨q, h1, h2⟩
  have hStabSp : IsStable Sp := isStable_spectrumObjects hSpacesFin hSpacesPb
  let : (reducedExcisiveFunctors pointedFiniteSpaces.{v}.toSSet spaces.{v} : SSet.{v + 1}).Quasicategory :=
    quasicategory_spectrumObjects spaces.{v}
  obtain ⟨hPresSp, hAdjAll⟩ := presentable_and_exists_leftAdjoint_eval_reducedExcisiveFunctors
    isEssentiallySmallQuasicategory_pointedFiniteSpaces.{v} isPresentableQuasicategory_spaces.{v}
  obtain ⟨L, hL⟩ := hAdjAll z.val
  let 𝕊 : Sp _⦋0⦌ := L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{v})
  have hZeroDetect : ∀ E : Sp _⦋0⦌,
      (∀ n : ℤ, Nonempty (Unique (mk ((shiftFunctor s t n).app (op ⦋0⦌) 𝕊) ⟶ mk E))) →
      IsZero Sp E := by
    intro E hE
    obtain ⟨adj⟩ := hL.nonempty_adjunction
    obtain ⟨a, ha⟩ := exists_isSuspensionSection_pointedFiniteSpaces.{v}
    -- First show `leftMappingSpace (𝕊[n]) E` is weakly contractible for all `n : ℤ`.
    have hContr : ∀ n : ℤ,
        IsWeaklyContractible (leftMappingSpace ((shiftFunctor s t n).app (op ⦋0⦌) 𝕊) E) := by
      let A : ObjectProperty Sp.HomotopyCategory := fun X ↦
        ∃ k : ℤ, Nonempty (mk ((shiftFunctor s t k).app (op ⦋0⦌) 𝕊) ≅ X)
      have hA : ∀ {x y : Sp _⦋0⦌}, IsSuspension x y → A (mk x) → A (mk y) := by
        rintro x y hxy ⟨k, ⟨ek⟩⟩
        obtain ⟨eAdd⟩ := hStabSp.nonempty_mapHomotopyCategory_shiftFunctor_iso hs htLoop k 1
        have hSusp1 : IsSuspension ((shiftFunctor s t k).app (op ⦋0⦌) 𝕊)
            ((suspension s).app (op ⦋0⦌) ((shiftFunctor s t k).app (op ⦋0⦌) 𝕊)) := by
          let hsSq := hs.isSuspensionSquare ((shiftFunctor s t k).app (op ⦋0⦌) 𝕊)
          let σ := (functionSpaceVertexEquiv _ Sp).symm
            (s.app (op ⦋0⦌) ((shiftFunctor s t k).app (op ⦋0⦌) 𝕊))
          have hEv (v : ((Δ[1] : SSet.{v + 1}) ⊗ Δ[1]) _⦋0⦌) :
              σ.app (op ⦋0⦌) v =
                (evalAtVertex v Sp).app (op ⦋0⦌)
                  (s.app (op ⦋0⦌) ((shiftFunctor s t k).app (op ⦋0⦌) 𝕊)) := by
            have h1 := evalAtVertex_app_functionSpaceVertexEquiv σ v
            rw [Equiv.apply_symm_apply] at h1
            exact h1.symm
          exact ⟨σ, ⟨hEv (squareShapeVertex 0 1) ▸ hsSq.zero_one, hsSq.isPushoutSquare⟩,
            hEv (squareShapeVertex 1 0) ▸ hsSq.one_zero,
            (hEv (squareShapeVertex 0 0)).trans hsSq.zero_zero,
            (hEv (squareShapeVertex 1 1)).trans hsSq.one_one⟩
        obtain ⟨isoY⟩ := hSusp1.nonempty_iso_right hStabSp hxy ek
        have hShift1 : shiftFunctor s t (1 : ℤ) = suspension s := by
          change functorZPow (suspension s) (loopFunctor t) 1 = suspension s
          simp [functorZPow, functorPow]
        have hIsoStep : mk ((shiftFunctor s t (k + 1)).app (op ⦋0⦌) 𝕊) ≅
            mk ((suspension s).app (op ⦋0⦌) ((shiftFunctor s t k).app (op ⦋0⦌) 𝕊)) :=
          (eAdd.symm.app (mk 𝕊)) ≪≫ eqToIso (by rw [hShift1]; rfl)
        exact ⟨k + 1, ⟨hIsoStep ≪≫ isoY⟩⟩
      intro n
      refine hStabSp.isWeaklyContractible_leftMappingSpace hA ⟨n, ⟨Iso.refl _⟩⟩ fun a ⟨k, ⟨ek⟩⟩ ↦ ?_
      obtain ⟨uk⟩ := hE k
      exact ⟨fun f g ↦ (cancel_epi ek.hom).1 (uk.instSubsingleton.elim _ _)⟩
    -- Next show `∀ K : spaces.{v} _⦋0⦌, ∀ n : ℤ, IsWeaklyContractible (leftMappingSpace ((L K)[n]) E)`.
    have hContrAll : ∀ (K : spaces.{v} _⦋0⦌) (n : ℤ),
        IsWeaklyContractible
          (leftMappingSpace ((shiftFunctor s t n).app (op ⦋0⦌) (L.app (op ⦋0⦌) K)) E) := by
      let R : ObjectProperty spaces.{v}.HomotopyCategory := fun K ↦
        ∀ n : ℤ, IsWeaklyContractible
          (leftMappingSpace ((shiftFunctor s t n).app (op ⦋0⦌) (L.app (op ⦋0⦌) (objEquiv K))) E)
      let hRiso : R.IsClosedUnderIsomorphisms := by
        refine ⟨fun {X Y} e hX n ↦ ?_⟩
        let x := (shiftFunctor s t n).app (op ⦋0⦌) (L.app (op ⦋0⦌) (objEquiv X))
        let y := (shiftFunctor s t n).app (op ⦋0⦌) (L.app (op ⦋0⦌) (objEquiv Y))
        have eSp : mk x ≅ mk y :=
          (SSet.mapHomotopyCategory (L ≫ shiftFunctor s t n)).mapIso
            (eqToIso (HomotopyCategory.objEquiv.symm_apply_apply X).symm ≪≫ e ≪≫
              eqToIso (HomotopyCategory.objEquiv.symm_apply_apply Y))
        obtain ⟨ef, hef⟩ := exists_edge_mk eSp.hom
        let q : simplicialJoin (Δ[0] : SSet.{v + 1}) Δ[0] ⟶ Sp :=
          (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm ef.edge
        have hqCol : IsColimitDiagram q := by
          have hIsoEf : IsIso (homMk ef) := by rw [hef]; exact eSp.isIso_hom
          exact isColimitDiagram_pointCone_of_isEquivalenceEdge
            (isIso_homMk_of_edge_eq ef _ (by
              apply SSet.yonedaEquiv.symm.injective
              rw [Edge.mk'_edge, Equiv.symm_apply_apply]) hIsoEf)
        have hres := ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram
          q hqCol E (fun v ↦ by
            have hv0 : v = stdSimplex.obj₀Equiv.symm 0 :=
              stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
            subst hv0
            have hInl : simplicialJoinInl (Δ[0] : SSet.{v + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
                stdSimplex.δ (1 : Fin 2) := by
              rw [simplicialJoinStdIso_inl,
                show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) by decide]
              rfl
            have hqInl : simplicialJoinInl (Δ[0] : SSet.{v + 1}) Δ[0] ≫ q =
                stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm ef.edge := by
              dsimp only [q]; rw [← Category.assoc, hInl]
            have hxEq : (simplicialRightConeDiagram.app (Δ[0] : SSet.{v + 1}) ≫ q).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0) = x := by
              have h1 : (simplicialJoinInl (Δ[0] : SSet.{v + 1}) Δ[0] ≫ q).app (op ⦋0⦌)
                  (stdSimplex.obj₀Equiv.symm 0) =
                  SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm ef.edge) := by
                rw [← hqInl]
                exact congrArg ((simplicialJoinInl (Δ[0] : SSet.{v + 1}) Δ[0] ≫ q).app (op ⦋0⦌))
                  (by apply stdSimplex.obj₀Equiv.injective; decide)
              refine h1.trans ?_
              rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
              exact ef.src_eq
            change IsWeaklyContractible (leftMappingSpace
              ((simplicialRightConeDiagram.app (Δ[0] : SSet.{v + 1}) ≫ q).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0)) E)
            rw [hxEq]; exact hX n)
        have hInr : simplicialJoinInr (Δ[0] : SSet.{v + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
            stdSimplex.δ (0 : Fin 2) := by
          rw [simplicialJoinStdIso_inr,
            show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide]
          rfl
        have hqInr : simplicialJoinInr (Δ[0] : SSet.{v + 1}) Δ[0] ≫ q =
            stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm ef.edge := by
          dsimp only [q]; rw [← Category.assoc, hInr]
        have hyEq : q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{v + 1}) Δ[0]).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) = y := by
          have h1 : (simplicialJoinInr (Δ[0] : SSet.{v + 1}) Δ[0] ≫ q).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) =
              SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm ef.edge) := by
            rw [← hqInr]
            exact congrArg ((simplicialJoinInr (Δ[0] : SSet.{v + 1}) Δ[0] ≫ q).app (op ⦋0⦌))
              (by apply stdSimplex.obj₀Equiv.injective; decide)
          refine h1.trans ?_
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
          exact ef.tgt_eq
        change IsWeaklyContractible (leftMappingSpace (q.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{v + 1}) Δ[0]).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))) E) at hres
        rwa [hyEq] at hres
      have hRcol : ∀ (J : SSet.{v + 1}), FunctorToTypes.Small.{v} J →
          StableUnderColimitsOfShape R J := by
        intro J _
        refine stableUnderColimitsOfShape_iff.2 fun q hq hv n ↦ ?_
        let q' : simplicialJoin J (Δ[0] : SSet.{v + 1}) ⟶ spaces.{v} := q
        have hColL : IsColimitDiagram (q' ≫ L ≫ shiftFunctor s t n) := by
          have hEqv : SSet.categoricalEquivalences (shiftFunctor s t n) := by
            refine (SSet.categoricalEquivalences_iff_exists_inverse _).2
              ⟨shiftFunctor s t (-n), ?_, ?_⟩
            · have h1 := hStabSp.areHomotopic_shiftFunctor_add hs htLoop n (-n)
              rw [add_neg_cancel] at h1
              exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1
            · have h1 := hStabSp.areHomotopic_shiftFunctor_add hs htLoop (-n) n
              rw [neg_add_cancel] at h1
              exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1
          rw [← Category.assoc]
          exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hEqv _).2
            (hL.isColimitDiagram_comp q' hq)
        have hRes := ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram
          (q' ≫ L ≫ shiftFunctor s t n) hColL E (fun j ↦ hv j n)
        have hObjEq : objEquiv (mk (colimitConeApex q)) = colimitConeApex q :=
          Equiv.apply_symm_apply HomotopyCategory.objEquiv _
        have hApexEq : (q' ≫ L ≫ shiftFunctor s t n).app (op ⦋0⦌)
            ((simplicialJoinInr J (Δ[0] : SSet.{v + 1})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
            (shiftFunctor s t n).app (op ⦋0⦌) (L.app (op ⦋0⦌) (objEquiv (mk (colimitConeApex q)))) := by
          have hPtEq : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{v + 1}) _⦋0⦌) =
              stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
            stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
          rw [hObjEq]
          change (shiftFunctor s t n).app (op ⦋0⦌) (L.app (op ⦋0⦌)
            ((simplicialJoinInr J (Δ[0] : SSet.{v + 1}) ≫ q').app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))) = _
          rw [hPtEq]
          rfl
        exact hApexEq ▸ hRes
      -- Transfer along `printedPresheavesPtIso : printedPresheaves Δ[0] ≅ spaces`.
      let ePt := printedPresheavesPtIso.{v}
      let R' : ObjectProperty (printedPresheaves (Δ[0] : SSet.{v})).HomotopyCategory :=
        R.inverseImage (SSet.mapHomotopyCategory ePt.hom)
      have hGen := (isFreeCocompletion_printedYonedaEmbedding (Δ[0] : SSet.{v})).isColimitGenerated
      have hR'All : ∀ X : (printedPresheaves (Δ[0] : SSet.{v})).HomotopyCategory, R' X := by
        refine fun X ↦ @hGen R' ⟨fun e h ↦ R.prop_of_iso ((SSet.mapHomotopyCategory ePt.hom).mapIso e) h⟩
          (fun a ↦ ?_) (fun J hJ ↦ ?_) X
        · obtain ⟨a0⟩ := a
          have hFinA : IsFinal (Δ[0] : SSet.{v}) a0 := fun n g _ ↦
            ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
          have hFinRep : IsFinal (printedPresheaves (Δ[0] : SSet.{v}))
              ((printedYonedaEmbedding (Δ[0] : SSet.{v})).app (op ⦋0⦌) ⟨a0⟩) :=
            isFinal_printedYonedaVertex hFinA
          have hFinImg : IsFinal spaces.{v}
              (ePt.hom.app (op ⦋0⦌) ((printedYonedaEmbedding (Δ[0] : SSet.{v})).app (op ⦋0⦌) ⟨a0⟩)) :=
            (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
              (SSet.categoricalEquivalences.of_isIso ePt.hom) _).1 hFinRep
          obtain ⟨isoPt⟩ := ToposShape.nonempty_iso_of_isFinal isFinal_onePointSpace.{v} hFinImg
          exact R.prop_of_iso isoPt (fun n ↦ by
            have h0 : objEquiv (mk (spaces.ofKan onePointSpace.{v})) = spaces.ofKan onePointSpace.{v} :=
              Equiv.apply_symm_apply HomotopyCategory.objEquiv _
            change IsWeaklyContractible (leftMappingSpace ((shiftFunctor s t n).app (op ⦋0⦌)
              (L.app (op ⦋0⦌) (objEquiv (mk (spaces.ofKan onePointSpace.{v}))))) E)
            rw [h0]
            exact hContr n)
        · refine stableUnderColimitsOfShape_iff.2 fun q hq hv ↦ ?_
          have hq' : IsColimitDiagram (q ≫ ePt.hom) :=
            (isColimitDiagram_comp_iff_of_categoricalEquivalences
              (categoricalEquivalences.of_isIso ePt.hom) q).2 hq
          exact stableUnderColimitsOfShape_iff.1 (hRcol J hJ) (q ≫ ePt.hom) hq' hv
      intro K n
      have hK' := hR'All (mk (ePt.inv.app (op ⦋0⦌) K)) n
      have hEqK : objEquiv (mk (ePt.hom.app (op ⦋0⦌) (ePt.inv.app (op ⦋0⦌) K))) = K := by
        have h0 : objEquiv (mk (ePt.hom.app (op ⦋0⦌) (ePt.inv.app (op ⦋0⦌) K))) =
            ePt.hom.app (op ⦋0⦌) (ePt.inv.app (op ⦋0⦌) K) :=
          Equiv.apply_symm_apply HomotopyCategory.objEquiv _
        rw [h0]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ePt.inv_hom_id (op ⦋0⦌)) K
      change IsWeaklyContractible (leftMappingSpace ((shiftFunctor s t n).app (op ⦋0⦌)
        (L.app (op ⦋0⦌) (objEquiv (mk (ePt.hom.app (op ⦋0⦌) (ePt.inv.app (op ⦋0⦌) K)))))) E) at hK'
      exact hEqK ▸ hK'
    -- Deduce that `(shiftFunctor s t m ≫ omegaInfinity) E` is final in `spaces.{v}` for all `m : ℕ`.
    refine isZero_of_forall_isFinal_spheres hSpacesFin ha z E fun m ↦ ?_
    have hHom := areHomotopic_shiftedOmegaInfinity_evalAtVertex spaces.{v} hSpacesFin hSpacesPb z
      hs htLoop ha m ((functorPow (suspension a) m).app (op ⦋0⦌) z.val) ⟨Iso.refl _⟩
    obtain ⟨isoEval⟩ := hHom.nonempty_vertex_iso E
    have hTerm : IsFinal spaces.{v}
        ((shiftFunctor s t (m : ℤ) ≫ omegaInfinity spaces.{v} z).app (op ⦋0⦌) E) := by
      have hUniq : ∀ K : spaces.{v} _⦋0⦌,
          Nonempty (Unique (mk K ⟶
            mk ((shiftFunctor s t (m : ℤ) ≫ omegaInfinity spaces.{v} z).app (op ⦋0⦌) E))) := by
        intro K
        obtain ⟨hU⟩ := ToposShape.nonempty_unique_hom_of_isWeaklyContractible (hContrAll K (-m))
        let Fm := SSet.mapHomotopyCategory (shiftFunctor s t (m : ℤ))
        have : Fm.IsEquivalence := hStabSp.isEquivalence_mapHomotopyCategory_shiftFunctor hs htLoop m
        obtain ⟨eShift⟩ := hStabSp.nonempty_mapHomotopyCategory_shiftFunctor_iso hs htLoop (-m) m
        have hZero : shiftFunctor s t (0 : ℤ) = 𝟙 Sp := by
          change functorZPow (suspension s) (loopFunctor t) 0 = 𝟙 Sp
          rfl
        have hIsoLK : Fm.obj (mk ((shiftFunctor s t (-m)).app (op ⦋0⦌) (L.app (op ⦋0⦌) K))) ≅
            mk (L.app (op ⦋0⦌) K) :=
          eShift.app (mk (L.app (op ⦋0⦌) K)) ≪≫
            eqToIso (by rw [neg_add_cancel, hZero]; rfl)
        let e1 : (mk ((shiftFunctor s t (-m)).app (op ⦋0⦌) (L.app (op ⦋0⦌) K)) ⟶ mk E) ≃
            (mk (L.app (op ⦋0⦌) K) ⟶ mk ((shiftFunctor s t (m : ℤ)).app (op ⦋0⦌) E)) :=
          (Equiv.ofBijective (fun f ↦ Fm.map f) ⟨fun _ _ h ↦ Fm.map_injective h, Fm.map_surjective⟩).trans
            (Iso.homCongr hIsoLK (Iso.refl _))
        let e2 := adj.homEquiv (mk K) (mk ((shiftFunctor s t (m : ℤ)).app (op ⦋0⦌) E))
        exact ⟨Equiv.unique (e1.trans e2).symm⟩
      obtain ⟨hT⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
        isFinal_onePointSpace.{v}).isTerminal_homotopyCategory
      have hT' : CategoryTheory.Limits.IsTerminal
          (mk ((shiftFunctor s t (m : ℤ) ≫ omegaInfinity spaces.{v} z).app (op ⦋0⦌) E)) :=
        CategoryTheory.Limits.IsTerminal.ofUniqueHom
          (fun X ↦ eqToHom (HomotopyCategory.objEquiv.symm_apply_apply X).symm ≫
            (hUniq (objEquiv X)).some.default)
          (fun X f ↦ by
            have hSub : Subsingleton (mk (objEquiv X) ⟶
                mk ((shiftFunctor s t (m : ℤ) ≫ omegaInfinity spaces.{v} z).app (op ⦋0⦌) E)) :=
              (hUniq (objEquiv X)).some.instSubsingleton
            have hEq : eqToHom (HomotopyCategory.objEquiv.symm_apply_apply X) ≫ f =
                (hUniq (objEquiv X)).some.default := hSub.elim _ _
            calc
              f = eqToHom (HomotopyCategory.objEquiv.symm_apply_apply X).symm ≫
                    eqToHom (HomotopyCategory.objEquiv.symm_apply_apply X) ≫ f := by simp
              _ = eqToHom (HomotopyCategory.objEquiv.symm_apply_apply X).symm ≫
                    (hUniq (objEquiv X)).some.default := by rw [hEq])
      exact isFinal_of_nonempty_iso isFinal_onePointSpace.{v} ⟨hT.uniqueUpToIso hT'⟩
    have hEfunEq : ((spectrumObjects spaces.{v}).ι ≫
        evalAtVertex ((functorPow (suspension a) m).app (op ⦋0⦌) z.val) spaces.{v}).app (op ⦋0⦌) E =
        ((functionSpaceVertexEquiv _ spaces.{v}).symm E.val).app (op ⦋0⦌)
          ((functorPow (suspension a) m).app (op ⦋0⦌) z.val) := by
      have h1 := evalAtVertex_app_functionSpaceVertexEquiv
        ((functionSpaceVertexEquiv _ spaces.{v}).symm E.val)
        ((functorPow (suspension a) m).app (op ⦋0⦌) z.val)
      rwa [Equiv.apply_symm_apply] at h1
    rw [← hEfunEq]
    exact isFinal_of_nonempty_iso hTerm ⟨isoEval⟩
  refine ⟨hPresSp, L, hL, ?_, hZeroDetect, ?_⟩
  · -- Compactness of `𝕊[n]`.
    have hPtFin : IsFiniteSpace (mk (spaces.ofKan onePointSpace.{v})) :=
      colimitClosure_app onePointSpaceVertex (stdSimplex.obj₀Equiv.symm 0)
    have hPtComp : IsCompactObject.{v + 1, v} (spaces.ofKan onePointSpace.{v}) :=
      isCompactObject_of_isFiniteSpace hPtFin
    have hSComp : IsCompactObject.{v + 1, v} 𝕊 :=
      isCompactObject_leftAdjoint_eval_reducedExcisiveFunctors
        FunctorFilteredColimits.hasLeftExactFilteredColimits_spaces.{v} hL hPtComp
    intro n
    have hEqv : SSet.categoricalEquivalences (shiftFunctor s t n) := by
      refine (SSet.categoricalEquivalences_iff_exists_inverse _).2 ⟨shiftFunctor s t (-n), ?_, ?_⟩
      · have h1 := hStabSp.areHomotopic_shiftFunctor_add hs htLoop n (-n)
        rw [add_neg_cancel] at h1
        exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1
      · have h1 := hStabSp.areHomotopic_shiftFunctor_add hs htLoop (-n) n
        rw [neg_add_cancel] at h1
        exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1
    exact (isCompactObject_iff_isKappaCompactObject.{v + 1, v, v} _).2
      (isKappaCompactObject_of_categoricalEquivalences hEqv
        ((isCompactObject_iff_isKappaCompactObject.{v + 1, v, v} _).1 hSComp))
  · -- Isomorphism detection by `{𝕊[n]}_{n : ℤ}`.
    intro A B θ hθ
    obtain ⟨_, _⟩ := hStabSp.exists_preadditive
    have : HasZeroObject Sp.HomotopyCategory := by
      obtain ⟨zSp, hzSp⟩ := hStabSp.1
      exact (isZero_homotopyCategory hzSp).hasZeroObject
    have : HasBinaryBiproducts Sp.HomotopyCategory := .of_hasBinaryProducts
    have : (SSet.mapHomotopyCategory (suspension s)).IsEquivalence :=
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (hStabSp.categoricalEquivalences_suspension hs)).isEquivalence_mapHomotopyCategory
    have hTriAx := hStabSp.triangulationAxioms hs
    obtain ⟨hShift, hShiftAdd, hPretri, e1, hIsTri, _⟩ :=
      (HigherAlgebra.Triangulated.triangulationAxioms_iff
        (SSet.mapHomotopyCategory (suspension s)) (IsTriangle s)).1 hTriAx
    let : HasShift Sp.HomotopyCategory ℤ := hShift
    let : ∀ n : ℤ, (CategoryTheory.shiftFunctor Sp.HomotopyCategory n).Additive := hShiftAdd
    let : CategoryTheory.Pretriangulated Sp.HomotopyCategory := hPretri
    let : CategoryTheory.IsTriangulated Sp.HomotopyCategory := hIsTri
    obtain ⟨C', g, h, hT⟩ := CategoryTheory.Pretriangulated.distinguished_cocone_triangle θ
    let C : Sp _⦋0⦌ := objEquiv C'
    have hCeq : mk C = C' := HomotopyCategory.objEquiv.symm_apply_apply C'
    have hT_rot := CategoryTheory.Pretriangulated.rot_of_distTriang _ hT
    have hZeroC : IsZero Sp C := by
      refine hZeroDetect C fun n ↦ ⟨⟨⟨0⟩, fun u ↦ ?_⟩⟩
      let u' : mk ((shiftFunctor s t n).app (op ⦋0⦌) 𝕊) ⟶ C' := u ≫ eqToHom hCeq
      have h1 : (u' ≫ h) ≫ (CategoryTheory.shiftFunctor Sp.HomotopyCategory (1 : ℤ)).map θ = 0 := by
        have h2 := CategoryTheory.Pretriangulated.comp_distTriang_mor_zero₂₃ _ hT_rot
        change h ≫ (-(CategoryTheory.shiftFunctor Sp.HomotopyCategory (1 : ℤ)).map θ) = 0 at h2
        rw [Preadditive.comp_neg, neg_eq_zero] at h2
        rw [Category.assoc, h2, Limits.comp_zero]
      have huh : u' ≫ h = 0 := by
        obtain ⟨eAdd⟩ := hStabSp.nonempty_mapHomotopyCategory_shiftFunctor_iso hs htLoop (n - 1) 1
        have hShift1 : shiftFunctor s t (1 : ℤ) = suspension s := by
          change functorZPow (suspension s) (loopFunctor t) 1 = suspension s
          simp [functorZPow, functorPow]
        have hIsoN : (CategoryTheory.shiftFunctor Sp.HomotopyCategory (1 : ℤ)).obj
            (mk ((shiftFunctor s t (n - 1)).app (op ⦋0⦌) 𝕊)) ≅
            mk ((shiftFunctor s t n).app (op ⦋0⦌) 𝕊) :=
          e1.app _ ≪≫ eqToIso (by rw [← hShift1]; rfl) ≪≫ eAdd.app (mk 𝕊) ≪≫
            eqToIso (by rw [sub_add_cancel]; rfl)
        let F1 := CategoryTheory.shiftFunctor Sp.HomotopyCategory (1 : ℤ)
        have hPre : F1.map (F1.preimage (hIsoN.hom ≫ u' ≫ h)) ≫ F1.map θ = 0 := by
          rw [Functor.map_preimage, Category.assoc, h1, Limits.comp_zero]
        have hPre0 : F1.preimage (hIsoN.hom ≫ u' ≫ h) ≫ θ = 0 := by
          apply F1.map_injective
          rw [Functor.map_comp, hPre, Functor.map_zero]
        have hZero0 : F1.preimage (hIsoN.hom ≫ u' ≫ h) = 0 :=
          (hθ (n - 1)).1 (hPre0.trans (Limits.zero_comp.symm))
        have hIsoZero : hIsoN.hom ≫ u' ≫ h = 0 := by
          rw [← F1.map_preimage (hIsoN.hom ≫ u' ≫ h), hZero0, Functor.map_zero]
        exact (cancel_epi hIsoN.hom).1 (hIsoZero.trans (Limits.comp_zero.symm))
      obtain ⟨v, hv⟩ := CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₃ _ hT u' huh
      obtain ⟨w, rfl⟩ := (hθ n).2 v
      have hu'0 : u' = 0 := by
        rw [hv]
        dsimp only
        rw [Category.assoc]
        change w ≫ (CategoryTheory.Pretriangulated.Triangle.mk θ g h).mor₁ ≫
          (CategoryTheory.Pretriangulated.Triangle.mk θ g h).mor₂ = 0
        rw [CategoryTheory.Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT, Limits.comp_zero]
      have hEq := congrArg (· ≫ eqToHom hCeq.symm) hu'0
      simpa only [u', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Limits.zero_comp] using hEq
    have hC'Zero : CategoryTheory.Limits.IsZero C' := by
      rw [← hCeq]; exact isZero_homotopyCategory hZeroC
    exact (CategoryTheory.Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1 hC'Zero

end SphereSpectrumDetection

end HigherAlgebra.Spectra

