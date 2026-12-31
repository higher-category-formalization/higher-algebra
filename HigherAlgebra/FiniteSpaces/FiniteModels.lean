module

public import HigherAlgebra.FiniteSpaces.Defs
public import HigherToposTheory.Chapter1.GeometricKanComparison
import all HigherAlgebra.FiniteSpaces.ModelPushouts
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.SimplicialSliceBaseChange
import HigherToposTheory.Chapter4.ColimitSpaceTotalHomotopyType
import all HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.InfinityConnectiveFiniteLimits
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter7.OpenSubsetSlices
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation

/-!
# Finite simplicial models of finite spaces

It suffices to check the initial space and pushouts. For a span of spaces,
pull back the classifier of pointed spaces to its indexing horn. The total
space is a pushout along monomorphisms of the two edge totals over the
common source fiber. Each edge total has the homotopy type of its last
fiber. The colimit comparison identifies the resulting homotopy type with
the given apex. Finally we shrink the model and represent the isomorphism
by a map into the original Kan complex.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.FiniteSpaces

private theorem modelOfWeakEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : simplicialGeometricWeakEquivalences f) (hX : HasFiniteModel X) :
    HasFiniteModel Y := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hX
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf
  exact ⟨K, hK, ⟨e ≪≫ asIso (toKanHomotopyCategory.map f)⟩⟩

private theorem modelRepresentative {X : SSet.{u}} [X.KanComplex] (h : HasFiniteModel X) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ f : K ⟶ X, simplicialGeometricWeakEquivalences f := by
  obtain ⟨K, hK, f, hf⟩ := modelMap h
  exact ⟨K, hK, f,
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).mpr hf⟩

private abbrev up := SSet.uliftFunctor.{u + 1, u}

-- The classified total spaces live one universe higher than the fibers.
-- Finiteness lets us shrink a model degreewise before descending the map.
private theorem modelLift {X : SSet.{u}} [X.KanComplex] :
    HasFiniteModel (up.obj X) ↔ HasFiniteModel X := by
  constructor
  · intro h
    let : (up.obj X).KanComplex := (kanComplex_ulift_iff X).mpr inferInstance
    obtain ⟨L, hL, f, hf⟩ := modelRepresentative h
    let : FunctorToTypes.Small.{u} L := LocalMorphismClasses.small_of_finite _
    let K : SSet.{u} := FunctorToTypes.shrink.{u} L
    let e := simplicialShrinkLiftIso L
    have : (up.obj K).Finite := SSet.finite_of_iso e.symm
    have hK : K.Finite := ⟨Finite.of_equiv (up.obj K).N (uliftNonDegenerateEquiv K)⟩
    let g : K ⟶ X := fullyFaithfulSSetULift.preimage (e.hom ≫ f)
    have hg : simplicialGeometricWeakEquivalences g := by
      apply (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1} _).mp
      rw [show up.map g = e.hom ≫ f from fullyFaithfulSSetULift.map_preimage _]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _) hf
    exact modelOfWeakEquivalence hg ⟨K, hK, ⟨Iso.refl _⟩⟩
  · intro h
    obtain ⟨K, hK, f, hf⟩ := modelRepresentative h
    have hu : (up.obj K).Finite := ⟨Finite.of_equiv K.N (uliftNonDegenerateEquiv K).symm⟩
    exact modelOfWeakEquivalence ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff f).mpr hf)
      ⟨_, hu, ⟨Iso.refl _⟩⟩

private def modelObjects : ObjectProperty spaces.{u}.HomotopyCategory :=
  fun x => HasFiniteModel (spaces.vertexEquiv (HomotopyCategory.objEquiv x)).obj

private theorem modelIso {x y : spaces.{u} _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hx : modelObjects (HomotopyCategory.mk x)) : modelObjects (HomotopyCategory.mk y) := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  change HasFiniteModel X.obj at hx
  change HasFiniteModel Y.obj
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  obtain ⟨(a : Edge (spaces.ofKan X) (spaces.ofKan Y)),
    (ha : HomotopyCategory.homMk a = e.hom)⟩ :=
    exists_edge_of_homotopyCategory_hom e.hom
  let f : X.obj ⟶ Y.obj := (spacesHom a).hom
  -- On maps of spaces, (−2)-truncation detects homotopy equivalences.
  have hei : IsTruncatedMorphism (-2) (spacesEdge f) := by
    rw [spacesEdge_eq_spacesEdgeOfHom]
    change IsTruncatedMorphism (-2) (spacesEdgeOfHom (spacesHom a))
    rw [spacesEdgeOfHom_spacesHom a]
    apply (isTruncatedMorphism_neg_two_iff_isIso a).mpr
    rw [ha]
    exact ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  exact modelOfWeakEquivalence (simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((isTruncatedKanMap_neg_two_iff f).mp ((isTruncatedMorphism_spacesEdge_iff _ f).mp hei))) hx

private theorem modelInitial (x : spaces.{u} _⦋0⦌)
    (hx : LeanFormalizations.Quasicategories.IsInitial spaces.{u} x) :
    modelObjects (HomotopyCategory.mk x) := by
  let X := (spaces.vertexEquiv x).obj
  have he := (isInitial_spaces_iff_isEmpty x).mp hx
  have : IsEmpty X.N := ⟨fun s => he.false (X.map
    (SimplexCategory.const ⦋0⦌ _ 0).op s.simplex)⟩
  exact ⟨X, ⟨inferInstance⟩, ⟨Iso.refl _⟩⟩

private theorem modelPoint (a : (Δ[0] : SSet.{u + 1}) _⦋0⦌) :
    modelObjects (HomotopyCategory.mk (onePointSpaceVertex.app (op ⦋0⦌) a)) := by
  change HasFiniteModel onePointSpace.{u}.obj
  let t : IsTerminal onePointSpace.{u}.obj := Functor.isTerminalConst _ Types.isTerminalPUnit
  exact ⟨_, SSet.finite_of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso t), ⟨Iso.refl _⟩⟩

private theorem modelFiber (x : spaces.{u} _⦋0⦌)
    (hx : modelObjects (HomotopyCategory.mk x)) : HasFiniteModel (pointedSpaceFiber x) := by
  let X := spaces.vertexEquiv x
  let : X.obj.KanComplex := X.property
  have h := modelOfWeakEquivalence (simplicialGeometricWeakEquivalences_of_homotopyInverse
    (liftedSpaceToPointedFiber_inverse X)) ((modelLift (X := X.obj)).mpr hx)
  simpa only [X, spaces.ofKan_vertexEquiv] using h

private theorem modelVertex (v : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
    (hv : modelObjects (HomotopyCategory.mk (SSet.yonedaEquiv v))) :
    HasFiniteModel (pullback v pointedSpacesProjection) := by
  have he : (SSet.const (SSet.yonedaEquiv v) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) = v :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  exact he ▸ modelFiber (SSet.yonedaEquiv v) hv

-- The last vertex is cofinal. The fiber inclusion is therefore a weak
-- equivalence after pulling back along the pointed-space left fibration.
private theorem modelEdge (f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (hf : modelObjects (HomotopyCategory.mk
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last 1))))) :
    HasFiniteModel (pullback f pointedSpacesProjection) := by
  have h := geometric_leftFibration_pullbackMap_of_cofinal _
    leftFibrations_pointedSpacesProjection (overLastVertex f)
    (isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      (rightAnodyneExtensions_stdSimplex_lastVertex 1)))
  apply modelOfWeakEquivalence h
  apply modelFiber
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact hf

private theorem modelSpan (b : (Λ[2, 0] : SSet.{u + 1}) ⟶ spaces.{u})
    (hb : ∀ k, modelObjects (HomotopyCategory.mk (b.app (op ⦋0⦌) k))) :
    HasFiniteModel (pullback b pointedSpacesProjection) := by
  -- Regard the two edges and their common vertex as objects over spaces.
  let l := horn₂₀.ι₀₁ ≫ b
  let r := horn₂₀.ι₀₂ ≫ b
  let v := stdSimplex.δ (1 : Fin 2) ≫ l
  let f : Over.mk v ⟶ Over.mk l := Over.homMk (stdSimplex.δ 1) rfl
  let g : Over.mk v ⟶ Over.mk r := Over.homMk (stdSimplex.δ 1) (by
    dsimp [v, l, r]
    rw [← Category.assoc, ← Category.assoc, horn₂₀.isPushout.w])
  let i : Over.mk l ⟶ Over.mk b := Over.homMk horn₂₀.ι₀₁ rfl
  let j : Over.mk r ⟶ Over.mk b := Over.homMk horn₂₀.ι₀₂ rfl
  let p := pointedSpacesProjection.{u}
  have hf : Mono f.left := inferInstanceAs (Mono (stdSimplex.δ (1 : Fin 2)))
  have hs := SimplicialSliceBaseChange.isPushout_pullback_map_of_mono p
    (f := f) (k := g) (l := i) (r := j) horn₂₀.isPushout
  refine HasFiniteModel.of_isPushout hs ?_ ?_ ?_
  · apply modelVertex v
    rw [show v = (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁) ≫ b from (Category.assoc _ _ _).symm,
      SSet.yonedaEquiv_comp]
    exact hb _
  · exact modelEdge l (hb _)
  · exact modelEdge r (hb _)

private theorem spanClosure : StableUnderColimitsOfShape modelObjects
    (Λ[2, 0] : SSet.{u + 1}) := by
  rw [stableUnderColimitsOfShape_iff]
  intro q hq hb
  obtain ⟨K, hK, ⟨e⟩⟩ := modelSpan _ hb
  let X := spaces.vertexEquiv (colimitConeApex q)
  let : X.obj.KanComplex := X.property
  apply (modelLift (X := X.obj)).mp
  exact ⟨K, hK, ⟨e ≪≫ toKanHomotopyCategory.mapIso (pullbackSymmetry _ _) ≪≫
    (pointedColimitApexTotalIso q hq).symm⟩⟩

/-- A space in the finite colimit closure of the point has a finite simplicial
model mapping by a geometric weak equivalence to that same Kan complex. -/
public theorem exists_finite_model_of_isFiniteSpace (X : KanCat.{u})
    (h : IsFiniteSpace (HomotopyCategory.mk (spaces.ofKan X))) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ f : K ⟶ X.obj, simplicialGeometricWeakEquivalences f := by
  let : X.obj.KanComplex := X.property
  apply modelRepresentative
  have col : AdmitsFiniteColimits spaces.{u} := by
    intro K hK q
    let : FunctorToTypes.Small.{u} K := LocalMorphismClasses.small_of_finite K
    exact exists_colimitDiagram_spaces q
  let : modelObjects.{u}.IsClosedUnderIsomorphisms := by
    refine ⟨?_⟩
    intro x y e
    exact modelIso (x := HomotopyCategory.objEquiv x) (y := HomotopyCategory.objEquiv y) e
  exact h modelObjects modelPoint fun K _hK =>
    stableUnderColimitsOfShape_of_finite col modelObjects modelIso modelInitial
      spanClosure K

end HigherAlgebra.FiniteSpaces
