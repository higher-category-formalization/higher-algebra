module

public import HASpec.Ch03.S02.S01.I007
import HASpec.Ch03.S02.S01.I001
import HigherAlgebra.Pointed.ZeroEdges
import HigherAlgebra.Quasicategory.MapsOver
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.OriginalHemisphereSpacesExactness
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

public section

open CategoryTheory Opposite SSet
open HigherToposTheory (AreHomotopic overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HABook

private theorem exists_edge_from_zero {O : SSet.{u}} {z : O _⦋0⦌} (hz : IsZero O z)
    (X : O _⦋0⦌) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ O,
      stdSimplex.δ 1 ≫ e = SSet.const z ∧ stdSimplex.δ 0 ≫ e = SSet.const X := by
  obtain ⟨e, h₁, h₀⟩ := hz.1.exists_hom X
  refine ⟨SSet.yonedaEquiv.symm e, ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, h₁, SSet.yonedaEquiv_symm_zero]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, h₀, SSet.yonedaEquiv_symm_zero]

private def edgeWithEndpoints {O : SSet.{u}} {x y : O _⦋0⦌}
    (e : (Δ[1] : SSet.{u}) ⟶ O)
    (hx : stdSimplex.δ 1 ≫ e = SSet.const x) (hy : stdSimplex.δ 0 ≫ e = SSet.const y) :
    O.Edge x y where
  edge := SSet.yonedaEquiv e
  src_eq := by
    change O.δ 1 (SSet.yonedaEquiv e) = x
    apply SSet.yonedaEquiv.symm.injective
    rwa [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      SSet.yonedaEquiv_symm_zero]
  tgt_eq := by
    change O.δ 0 (SSet.yonedaEquiv e) = y
    apply SSet.yonedaEquiv.symm.injective
    rwa [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      SSet.yonedaEquiv_symm_zero]

/-- The initiality of both zero objects identifies any two outgoing edges to the same target. -/
private theorem areHomotopic_edges_from_zero {O : SSet.{u}} [O.Quasicategory]
    {z z' X : O _⦋0⦌} (hz : IsZero O z) (hz' : IsZero O z')
    {e e' : (Δ[1] : SSet.{u}) ⟶ O}
    (he₁ : stdSimplex.δ 1 ≫ e = SSet.const z) (he₀ : stdSimplex.δ 0 ≫ e = SSet.const X)
    (he'₁ : stdSimplex.δ 1 ≫ e' = SSet.const z') (he'₀ : stdSimplex.δ 0 ≫ e' = SSet.const X) :
    AreHomotopic e e' := by
  let f := edgeWithEndpoints e he₁ he₀
  let g := edgeWithEndpoints e' he'₁ he'₀
  let hZ := HigherAlgebra.Pointed.isZero_homotopyCategory_mk hz
  let hZ' := HigherAlgebra.Pointed.isZero_homotopyCategory_mk hz'
  obtain ⟨k, hk, hk'⟩ := hz.1.exists_hom z'
  let d : O.Edge z z' := ⟨k, hk, hk'⟩
  obtain ⟨triangle⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      (e := d) (f := g) (g := f) (hZ.eq_of_src _ _)
  have hd : IsIso (homMk d) :=
    Limits.isIso_of_isInitial hZ.isInitial hZ'.isInitial _
  have h := HigherToposTheory.RelativeHomotopyBoundary.areHomotopic_of_comp_isIso_left triangle hd
  change AreHomotopic (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e))
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e')) at h
  simpa only [Equiv.symm_apply_apply] using h

/-- An isomorphism of sections gives a pointwise equivalence of the underlying functors. -/
private theorem areHomotopic_sections_of_iso {O C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ O} (hp : IsCategoricalFibration p)
    {A : (overMappingSpace (Over.mk (𝟙 O)) (Over.mk p)).Subcomplex}
    {F G : (A : SSet.{u}).HomotopyCategory} (i : F ≅ G) :
    AreHomotopic
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk p) (HomotopyCategory.objEquiv F).1).left
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk p) (HomotopyCategory.objEquiv G).1).left := by
  let : InnerFibration p := hp.innerFibration
  let : (overMappingSpace (Over.mk (𝟙 O)) (Over.mk p)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p (𝟙 O)
  let i' : mk (HomotopyCategory.objEquiv F).1 ≅ mk (HomotopyCategory.objEquiv G).1 :=
    (mapHomotopyCategory A.ι).mapIso i
  let : (Over.mk p).left.Quasicategory := ‹C.Quasicategory›
  obtain ⟨H, -, hH⟩ := HigherAlgebra.Quasicategory.exists_homotopy_of_iso i'
  apply HigherToposTheory.areHomotopic_of_pointwise_isIso H.h H.h₀ H.h₁
  intro x
  rw [← HigherToposTheory.SliceClassification.homEdge_yoneda H x, Equiv.apply_symm_apply]
  exact HigherToposTheory.isIso_homMk_of_edge_eq
    (HigherToposTheory.SliceClassification.homEdge H x) _ rfl (hH x)

/-- The homotopy-invariance clause of the unit-object predicate gives both well-definedness
clauses for trivial algebras. -/
private theorem trivialAlgebraObject_of_operadicUnitObject
    (hUnit : HASpec.operadicUnitObject.{u}) : HASpec.trivialAlgebraObject.{u} := by
  unfold HASpec.trivialAlgebraObject
  intro inert active ρ add pr₁ pr₂ isInfinityOperad inertEdge activeEdge isOperadMap
    isOperadFibration actSub O C instO instC r p s hO hC hp hPointed Cact Oact pAct c₁ C₁ iC₁
    isWeakOperadicColimit isConcat isOperadicColimit overZero overOne exhibitsXUnit exhibitsUnitObject
    FunOver mapOver Alg isTrivial TrivialProp
  have transport (f g : (Δ[1] : SSet.{u}) ⟶ C) (hfg : AreHomotopic f g) :
      exhibitsUnitObject f ↔ exhibitsUnitObject g :=
    ((hUnit O C r p hO hC hp).2 f g hfg).2
  constructor
  · intro A
    constructor
    · intro hA
      obtain ⟨z, hz⟩ := hPointed
      refine ⟨z, hz, fun X ↦ ?_⟩
      obtain ⟨e, he₁, he₀⟩ := exists_edge_from_zero hz X
      exact ⟨e, he₁, he₀, hA z hz X e he₁ he₀⟩
    · rintro ⟨z, hz, hChosen⟩ z' hz' X e' he'₁ he'₀
      obtain ⟨e, he₁, he₀, he⟩ := hChosen X
      have h := areHomotopic_edges_from_zero hz hz' he₁ he₀ he'₁ he'₀
      exact (transport _ _ (h.comp_right (mapOver A.1))).1 he
  · constructor
    intro F G i hF z hz X e he₁ he₀
    have h := areHomotopic_sections_of_iso hp.2 i
    exact (transport _ _ (h.comp_left e)).1 (hF z hz X e he₁ he₀)

end HABook
