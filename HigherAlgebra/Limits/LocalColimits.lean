module

public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter6.LocalizedOuterCones
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.RepresentedConeLocality
import HigherToposTheory.Chapter6.StronglySaturatedReflections
-- The edges `eEdge` of the enriched homotopy category and their composition law `eEdge_comp` are
-- private there.
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Colimits in a full subcategory and arrows inverted by its objects

Let `P` be a class of objects of a quasicategory `C` and let `T` be a map between a cone `r` in the
full subcategory on `P` and a colimit cone in `C`, in either direction. We give a condition under
which `r` is a colimit diagram in the full subcategory.

For the proof we compare the two cones with colimit cones on the same diagrams. This gives an arrow
between the two cone points for each of the two ends of `T`. These arrows are two sides of a
commutative square. If the maps to the objects of `P` invert the other two sides, then they invert
the arrow that belongs to `r`, because the arrow that belongs to the colimit cone is an equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.LocalEquivalences (representedEdge representedEdge_of_equivalence
  representedEquivalences_apex_of_endpointLimits isLimitDiagram_representedCocone)
open HigherAlgebra.Quasicategories (exists_edge_yonedaEquiv_symm)
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet (Edge stdSimplex)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}} [C.Quasicategory]

/-- For a commutative square whose sides `v₀` and `v₁` are inverted by the maps to `z`, these maps
invert `e₀` exactly when they invert `e₁`. -/
private theorem isEquivalenceEdge_representedEdge_iff_of_comm {a b c d : C _⦋0⦌} {v₀ : Edge a b}
    {e₁ : Edge b d} {e₀ : Edge a c} {v₁ : Edge c d}
    (h : homMk v₀ ≫ homMk e₁ = homMk e₀ ≫ homMk v₁) (z : C _⦋0⦌)
    (h₀ : IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm v₀.edge)))
    (h₁ : IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm v₁.edge))) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e₀.edge)) ↔
      IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e₁.edge)) := by
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom (homMk v₀ ≫ homMk e₁)
  obtain ⟨t⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hk.symm
  obtain ⟨t'⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (h.symm.trans hk.symm)
  simp only [isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose] at h₀ h₁ ⊢
  have h₀ : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge v₀)
    (eVertex C z)) := h₀
  have h₁ : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge v₁)
    (eVertex C z)) := h₁
  change IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e₀) (eVertex C z)) ↔
    IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e₁) (eVertex C z))
  have e := eEdge_comp t
  rw [← eEdge_comp t'] at e
  have e := congrArg (eHomWhiskerRight SimplicialGeometricHomotopyCategory · (eVertex C z)) e
  simp only [eHomWhiskerRight_comp] at e
  rw [← isIso_comp_left_iff (eHomWhiskerRight _ (eEdge v₁) _), ← e, isIso_comp_right_iff]

/-- The end points of the edge between the two cone points. -/
private theorem exists_edge_apexEdge {K D : SSet.{u}}
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ D) :
    ∃ e : Edge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫
        simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Φ))
      (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫
        simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ)),
      SSet.yonedaEquiv.symm e.edge = CechTruncation.apexEdge Φ := by
  have vertex {A : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) (g : (Δ[0] : SSet.{u}) ⟶ A)
      (h : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ f = g) :
      f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = SSet.yonedaEquiv g := by
    rw [← h, SSet.const_comp, SSet.yonedaEquiv_const]
  have hi : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl, CosimplicialObject.δ]
    congr 1; ext i : 3; fin_cases i; rfl
  have hi' : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr, CosimplicialObject.δ]
    congr 1; ext i : 3; fin_cases i; rfl
  refine exists_edge_yonedaEquiv_symm _ ((vertex _ 0 _ rfl).trans ?_)
    ((vertex _ 1 _ rfl).trans ?_)
  · rw [← stdSimplex.δ_one_eq_const, CechTruncation.apexEdge, reassoc_of% hi,
      ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  · rw [← stdSimplex.δ_zero_eq_const, CechTruncation.apexEdge, reassoc_of% hi',
      ← Category.assoc, simplicialJoinInr_naturality, ← Category.assoc (simplicialJoinInr K Δ[0]),
      simplicialJoinInr_naturality, Category.id_comp]

/-- **Colimits in a full subcategory.** Let `T` be a map between two cones on `K`, in either
direction. Suppose that one cone `r` lies in the full subcategory of the objects with the property
`P`, that the other cone is a colimit diagram, and that the maps to the objects with the property
`P` invert two arrows: the component of `T` at the cone point, and the arrow at the cone point of a
colimit diagram on the same diagram of arrows. Then `r` is a colimit diagram in the full
subcategory. -/
theorem isColimitDiagram_fullSubcategory_of_arrowsInvertedBy {K : SSet.{u}}
    {i j : Fin 2} (hij : i ≠ j) {P : ObjectProperty C.HomotopyCategory}
    (T : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hK : ∀ d : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    {r : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u})}
    (h₀ : T ≫ arrowEndpoint C i = r ≫ (fullSubcategory C P).ι)
    (h₁ : IsColimitDiagram (T ≫ arrowEndpoint C j))
    (hT : edgeOfArrowVertex (T.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ arrowsInvertedBy P)
    (hc : ∀ c : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      simplicialRightConeDiagram.app K ≫ c = simplicialRightConeDiagram.app K ≫ T →
        IsColimitDiagram c →
          edgeOfArrowVertex (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ arrowsInvertedBy P) :
    IsColimitDiagram r := by
  have : (functorSimplicialSet (Δ[1] : SSet.{u}) C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨c, hc₀, hc'⟩ : ∃ c : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      simplicialRightConeDiagram.app K ≫ c = simplicialRightConeDiagram.app K ≫ T ∧
        IsColimitDiagram c := exists_colimitDiagram_functorSimplicialSet
    (simplicialRightConeDiagram.app K ≫ T) fun _ ↦ hK _
  have hci (i : Fin 2) : IsColimitDiagram (c ≫ arrowEndpoint C i) := by
    rw [arrowEndpoint_eq_evalAtVertex]
    exact (isColimitDiagram_functorSimplicialSet_iff c fun _ ↦ hK _).1 hc' _
  obtain ⟨Φ, hΦ, hΦ'⟩ : ∃ Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C, simplicialJoinInl _ Δ[0] ≫ Φ = c ∧
        simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ = T :=
    CechTruncation.exists_of_isColimitDiagram hc' T hc₀.symm
  obtain ⟨F, hF'⟩ := exists_edge_apexEdge Φ
  have hF (i : Fin 2) : SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge =
      CechTruncation.apexEdge (Φ ≫ arrowEndpoint C i) := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hF']
    simp only [CechTruncation.apexEdge, Category.assoc]
  have hin (i : Fin 2) : IsColimitDiagram (simplicialJoinInl _ Δ[0] ≫ Φ ≫ arrowEndpoint C i) := by
    have := hci i
    rwa [← hΦ, Category.assoc] at this
  refine isColimitDiagram_of_isLocalizationMorphism_apexEdge (Φ := Φ ≫ arrowEndpoint C i) (hin i)
    ?_ ((congrArg (· ≫ arrowEndpoint C i) hΦ').trans h₀)
  rw [isLocalizationMorphism_iff_mem_arrowsInvertedBy]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have h₂ : edgeTarget (CechTruncation.apexEdge (Φ ≫ arrowEndpoint C i)) =
        SSet.yonedaEquiv ((simplicialJoinInr K Δ[0] ≫ r) ≫ (fullSubcategory C P).ι) := by
      rw [← hF i]
      refine ((edge_δ_zero _).symm.trans ((congrArg (C.δ 0) (Equiv.apply_symm_apply _ _)).trans
        (F.map (arrowEndpoint C i)).tgt_eq)).trans ?_
      refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
      exact congrArg (simplicialJoinInr K Δ[0] ≫ ·)
        ((congrArg (· ≫ arrowEndpoint C i) hΦ').trans h₀)
    rw [h₂, SSet.yonedaEquiv_comp]
    exact (mem_fullSubcategory_obj_zero _ _).1 (Subtype.prop _)
  · rw [← hF i]
    have hi := CechTruncation.isEquivalenceEdge_apexEdge_of_isColimitDiagram (hin j) (by
      rwa [← Category.assoc, hΦ'])
    rw [← hF j] at hi
    have key := isEquivalenceEdge_representedEdge_iff_of_comm
      (isSquareWithSides_uncurry_edge F).homMk_comp_eq z ?_ ?_
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact key.2 (representedEdge_of_equivalence z hi)
      · exact key.1 (representedEdge_of_equivalence z hi)
      · exact absurd rfl hij
    · have h2 := hc c hc₀ hc' z hz
      have e := app_simplicialRightConeVertex c
      rw [← hΦ] at h2 e
      rw [e] at h2
      exact (congrArg (fun f ↦ IsEquivalenceEdge (representedEdge z f))
        (Equiv.symm_apply_apply _ _)).mpr h2
    · have h2 := hT z hz
      have e := app_simplicialRightConeVertex T
      rw [← hΦ'] at h2 e
      rw [e] at h2
      exact (congrArg (fun f ↦ IsEquivalenceEdge (representedEdge z f))
        (Equiv.symm_apply_apply _ _)).mpr h2

end HigherAlgebra.Limits
