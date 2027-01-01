module

public import HASpec.Ch04.S08.S02.I004
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.AccessibleLocalizations
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.SheafStalks
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherAlgebra.Operad.Associative
import all HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.FiberProducts
import HABook.Ch04.S02.S01.I007
import all HigherAlgebra.Operad.MonoidalEnvelope
import Mathlib.CategoryTheory.IsoCat
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.CocartesianFamilyExtension
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage


/-! # Proof components for Higher Algebra, Proposition 4.8.2.4 -/

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HABook

private noncomputable abbrev homotopyComponent {K M : SSet.{u}} {F G : K ⟶ M}
    (H : SSet.Homotopy F G) (x : K _⦋0⦌) :
    Edge (F.app (op ⦋0⦌) x) (G.app (op ⦋0⦌) x) :=
  Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x

/-- Compose the unitor and the action in the functor quasicategory. The evaluating
triangles identify every component of the resulting unit. -/
private theorem exists_unitComposite {M : SSet.{u}} [M.Quasicategory] {U L : M ⟶ M}
    (α : SSet.Homotopy (𝟙 M) U) (β : SSet.Homotopy U L) :
    ∃ η : LocalizationUnit L, ∀ m,
      Nonempty (Edge.CompStruct (homotopyComponent α m) (homotopyComponent β m) (η.app m)) := by
  let a := (functorSimplicialSetEdgeEquiv _ _).symm α
  let b := (functorSimplicialSetEdgeEquiv _ _).symm β
  have := functorSimplicialSet_quasicategory M M
  let c := a.comp b
  let τ := a.compStruct b
  let η := functorSimplicialSetEdgeEquiv _ _ c
  let T := functorSimplicialSetSimplexEquiv M M ⦋2⦌ τ.simplex
  have face (i : Fin 3) :
      M ◁ stdSimplex.δ i ≫ T =
      functorSimplicialSetSimplexEquiv M M ⦋1⦌ ((functorSimplicialSet M M).δ i τ.simplex) :=
    (functorSimplicialSetSimplexEquiv_naturality M M (SimplexCategory.δ i) τ.simplex).symm
  refine ⟨η, fun m ↦ ⟨simplicialHomotopy_components_compStruct m T α β η ?_ ?_ ?_⟩⟩
  · exact (face 2).trans ((congrArg _ τ.d₂).trans (Equiv.apply_symm_apply _ _))
  · exact (face 0).trans ((congrArg _ τ.d₀).trans (Equiv.apply_symm_apply _ _))
  · exact (face 1).trans (congrArg _ τ.d₁)

private abbrev actAt {C M : SSet.{u}} (act : C ⊗ M ⟶ M) (c : C _⦋0⦌) : M ⟶ M :=
  lift (SSet.const c) (𝟙 M) ≫ act

private abbrev actionCylinder {C M : SSet.{u}} (act : C ⊗ M ⟶ M)
    {unit E : C _⦋0⦌} (e : Edge unit E) : M ⊗ Δ[1] ⟶ M :=
  lift (snd M Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (fst M Δ[1]) ≫ act

private theorem exists_actionUnit {C M : SSet.{u}} [M.Quasicategory] (act : C ⊗ M ⟶ M)
    {unit E : C _⦋0⦌} (e : Edge unit E)
    (α : SSet.Homotopy (𝟙 M) (actAt act unit)) :
    ∃ η : LocalizationUnit (actAt act E), ∀ m,
      ∃ eH : Edge ((actAt act unit).app (op ⦋0⦌) m) ((actAt act E).app (op ⦋0⦌) m),
        SSet.yonedaEquiv.symm eH.edge = lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ actionCylinder act e ∧
        Nonempty (Edge.CompStruct (homotopyComponent α m) eH (η.app m)) := by
  have h₀ := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
  have h₁ := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
  rw [stdSimplex.δ_one_eq_const, const_comp, yonedaEquiv_const,
    Equiv.apply_symm_apply] at h₀
  rw [stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_const,
    Equiv.apply_symm_apply] at h₁
  let β : SSet.Homotopy (actAt act unit) (actAt act E) :=
    { h := actionCylinder act e
      h₀ := by change ι₀ ≫ actionCylinder act e = actAt act unit; rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₀_fst,
        ← Category.assoc, ι₀_snd, const_comp, h₀]
      h₁ := by change ι₁ ≫ actionCylinder act e = actAt act E; rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₁_fst,
        ← Category.assoc, ι₁_snd, const_comp, h₁]
      rel := ((SSet.Subcomplex.isInitialBot (X := M)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  obtain ⟨η, hη⟩ := exists_unitComposite α β
  exact ⟨η, fun m ↦ ⟨homotopyComponent β m, simplicialHomotopy_component_yoneda β m, hη m⟩⟩


open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open SSet.HomotopyCategory (homMk_comp_homMk)

private theorem actionComponent_yoneda {C M : SSet.{u}} {act : C ⊗ M ⟶ M}
    {unit E : C _⦋0⦌} {e : Edge unit E} {m : M _⦋0⦌}
    {d : Edge ((actAt act unit).app (op ⦋0⦌) m) ((actAt act E).app (op ⦋0⦌) m)}
    (hd : SSet.yonedaEquiv.symm d.edge = lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫
      actionCylinder act e) :
    SSet.yonedaEquiv.symm d.edge = lift (SSet.yonedaEquiv.symm e.edge) (SSet.const m) ≫ act := by
  rw [hd, ← Category.assoc, CartesianMonoidalCategory.comp_lift]
  simp

/-- Cancel the unitor from both whiskerings using the component triangles. -/
private theorem invertibleWhiskerings_iff_tensorEdges {C M : SSet.{u}} [M.Quasicategory]
    {act : C ⊗ M ⟶ M} {unit E : C _⦋0⦌} {e : Edge unit E} {η : LocalizationUnit (actAt act E)}
    {α : SSet.Homotopy (𝟙 M) (actAt act unit)}
    (hα : ∀ m, IsEquivalenceEdge (lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ α.h))
    (hη : ∀ m, ∃ d : Edge ((actAt act unit).app (op ⦋0⦌) m) ((actAt act E).app (op ⦋0⦌) m),
      SSet.yonedaEquiv.symm d.edge = lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ actionCylinder act e ∧
      Nonempty (Edge.CompStruct (homotopyComponent α m) d (η.app m))) :
    η.HasInvertibleWhiskerings ↔ ∀ m,
      IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const m) ≫ act ≫ actAt act E) ∧
      IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge)
        (SSet.const ((actAt act E).app (op ⦋0⦌) m)) ≫ act) := by
  refine forall_congr' fun m ↦ ?_
  obtain ⟨d, hd, ⟨τ⟩⟩ := hη m
  obtain ⟨d', hd', ⟨τ'⟩⟩ := hη ((actAt act E).app (op ⦋0⦌) m)
  have hα' (x : M _⦋0⦌) : IsIso (homMk (homotopyComponent α x)) := by
    apply (isEquivalenceEdge_edge_iff _).mp
    rw [homotopyComponent, simplicialHomotopy_component_yoneda]
    exact hα x
  have i₁ : IsIso (homMk ((homotopyComponent α m).map (actAt act E))) :=
    by
      have := hα' m
      rw [← SSet.mapHomotopyCategory_map_homMk]
      exact (SSet.mapHomotopyCategory (actAt act E)).map_isIso (homMk (homotopyComponent α m))
  have i₂ := hα' ((actAt act E).app (op ⦋0⦌) m)
  have h₁ : IsIso (homMk ((η.app m).map (actAt act E))) ↔
      IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const m) ≫ act ≫ actAt act E) := by
    rw [← homMk_comp_homMk (τ.map (actAt act E)), isIso_comp_left_iff,
      ← isEquivalenceEdge_edge_iff, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      actionComponent_yoneda hd, Category.assoc]
  have h₂ : IsIso (homMk (η.app ((actAt act E).app (op ⦋0⦌) m))) ↔
      IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge)
        (SSet.const ((actAt act E).app (op ⦋0⦌) m)) ≫ act) := by
    rw [← homMk_comp_homMk τ', isIso_comp_left_iff, ← isEquivalenceEdge_edge_iff,
      actionComponent_yoneda hd']
  exact and_congr h₁ h₂


private abbrev tensorThenAct {C M : SSet.{u}} (T : C ⊗ C ⟶ C) (act : C ⊗ M ⟶ M) :
    (C ⊗ C) ⊗ M ⟶ M :=
  lift (fst _ _ ≫ T) (snd _ _) ≫ act

private abbrev actTwice {C M : SSet.{u}} (act : C ⊗ M ⟶ M) : (C ⊗ C) ⊗ M ⟶ M :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ act) ≫ act

/-- The action associates both whiskered edges with the action of an idempotency edge. -/
private theorem tensorEdges_are_equivalences {C M : SSet.{u}} [M.Quasicategory]
    (T : C ⊗ C ⟶ C) (act : C ⊗ M ⟶ M) (hAssoc : AreHomotopic (tensorThenAct T act) (actTwice act))
    {E : C _⦋0⦌} {e : (Δ[1] : SSet.{u}) ⟶ C}
    (h₁ : IsEquivalenceEdge (lift (SSet.const E) e ≫ T))
    (h₂ : IsEquivalenceEdge (lift e (SSet.const E) ≫ T)) (m : M _⦋0⦌) :
    IsEquivalenceEdge (lift e (SSet.const m) ≫ act ≫ actAt act E) ∧
    IsEquivalenceEdge (lift e (SSet.const ((actAt act E).app (op ⦋0⦌) m)) ≫ act) := by
  have comparison (a b : (Δ[1] : SSet.{u}) ⟶ C) (h : IsEquivalenceEdge (lift a b ≫ T)) :
      IsEquivalenceEdge (lift a (lift b (SSet.const m) ≫ act) ≫ act) := by
    have k := hAssoc.comp_left (lift (lift a b) (SSet.const m))
    have h' := HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor h
      (lift (𝟙 C) (SSet.const m) ≫ act)
    apply (isEquivalenceEdge_iff_of_areHomotopic ?_).mp h'
    simpa only [tensorThenAct, actTwice, Category.assoc, CartesianMonoidalCategory.comp_lift_assoc,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_fst, Category.comp_id, comp_const] using k
  refine ⟨?_, ?_⟩
  · simpa only [actAt, Category.assoc, CartesianMonoidalCategory.comp_lift_assoc, comp_const,
      Category.comp_id] using comparison (SSet.const E) e h₁
  · rw [← const_comp (X := Δ[1]) m (actAt act E)]
    simpa only [actAt, CartesianMonoidalCategory.comp_lift_assoc, comp_const, Category.comp_id]
      using comparison e (SSet.const E) h₂


/-- Evaluate the two whiskerings on the unit, then use the right unitor to recover
the original two tensor edges. -/
private theorem tensorEdges_of_whiskerings_at_unit {C : SSet.{u}} [C.Quasicategory]
    (T : C ⊗ C ⟶ C) {unit E : C _⦋0⦌} (e : Edge unit E)
    (hRight : AreHomotopic (lift (𝟙 C) (SSet.const unit) ≫ T) (𝟙 C))
    (h₁ : IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const unit) ≫ T ≫ actAt T E))
    (h₂ : IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge)
      (SSet.const ((actAt T E).app (op ⦋0⦌) unit)) ≫ T)) :
    IsEquivalenceEdge (lift (SSet.const E) (SSet.yonedaEquiv.symm e.edge) ≫ T) ∧
    IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const E) ≫ T) := by
  let eMap := SSet.yonedaEquiv.symm e.edge
  let R := lift (𝟙 C) (SSet.const unit) ≫ T
  refine ⟨?_, ?_⟩
  · have h := (hRight.comp_left eMap).comp_right (actAt T E)
    apply (isEquivalenceEdge_iff_of_areHomotopic ?_).mp h₁
    simpa only [actAt, Category.assoc, CartesianMonoidalCategory.comp_lift_assoc,
      Category.comp_id, comp_const] using h
  · have hconst : (SSet.const ((actAt T E).app (op ⦋0⦌) unit) : (Δ[1] : SSet.{u}) ⟶ C) =
        SSet.const E ≫ R := by
      rw [← const_comp (X := Δ[1]) unit (actAt T E)]
      simp only [actAt, R, CartesianMonoidalCategory.comp_lift_assoc, comp_const, Category.comp_id]
    have h : AreHomotopic (SSet.const ((actAt T E).app (op ⦋0⦌) unit) : (Δ[1] : SSet.{u}) ⟶ C)
        (SSet.const E) := by
      rw [hconst]
      simpa only [Category.comp_id] using hRight.comp_left (SSet.const E : (Δ[1] : SSet.{u}) ⟶ C)
    exact (isEquivalenceEdge_iff_of_areHomotopic
      (((AreHomotopic.refl eMap).lift h).comp_right T)).mp h₂

private abbrev isInducedUnit {C M : SSet.{u}} (act : C ⊗ M ⟶ M) {u E : C _⦋0⦌} (e : Edge u E)
      (η : LocalizationUnit (actAt act E)) : Prop :=
    let l1 := actAt act u
    let He := actionCylinder act e
    ∃ α : SSet.Homotopy (𝟙 M) l1,
      (∀ m : M _⦋0⦌, IsEquivalenceEdge (lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ α.h)) ∧
      ∀ m : M _⦋0⦌,
        ∃ (eα : Edge m (l1.app (op ⦋0⦌) m))
          (eH : Edge (l1.app (op ⦋0⦌) m) ((actAt act E).app (op ⦋0⦌) m)),
          SSet.yonedaEquiv.symm eα.edge = lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ α.h ∧
          SSet.yonedaEquiv.symm eH.edge = lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ He ∧
          Nonempty (Edge.CompStruct eα eH (η.app m))

/-- The specified action of the unit is a localization unit once the left unitor and associativity
comparison have been identified. -/
private theorem localizationUnit_of_actionCoherence {C M : SSet.{u}} [M.Quasicategory]
    (T : C ⊗ C ⟶ C) (act : C ⊗ M ⟶ M)
    {unit E : C _⦋0⦌} (e : Edge unit E)
    (hUnit : AreHomotopic (𝟙 M) (actAt act unit))
    (hAssoc : AreHomotopic (tensorThenAct T act) (actTwice act))
    (h₁ : IsEquivalenceEdge (lift (SSet.const E) (SSet.yonedaEquiv.symm e.edge) ≫ T))
    (h₂ : IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const E) ≫ T)) :
    ∃ η : LocalizationUnit (actAt act E), isInducedUnit act e η ∧ η.HasInvertibleWhiskerings := by
  obtain ⟨H, h₀, h₁', hH⟩ := (naturallyEquivalent_iff_areHomotopic _ _).mpr hUnit
  let α : SSet.Homotopy (𝟙 M) (actAt act unit) :=
    { h := H
      h₀ := h₀
      h₁ := h₁'
      rel := ((SSet.Subcomplex.isInitialBot (X := M)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  have hα (m : M _⦋0⦌) :
      IsEquivalenceEdge (lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ α.h) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 (hH m)
  obtain ⟨η, hη⟩ := exists_actionUnit act e α
  refine ⟨η, ⟨α, hα, fun m ↦ ?_⟩, ?_⟩
  · obtain ⟨d, hd, hτ⟩ := hη m
    exact ⟨homotopyComponent α m, d, simplicialHomotopy_component_yoneda α m, hd, hτ⟩
  · exact (invertibleWhiskerings_iff_tensorEdges hα hη).mpr
      (tensorEdges_are_equivalences T act hAssoc h₁ h₂)

/-- Recover both idempotency tests from the given localization unit and the right unitor. -/
private theorem idempotent_of_inducedUnit {C : SSet.{u}} [C.Quasicategory] (T : C ⊗ C ⟶ C)
    {unit E : C _⦋0⦌} (e : Edge unit E)
    (hRight : AreHomotopic (lift (𝟙 C) (SSet.const unit) ≫ T) (𝟙 C))
    (h : ∃ η : LocalizationUnit (actAt T E), isInducedUnit T e η ∧ η.HasInvertibleWhiskerings) :
    IsEquivalenceEdge (lift (SSet.const E) (SSet.yonedaEquiv.symm e.edge) ≫ T) ∧
    IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const E) ≫ T) := by
  obtain ⟨η, ⟨α, hα, hη⟩, hw⟩ := h
  have he m : ∃ d : Edge ((actAt T unit).app (op ⦋0⦌) m) ((actAt T E).app (op ⦋0⦌) m),
      SSet.yonedaEquiv.symm d.edge = lift (SSet.const m) (𝟙 (Δ[1] : SSet.{u})) ≫ actionCylinder T e ∧
      Nonempty (Edge.CompStruct (homotopyComponent α m) d (η.app m)) := by
    obtain ⟨a, d, ha, hd, ⟨τ⟩⟩ := hη m
    have hea : a = homotopyComponent α m := by
      apply Edge.ext
      exact SSet.yonedaEquiv.symm.injective (ha.trans (simplicialHomotopy_component_yoneda α m).symm)
    exact ⟨d, hd, ⟨hea ▸ τ⟩⟩
  obtain ⟨hl, hr⟩ := ((invertibleWhiskerings_iff_tensorEdges hα he).mp hw) unit
  exact tensorEdges_of_whiskerings_at_unit T e hRight hl hr

open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory.PresentableFibrations (strictFiber)
open HASpec.IdempotentObjectLocalization

private abbrev aObj (n : ℕ) : AssocObj.{u} := (PUnit.unit, FinitePointed.obj n)
private def assocForget : AssocObj.{u} ⥤ FinitePointed.{u} where
  obj M := M.2
  map h := h.1.1

private theorem assocZeroHom_subsingleton (Y : AssocObj.{u}) : Subsingleton (aObj 0 ⟶ Y) := by
  constructor
  intro f g
  change AssocHom (aObj 0) Y at f g
  apply Subtype.ext
  have h : f.1.1 = g.1.1 := by
    apply Pointed.Hom.ext
    funext x
    rcases x with _ | x
    · exact f.1.1.map_point.trans g.1.1.map_point.symm
    · exact x.down.elim0
  refine Sigma.ext h ?_
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      obtain ⟨a, r⟩ := f
      obtain ⟨b, s⟩ := g
      dsimp at h
      subst b
      exact heq_of_eq (funext fun j ↦ funext fun x ↦ x.1.down.elim0)

private theorem assocZeroDiagram {n : SimplexCategoryᵒᵖ} (x : (nerve AssocObj.{u}).obj n)
    (y : (Δ[0] : SSet.{u}).obj n)
    (h : (nerveMap assocForget).app n x =
      (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))).app n y) :
    x = (SSet.const (ComposableArrows.mk₀ (aObj 0))).app n y := by
  let z : (nerve AssocObj.{u}).obj n := (SSet.const (ComposableArrows.mk₀ (aObj.{u} 0))).app n y
  have hobj : ∀ i, x.obj i = z.obj i := by
    intro i
    have hi := Functor.congr_obj h i
    change (x.obj i).2 = FinitePointed.obj 0 at hi
    exact Prod.ext (Subsingleton.elim _ _) hi
  refine CategoryTheory.Functor.ext hobj ?_
  intro i j g
  have hi : x.obj i = aObj 0 := hobj i
  have hs : Subsingleton (x.obj i ⟶ x.obj j) := by rw [hi]; exact assocZeroHom_subsingleton _
  exact hs.elim _ _

/-- Over arity zero, the Segal comparison has an empty family of factors. -/
private theorem const_arityZero {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ nerve AssocObj.{u}}
    (hp : IsInfinityOperad (p ≫ nerveMap assocForget))
    {K : SSet.{u}} (f g : K ⟶ nerveFiber p (aObj 0)) : AreHomotopic f g := by
  let p' := p ≫ nerveMap assocForget
  let P := nerveFiber p (aObj 0)
  let P' := nerveFiber p' (FinitePointed.obj 0)
  let j : P ⟶ P' := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    change pullback.fst p _ ≫ p ≫ nerveMap assocForget = _
    rw [← Category.assoc, pullback.condition, Category.assoc]
    exact congrArg (pullback.snd p _ ≫ ·)
      (SSet.const_comp (ComposableArrows.mk₀ (aObj 0) : nerve AssocObj.{u} _⦋0⦌) (nerveMap assocForget)))
  let k : P' ⟶ P := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    refine assocZeroDiagram _ ((pullback.snd p' _).app n x) ?_
    exact ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p')) n) x)
  have hjk : j ≫ k = 𝟙 _ := by apply pullback.hom_ext <;> simp [j, k]
  let F : ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity) → (P' ⟶ nerveFiber p' (FinitePointed.obj 1)) :=
    fun i ↦ i.down.elim0
  have : (∏ᶜ fun _ : ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity) ↦
      nerveFiber p' (FinitePointed.obj 1)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have hF := HasSegalMappingSpaces.isFullyFaithful_lift hp.2.1 (F := F) (fun i ↦ i.down.elim0)
  have hm : (f ≫ j) ≫ Pi.lift F = (g ≫ j) ≫ Pi.lift F :=
    Pi.hom_ext _ _ fun i ↦ i.down.elim0
  have h : AreHomotopic (f ≫ j) (g ≫ j) := HigherToposTheory.ColimitCompletion.areHomotopic_of_comp_isFullyFaithful hF (hm ▸ AreHomotopic.refl _)
  have h' := h.comp_right k
  rw [Category.assoc, Category.assoc, hjk, Category.comp_id, Category.comp_id] at h'
  exact h'

private def assocOneHom {Y : AssocObj.{u}} (f : (aObj 1).2 ⟶ Y.2) : aObj 1 ⟶ Y :=
  (⟨⟨f, fun _ a b ↦ a = b⟩, fun _ ↦
    ⟨fun _ ↦ rfl, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂, fun _ _ h _ ↦ h,
      fun _ _ ↦ Or.inl (Subtype.ext (ULift.ext (Subsingleton.elim _ _)))⟩⟩ : AssocHom _ _)

private theorem assocOneHom_ext {Y : AssocObj.{u}} {f g : aObj 1 ⟶ Y}
    (h : f.1.1.toFun (some ⟨0⟩) = g.1.1.toFun (some ⟨0⟩)) : f = g := by
  change AssocHom (aObj 1) Y at f g
  have eq : f.1.1 = g.1.1 := by
    apply Pointed.Hom.ext
    funext x
    rcases x with _ | x
    · exact f.1.1.map_point.trans g.1.1.map_point.symm
    · have hx : x = ⟨0⟩ := ULift.ext (Subsingleton.elim _ _)
      subst x
      exact h
  apply Subtype.ext
  rcases f with ⟨⟨f, r⟩, fr⟩
  rcases g with ⟨⟨g, s⟩, gs⟩
  dsimp at eq
  subst g
  refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ funext fun a ↦ funext fun b ↦ ?_))
  have hab : b = a := Subtype.ext (ULift.ext (Subsingleton.elim _ _))
  subst b
  exact propext ⟨fun _ ↦ (gs j).1 a, fun _ ↦ (fr j).1 a⟩

private theorem identity_isEdgeTransport {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    {p : X ⟶ S} [InnerFibration p] (v : S _⦋0⦌) :
    IsEdgeTransport p (Edge.id v) (𝟙 (strictFiber p v)) (fst _ _ ≫ pullback.fst _ _) where
  ι₀_comp := by rw [← Category.assoc, ι₀_fst, Category.id_comp]
  ι₁_comp := by rw [← Category.assoc, ι₁_fst]
  comp_eq := by rw [Category.assoc, pullback.condition, yonedaEquiv_symm_id_edge, comp_const, comp_const, comp_const]
  isCocartesianEdge x := by
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp, ← yonedaEquiv_symm_id_edge]
    have : IsIso (homMk (Edge.id ((pullback.fst p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ S)).app _ x))) := by
      rw [HomotopyCategory.homMk_id]
      infer_instance
    exact isCocartesianEdge_of_isIso_homMk p _

private theorem transportUnitImage {X : SSet.{u}} [X.Quasicategory]
    {S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]
    {s t : S _⦋0⦌} {k : Edge s t} {D : strictFiber p s ⟶ strictFiber p t}
    {H : strictFiber p s ⊗ Δ[1] ⟶ X} (hD : IsEdgeTransport p k D H)
    {x : (strictFiber p s) _⦋0⦌} {unit : (strictFiber p t) _⦋0⦌}
    (d : Edge ((pullback.fst p _).app _ x) ((pullback.fst p _).app _ unit))
    (hd : p.app _ d.edge = k.edge) (hcd : IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge))
    (K : SSet.{u}) :
    AreHomotopic (SSet.const (X := K) (D.app (op ⦋0⦌) x)) (SSet.const unit) := by
  obtain ⟨d', -, hd', hcd'⟩ := hD.exists_edge x
  obtain ⟨c, _, ⟨τ⟩, hc⟩ :=
    exists_invStruct_of_isCocartesianEdge (p := p) d' d hcd' hcd (hd'.trans hd.symm)
  have hc' : p.app (op ⦋1⦌) c.edge = S.σ 0 t := by
    rw [hc, strictFiber_over]
  obtain ⟨l, il⟩ := exists_strictFiber_edge (p := p) c hc'
    ((isCocartesianEdge_iff_of_compStruct τ hcd').2 hcd)
  have := quasicategory_strictFiber (p := p) t
  have hl : IsIso (homMk l) := (isIso_homMk_iff_nonempty_invStruct l).2 il
  have h := (HigherToposTheory.areHomotopic_const_of_isIso l hl).comp_left
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1])
  exact (SSet.comp_const _ _ ▸ const_one_comp_edge l K ▸ h)

/-- Insert the nullary operation after the remaining input. Transport along the two
projections and multiplication identifies tensoring on the right by the unit with the identity. -/
private theorem assocTensorRightUnit {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ nerve AssocObj.{u}} (hp : IsCocartesianFibration p)
    (hop : IsInfinityOperad (p ≫ nerveMap assocForget))
    {u0 : aObj 0 ⟶ aObj 1} {pr₀ pr₁ μ : aObj 2 ⟶ aObj 1}
    (hpr₀ : pr₀.1.1.toFun (some ⟨0⟩) = some ⟨0⟩)
    (hpr₁ : pr₁.1.1.toFun (some ⟨0⟩) = none)
    (hμ : μ.1.1.toFun (some ⟨0⟩) = some ⟨0⟩)
    {unit : (nerveFiber p (aObj 1)) _⦋0⦌}
    (T : nerveFiber p (aObj 1) ⊗ nerveFiber p (aObj 1) ⟶ nerveFiber p (aObj 1)) :
    (∃ (x : (nerveFiber p (aObj 0)) _⦋0⦌)
      (d : Edge ((pullback.fst p _).app _ x) ((pullback.fst p _).app _ unit)),
      p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ u0 ∧
        IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge)) →
    (∃ F₀ F₁ L : nerveFiber p (aObj 2) ⟶ nerveFiber p (aObj 1),
      (∃ H, IsEdgeTransport p (nerve.edgeMk pr₀) F₀ H) ∧
      (∃ H, IsEdgeTransport p (nerve.edgeMk pr₁) F₁ H) ∧
      (∃ H, IsEdgeTransport p (nerve.edgeMk μ) L H) ∧
      AreHomotopic (lift F₀ F₁ ≫ T) L) →
    AreHomotopic (lift (𝟙 (nerveFiber p (aObj 1))) (SSet.const unit) ≫ T) (𝟙 (nerveFiber p (aObj 1))) := by
  rintro ⟨x, d, hd, hcd⟩ ⟨F₀, F₁, L, ⟨H₀, hF₀⟩, ⟨H₁, hF₁⟩, ⟨Hμ, hL⟩, hT⟩
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).mp hp).1
  have := quasicategory_strictFiber (p := p) (nerveEquiv.symm (aObj 1))
  let insert : aObj 1 ⟶ aObj 2 := assocOneHom ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let discard : aObj 1 ⟶ aObj 0 := assocOneHom ⟨fun _ ↦ none, rfl⟩
  have insert_pr₀ : insert ≫ pr₀ = 𝟙 _ := assocOneHom_ext hpr₀
  have insert_pr₁ : insert ≫ pr₁ = discard ≫ u0 := assocOneHom_ext (hpr₁.trans u0.1.1.map_point.symm)
  have insert_μ : insert ≫ μ = 𝟙 _ := assocOneHom_ext hμ
  obtain ⟨I, HI, hI⟩ := exists_isEdgeTransport hp (nerve.edgeMk insert)
  obtain ⟨D, HD, hD⟩ := exists_isEdgeTransport hp (nerve.edgeMk discard)
  obtain ⟨U, HU, hU⟩ := exists_isEdgeTransport hp (nerve.edgeMk u0)
  obtain ⟨_, hI₀⟩ := hI.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 insert_pr₀).some hF₀
  obtain ⟨_, hI₁⟩ := hI.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 insert_pr₁).some hF₁
  obtain ⟨_, hIμ⟩ := hI.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 insert_μ).some hL
  obtain ⟨_, hDU⟩ := hD.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some hU
  rw [nerve.edgeMk_id] at hI₀ hIμ
  have h₀ := hI₀.areHomotopic hp (identity_isEdgeTransport _)
  have hμ' := hIμ.areHomotopic hp (identity_isEdgeTransport _)
  have hD' := (const_arityZero hop D (SSet.const x)).comp_right U
  have hD'' : AreHomotopic (D ≫ U) (SSet.const (U.app (op ⦋0⦌) x)) :=
    (SSet.const_comp x U) ▸ hD'
  have h₁ := (hI₁.areHomotopic hp hDU).trans (hD''.trans (transportUnitImage hU d hd hcd _))
  refine ((h₀.symm.lift h₁.symm).comp_right T).trans ?_
  have heq : I ≫ (lift F₀ F₁ ≫ T) = lift (I ≫ F₀) (I ≫ F₁) ≫ T :=
    (Category.assoc I (lift F₀ F₁) T).symm.trans
      (congrArg (· ≫ T) (CartesianMonoidalCategory.comp_lift I F₀ F₁))
  exact heq ▸ (hT.comp_left I).trans hμ'

private def assocInclude : AssocObj.{u} ⥤ LMObj.{u} where
  obj M := ⟨M, ∅⟩
  map h := (⟨h, fun _ hi ↦ False.elim hi, fun _ hj ↦ False.elim hj⟩ : LMHom _ _)

private abbrev lmA := assocInclude.obj (aObj.{u} 1)
private abbrev lmM : LMObj.{u} := ⟨aObj 1, Set.univ⟩
private abbrev lmAM : LMObj.{u} := ⟨aObj 2, {⟨1⟩}⟩

private def insertM : lmM.{u} ⟶ lmAM :=
  (⟨assocOneHom ⟨Option.map fun _ ↦ ⟨1⟩, rfl⟩,
    fun _ _ _ h ↦ (Option.some.inj h) ▸ Set.mem_singleton _,
    fun j hj ↦ by
      obtain rfl : j = ⟨1⟩ := Set.mem_singleton_iff.mp hj
      exact ⟨⟨⟨⟨0⟩, rfl⟩, trivial, fun _ _ ↦ Subtype.ext (ULift.ext (Subsingleton.elim _ _))⟩,
        fun _ _ _ ↦ Subtype.ext (ULift.ext (Subsingleton.elim _ _))⟩⟩ : LMHom _ _)

private def discardM : lmM.{u} ⟶ assocInclude.obj (aObj 0) :=
  (⟨assocOneHom ⟨fun _ ↦ none, rfl⟩, fun _ _ _ h ↦ (by cases h),
    fun _ hj ↦ False.elim hj⟩ : LMHom _ _)

/-- Insert the module input after the nullary algebra operation. The pullback identifies
its algebra projection with the given unit, and the module projection and action with identity. -/
private theorem actionLeftUnit {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    {p : X ⟶ nerve AssocObj.{u}} {q : O ⟶ nerve LMObj.{u}} {k : X ⟶ O}
    (sq : IsPullback k p q (nerveMap assocInclude))
    (hop : IsInfinityOperad (p ≫ nerveMap assocForget)) (hq : IsCocartesianFibration q)
    {j : nerveFiber p (aObj 1) ⟶ nerveFiber q lmA}
    (hj : j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k)
    {u0 : aObj 0 ⟶ aObj 1} {prA : lmAM ⟶ lmA} {prM μ : lmAM ⟶ lmM}
    (hA : prA.1.1.1.toFun (some ⟨1⟩) = none)
    (hM : prM.1.1.1.toFun (some ⟨1⟩) = some ⟨0⟩)
    (hμ : μ.1.1.1.toFun (some ⟨1⟩) = some ⟨0⟩)
    {unit : (nerveFiber p (aObj 1)) _⦋0⦌}
    (act : nerveFiber q lmA ⊗ nerveFiber q lmM ⟶ nerveFiber q lmM) :
    (∃ (x : (nerveFiber p (aObj 0)) _⦋0⦌)
      (d : Edge ((pullback.fst p _).app _ x) ((pullback.fst p _).app _ unit)),
      p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ u0 ∧
        IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge)) →
    (∃ (FA : nerveFiber q lmAM ⟶ nerveFiber q lmA)
      (FM L : nerveFiber q lmAM ⟶ nerveFiber q lmM),
      (∃ H, IsEdgeTransport q (nerve.edgeMk prA) FA H) ∧
      (∃ H, IsEdgeTransport q (nerve.edgeMk prM) FM H) ∧
      (∃ H, IsEdgeTransport q (nerve.edgeMk μ) L H) ∧
      AreHomotopic (lift FA FM ≫ act) L) →
    AreHomotopic (𝟙 _) (actAt act (j.app (op ⦋0⦌) unit)) := by
  rintro ⟨x, d, hd, hcd⟩ ⟨FA, FM, L, ⟨_, hf⟩, ⟨_, hg⟩, ⟨_, hl⟩, ha⟩
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).mp hq).1
  have := quasicategory_strictFiber (p := q) (nerveEquiv.symm lmM)
  have := quasicategory_strictFiber (p := q) (nerveEquiv.symm lmA)
  have iA : insertM ≫ prA = discardM ≫ assocInclude.map u0 :=
    Subtype.ext (assocOneHom_ext (hA.trans u0.1.1.map_point.symm))
  have iM : insertM ≫ prM = 𝟙 _ := Subtype.ext (assocOneHom_ext hM)
  have iμ : insertM ≫ μ = 𝟙 _ := Subtype.ext (assocOneHom_ext hμ)
  obtain ⟨I, _, hi⟩ := exists_isEdgeTransport hq (nerve.edgeMk insertM)
  obtain ⟨D, _, hD⟩ := exists_isEdgeTransport hq (nerve.edgeMk discardM)
  obtain ⟨U, _, hU⟩ := exists_isEdgeTransport hq (nerve.edgeMk (assocInclude.map u0))
  obtain ⟨_, hiA⟩ := hi.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 iA).some hf
  obtain ⟨_, hiM⟩ := hi.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 iM).some hg
  obtain ⟨_, hiμ⟩ := hi.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 iμ).some hl
  obtain ⟨_, hDU⟩ := hD.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some hU
  rw [nerve.edgeMk_id] at hiM hiμ
  have hm := hiM.areHomotopic hq (identity_isEdgeTransport _)
  have hL := hiμ.areHomotopic hq (identity_isEdgeTransport _)
  obtain ⟨z, hz⟩ := exists_fiber_iso_of_isPullback sq (x := nerveEquiv.symm (aObj 0))
    (s := nerveEquiv.symm (assocInclude.obj (aObj 0))) rfl
  have hDz := (const_arityZero hop (D ≫ z.inv) (SSet.const x)).comp_right z.hom
  erw [Category.assoc D z.inv z.hom, z.inv_hom_id, Category.comp_id, SSet.const_comp] at hDz
  have hDU' := hDz.comp_right U
  erw [SSet.const_comp] at hDU'
  have hd' : ∃ d' : Edge ((pullback.fst q _).app _ (z.hom.app _ x))
      ((pullback.fst q _).app _ (j.app _ unit)), d'.edge = k.app _ d.edge := by
    exact ⟨Edge.mk (d.map k).edge ((d.map k).src_eq.trans
      (ConcreteCategory.congr_hom (congr_app hz.symm _) x)) ((d.map k).tgt_eq.trans
      (ConcreteCategory.congr_hom (congr_app hj.symm _) unit)), rfl⟩
  obtain ⟨d', he⟩ := hd'
  have hc := (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hq sq _).mp hcd
  have hp' : q.app _ d'.edge = (nerve.edgeMk (assocInclude.map u0)).edge := by
    rw [he, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, sq.w, NatTrans.comp_app,
      ConcreteCategory.comp_apply, hd]
    exact nerveMap_app_mk₁ assocInclude u0
  have hc' : IsCocartesianEdge q (SSet.yonedaEquiv.symm d'.edge) := by
    rw [he, ← SSet.yonedaEquiv_symm_comp]
    exact hc
  have hu := (hiA.areHomotopic hq hDU).trans (hDU'.trans
    (transportUnitImage hU d' hp' hc' _))
  refine hL.symm.trans ((ha.comp_left I).symm.trans ?_)
  erw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
  exact (hu.lift hm).comp_right act

/-- A transport on the restriction to algebra inputs gives the corresponding
transport in the module operad, using the specified identifications of fibers. -/
private theorem algebraTransport {X O : SSet.{u}} {p : X ⟶ nerve AssocObj.{u}}
    {q : O ⟶ nerve LMObj.{u}} {k : X ⟶ O} (sq : IsPullback k p q (nerveMap assocInclude))
    (hq : IsCocartesianFibration q) {a b : AssocObj.{u}} {g : a ⟶ b}
    {i : nerveFiber p a ≅ nerveFiber q (assocInclude.obj a)}
    {j : nerveFiber p b ≅ nerveFiber q (assocInclude.obj b)}
    (hi : i.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k)
    (hj : j.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k)
    {F : nerveFiber p a ⟶ nerveFiber p b}
    (hF : ∃ H, IsEdgeTransport p (nerve.edgeMk g) F H) :
    ∃ H, IsEdgeTransport q (nerve.edgeMk (assocInclude.map g)) (i.inv ≫ F ≫ j.hom) H := by
  obtain ⟨H, h⟩ := hF
  refine ⟨i.inv ▷ Δ[1] ≫ H ≫ k, ⟨?_, ?_, ?_, fun c ↦ ?_⟩⟩
  · erw [ι₀_comp_assoc, ← Category.assoc ι₀ H, h.ι₀_comp, ← hi, Iso.inv_hom_id_assoc]
    rfl
  · erw [ι₁_comp_assoc, ← Category.assoc ι₁ H, h.ι₁_comp, Category.assoc, Category.assoc, Category.assoc, hj]
    rfl
  · erw [Category.assoc, Category.assoc, sq.w, ← Category.assoc H, h.comp_eq,
      Category.assoc, CartesianMonoidalCategory.whiskerRight_snd_assoc, SSet.yonedaEquiv_symm_comp]
    exact congrArg (snd _ _ ≫ ·) (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ assocInclude g))
  · erw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc]
    exact (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hq sq _).mp
      (h.isCocartesianEdge (i.inv.app _ c))

private abbrev lmAA := assocInclude.obj (aObj.{u} 2)

/-- The supplied tensor, conjugated by the unary fiber identification, represents
the algebra multiplication on the two-algebra fiber of the actual action. -/
private theorem algebraTensor {X O : SSet.{u}} {p : X ⟶ nerve AssocObj.{u}}
    {q : O ⟶ nerve LMObj.{u}} {k : X ⟶ O} (sq : IsPullback k p q (nerveMap assocInclude))
    (hq : IsCocartesianFibration q)
    {j : nerveFiber p (aObj 1) ≅ nerveFiber q lmA}
    (hj : j.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k)
    {r s μ : aObj 2 ⟶ aObj 1}
    (T : nerveFiber p (aObj 1) ⊗ nerveFiber p (aObj 1) ⟶ nerveFiber p (aObj 1))
    (hT : ∃ F G L : nerveFiber p (aObj 2) ⟶ nerveFiber p (aObj 1),
      (∃ H, IsEdgeTransport p (nerve.edgeMk r) F H) ∧
      (∃ H, IsEdgeTransport p (nerve.edgeMk s) G H) ∧
      (∃ H, IsEdgeTransport p (nerve.edgeMk μ) L H) ∧
      AreHomotopic (lift F G ≫ T) L) :
    let T' := lift (fst _ _ ≫ j.inv) (snd _ _ ≫ j.inv) ≫ T ≫ j.hom
    ∃ F G L : nerveFiber q lmAA ⟶ nerveFiber q lmA,
      (∃ H, IsEdgeTransport q (nerve.edgeMk (assocInclude.map r)) F H) ∧
      (∃ H, IsEdgeTransport q (nerve.edgeMk (assocInclude.map s)) G H) ∧
      (∃ H, IsEdgeTransport q (nerve.edgeMk (assocInclude.map μ)) L H) ∧
      AreHomotopic (lift F G ≫ T') L := by
  obtain ⟨F, G, L, hf, hg, hl, ht⟩ := hT
  obtain ⟨i, hi⟩ := exists_fiber_iso_of_isPullback sq (x := nerveEquiv.symm (aObj 2))
    (s := nerveEquiv.symm lmAA) rfl
  refine ⟨_, _, _, algebraTransport sq hq hi hj hf, algebraTransport sq hq hi hj hg,
    algebraTransport sq hq hi hj hl, ?_⟩
  have h := (ht.comp_left i.inv).comp_right j.hom
  erw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc i.inv (lift F G),
    CartesianMonoidalCategory.comp_lift] at h
  erw [← Category.assoc (lift _ _) (lift _ _), CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
    Category.assoc, Category.assoc F, j.hom_inv_id, Category.comp_id, Category.assoc,
    Category.assoc G, j.hom_inv_id, Category.comp_id]
  exact h

private abbrev carries {O : SSet.{u}} (q : O ⟶ nerve LMObj.{u}) {a b : LMObj.{u}}
    (g : a ⟶ b) (F : nerveFiber q a ⟶ nerveFiber q b) :=
  ∃ H, IsEdgeTransport q (nerve.edgeMk g) F H

private theorem carriesComp {O : SSet.{u}} {q : O ⟶ nerve LMObj.{u}} [InnerFibration q]
    {a b c : LMObj.{u}} {g : a ⟶ b} {h : b ⟶ c}
    {F : nerveFiber q a ⟶ nerveFiber q b} {G : nerveFiber q b ⟶ nerveFiber q c}
    (hf : carries q g F) (hg : carries q h G) : carries q (g ≫ h) (F ≫ G) := by
  obtain ⟨_, hF⟩ := hf
  obtain ⟨_, hG⟩ := hg
  exact hF.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some hG

private theorem compareTransports {O : SSet.{u}} {q : O ⟶ nerve LMObj.{u}}
    (hq : IsCocartesianFibration q) {a b : LMObj.{u}} {g h : a ⟶ b}
    {F G : nerveFiber q a ⟶ nerveFiber q b} (e : g = h)
    (hf : carries q g F) (hg : carries q h G) : AreHomotopic F G := by
  subst h
  exact hf.choose_spec.areHomotopic hq hg.choose_spec

private theorem binaryComparison {K A B C D : SSet.{u}}
    {F : D ⟶ A} {G : D ⟶ B} {L : D ⟶ C} {op : A ⊗ B ⟶ C}
    (h : AreHomotopic (lift F G ≫ op) L) (P : K ⟶ D) :
    AreHomotopic (lift (P ≫ F) (P ≫ G) ≫ op) (P ≫ L) := by
  rw [← CartesianMonoidalCategory.comp_lift, Category.assoc]
  exact h.comp_left P

/-- Compare both parenthesizations on the three-input fiber. The section of
the three projections is used only to return to the product of unary fibers. -/
private theorem actionAssociativity {O : SSet.{u}} {q : O ⟶ nerve LMObj.{u}}
    (hq : IsCocartesianFibration q) {t : LMObj.{u}}
    {r s m : lmAA ⟶ lmA} {a : lmAM ⟶ lmA} {b l : lmAM ⟶ lmM}
    {pair : t ⟶ lmAA} {tail left right : t ⟶ lmAM}
    (e₀ : pair ≫ r = right ≫ a) (e₁ : pair ≫ s = tail ≫ a)
    (e₂ : left ≫ b = tail ≫ b) (eT : pair ≫ m = left ≫ a)
    (eA : tail ≫ l = right ≫ b) (eL : left ≫ l = right ≫ l)
    (T : nerveFiber q lmA ⊗ nerveFiber q lmA ⟶ nerveFiber q lmA)
    (act : nerveFiber q lmA ⊗ nerveFiber q lmM ⟶ nerveFiber q lmM)
    (hT : ∃ F G L, carries q r F ∧ carries q s G ∧ carries q m L ∧
      AreHomotopic (lift F G ≫ T) L)
    (ha : ∃ A B N, carries q a A ∧ carries q b B ∧ carries q l N ∧
      AreHomotopic (lift A B ≫ act) N)
    (hs : ∀ U V W, carries q (pair ≫ r) U → carries q (pair ≫ s) V →
      carries q (tail ≫ b) W → ∃ J, AreHomotopic (J ≫ lift (lift U V) W) (𝟙 _)) :
    AreHomotopic (tensorThenAct T act) (actTwice act) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).mp hq).1
  have : (nerveFiber q lmA).Quasicategory := quasicategory_strictFiber (p := q) _
  have : (nerveFiber q lmM).Quasicategory := quasicategory_strictFiber (p := q) _
  obtain ⟨F, G, L, hf, hg, hl, ht⟩ := hT
  obtain ⟨A, B, N, ha, hb, hn, hact⟩ := ha
  obtain ⟨P, HP, hp⟩ := exists_isEdgeTransport hq (nerve.edgeMk pair)
  obtain ⟨Q, HQ, hq'⟩ := exists_isEdgeTransport hq (nerve.edgeMk tail)
  obtain ⟨R, HR, hr⟩ := exists_isEdgeTransport hq (nerve.edgeMk left)
  obtain ⟨S, HS, hs'⟩ := exists_isEdgeTransport hq (nerve.edgeMk right)
  have hP : carries q pair P := ⟨HP, hp⟩
  have hQ : carries q tail Q := ⟨HQ, hq'⟩
  have hR : carries q left R := ⟨HR, hr⟩
  have hS : carries q right S := ⟨HS, hs'⟩
  have h₀ := compareTransports hq e₀ (carriesComp hP hf) (carriesComp hS ha)
  have h₁ := compareTransports hq e₁ (carriesComp hP hg) (carriesComp hQ ha)
  have h₂ := compareTransports hq e₂ (carriesComp hR hb) (carriesComp hQ hb)
  have hm := (binaryComparison ht P).trans
    (compareTransports hq eT (carriesComp hP hl) (carriesComp hR ha))
  have hleft := ((hm.lift h₂.symm).comp_right act).trans (binaryComparison hact R)
  have hx := ((h₁.lift (AreHomotopic.refl (Q ≫ B))).comp_right act).trans
    ((binaryComparison hact Q).trans
      (compareTransports hq eA (carriesComp hQ hn) (carriesComp hS hb)))
  have hright := ((h₀.lift hx).comp_right act).trans (binaryComparison hact S)
  have h := hleft.trans ((compareTransports hq eL (carriesComp hR hn)
    (carriesComp hS hn)).trans hright.symm)
  obtain ⟨J, hJ⟩ := hs _ _ _ (carriesComp hP hf) (carriesComp hP hg) (carriesComp hQ hb)
  let π := lift (lift (P ≫ F) (P ≫ G)) (Q ≫ B)
  have hπ : AreHomotopic (π ≫ tensorThenAct T act) (π ≫ actTwice act) := by
    simp only [π, tensorThenAct, actTwice, CartesianMonoidalCategory.comp_lift_assoc,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd]
    exact h
  have h' := hπ.comp_left J
  rw [← Category.assoc, ← Category.assoc] at h'
  have u := (hJ.symm.comp_right (tensorThenAct T act)).trans
    (h'.trans (hJ.comp_right (actTwice act)))
  rwa [Category.id_comp, Category.id_comp] at u

private abbrev lmAAM : LMObj.{u} := ⟨aObj 3, {⟨2⟩}⟩

private def orderedPair (f : Fin 3 → Option (Fin 2)) : aObj.{u} 3 ⟶ aObj 2 :=
  (⟨⟨⟨fun i ↦ i.bind (fun x ↦ (f x.down).map ULift.up), rfl⟩,
      fun _ x y ↦ x.1.down ≤ y.1.down⟩,
    fun _ ↦ ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_trans,
      fun _ _ h k ↦ Subtype.ext (ULift.ext (le_antisymm h k)), fun _ _ ↦ le_total _ _⟩⟩ :
    AssocHom (aObj 3) (aObj 2))

private def pairA : lmAAM.{u} ⟶ lmAA :=
  (⟨orderedPair ![some 0, some 1, none],
    fun i hi _ h ↦ (by
      obtain rfl : i = ⟨2⟩ := Set.mem_singleton_iff.mp hi
      cases h), fun _ h ↦ False.elim h⟩ : LMHom lmAAM lmAA)

private def orderedAM (f : Fin 3 → Option (Fin 2)) (hf : f 2 = some 1) : lmAAM.{u} ⟶ lmAM :=
  (⟨orderedPair f, fun i hi j h ↦ (by
    obtain rfl : i = ⟨2⟩ := Set.mem_singleton_iff.mp hi
    change (f 2).map ULift.up = some j at h
    rw [hf] at h
    exact Set.mem_singleton_iff.mpr (Option.some.inj h).symm),
    fun j hj ↦ by
      obtain rfl : j = ⟨1⟩ := Set.mem_singleton_iff.mp hj
      refine ⟨⟨⟨⟨2⟩, ?_⟩, rfl, fun _ hx ↦ Subtype.ext (Set.mem_singleton_iff.mp hx)⟩,
        fun i hi x ↦ ?_⟩
      · change (f 2).map ULift.up = some _
        rw [hf]; rfl
      · change x.1.down ≤ i.1.down
        rw [show i.1 = ⟨2⟩ from Set.mem_singleton_iff.mp hi]
        exact Fin.is_le x.1.down⟩ : LMHom lmAAM lmAM)

private abbrev tailAM := orderedAM.{u} ![none, some 0, some 1] rfl
private abbrev leftAM := orderedAM.{u} ![some 0, some 0, some 1] rfl
private abbrev rightAM := orderedAM.{u} ![some 0, some 1, some 1] rfl

private def inOrder {n m : ℕ} (f : aObj.{u} n ⟶ aObj m) : Prop :=
  ∀ j x y, f.1.2 j x y ↔ x.1.down ≤ y.1.down

private theorem orderedComp {f : Fin 3 → Option (Fin 2)}
    (hf : ∀ i j a b, f i = some a → f j = some b → i ≤ j → a ≤ b)
    {g : aObj.{u} 2 ⟶ aObj 1} (hg : inOrder g) : inOrder (orderedPair f ≫ g) := by
  intro k x y
  let a := assocLiftMid (orderedPair f) g x
  let b := assocLiftMid (orderedPair f) g y
  have ha : f x.1.down = some a.1.down := by
    have h := a.2.1
    change (f x.1.down).map ULift.up = some a.1 at h
    exact Option.map_eq_some_iff.mp h |>.elim fun _ ⟨e, he⟩ ↦ he ▸ e
  have hb : f y.1.down = some b.1.down := by
    have h := b.2.1
    change (f y.1.down).map ULift.up = some b.1 at h
    exact Option.map_eq_some_iff.mp h |>.elim fun _ ⟨e, he⟩ ↦ he ▸ e
  constructor
  · rintro (⟨h, ne⟩ | ⟨_, h⟩)
    · have hab : a.1.down ≤ b.1.down := (hg _ _ _).mp h
      exact le_of_not_gt fun h' ↦ ne (ULift.ext (le_antisymm hab (hf _ _ _ _ hb ha h'.le)))
    · exact h
  · intro h
    by_cases e : a.1 = b.1
    · exact Or.inr ⟨e, h⟩
    · exact Or.inl ⟨(hg _ _ _).mpr (hf _ _ _ _ ha hb h), e⟩

private theorem orderedExt {f g : aObj.{u} 3 ⟶ aObj 1}
    (hf : inOrder f) (hg : inOrder g)
    (h : ∀ i, f.1.1.toFun (some ⟨i⟩) = g.1.1.toFun (some ⟨i⟩)) : f = g := by
  have e : f.1.1 = g.1.1 := by
    apply Pointed.Hom.ext
    funext i
    rcases i with _ | i
    · exact f.1.1.map_point.trans g.1.1.map_point.symm
    · exact h i.down
  apply Subtype.ext
  rcases f with ⟨⟨f, r⟩, fr⟩
  rcases g with ⟨⟨g, s⟩, gs⟩
  dsimp at e
  subst g
  exact Sigma.ext rfl (heq_of_eq (funext fun j ↦ funext fun x ↦ funext fun y ↦
    propext ((hf j x y).trans (hg j x y).symm)))

private def rhoBase (i : Fin 2) : (aObj.{u} 2).2 ⟶ (aObj 1).2 :=
  ⟨fun x ↦ if x = some ⟨i⟩ then some ⟨0⟩ else none, by simp⟩

private def mulBase : (aObj.{u} 2).2 ⟶ (aObj 1).2 :=
  ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩

private theorem rhoOrder {i : Fin 2} {f : aObj.{u} 2 ⟶ aObj 1}
    (hf : f.1.1 = rhoBase i) : inOrder f := by
  intro j x y
  have h (z : {z // f.1.1.toFun (some z) = some j}) : z.val = ⟨i⟩ := by
    obtain ⟨z, hz⟩ := z
    change z = ⟨i⟩
    rw [hf] at hz
    by_contra hn
    simp [rhoBase, hn] at hz
  have e : x = y := Subtype.ext ((h x).trans (h y).symm)
  subst y
  exact iff_of_true ((f.2 j).1 x) le_rfl

private theorem ternaryEquation {f g : Fin 3 → Option (Fin 2)}
    {a b : aObj.{u} 2 ⟶ aObj 1} {v w : (aObj.{u} 2).2 ⟶ (aObj 1).2}
    (ha : a.1.1 = v) (hb : b.1.1 = w) (oa : inOrder a) (ob : inOrder b)
    (hf : ∀ i j a b, f i = some a → f j = some b → i ≤ j → a ≤ b)
    (hg : ∀ i j a b, g i = some a → g j = some b → i ≤ j → a ≤ b)
    (e : ∀ i, v.toFun ((f i).map ULift.up) = w.toFun ((g i).map ULift.up)) :
    orderedPair f ≫ a = orderedPair g ≫ b := by
  apply orderedExt (orderedComp hf oa) (orderedComp hg ob)
  intro i
  change a.1.1.toFun ((f i).map ULift.up) = b.1.1.toFun ((g i).map ULift.up)
  rw [ha, hb]
  exact e i

private theorem actionOnThreeInputs {O : SSet.{u}} {q : O ⟶ nerve LMObj.{u}}
    (hq : IsCocartesianFibration q)
    {r s m : aObj 2 ⟶ aObj 1} {a : lmAM ⟶ lmA} {b l : lmAM ⟶ lmM}
    (hr : r.1.1 = rhoBase 0) (hs : s.1.1 = rhoBase 1) (hm : m.1.1 = mulBase)
    (om : inOrder m) (ea : a.1 = r) (eb : b.1 = s) (el : l.1 = m)
    (T : nerveFiber q lmA ⊗ nerveFiber q lmA ⟶ nerveFiber q lmA)
    (act : nerveFiber q lmA ⊗ nerveFiber q lmM ⟶ nerveFiber q lmM)
    (hT : ∃ F G L, carries q (assocInclude.map r) F ∧ carries q (assocInclude.map s) G ∧
      carries q (assocInclude.map m) L ∧ AreHomotopic (lift F G ≫ T) L)
    (ha : ∃ A B N, carries q a A ∧ carries q b B ∧ carries q l N ∧
      AreHomotopic (lift A B ≫ act) N)
    (hπ : ∀ U V W, carries q (pairA ≫ assocInclude.map r) U →
      carries q (pairA ≫ assocInclude.map s) V → carries q (tailAM ≫ b) W →
      ∃ J, AreHomotopic (J ≫ lift (lift U V) W) (𝟙 _)) :
    AreHomotopic (tensorThenAct T act) (actTwice act) := by
  refine actionAssociativity hq (left := leftAM) (right := rightAM)
    ?_ ?_ ?_ ?_ ?_ ?_ T act hT ha hπ
  · apply Subtype.ext
    change pairA.1 ≫ r = assocComp rightAM.1 a.1
    rw [ea]
    exact ternaryEquation hr hr (rhoOrder hr) (rhoOrder hr) (by decide) (by decide) (by decide)
  · apply Subtype.ext
    change pairA.1 ≫ s = assocComp tailAM.1 a.1
    rw [ea]
    exact ternaryEquation hs hr (rhoOrder hs) (rhoOrder hr) (by decide) (by decide) (by decide)
  · apply Subtype.ext
    change assocComp leftAM.1 b.1 = assocComp tailAM.1 b.1
    rw [eb]
    exact ternaryEquation hs hs (rhoOrder hs) (rhoOrder hs) (by decide) (by decide) (by decide)
  · apply Subtype.ext
    change pairA.1 ≫ m = assocComp leftAM.1 a.1
    rw [ea]
    exact ternaryEquation hm hr om (rhoOrder hr) (by decide) (by decide) (by decide)
  · apply Subtype.ext
    change assocComp tailAM.1 l.1 = assocComp rightAM.1 b.1
    rw [el, eb]
    exact ternaryEquation hm hs om (rhoOrder hs) (by decide) (by decide) (by decide)
  · apply Subtype.ext
    change assocComp leftAM.1 l.1 = assocComp rightAM.1 l.1
    rw [el]
    exact ternaryEquation hm hm om om (by decide) (by decide) (by decide)

private def lmForget : LMObj.{u} ⥤ FinitePointed.{u} where
  obj A := A.1.2
  map h := h.1.1.1

private def triple {P : ULift.{u} (Fin 3) → Sort _} (x : P ⟨0⟩) (y : P ⟨1⟩) (z : P ⟨2⟩)
    (i : ULift.{u} (Fin 3)) : P i := by
  rcases i with ⟨i⟩
  refine Fin.cases (motive := fun i ↦ P ⟨i⟩) x ?_ i
  intro j
  refine Fin.cases (motive := fun j ↦ P ⟨j.succ⟩) y ?_ j
  intro k
  exact Fin.cases (motive := fun k ↦ P ⟨k.succ.succ⟩) z (fun l ↦ l.elim0) k

private def colors : ULift.{u} (Fin 3) → LMObj.{u} :=
  triple (P := fun _ ↦ LMObj.{u}) lmA lmA lmM

private theorem liftSection {X K : SSet.{u}} {I : Type u} {B : I → SSet.{u}}
    [X.Quasicategory] [(∏ᶜ B).Quasicategory]
    (F : ∀ i, X ⟶ B i) (k : ∀ i, K ⟶ B i) (hF : categoricalEquivalences (Pi.lift F)) :
    ∃ J : K ⟶ X, ∀ i, AreHomotopic (J ≫ F i) (k i) := by
  obtain ⟨E, -, hE⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 hF
  have he := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hE).comp_left (Pi.lift k)
  refine ⟨Pi.lift k ≫ E, fun i ↦ ?_⟩
  have p := he.comp_right (Pi.π B i)
  rw [Category.comp_id, Category.assoc, Category.assoc, Limits.Pi.lift_comp_π,
    Limits.Pi.lift_comp_π, ← Category.assoc] at p
  exact p

private theorem nestedSection {X A M : SSet.{u}} [A.Quasicategory] [M.Quasicategory]
    {U V : X ⟶ A} {W : X ⟶ M} (J : (A ⊗ A) ⊗ M ⟶ X)
    (hu : AreHomotopic (J ≫ U) (fst _ _ ≫ fst _ _))
    (hv : AreHomotopic (J ≫ V) (fst _ _ ≫ snd _ _))
    (hw : AreHomotopic (J ≫ W) (snd _ _)) :
    AreHomotopic (J ≫ lift (lift U V) W) (𝟙 _) := by
  have : (A ⊗ A).Quasicategory := SSet.quasicategory_of_innerFibration (snd A A)
  have h := (hu.lift hv).lift hw
  rw [← CartesianMonoidalCategory.comp_lift, ← CartesianMonoidalCategory.comp_lift,
    ← CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_fst_snd,
    Category.comp_id, CartesianMonoidalCategory.lift_fst_snd] at h
  exact h

private theorem sectionOfDirectSum {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ nerve LMObj.{u}}
    (hq : IsCocartesianFibration q) (hO : IsInfinityOperad (q ≫ nerveMap.{u,u} lmForget.{u}))
    (hLM : IsInfinityOperad (nerveMap.{u,u} lmForget.{u}))
    {x y : lmAAM ⟶ lmA} {z : lmAAM ⟶ lmM}
    (hx : IsCocartesianLift (nerveMap.{u,u} lmForget.{u}) (nerve.edgeMk x)
      (FinitePointed.ρ (FinitePointed.obj 3) ⟨0⟩))
    (hy : IsCocartesianLift (nerveMap.{u,u} lmForget.{u}) (nerve.edgeMk y)
      (FinitePointed.ρ (FinitePointed.obj 3) ⟨1⟩))
    (hz : IsCocartesianLift (nerveMap.{u,u} lmForget.{u}) (nerve.edgeMk z)
      (FinitePointed.ρ (FinitePointed.obj 3) ⟨2⟩))
    {U V W} (hu : carries q x U) (hv : carries q y V) (hw : carries q z W) :
    ∃ J, AreHomotopic (J ≫ lift (lift U V) W) (𝟙 _) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).mp hq).1
  have qf := quasicategory_strictFiber (p := q)
  let c : ULift.{u} (Fin 3) → nerve LMObj.{u} _⦋0⦌ := fun i : ULift.{u} (Fin 3) ↦ nerveEquiv.symm (colors i)
  let t : nerve LMObj.{u} _⦋0⦌ := nerveEquiv.symm lmAAM.{u}
  let g := triple (P := fun i ↦ Edge t (c i)) (nerve.edgeMk x) (nerve.edgeMk y) (nerve.edgeMk z)
  have hd : IsDirectSum (N := FinitePointed.obj 3) (nerveMap.{u,u} lmForget.{u}) c t g := by
    refine ⟨rfl, ?_⟩
    exact triple (P := fun i ↦ IsCocartesianLift (nerveMap.{u,u} lmForget.{u}) (g i)
      (FinitePointed.ρ (FinitePointed.obj 3) i)) hx hy hz
  let F := triple (P := fun i ↦ strictFiber q t ⟶ strictFiber q (c i)) U V W
  have hF : ∀ i, ∃ H, IsEdgeTransport q (g i) (F i) H :=
    triple (P := fun i ↦ ∃ H, IsEdgeTransport q (g i) (F i) H) hu hv hw
  have : (∏ᶜ fun i ↦ strictFiber q (c i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  let A := nerveFiber q lmA
  let M := nerveFiber q lmM
  let K := (A ⊗ A) ⊗ M
  let k := triple (P := fun i ↦ K ⟶ strictFiber q (c i))
    (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) (snd _ _)
  obtain ⟨J, hJ⟩ := liftSection F k (hLM.categoricalEquivalences_lift hq hO hd hF)
  have : A.Quasicategory := qf _
  have : M.Quasicategory := qf _
  exact ⟨J, nestedSection J (hJ ⟨0⟩) (hJ ⟨1⟩) (hJ ⟨2⟩)⟩

private theorem projectionOrder {f : aObj.{u} 3 ⟶ aObj 1}
    (hf : FinitePointed.IsInert f.1.1) : inOrder f := by
  intro j x y
  have e : x = y := Subtype.ext (Option.some.inj ((hf j).unique x.2 y.2))
  subst y
  exact iff_of_true ((f.2 j).1 x) le_rfl

private theorem projectionColors {S : Set (ULift.{u} (Fin 1))}
    (f : lmAAM ⟶ (⟨aObj 1, S⟩ : LMObj.{u})) (j : ULift.{u} (Fin 1)) :
    j ∈ S ↔ f.1.1.1.toFun (some ⟨2⟩) = some j := by
  constructor
  · intro hj
    obtain ⟨i, hi, _⟩ := (f.2.2 j hj).1
    exact (show i.val = ⟨2⟩ from Set.mem_singleton_iff.mp hi) ▸ i.property
  · exact f.2.1 ⟨2⟩ rfl j

/-- A projection has only one possible target coloring and only singleton
nonempty fibers. Hence the given inert lift must be this projection. -/
private theorem projectionLift (h : HasInertLifts (nerveMap.{u,u} lmForget.{u}))
    {S : Set (ULift.{u} (Fin 1))} (f : lmAAM ⟶ (⟨aObj 1, S⟩ : LMObj.{u}))
    (i : ULift.{u} (Fin 3)) (hf : f.1.1.1 = FinitePointed.ρ (FinitePointed.obj 3) i) :
    IsCocartesianLift (nerveMap.{u,u} lmForget.{u}) (nerve.edgeMk f)
      (FinitePointed.ρ (FinitePointed.obj 3) i) := by
  have hi := FinitePointed.isInert_ρ (FinitePointed.obj 3) i
  obtain ⟨y, e, he, hc⟩ := h _ _ _ hi (nerveEquiv.symm lmAAM) rfl
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
  have hY : Y.1 = aObj 1 := Prod.ext (Subsingleton.elim _ _)
    (congrArg (fun z : ComposableArrows FinitePointed.{u} 0 ↦ z.left) he.target)
  obtain ⟨Y, T⟩ := Y
  change Y = aObj 1 at hY
  subst Y
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  have hg : g.1.1.1 = FinitePointed.ρ (FinitePointed.obj 3) i :=
    HigherAlgebra.Quasicategory.mk₁_injective ((nerveMap_app_mk₁ lmForget g).symm.trans he)
  have eST : S = T := by
    ext j
    rw [projectionColors f j, projectionColors g j, hf, hg]
  subst T
  have efg : f = g := by
    apply Subtype.ext
    apply orderedExt (projectionOrder (hf.symm ▸ hi)) (projectionOrder (hg.symm ▸ hi))
    intro j
    rw [hf, hg]
  subst g
  exact ⟨he, hc⟩

private theorem threeInputSection {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ nerve LMObj.{u}}
    (hq : IsCocartesianFibration q) (hO : IsInfinityOperad (q ≫ nerveMap lmForget))
    (hLM : IsInfinityOperad (nerveMap.{u,u} lmForget.{u}))
    {r s : aObj 2 ⟶ aObj 1} {b : lmAM ⟶ lmM}
    (hr : r.1.1 = rhoBase 0) (hs : s.1.1 = rhoBase 1) (eb : b.1 = s) :
    ∀ U V W, carries q (pairA ≫ assocInclude.map r) U →
      carries q (pairA ≫ assocInclude.map s) V → carries q (tailAM ≫ b) W →
      ∃ J, AreHomotopic (J ≫ lift (lift U V) W) (𝟙 _) := by
  intro U V W hu hv hw
  refine sectionOfDirectSum hq hO hLM (projectionLift hLM.1 _ _ ?_)
    (projectionLift hLM.1 _ _ ?_) (projectionLift hLM.1 _ _ ?_) hu hv hw
  · change pairA.1.1.1 ≫ r.1.1 = _
    rw [hr]
    apply Pointed.Hom.ext
    funext i
    rcases i with _ | ⟨i⟩
    · rfl
    · exact (show ∀ j : Fin 3, (pairA.{u}.1.1.1 ≫ rhoBase 0).toFun (some ⟨j⟩) =
        (FinitePointed.ρ (FinitePointed.obj 3) ⟨0⟩).toFun (some ⟨j⟩) by decide) i.down
  · change pairA.1.1.1 ≫ s.1.1 = _
    rw [hs]
    apply Pointed.Hom.ext
    funext i
    rcases i with _ | ⟨i⟩
    · rfl
    · exact (show ∀ j : Fin 3, (pairA.{u}.1.1.1 ≫ rhoBase 1).toFun (some ⟨j⟩) =
        (FinitePointed.ρ (FinitePointed.obj 3) ⟨1⟩).toFun (some ⟨j⟩) by decide) i.down
  · change tailAM.1.1.1 ≫ b.1.1.1 = _
    rw [eb, hs]
    apply Pointed.Hom.ext
    funext i
    rcases i with _ | ⟨i⟩
    · rfl
    · exact (show ∀ j : Fin 3, (tailAM.{u}.1.1.1 ≫ rhoBase 1).toFun (some ⟨j⟩) =
        (FinitePointed.ρ (FinitePointed.obj 3) ⟨2⟩).toFun (some ⟨j⟩) by decide) i.down

private theorem nerveMap_comp {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (a : A ⥤ B) (b : B ⥤ C) :
    nerveMap.{u,u} (a ⋙ b) = nerveMap a ≫ nerveMap b := by
  apply SSet.hom_ext
  intro m
  ext x
  rfl

private noncomputable def nerveIso {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.IsIso] : nerve C ≅ nerve D := by
  let e := F.asIsomorphism
  have ident (A : Type u) [SmallCategory A] : nerveMap (𝟭 A) = 𝟙 (nerve A) := by
    apply SSet.hom_ext
    intro m
    ext x
    rfl
  exact ⟨nerveMap e.functor, nerveMap e.inverse, by rw [← nerveMap_comp, ← e.unit_eq, ident],
    by rw [← nerveMap_comp, e.counit_eq, ident]⟩

private theorem isoOperadMap {X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {q : Y ⟶ FinitePointed.nerve.{u}} (e : X ≅ Y) (he : e.hom ≫ q = p) :
    IsOperadMap p q e.hom := by
  refine ⟨he, fun d ⟨⟨M, N, f, hf, hi⟩, hc⟩ ↦ ⟨⟨M, N, f, ?_, hi⟩, ?_⟩⟩
  · rwa [Category.assoc, he]
  · have sq : IsPullback e.inv q p (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨((Iso.inv_comp_eq e).2 he.symm).trans (Category.comp_id _).symm⟩
    apply HigherToposTheory.isCocartesianEdge_of_isPullback sq
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hc

private def lmForgetAssoc : LMObj.{u} ⥤ AssocObj.{u} where
  obj M := M.1
  map h := h.1

/-- Identify the Boolean colors in HA 4.2.1.7 with the module subset used here.
The comparison respects the ordering on each composite fiber over finite pointed sets. -/
private theorem baseTransport (provider : HASpec.leftModuleOperad.{u}) :
    IsInfinityOperad (nerveMap.{u,u} lmForget.{u}) ∧
      IsOperadMap (nerveMap.{u,u} lmForget.{u}) (nerveMap.{u,u} assocForget.{u})
        (nerveMap.{u,u} lmForgetAssoc.{u}) := by
  classical
  unfold HASpec.leftModuleOperad at provider
  extract_lets IsLinOrd LinOrd assocOne assocComp' LMColor colA colM lmMul lmOne lmComp fiber split
    compRel hasLift compLinOrd A toFP assocCat assocProj assocNerve assocMap B isLMMor
    lmCat lmToAssoc lmProj assocToLM lmNerve lmMap lmToAssocMap at provider
  let obj : B → LMObj.{u} := fun X ↦ ⟨aObj X.1.down, {i | X.2 i = true}⟩
  have bij : Function.Bijective obj := by
    let back : LMObj.{u} → B := fun X ↦ ⟨⟨X.1.2.arity⟩, fun i ↦ decide (i ∈ X.2)⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨back, ?_, ?_⟩
    · rintro ⟨⟨n⟩, c⟩
      refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
      simp [back, obj]
    · rintro ⟨⟨⟨⟩, ⟨n⟩⟩, S⟩
      refine Sigma.ext rfl (heq_of_eq (Set.ext fun i ↦ ?_))
      change decide (i ∈ S) = true ↔ _
      simp
  let map {X Y : B} (f : X ⟶ Y) : obj X ⟶ obj Y :=
    (⟨⟨⟨f.1.1, fun j ↦ (f.1.2 j).1⟩, fun j ↦ (f.1.2 j).2⟩, f.2.1,
      fun j hj ↦ by
        obtain ⟨a, ha, hu, hm⟩ := f.2.2 j hj
        have uniq : ∀ b : fiber f.1.1 j, X.2 b.1 = true → b = a := by
          intro b hb
          by_contra hn
          exact Bool.false_ne_true ((hu b hn).symm.trans hb)
        exact ⟨⟨a, ha, uniq⟩, fun i hi ↦ (uniq i hi).symm ▸ hm⟩⟩ : LMHom (obj X) (obj Y))
  let backMap {X Y : B} (f : obj X ⟶ obj Y) : X ⟶ Y :=
    ⟨⟨f.1.1.1, fun j ↦ ⟨f.1.1.2 j, f.1.2 j⟩⟩, f.2.1, fun j hj ↦ by
      obtain ⟨⟨a, ha, hu⟩, hm⟩ := f.2.2 j hj
      exact ⟨a, ha, fun b hn ↦ Bool.eq_false_iff.mpr (fun hb ↦ hn (hu b hb)), hm a ha⟩⟩
  have mid {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g := by
    apply Subtype.ext
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ funext fun x ↦ funext fun y ↦ propext ?_))
    let a := assocLiftMid (map f).1 (map g).1 x
    let b := assocLiftMid (map f).1 (map g).1 y
    let ja : fiber g.1.1 k := ⟨a.1, a.2.2⟩
    let jb : fiber g.1.1 k := ⟨b.1, b.2.2⟩
    change compRel f.1.1 g.1.1 f.1.2 g.1.2 k x y ↔ _
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := h ja jb a.2.1 b.2.1
      by_cases e : a.1 = b.1
      · exact Or.inr ⟨e, h₂ (Subtype.ext e)⟩
      · exact Or.inl ⟨h₁, e⟩
    · intro h i j hi hj
      obtain rfl : i = ja := Subtype.ext (Option.some.inj (hi.symm.trans a.2.1))
      obtain rfl : j = jb := Subtype.ext (Option.some.inj (hj.symm.trans b.2.1))
      rcases h with ⟨h, ne⟩ | ⟨e, h⟩
      · exact ⟨h, fun eq ↦ (ne (congrArg Subtype.val eq)).elim⟩
      · have eq : ja = jb := Subtype.ext e
        exact ⟨eq ▸ (g.1.2 k).2.1 ja, fun _ ↦ h⟩
  let F : B ⥤ LMObj.{u} :=
    { obj := obj
      map := map
      map_id := by
        intro X
        apply Subtype.ext
        apply Subtype.ext
        refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ funext fun x ↦ funext fun y ↦ propext ?_))
        exact iff_of_true trivial (Subtype.ext (Option.some.inj (x.2.trans y.2.symm)))
      map_comp := mid }
  have ff : F.FullyFaithful := ⟨backMap, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let : F.IsIso := ⟨ff.faithful, ff.full, bij⟩
  let K := assocToLM ⋙ F ⋙ lmForgetAssoc
  have hK : Function.Bijective K.obj := by
    constructor
    · rintro ⟨m⟩ ⟨n⟩ h
      exact ULift.ext (congrArg (fun M : AssocObj.{u} ↦ M.2.arity) h)
    · rintro ⟨⟨⟩, ⟨n⟩⟩
      exact ⟨⟨n⟩, rfl⟩
  let fullK : K.FullyFaithful :=
    ⟨fun f ↦ ⟨f.1.1, fun j ↦ ⟨f.1.2 j, f.2 j⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let : K.IsIso := ⟨fullK.faithful, fullK.full, hK⟩
  let i := nerveIso F
  let j := nerveIso K
  have hF : i.hom ≫ nerveMap lmForget = lmMap := rfl
  have hK' : j.hom ≫ nerveMap assocForget = assocMap := rfl
  have hf : IsOperadMap lmMap assocMap lmToAssocMap := provider.2.2.2.2.1.1
  have h := ((isoOperadMap i.symm ((Iso.inv_comp_eq i).2 hF.symm)).comp hf).comp
    (isoOperadMap j hK')
  have hn : lmToAssocMap ≫ j.hom = i.hom ≫ nerveMap lmForgetAssoc := by
    change nerveMap lmToAssoc ≫ nerveMap K = nerveMap F ≫ nerveMap lmForgetAssoc
    rw [← nerveMap_comp, ← nerveMap_comp]
    rfl
  rw [Category.assoc, hn, Iso.symm_hom, Iso.inv_hom_id_assoc] at h
  exact ⟨MonoidalEnvelope.isInfinityOperad_of_iso i hF provider.2.2.1, h⟩

/-- The associative operators in the specification have one ordering per fiber.
The library combines those orderings into a single relation on the source. -/
private theorem assocBase : IsInfinityOperad (nerveMap.{u,u} assocForget.{u}) := by
  let obj : AssociativeOperators.{u} → AssocObj.{u} := fun M ↦ (⟨⟩, M.1)
  have bij : Function.Bijective obj := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun M ↦ AssociativeOperators.of M.2, ?_, ?_⟩
    · rintro ⟨M, c⟩
      exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
    · rintro ⟨⟨⟩, M⟩
      rfl
  let map {A B : AssociativeOperators.{u}} (f : A ⟶ B) : obj A ⟶ obj B :=
    (⟨⟨f.1.1, fun _ a b ↦ f.1.2 a.1 b.1⟩, fun j ↦
      ⟨fun a ↦ f.2.2.1 _ j a.2, fun _ _ _ ↦ f.2.2.2.1 _ _ _,
        fun _ _ h k ↦ Subtype.ext (f.2.2.2.2.1 _ _ h k),
        fun a b ↦ f.2.2.2.2.2 _ _ j a.2 b.2⟩⟩ : AssocHom _ _)
  let back {A B : AssociativeOperators.{u}} (f : obj A ⟶ obj B) : A ⟶ B :=
    ⟨(f.1.1, fun a b ↦ ∃ (j : ULift.{u} (Fin B.1.arity))
        (ha : f.1.1.toFun (some a) = some j) (hb : f.1.1.toFun (some b) = some j),
      f.1.2 j ⟨a, ha⟩ ⟨b, hb⟩), by
      refine ⟨fun _ _ ⟨j, ha, hb, _⟩ ↦ ⟨j, ha, hb⟩,
        fun a j ha ↦ ⟨j, ha, ha, (f.2 j).1 _⟩, ?_, ?_, ?_⟩
      · rintro a b c ⟨j, ha, hb, h⟩ ⟨k, hb', hc, h'⟩
        obtain rfl : j = k := Option.some.inj (hb.symm.trans hb')
        exact ⟨j, ha, hc, (f.2 j).2.1 _ _ _ h h'⟩
      · rintro a b ⟨j, ha, hb, h⟩ ⟨k, hb', ha', h'⟩
        obtain rfl : j = k := Option.some.inj (hb.symm.trans hb')
        exact congrArg Subtype.val ((f.2 j).2.2.1 _ _ h h')
      · intro a b j ha hb
        exact ((f.2 j).2.2.2 ⟨a, ha⟩ ⟨b, hb⟩).imp
          (fun h ↦ ⟨j, ha, hb, h⟩) (fun h ↦ ⟨j, hb, ha, h⟩)⟩
  let F : AssociativeOperators.{u} ⥤ AssocObj.{u} :=
    { obj := obj
      map := map
      map_id := by
        intro A
        apply Subtype.ext
        refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ funext fun a ↦ funext fun b ↦ ?_))
        exact propext ⟨Subtype.ext, congrArg Subtype.val⟩
      map_comp := by
        intro A B C f g
        apply Subtype.ext
        refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ funext fun a ↦ funext fun b ↦ propext ?_))
        let ma := assocLiftMid (map f) (map g) a
        let mb := assocLiftMid (map f) (map g) b
        change (∃ i j, f.1.1.toFun (some a.1) = some i ∧ f.1.1.toFun (some b.1) = some j ∧
          g.1.2 i j ∧ (i = j → f.1.2 a.1 b.1)) ↔
          (g.1.2 ma.1 mb.1 ∧ ma.1 ≠ mb.1) ∨ ∃ e : ma.1 = mb.1, f.1.2 a.1 b.1
        constructor
        · rintro ⟨i, j, hi, hj, h, hf⟩
          obtain rfl : i = ma.1 := Option.some.inj (hi.symm.trans ma.2.1)
          obtain rfl : j = mb.1 := Option.some.inj (hj.symm.trans mb.2.1)
          by_cases e : ma.1 = mb.1
          · exact .inr ⟨e, hf e⟩
          · exact .inl ⟨h, e⟩
        · rintro (⟨h, ne⟩ | ⟨e, h⟩)
          · exact ⟨ma.1, mb.1, ma.2.1, mb.2.1, h, fun eq ↦ (ne eq).elim⟩
          · exact ⟨ma.1, mb.1, ma.2.1, mb.2.1,
              e ▸ g.2.2.1 ma.1 k ma.2.2, fun _ ↦ h⟩ }
  let ff : F.FullyFaithful := by
    refine ⟨back, ?_, ?_⟩
    · intro A B f
      apply Subtype.ext
      refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ funext fun a ↦ funext fun b ↦ propext ?_))
      change (∃ k ha hb, f.1.2 k ⟨a.1, ha⟩ ⟨b.1, hb⟩) ↔ f.1.2 j a b
      refine ⟨?_, fun h ↦ ⟨j, a.2, b.2, h⟩⟩
      rintro ⟨k, ha, hb, h⟩
      obtain rfl : k = j := Option.some.inj (ha.symm.trans a.2)
      exact h
    · intro A B f
      apply Subtype.ext
      refine Prod.ext rfl (funext fun a ↦ funext fun b ↦ propext ?_)
      exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ by
        obtain ⟨j, ha, hb⟩ := f.2.1 _ _ h
        exact ⟨j, ha, hb, h⟩⟩
  let : F.IsIso := ⟨ff.faithful, ff.full, bij⟩
  exact MonoidalEnvelope.isInfinityOperad_of_iso (nerveIso F) rfl
    HigherAlgebra.Operad.isInfinityOperad_associative

private theorem transportedIdempotency {C CA : SSet.{u}} (j : C ≅ CA) (T : C ⊗ C ⟶ C)
    {unit E : C _⦋0⦌} (e : Edge unit E)
    (h₁ : IsEquivalenceEdge (lift (SSet.const E) (SSet.yonedaEquiv.symm e.edge) ≫ T))
    (h₂ : IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const E) ≫ T)) :
    let T' := lift (fst CA CA ≫ j.inv) (snd CA CA ≫ j.inv) ≫ T ≫ j.hom
    let E' := j.hom.app (op ⦋0⦌) E
    let e' := e.map j.hom
    IsEquivalenceEdge (lift (SSet.const E') (SSet.yonedaEquiv.symm e'.edge) ≫ T') ∧
      IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e'.edge) (SSet.const E') ≫ T') := by
  dsimp only
  have he : SSet.yonedaEquiv.symm (e.map j.hom).edge ≫ j.inv = SSet.yonedaEquiv.symm e.edge := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, j.hom_inv_id, Category.comp_id]
  have hE : (SSet.const (j.hom.app (op ⦋0⦌) E) : (Δ[1] : SSet.{u}) ⟶ CA) ≫ j.inv =
      SSet.const E := by rw [← const_comp, Category.assoc, j.hom_inv_id, Category.comp_id]
  have transport (a b : (Δ[1] : SSet.{u}) ⟶ CA) :
      lift a b ≫ lift (fst CA CA ≫ j.inv) (snd CA CA ≫ j.inv) ≫ T ≫ j.hom =
        lift (a ≫ j.inv) (b ≫ j.inv) ≫ T ≫ j.hom := by
    rw [← Category.assoc (lift a b), CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc]
  refine ⟨?_, ?_⟩
  · rw [transport, hE, he, ← Category.assoc]
    exact HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor h₁ j.hom
  · rw [transport, hE, he, ← Category.assoc]
    exact HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor h₂ j.hom

/-- HA 4.8.2.4, (1) ⇒ (2), with HA 4.2.1.7 supplied at its reviewed statement.
The pullback square and the unary fiber identification are the ones in condition (2). -/
private theorem actionLocalization (provider : HASpec.leftModuleOperad.{u})
    {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    {p : X ⟶ nerve AssocObj.{u}} {q : O ⟶ nerve LMObj.{u}} {k : X ⟶ O}
    (sq : IsPullback k p q (nerveMap assocInclude))
    (hop : IsInfinityOperad (p ≫ nerveMap assocForget))
    (hq : IsCocartesianFibration q) (hO : IsInfinityOperad (q ≫ nerveMap lmForget))
    {j : nerveFiber p (aObj 1) ≅ nerveFiber q lmA}
    (hj : j.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k)
    {u0 : aObj 0 ⟶ aObj 1} {r s m : aObj 2 ⟶ aObj 1}
    {a : lmAM ⟶ lmA} {b l : lmAM ⟶ lmM}
    (hr : r.1.1 = rhoBase 0) (hs : s.1.1 = rhoBase 1) (hm : m.1.1 = mulBase)
    (om : inOrder m) (ea : a.1 = r) (eb : b.1 = s) (el : l.1 = m)
    {unit E : (nerveFiber p (aObj 1)) _⦋0⦌} (e : Edge unit E)
    (T : nerveFiber p (aObj 1) ⊗ nerveFiber p (aObj 1) ⟶ nerveFiber p (aObj 1))
    (act : nerveFiber q lmA ⊗ nerveFiber q lmM ⟶ nerveFiber q lmM)
    (hUnit : ∃ (x : (nerveFiber p (aObj 0)) _⦋0⦌)
      (d : Edge ((pullback.fst p _).app _ x) ((pullback.fst p _).app _ unit)),
      p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ u0 ∧
        IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge))
    (hT : ∃ F G L : nerveFiber p (aObj 2) ⟶ nerveFiber p (aObj 1),
      (∃ H, IsEdgeTransport p (nerve.edgeMk r) F H) ∧
      (∃ H, IsEdgeTransport p (nerve.edgeMk s) G H) ∧
      (∃ H, IsEdgeTransport p (nerve.edgeMk m) L H) ∧
      AreHomotopic (lift F G ≫ T) L)
    (ha : ∃ A B N, carries q a A ∧ carries q b B ∧ carries q l N ∧
      AreHomotopic (lift A B ≫ act) N)
    (h₁ : IsEquivalenceEdge (lift (SSet.const E) (SSet.yonedaEquiv.symm e.edge) ≫ T))
    (h₂ : IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const E) ≫ T)) :
    ∃ η : LocalizationUnit (actAt act (j.hom.app (op ⦋0⦌) E)),
      isInducedUnit act (e.map j.hom) η ∧ η.HasInvertibleWhiskerings := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).mp hq).1
  have : (nerveFiber q lmM).Quasicategory := quasicategory_strictFiber (p := q) _
  have hu := actionLeftUnit (prA := a) (prM := b) (μ := l) sq hop hq hj
    (by rw [ea, hr]; rfl) (by rw [eb, hs]; rfl) (by rw [el, hm]; rfl) act hUnit ha
  have hπ := threeInputSection hq hO (baseTransport provider).1 hr hs eb
  have hAssoc := actionOnThreeInputs hq hr hs hm om ea eb el _ act
    (algebraTensor sq hq hj T hT) ha hπ
  obtain ⟨h₁', h₂'⟩ := transportedIdempotency j T e h₁ h₂
  exact localizationUnit_of_actionCoherence _ act (e.map j.hom) hu hAssoc h₁' h₂'

/-- Restricting the regular-action pullback to algebra inputs recovers the given monoidal category. -/
private theorem regularRestriction {X : SSet.{u}} (p : X ⟶ nerve AssocObj.{u}) :
    ∃ k, IsPullback k p (pullback.snd p (nerveMap lmForgetAssoc)) (nerveMap assocInclude) ∧
      k ≫ pullback.fst p (nerveMap lmForgetAssoc) = 𝟙 X := by
  let f := nerveMap lmForgetAssoc.{u}
  let j := nerveMap assocInclude.{u}
  have hj : j ≫ f = 𝟙 _ := rfl
  have sq : IsPullback (𝟙 X) p p (j ≫ f) := by
    rw [hj]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  let reg := IsPullback.of_hasPullback p f
  exact ⟨_, sq.of_right' reg, reg.lift_fst _ _ _⟩

/-- The given tensor transports furnish the action of the regular left module. -/
private theorem regularAction {X O : SSet.{u}}
    {p : X ⟶ nerve AssocObj.{u}} {q : O ⟶ nerve LMObj.{u}} {k : O ⟶ X}
    (sq : IsPullback k q p (nerveMap lmForgetAssoc))
    {a : lmAM ⟶ lmA} {b l : lmAM ⟶ lmM}
    (i : nerveFiber q lmAM ≅ nerveFiber p (aObj 2))
    (j : nerveFiber q lmA ≅ nerveFiber p (aObj 1))
    (m : nerveFiber q lmM ≅ nerveFiber p (aObj 1))
    (hi : i.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k)
    (hj : j.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k)
    (hm : m.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k)
    (T : nerveFiber p (aObj 1) ⊗ nerveFiber p (aObj 1) ⟶ nerveFiber p (aObj 1))
    (hT : ∃ F G L : nerveFiber p (aObj 2) ⟶ nerveFiber p (aObj 1),
      (∃ H, IsEdgeTransport p (nerve.edgeMk a.1) F H) ∧
      (∃ H, IsEdgeTransport p (nerve.edgeMk b.1) G H) ∧
      (∃ H, IsEdgeTransport p (nerve.edgeMk l.1) L H) ∧
      AreHomotopic (lift F G ≫ T) L) :
    let act := lift (fst _ _ ≫ j.hom) (snd _ _ ≫ m.hom) ≫ T ≫ m.inv
    ∃ F : nerveFiber q lmAM ⟶ nerveFiber q lmA,
      ∃ G L : nerveFiber q lmAM ⟶ nerveFiber q lmM,
        (∃ H, IsEdgeTransport q (nerve.edgeMk a) F H) ∧
        (∃ H, IsEdgeTransport q (nerve.edgeMk b) G H) ∧
        (∃ H, IsEdgeTransport q (nerve.edgeMk l) L H) ∧
        AreHomotopic (lift F G ≫ act) L := by
  dsimp only
  obtain ⟨F, G, L, ⟨HF, hf⟩, ⟨HG, hg⟩, ⟨HL, hl⟩, ht⟩ := hT
  have edge {A B : LMObj.{u}} (g : A ⟶ B) :
      (nerve.edgeMk g).map (nerveMap lmForgetAssoc) = nerve.edgeMk (lmForgetAssoc.map g) := by
    apply Edge.ext
    exact nerveMap_app_mk₁ lmForgetAssoc g
  refine ⟨_, _, _, isEdgeTransport_of_isPullback sq ((edge a).symm ▸ hf) hi hj,
    isEdgeTransport_of_isPullback sq ((edge b).symm ▸ hg) hi hm,
    isEdgeTransport_of_isPullback sq ((edge l).symm ▸ hl) hi hm, ?_⟩
  have h := (ht.comp_left i.hom).comp_right m.inv
  erw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc i.hom (lift F G),
    CartesianMonoidalCategory.comp_lift] at h
  erw [← Category.assoc (lift _ _) (lift _ _), CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
    Category.assoc, Category.assoc F, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    Category.assoc G, Iso.inv_hom_id, Category.comp_id]
  exact h

private def conjugateUnit {M C : SSet.{u}} (j : M ≅ C) {L : C ⟶ C} {L' : M ⟶ M}
    (h : j.inv ≫ L' = L ≫ j.inv) (η : LocalizationUnit L') : LocalizationUnit L where
  h := j.inv ▷ Δ[1] ≫ η.h ≫ j.hom
  h₀ := by
    change ι₀ ≫ _ = 𝟙 C
    erw [ι₀_comp_assoc, ← Category.assoc ι₀ η.h, η.h₀, Category.id_comp, Iso.inv_hom_id]
  h₁ := by
    change ι₁ ≫ _ = L
    erw [ι₁_comp_assoc, ← Category.assoc ι₁ η.h, η.h₁, ← Category.assoc j.inv L', h,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rel := ((SSet.Subcomplex.isInitialBot (X := C)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

private theorem conjugateUnit_eval {M C : SSet.{u}} (j : M ≅ C) {L : C ⟶ C} {L' : M ⟶ M}
    (h : j.inv ≫ L' = L ≫ j.inv) (η : LocalizationUnit L') (x : C _⦋0⦌) :
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ (conjugateUnit j h η).h =
      (lift (SSet.const (j.inv.app (op ⦋0⦌) x)) (𝟙 (Δ[1] : SSet.{u})) ≫ η.h) ≫ j.hom := by
  change _ ≫ j.inv ▷ Δ[1] ≫ η.h ≫ j.hom = _
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp, Category.assoc]

private theorem conjugateUnit_app {M C : SSet.{u}} (j : M ≅ C) {L : C ⟶ C} {L' : M ⟶ M}
    (h : j.inv ≫ L' = L ≫ j.inv) (η : LocalizationUnit L') (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm ((conjugateUnit j h η).app x).edge =
      SSet.yonedaEquiv.symm (η.app (j.inv.app (op ⦋0⦌) x)).edge ≫ j.hom := by
  rw [LocalizationUnit.app, LocalizationUnit.app, simplicialHomotopy_component_yoneda,
    simplicialHomotopy_component_yoneda, conjugateUnit_eval]

private theorem conjugateUnit_whiskerings {M C : SSet.{u}} [M.Quasicategory] [C.Quasicategory]
    (j : M ≅ C)
    {L : C ⟶ C} {L' : M ⟶ M} (h : j.inv ≫ L' = L ≫ j.inv)
    (η : LocalizationUnit L') (hw : η.HasInvertibleWhiskerings) :
    (conjugateUnit j h η).HasInvertibleWhiskerings := by
  have comm : j.hom ≫ L = L' ≫ j.hom := by
    apply (cancel_mono j.inv).mp
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← h, Iso.hom_inv_id_assoc]
  intro x
  obtain ⟨hR, hL⟩ := hw (j.inv.app (op ⦋0⦌) x)
  refine ⟨?_, ?_⟩
  · apply (isEquivalenceEdge_edge_iff _).mp
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, conjugateUnit_app,
      Category.assoc, comm, ← Category.assoc, SSet.yonedaEquiv_symm_comp]
    exact HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor
      ((isEquivalenceEdge_edge_iff _).mpr hR) j.hom
  · apply (isEquivalenceEdge_edge_iff _).mp
    rw [conjugateUnit_app, show j.inv.app (op ⦋0⦌) (L.app (op ⦋0⦌) x) =
      L'.app (op ⦋0⦌) (j.inv.app (op ⦋0⦌) x) from
        ConcreteCategory.congr_hom (congr_app h.symm (op ⦋0⦌)) x]
    exact HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor
      ((isEquivalenceEdge_edge_iff _).mpr hL) j.hom

set_option maxHeartbeats 600000 in
/-- Carry the induced unit and its two whiskerings from the regular module back to the tensor. -/
private theorem regularUnit {C CA M : SSet.{u}} [C.Quasicategory] [M.Quasicategory]
    (j : CA ≅ C) (m : M ≅ C)
    (T : C ⊗ C ⟶ C) {unit E : C _⦋0⦌} (e : Edge unit E) :
    let act := lift (fst CA M ≫ j.hom) (snd CA M ≫ m.hom) ≫ T ≫ m.inv
    (∃ η : LocalizationUnit (actAt act (j.inv.app (op ⦋0⦌) E)),
      isInducedUnit act (e.map j.inv) η ∧ η.HasInvertibleWhiskerings) →
    ∃ η : LocalizationUnit (actAt T E), isInducedUnit T e η ∧ η.HasInvertibleWhiskerings := by
  dsimp only
  let act := lift (fst CA M ≫ j.hom) (snd CA M ≫ m.hom) ≫ T ≫ m.inv
  have conjConst {Z W V : SSet.{u}} (i : W ≅ V) (x : V _⦋0⦌) :
      (SSet.const (i.inv.app (op ⦋0⦌) x) : Z ⟶ W) ≫ i.hom = SSet.const x := by
    rw [← SSet.const_comp, Category.assoc, i.inv_hom_id, Category.comp_id]
  have hat (x : C _⦋0⦌) : m.inv ≫ actAt act (j.inv.app (op ⦋0⦌) x) =
      actAt T x ≫ m.inv := by
    simp only [actAt, act, Category.assoc, CartesianMonoidalCategory.comp_lift_assoc,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
      SSet.comp_const, Category.id_comp, conjConst, Iso.inv_hom_id]
  have hcomp (x y : C _⦋0⦌) :
      m.hom.app (op ⦋0⦌) ((actAt act (j.inv.app (op ⦋0⦌) x)).app (op ⦋0⦌)
        (m.inv.app (op ⦋0⦌) y)) = (actAt T x).app (op ⦋0⦌) y := by
    have h : m.inv ≫ actAt act (j.inv.app (op ⦋0⦌) x) ≫ m.hom = actAt T x := by
      rw [← Category.assoc, hat x, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using
      (congrArg (fun f : C ⟶ C ↦ f.app (op ⦋0⦌) y) h)
  have he : SSet.yonedaEquiv.symm (e.map j.inv).edge ≫ j.hom = SSet.yonedaEquiv.symm e.edge := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, j.inv_hom_id, Category.comp_id]
  intro hLoc
  change ∃ η : LocalizationUnit (actAt act (j.inv.app (op ⦋0⦌) E)),
    isInducedUnit act (e.map j.inv) η ∧ η.HasInvertibleWhiskerings at hLoc
  obtain ⟨η, ⟨α, hα, hc⟩, hw⟩ := hLoc
  let α' := conjugateUnit m (hat unit) α
  refine ⟨conjugateUnit m (hat E) η, ⟨α', ?_, ?_⟩, conjugateUnit_whiskerings m (hat E) η hw⟩
  · intro x
    rw [conjugateUnit_eval]
    exact HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor
      (hα (m.inv.app (op ⦋0⦌) x)) m.hom
  · intro x
    obtain ⟨a, d, ha, hd, ⟨τ⟩⟩ := hc (m.inv.app (op ⦋0⦌) x)
    let d' := (d.map m.hom).ofEq (hcomp unit x) (hcomp E x)
    refine ⟨homotopyComponent α' x, d', simplicialHomotopy_component_yoneda α' x, ?_, ?_⟩
    · change SSet.yonedaEquiv.symm (d.map m.hom).edge = _
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, actionComponent_yoneda hd]
      simp only [act, actionCylinder, Category.assoc, CartesianMonoidalCategory.comp_lift_assoc,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
        CartesianMonoidalCategory.lift_fst, Category.id_comp,
        he, conjConst, Iso.inv_hom_id, Category.comp_id]
    · refine ⟨(τ.map m.hom).ofEq (SSet.yonedaEquiv.symm.injective ?_) rfl
        (SSet.yonedaEquiv.symm.injective ?_)⟩
      · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ha, homotopyComponent,
          simplicialHomotopy_component_yoneda, conjugateUnit_eval]
      · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, conjugateUnit_app]

set_option maxHeartbeats 1500000 in
/-- Higher Algebra, Proposition 4.8.2.4. -/
public theorem idempotentObjectLocalization : HASpec.idempotentObjectLocalization.{u} := by
  let provider := HABook.leftModuleOperad.{u}
  unfold HASpec.idempotentObjectLocalization
  intro inert ρ β isInfinityOperad isOperadCocartesianFibration assocForget lmForget assocToLM
    assocOperad assocMap lmOperad lmMap assocIncl aObj assocU0 assocRho assocM2 lmA lmM lmAM
    lmRhoA lmRhoM lmMu fiber inc induced edgeOf isUnit isTensorAssoc isAction isInducedUnit
    X _ p hp C unit E e T hUnit hTensor eMap cond1 cond2 cond3
  have hT : ∃ F G L : fiber p (ComposableArrows.mk₀ (aObj 2)) ⟶ C,
      (∃ H, IsEdgeTransport p (nerve.edgeMk (assocRho ⟨0⟩)) F H) ∧
      (∃ H, IsEdgeTransport p (nerve.edgeMk (assocRho ⟨1⟩)) G H) ∧
      (∃ H, IsEdgeTransport p (nerve.edgeMk assocM2) L H) ∧
      AreHomotopic (lift F G ≫ T) L := by
    obtain ⟨F, G, L, ⟨HF, hf₀, hf₁, hfP, hf⟩, ⟨HG, hg₀, hg₁, hgP, hg⟩,
      ⟨HL, hl₀, hl₁, hlP, hl⟩, h⟩ := hTensor
    exact ⟨F, G, L, ⟨HF, hf₀, hf₁, hfP, hf⟩, ⟨HG, hg₀, hg₁, hgP, hg⟩,
      ⟨HL, hl₀, hl₁, hlP, hl⟩, h⟩
  have forward : cond1 → cond2 := by
    intro h O _ q hq iso hiso CA M toCA act ha
    have sq : IsPullback (iso.hom ≫ pullback.fst q assocIncl) p q assocIncl :=
      (IsPullback.of_hasPullback q assocIncl).of_iso iso.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [Iso.symm_hom]) (by simp [← hiso, Iso.symm_hom])
        (Category.comp_id _).symm (Category.comp_id _).symm
    obtain ⟨j, hj⟩ := exists_fiber_iso_of_isPullback sq
      (x := ComposableArrows.mk₀ (aObj 1)) (s := ComposableArrows.mk₀ lmA) rfl
    have eq : j.hom = toCA := by
      apply pullback.hom_ext
      · exact hj.trans (pullback.lift_fst _ _ _).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← eq]
    refine actionLocalization provider sq hp.2 hq.1 hq.2 hj (u0 := assocU0)
      (r := assocRho ⟨0⟩) (s := assocRho ⟨1⟩) (m := assocM2)
      (a := lmRhoA) (b := lmRhoM) (l := lmMu)
      rfl rfl rfl (fun _ _ _ ↦ Iff.rfl) rfl rfl rfl e T act hUnit hT ?_ h.1 h.2
    obtain ⟨F, G, L, ⟨HF, hf₀, hf₁, hfP, hf⟩, ⟨HG, hg₀, hg₁, hgP, hg⟩,
      ⟨HL, hl₀, hl₁, hlP, hl⟩, h⟩ := ha
    exact ⟨F, G, L, ⟨HF, hf₀, hf₁, hfP, hf⟩, ⟨HG, hg₀, hg₁, hgP, hg⟩,
      ⟨HL, hl₀, hl₁, hlP, hl⟩, h⟩
  have regular : cond2 → cond3 := by
    intro h
    let f := nerveMap lmForgetAssoc.{u}
    let O := pullback p f
    let q : O ⟶ lmOperad := pullback.snd p f
    have sq := IsPullback.of_hasPullback p f
    let _ : O.Quasicategory := quasicategory_of_isPullback_isCocartesianFibration sq hp.1
    obtain ⟨hLM, hForget⟩ := baseTransport provider
    have hq : isOperadCocartesianFibration lmMap q :=
      ⟨isCocartesianFibration_of_isPullback sq hp.1,
        IsInfinityOperad.of_isPullback sq hLM assocBase hForget hp.1 hp.2⟩
    obtain ⟨k, sk, hk⟩ := regularRestriction p
    let iso : X ≅ pullback q assocIncl := sk.isoPullback
    have hiso : iso.hom ≫ pullback.snd q assocIncl = p := sk.isoPullback_hom_snd
    obtain ⟨i, hi⟩ := exists_fiber_iso_of_isPullback sq
      (x := ComposableArrows.mk₀ lmAM) (s := ComposableArrows.mk₀ (aObj 2)) rfl
    obtain ⟨j, hj⟩ := exists_fiber_iso_of_isPullback sq
      (x := ComposableArrows.mk₀ lmA) (s := ComposableArrows.mk₀ (aObj 1)) rfl
    obtain ⟨m, hm⟩ := exists_fiber_iso_of_isPullback sq
      (x := ComposableArrows.mk₀ lmM) (s := ComposableArrows.mk₀ (aObj 1)) rfl
    have hiK : iso.hom ≫ pullback.fst q assocIncl = k := sk.isoPullback_hom_fst
    have hw : (iso.hom ≫ pullback.fst q assocIncl) ≫ q = p ≫ assocIncl :=
      (congrArg (· ≫ q) hiK).trans sk.w
    let toCA : C ⟶ fiber q (ComposableArrows.mk₀ lmA) :=
      pullback.lift (inc p _ ≫ iso.hom ≫ pullback.fst q assocIncl) (pullback.snd p _) (by
        rw [Category.assoc, hw, ← Category.assoc]
        change (pullback.fst p _ ≫ p) ≫ assocIncl = _
        rw [pullback.condition, Category.assoc]
        exact congrArg (pullback.snd p _ ≫ ·)
          (SSet.const_comp (ComposableArrows.mk₀ (aObj 1) : assocOperad _⦋0⦌) assocIncl))
    have eq : toCA = j.inv := by
      apply (cancel_mono j.hom).mp
      rw [Iso.inv_hom_id]
      apply pullback.hom_ext
      · rw [Category.assoc, hj, ← Category.assoc, pullback.lift_fst, Category.assoc,
          hiK, hk, Category.comp_id, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let act := lift (fst _ _ ≫ j.hom) (snd _ _ ≫ m.hom) ≫ T ≫ m.inv
    have ha : isAction q act := by
      obtain ⟨F, G, L, ⟨HF, hf⟩, ⟨HG, hg⟩, ⟨HL, hl⟩, ht⟩ :=
        regularAction sq (a := lmRhoA) (b := lmRhoM) (l := lmMu) i j m hi hj hm T hT
      exact ⟨F, G, L, ⟨HF, hf.ι₀_comp, hf.ι₁_comp, hf.comp_eq, hf.isCocartesianEdge⟩,
        ⟨HG, hg.ι₀_comp, hg.ι₁_comp, hg.comp_eq, hg.isCocartesianEdge⟩,
        ⟨HL, hl.ι₀_comp, hl.ι₁_comp, hl.comp_eq, hl.isCocartesianEdge⟩, ht⟩
    have hLoc : ∃ η : LocalizationUnit (actAt act (toCA.app (op ⦋0⦌) E)),
        HABook.isInducedUnit act (e.map toCA) η ∧ η.HasInvertibleWhiskerings :=
      h O q hq iso hiso act ha
    rw [eq] at hLoc
    have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).mp hp.1).1
    have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).mp hq.1).1
    have : C.Quasicategory := quasicategory_strictFiber (p := p) (ComposableArrows.mk₀ (aObj 1))
    have : (fiber q (ComposableArrows.mk₀ lmM)).Quasicategory :=
      quasicategory_strictFiber (p := q) (ComposableArrows.mk₀ lmM)
    exact regularUnit j m T e hLoc
  have converse : cond3 → cond1 := by
    intro hLoc
    have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).mp hp.1).1
    have := quasicategory_strictFiber (p := p) (ComposableArrows.mk₀ (aObj 1))
    exact idempotent_of_inducedUnit T e
      (assocTensorRightUnit (pr₀ := assocRho ⟨0⟩) (pr₁ := assocRho ⟨1⟩) (μ := assocM2)
        hp.1 hp.2 rfl rfl rfl T hUnit hT) hLoc
  exact ⟨⟨forward, fun h ↦ converse (regular h)⟩, ⟨fun h ↦ regular (forward h), converse⟩⟩

end HABook
