module

import HigherAlgebra.Stable.Generation.ArrowFamily
public import HigherAlgebra.Stable.Generation.CompactCofiber
public import HigherAlgebra.Stable.HeartFunctors
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.StronglySaturatedReflections
public import HigherToposTheory.Chapter6.SlicePresentability

/-!
# HA 1.4.4.11(2), extension closure

For an extension Y → M → X, present M as the cofiber of an arrow ΩX → Y.
Reduce first X and then Y to compact stages. The second reduction uses compactness
of the fixed source, since Ω is an equivalence. Rotation identifies the resulting
cofibers as extensions in the original class.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v

public section

namespace HigherAlgebra.Stable.Generation

/-- Closure under extensions, using membership of the objects of the homotopy category. -/
@[expose] def ExtClosed {C : SSet.{v}} (P : ObjectProperty C.HomotopyCategory) : Prop :=
  ∀ σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ →
    P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
    P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
    P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))

/-- The shift equivalence transports every replete object property.
The same equivalence at −1 supplies the desuspension for the compact-arrow argument. -/
theorem shiftEquivalence {C : SSet.{u}} [C.Quasicategory] (st : IsStable C) (n : ℤ) :
    ∃ F : C ⟶ C, SSet.categoricalEquivalences F ∧
      ∀ P : ObjectProperty C.HomotopyCategory, P.IsClosedUnderIsomorphisms →
      ∀ x : C _⦋0⦌, P (mk x) ↔ shift P n (mk (F.app (op ⦋0⦌) x)) := by
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection st.1 st.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection st.1 st.hasFiber
  let F := HigherAlgebra.Stable.shiftFunctor σ τ
  have inv (m : ℤ) : AreHomotopic (F m ≫ F (-m)) (𝟙 C) := by
    have h := st.areHomotopic_shiftFunctor_add hσ hτ m (-m)
    rw [add_neg_cancel] at h
    exact h
  have hF : SSet.categoricalEquivalences (F n) := by
    refine (SSet.categoricalEquivalences_iff_exists_inverse _).mpr
      ⟨F (-n), (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp (inv n), ?_⟩
    simpa only [neg_neg] using (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp (inv (-n))
  refine ⟨F n, hF, ?_⟩
  intro P hp x
  constructor
  · intro hx
    have hx' : shift P 0 (mk x) := by rwa [shift_zero st hp]
    simpa only [zero_add] using st.shift_shiftFunctor_app hp hσ hτ hx' n
  · intro hx
    have h := st.shift_shiftFunctor_app hp hσ hτ hx (-n)
    rw [add_neg_cancel, shift_zero st hp] at h
    obtain ⟨e⟩ := (inv n).iso_app_zero x
    exact hp.of_iso e h

/-- The inverse shift realizes desuspension at every vertex. -/
theorem desuspension {C : SSet.{u}} [C.Quasicategory] (st : IsStable C) :
    ∃ L : C ⟶ C, SSet.categoricalEquivalences L ∧ ∀ x : C _⦋0⦌,
      IsSuspension (L.app (op ⦋0⦌) x) x := by
  obtain ⟨L, hL, transport⟩ := shiftEquivalence st (-1)
  refine ⟨L, hL, fun x ↦ ?_⟩
  let P : ObjectProperty C.HomotopyCategory := fun X ↦ Nonempty (X ≅ mk x)
  have hp : P.IsClosedUnderIsomorphisms := ⟨fun e ⟨i⟩ ↦ ⟨e.symm ≪≫ i⟩⟩
  obtain ⟨s, hs, hx, e⟩ := (transport P hp x).mp ⟨Iso.refl _⟩
  exact (hs (-1)).congr ⟨eqToIso e⟩ hx

private theorem middle {C : SSet.{u + 1}} {P : ObjectProperty C.HomotopyCategory}
    (ext : ExtClosed P) {x y z : C _⦋0⦌} {a : Edge x y} {b : Edge y z}
    (h : HasFiberSequence a b) (hx : P (mk x)) (hz : P (mk z)) : P (mk y) := by
  obtain ⟨σ, _, _, _, hσ, hs⟩ := h
  obtain ⟨rfl, rfl, -, rfl⟩ := hs.corners
  exact ext σ hσ hx hz

/-- The compact model is extension-closed. An arrow from a desuspension reduces to
arrows between compact stages by two successive colimit arguments. -/
theorem closesExtensions :
  ∀ {C : SSet.{u + 1}} [C.Quasicategory], IsPresentableQuasicategory.{u, u + 1} C → IsStable C →
    ∀ {κ : Cardinal.{u}}, κ.IsRegular → ∀ P A : ObjectProperty C.HomotopyCategory,
      IsStableUnderSmallColimits.{u, u + 1} P → ExtClosed P →
      IsStableUnderSmallColimits.{u, u + 1} A →
      (∀ x, P (mk x) → IsKappaCompactObject.{u + 1, u, u} κ x → A (mk x)) →
      (∀ x, A (mk x) → ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
        (_ : IsKappaFiltered K κ) (q : simplicialRightCone K ⟶ C),
        IsColimitDiagram q ∧ Nonempty (mk (colimitConeApex q) ≅ mk x) ∧
        ∀ k : K _⦋0⦌, let y := (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k
          P (mk y) ∧ IsKappaCompactObject.{u + 1, u, u} κ y) → ExtClosed A := by
  intro C inst hc st κ hκ P A col ext acol mem witness
  obtain ⟨F, hF⟩ := exists_computes st
  obtain ⟨L, hL, susp⟩ := desuspension st
  have compact (x y : C _⦋0⦌) (hx : P (mk x)) (cx : IsKappaCompactObject.{u + 1, u, u} κ x)
      (hy : P (mk y)) (cy : IsKappaCompactObject.{u + 1, u, u} κ y) :
      Accepts A F (L.app (op ⦋0⦌) x) y := by
    intro a
    obtain ⟨b, g, h⟩ := st.exists_hasFiberSequence_right a
    obtain ⟨ib⟩ := hF.value h
    apply acol.mem_of_iso ib.symm
    obtain ⟨s, e, hs, hsusp⟩ := h.exists_rotate st
    obtain ⟨i⟩ := (susp x).nonempty_iso_right st hsusp (Iso.refl _)
    exact mem _ (middle ext hs hy (col.mem_of_iso i hx))
      (compactCofiber hc st hκ h (isKappaCompactObject_of_categoricalEquivalences hL cx) cy)
  have fixed (x y : C _⦋0⦌) (hx : P (mk x)) (cx : IsKappaCompactObject.{u + 1, u, u} κ x)
      (hy : A (mk y)) : Accepts A F (L.app (op ⦋0⦌) x) y := by
    obtain ⟨K, _, hK, q, hq, ⟨i⟩, stages⟩ := witness y hy
    exact byTarget acol hF hK q hq i (isKappaCompactObject_of_categoricalEquivalences hL cx)
      fun k => compact x _ hx cx (stages k).1 (stages k).2
  have general (x y : C _⦋0⦌) (hx : A (mk x)) (hy : A (mk y)) :
      Accepts A F (L.app (op ⦋0⦌) x) y := by
    obtain ⟨K, _, hK, q, hq, ⟨i⟩, stages⟩ := witness x hx
    have hi : mk (colimitConeApex (q ≫ L)) ≅ mk (L.app (op ⦋0⦌) x) := by
      rw [colimitConeApex_comp_app]
      exact (mapHomotopyCategory L).mapIso i
    exact bySource acol hF hK (q ≫ L)
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences hL q).mpr hq) hi
      fun k => fixed _ y (stages k).1 (stages k).2 hy
  intro σ hσ hy hx
  obtain ⟨f, g, h⟩ := hσ.exists_hasFiberSequence
  obtain ⟨d, k, hk, hd⟩ := h.exists_rotate_back st
  obtain ⟨i⟩ := (susp _).nonempty_iso_left st hd (Iso.refl _)
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom (i.hom ≫ homMk k)
  obtain ⟨j⟩ := changeArrow F a k i (Iso.refl _) (by exact (Category.comp_id (homMk a)).trans ha)
  obtain ⟨l⟩ := hF.value hk
  exact acol.mem_of_iso (j ≪≫ l) (general _ _ hx hy a)

end HigherAlgebra.Stable.Generation
