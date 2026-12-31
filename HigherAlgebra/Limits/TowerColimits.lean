module

public import HigherToposTheory.Chapter5.AmbientTowerHomotopyEqualizer
public import HigherToposTheory.Chapter5.HomotopyPullbackColimits
import HigherAlgebra.Limits.PullbackColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.ProductColimits

/-!
# Computing one colimit in a homotopy limit of quasicategories

In [HA 1.4.3.9](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=153) the transitions
preserve colimits of the projected diagram because the positive levels are connected. They need not preserve all
colimits of that shape. Use the homotopy pullback of the diagonal-shift
map against the endpoint map on coherent isomorphisms. Both endpoints
of the resulting path cone are determined by the product cone.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

noncomputable section

variable {K X : SSet.{u}}

/-- Build a colimit cone in the Cartesian tensor from its two coordinates. -/
private theorem pairColimit [X.Quasicategory]
    (c : simplicialRightCone K ⟶ X ⊗ X)
    (h₀ : IsColimitDiagram (c ≫ fst X X)) (h₁ : IsColimitDiagram (c ≫ snd X X)) :
    IsColimitDiagram c := by
  let F : ULift.{u} Bool → SSet.{u} := fun _ ↦ X
  let f : X ⊗ X ⟶ ∏ᶜ F := Pi.lift fun b : ULift.{u} Bool ↦
    if b.down then snd X X else fst X X
  let g : (∏ᶜ F) ⟶ X ⊗ X := lift (Pi.π F ⟨false⟩) (Pi.π F ⟨true⟩)
  have : IsIso f := by
    refine ⟨g, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [f, g, F]
    · apply Pi.hom_ext
      rintro ⟨_ | _⟩ <;> simp [f, g, F]
  have hQ : ∀ b, (F b).Quasicategory := fun _ ↦ inferInstanceAs X.Quasicategory
  let : (∏ᶜ F).Quasicategory := quasicategory_pi_of_factors hQ
  let : (X ⊗ X).Quasicategory := SSet.quasicategory_of_innerFibration (snd X X)
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso f) c).mp
  apply (isColimitDiagram_pi_iff _).mpr
  rintro ⟨_ | _⟩
  · unfold f
    erw [Category.assoc, Pi.lift_comp_π]
    exact h₀
  · unfold f
    erw [Category.assoc, Pi.lift_comp_π]
    exact h₁

private abbrev J := SSet.coherentIso.{u}


private theorem endpoints (v : SSet.coherentIso.{u} _⦋0⦌) :
    v = SSet.coherentIso.x₀ ∨ v = SSet.coherentIso.x₁ := by
  rcases hw : WalkingIso.equivBool (nerveEquiv v) with _ | _
  · left
    exact nerveEquiv.injective (WalkingIso.equivBool.injective hw)
  · right
    exact nerveEquiv.injective (WalkingIso.equivBool.injective hw)

variable (Y : ℕᵒᵖ ⥤ SSet.{u}) [∀ n, (Y.obj (op n)).Quasicategory]

private abbrev level (n : ℕ) :=
  Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩

omit [∀ n, (Y.obj (op n)).Quasicategory] in
private theorem productColimit (q : simplicialRightCone K ⟶ AmbientTower.towerProduct Y) :
    IsColimitDiagram q ↔ ∀ n, IsColimitDiagram (q ≫ level Y n) :=
  (isColimitDiagram_pi_iff q).trans ⟨fun h n ↦ h ⟨n⟩, fun h m ↦ h m.down⟩

private theorem diagShiftColimit (c : simplicialRightCone K ⟶ AmbientTower.towerProduct Y)
    (hc : IsColimitDiagram c)
    (hp : ∀ n : ℕ, IsColimitDiagram ((c ≫ level Y (n + 1)) ≫ Y.map (homOfLE (Nat.le_succ n)).op)) :
    IsColimitDiagram (c ≫ AmbientTower.towerDiagShift Y) ∧
      IsColimitDiagram (c ≫ AmbientTower.towerShift Y) := by
  let : (AmbientTower.towerProduct Y).Quasicategory :=
    quasicategory_pi_of_factors (fun _ ↦ inferInstance)
  suffices h : IsColimitDiagram (c ≫ AmbientTower.towerShift Y) from by
    refine ⟨pairColimit _ ?_ ?_, h⟩
    · erw [Category.assoc, AmbientTower.towerDiagShift, lift_fst, Category.comp_id]
      exact hc
    · erw [Category.assoc, AmbientTower.towerDiagShift, lift_snd]
      exact h
  · apply (productColimit Y _).mpr
    intro n
    have h : AmbientTower.towerShift Y ≫ level Y n =
        level Y (n + 1) ≫ Y.map (homOfLE (Nat.le_succ n)).op := Pi.lift_comp_π _ _
    erw [Category.assoc, h, ← Category.assoc]
    exact hp n

/-- Colimits of a single diagram in the Joyal homotopy limit of a tower.
The levels admit colimits of shape `K`, but each transition need only
preserve the colimit of the projection of `f` at its source. -/
public theorem colimitDiagrams_towerHomotopyEqualizer
    [(AmbientTower.towerHomotopyEqualizer Y).Quasicategory]
    (f : K ⟶ AmbientTower.towerHomotopyEqualizer Y)
    (hl : ∀ (n : ℕ) (p : K ⟶ Y.obj (op n)),
      ∃ c : simplicialRightCone K ⟶ Y.obj (op n),
        simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c)
    (hp : ∀ (n : ℕ) (c : simplicialRightCone K ⟶ Y.obj (op (n + 1))),
      simplicialRightConeDiagram.app K ≫ c =
        f ≫ pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
          Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n + 1⟩ →
      IsColimitDiagram c → IsColimitDiagram (c ≫ Y.map (homOfLE (Nat.le_succ n)).op)) :
    (∃ c : simplicialRightCone K ⟶ AmbientTower.towerHomotopyEqualizer Y,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c) ∧
    (∀ c : simplicialRightCone K ⟶ AmbientTower.towerHomotopyEqualizer Y,
      simplicialRightConeDiagram.app K ≫ c = f →
        (IsColimitDiagram c ↔ ∀ n : ℕ, IsColimitDiagram
          (c ≫ pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
            Pi.π (fun m : ULift.{u} ℕ ↦ Y.obj (op m.down)) ⟨n⟩))) := by
  let P := AmbientTower.towerProduct Y
  let R := (ihom J).obj P
  let T := AmbientTower.towerHomotopyEqualizer Y
  let d := AmbientTower.towerDiagShift Y
  let e := AmbientTower.towerCoherentEval Y
  let a : T ⟶ R := pullback.snd d e
  let b : T ⟶ P := pullback.fst d e
  have hQ : ∀ m : ULift.{u} ℕ, (Y.obj (op m.down)).Quasicategory := fun _ ↦ inferInstance
  let : P.Quasicategory := quasicategory_pi_of_factors hQ
  let : R.Quasicategory := functorSimplicialSet_quasicategory J P
  let : (P ⊗ P).Quasicategory := SSet.quasicategory_of_innerFibration (snd P P)
  have hP (p : K ⟶ P) : ∃ c : simplicialRightCone K ⟶ P,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c := by
    have h (m : ULift.{u} ℕ) : ∃ v, IsInfinityColimit (p ≫ level Y m.down) v := by
      obtain ⟨c, hc, hcol⟩ := hl m.down (p ≫ level Y m.down)
      refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c, hc⟩, ?_⟩
      rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    obtain ⟨v, hv⟩ := exists_isInfinityColimit_pi p h
    exact ⟨_, (simplicialUndercategoryVertexEquiv p v).property,
      (isInfinityColimit_iff_isColimitDiagram p v).mp hv⟩
  have sq : IsJoyalHomotopyCartesian a b e d :=
    IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback d e).flip
      (AmbientTower.categoricalFibrations_towerCoherentEval Y)
  have hd (c : simplicialRightCone K ⟶ P) (hc : simplicialRightConeDiagram.app K ≫ c = f ≫ b)
      (hcol : IsColimitDiagram c) : IsColimitDiagram (c ≫ d) ∧
        IsColimitDiagram (c ≫ AmbientTower.towerShift Y) := by
    refine diagShiftColimit Y c hcol fun n ↦ hp n _ ?_ ((productColimit Y c).mp hcol _)
    erw [← Category.assoc, hc, Category.assoc]
  have he (c : simplicialRightCone K ⟶ R) (_ : simplicialRightConeDiagram.app K ≫ c = f ≫ a)
      (hcol : IsColimitDiagram c) : IsColimitDiagram (c ≫ e) := by
    have h := (isColimitDiagram_functorSimplicialSet_iff c fun _ ↦ hP _).mp hcol
    unfold e
    apply pairColimit
    · erw [Category.assoc, AmbientTower.towerCoherentEval, lift_fst]
      exact h _
    · erw [Category.assoc, AmbientTower.towerCoherentEval, lift_snd]
      exact h _
  obtain ⟨exist, detect⟩ := colimitDiagrams_homotopyPullback sq f
    (exists_colimitDiagram_functorSimplicialSet _ fun _ ↦ hP _) (hP _) he (fun c eq h ↦ (hd c eq h).1)
  refine ⟨exist, fun c hc ↦ ?_⟩
  rw [detect c hc]
  constructor
  · exact fun h n ↦ (productColimit Y _).mp h.2 n
  · intro h
    have hb := (productColimit Y (c ≫ b)).mpr h
    refine ⟨(isColimitDiagram_functorSimplicialSet_iff (c ≫ a) fun _ ↦ hP _).mpr ?_, hb⟩
    have shift := hd (c ≫ b) (by erw [← Category.assoc, hc]) hb
    have heq : (c ≫ a) ≫ e = (c ≫ b) ≫ d := by
      erw [Category.assoc, sq.w, Category.assoc]
    intro v
    rcases endpoints v with rfl | rfl
    · have w := congrArg (· ≫ fst P P) heq
      unfold d e at w
      erw [Category.assoc (c ≫ a), Category.assoc (c ≫ b), AmbientTower.towerDiagShift,
        AmbientTower.towerCoherentEval, lift_fst, lift_fst, Category.comp_id] at w
      exact w.symm ▸ hb
    · have w := congrArg (· ≫ snd P P) heq
      unfold d e at w
      erw [Category.assoc (c ≫ a), Category.assoc (c ≫ b), AmbientTower.towerDiagShift,
        AmbientTower.towerCoherentEval, lift_snd, lift_snd] at w
      exact w.symm ▸ shift.2

end

end HigherAlgebra.Limits
