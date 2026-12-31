module

public import HigherAlgebra.Limits.TowerProjection
public import HigherToposTheory.Chapter5.HomotopyPullbackColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ProductLimits

/-!
# Limits in a homotopy limit of quasicategories

For [HA 1.4.2.24](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=149),
the transition maps preserve limits but need not be categorical fibrations.
Use the Joyal homotopy equalizer of the identity and the shift on the product.
Its comparison paths are coherent isomorphisms, so a limiting cone on the
product already determines the limit condition on the path coordinate.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

noncomputable section

variable {K X : SSet.{u}}

/-- Build a limiting cone in the Cartesian tensor from its two coordinates. -/
private theorem pairLimit [X.Quasicategory]
    (c : simplicialLeftCone K ⟶ X ⊗ X)
    (h₀ : IsLimitDiagram (c ≫ fst X X)) (h₁ : IsLimitDiagram (c ≫ snd X X)) :
    IsLimitDiagram c := by
  let F : ULift.{u} Bool → SSet.{u} := fun _ => X
  let f : X ⊗ X ⟶ ∏ᶜ F := Pi.lift fun b : ULift.{u} Bool =>
    if b.down then snd X X else fst X X
  let g : (∏ᶜ F) ⟶ X ⊗ X := lift (Pi.π F ⟨false⟩) (Pi.π F ⟨true⟩)
  have : IsIso f := by
    refine ⟨g, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [f, g, F]
    · apply Pi.hom_ext
      rintro ⟨_ | _⟩ <;> simp [f, g, F]
  have hQ : ∀ b, (F b).Quasicategory := fun _ => inferInstanceAs X.Quasicategory
  let : (∏ᶜ F).Quasicategory := quasicategory_pi_of_factors hQ
  let : (X ⊗ X).Quasicategory := SSet.quasicategory_of_innerFibration (snd X X)
  apply (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso f) c).mp
  apply (isLimitDiagram_pi_iff hQ _).mpr
  rintro ⟨_ | _⟩
  · unfold f
    erw [Category.assoc, Pi.lift_comp_π]
    exact h₀
  · unfold f
    erw [Category.assoc, Pi.lift_comp_π]
    exact h₁

private abbrev J := SSet.coherentIso.{u}

private theorem pathLimit [X.Quasicategory] (c : simplicialLeftCone K ⟶ (ihom J).obj X)
    (v : J _⦋0⦌) : IsLimitDiagram (c ≫ evalAtVertex v X) ↔ IsLimitDiagram c := by
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  exact isLimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms
      (AssociatedRelativeOvercategory.coherentEvaluation_rlp X v)) c

private theorem pathPair [X.Quasicategory] (c : simplicialLeftCone K ⟶ (ihom J).obj X)
    (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ lift (evalAtVertex SSet.coherentIso.x₀ X)
      (evalAtVertex SSet.coherentIso.x₁ X)) := by
  apply pairLimit
  · erw [Category.assoc, lift_fst]
    exact (pathLimit c _).mpr hc
  · erw [Category.assoc, lift_snd]
    exact (pathLimit c _).mpr hc

variable (Y : ℕᵒᵖ ⥤ SSet.{u}) [∀ n, (Y.obj (op n)).Quasicategory]

private abbrev level (n : ℕ) :=
  Pi.π (fun m : ULift.{u} ℕ => Y.obj (op m.down)) ⟨n⟩

private theorem productLimit (q : simplicialLeftCone K ⟶ AmbientTower.towerProduct Y) :
    IsLimitDiagram q ↔ ∀ n, IsLimitDiagram (q ≫ level Y n) := by
  have h : ∀ i : ULift.{u} ℕ, (Y.obj (op i.down)).Quasicategory := fun _ => inferInstance
  exact (isLimitDiagram_pi_iff h q).trans
    ⟨fun h n => h ⟨n⟩, fun h m => h m.down⟩

private theorem diagShiftLimit
    (hp : ∀ (n : ℕ) (c : simplicialLeftCone K ⟶ Y.obj (op (n + 1))),
      IsLimitDiagram c → IsLimitDiagram (c ≫ Y.map (homOfLE (Nat.le_succ n)).op))
    (c : simplicialLeftCone K ⟶ AmbientTower.towerProduct Y) (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ AmbientTower.towerDiagShift Y) := by
  let : (AmbientTower.towerProduct Y).Quasicategory :=
    quasicategory_pi_of_factors (fun _ => inferInstance)
  apply pairLimit
  · erw [Category.assoc, AmbientTower.towerDiagShift, lift_fst, Category.comp_id]
    exact hc
  · erw [Category.assoc, AmbientTower.towerDiagShift, lift_snd]
    apply (productLimit Y _).mpr
    intro n
    have h : AmbientTower.towerShift Y ≫ level Y n =
        level Y (n + 1) ≫ Y.map (homOfLE (Nat.le_succ n)).op := Pi.lift_comp_π _ _
    erw [Category.assoc, h, ← Category.assoc]
    exact hp n _ ((productLimit Y c).mp hc (n + 1))

/-- If the terms of a tower admit limits of shape `K` and each transition
preserves them, the homotopy limit has these limits and detects them at all
levels. The transitions need not be categorical fibrations. -/
public theorem limitDiagrams_towerHomotopyEqualizer
    (hl : ∀ (n : ℕ) (p : K ⟶ Y.obj (op n)),
      ∃ c : simplicialLeftCone K ⟶ Y.obj (op n),
        simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c)
    (hp : ∀ (n : ℕ) (c : simplicialLeftCone K ⟶ Y.obj (op (n + 1))),
      IsLimitDiagram c → IsLimitDiagram (c ≫ Y.map (homOfLE (Nat.le_succ n)).op)) :
    (∀ p : K ⟶ AmbientTower.towerHomotopyEqualizer Y,
      ∃ c : simplicialLeftCone K ⟶ AmbientTower.towerHomotopyEqualizer Y,
        simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c) ∧
    (∀ c : simplicialLeftCone K ⟶ AmbientTower.towerHomotopyEqualizer Y,
      IsLimitDiagram c ↔ ∀ n : ℕ, IsLimitDiagram
        (c ≫ pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
          Pi.π (fun m : ULift.{u} ℕ => Y.obj (op m.down)) ⟨n⟩)) := by
  let P := AmbientTower.towerProduct Y
  let R := (ihom J).obj P
  let T := AmbientTower.towerHomotopyEqualizer Y
  let d := AmbientTower.towerDiagShift Y
  let e := AmbientTower.towerCoherentEval Y
  let a : T ⟶ R := pullback.snd d e
  let b : T ⟶ P := pullback.fst d e
  have hQ : ∀ m : ULift.{u} ℕ, (Y.obj (op m.down)).Quasicategory := fun _ => inferInstance
  let : P.Quasicategory := quasicategory_pi_of_factors hQ
  let : R.Quasicategory := functorSimplicialSet_quasicategory J P
  let : (P ⊗ P).Quasicategory := SSet.quasicategory_of_innerFibration (snd P P)
  let : T.Quasicategory := quasicategory_towerHomotopyEqualizer Y
  have hP (p : K ⟶ P) : ∃ c : simplicialLeftCone K ⟶ P,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c :=
    exists_isLimitDiagram_pi hQ p fun m => hl m.down _
  have hR (p : K ⟶ R) : ∃ c : simplicialLeftCone K ⟶ R,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c := by
    obtain ⟨c, hc, hlim, _⟩ := exists_pointwiseLimitDiagram p fun _ => hP _
    exact ⟨c, hc, hlim⟩
  have sq : IsJoyalHomotopyCartesian a b e d :=
    IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback d e).flip
      (AmbientTower.categoricalFibrations_towerCoherentEval Y)
  obtain ⟨detect, exist⟩ := sq.limits K hR hP (fun c hc => pathPair c hc)
    (diagShiftLimit Y hp)
  refine ⟨exist, fun c => ?_⟩
  have base : a ≫ evalAtVertex SSet.coherentIso.x₀ P = b := by
    have h := congrArg (· ≫ fst P P) (show a ≫ e = b ≫ d from sq.w)
    unfold d e at h
    erw [Category.assoc, Category.assoc, AmbientTower.towerDiagShift,
      AmbientTower.towerCoherentEval, lift_fst, lift_fst, Category.comp_id] at h
    exact h
  have h : IsLimitDiagram (c ≫ a) ↔ IsLimitDiagram (c ≫ b) := by
    erw [← pathLimit (c ≫ a) SSet.coherentIso.x₀]
    erw [Category.assoc, base]
  erw [detect, h, and_self, productLimit Y]
  exact forall_congr' fun n => by erw [Category.assoc]

end

end HigherAlgebra.Limits
