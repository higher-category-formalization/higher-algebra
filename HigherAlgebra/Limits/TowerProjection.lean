module

public import HigherToposTheory.Chapter5.AmbientTowerHomotopyEqualizer
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Projection from the homotopy limit of an inverse sequence

In the proof of [HA 1.4.2.24](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=149)
one projects a tower of equivalences of left exact functor categories to
its first term. The same argument applies to the loop tower in 1.4.2.27.
We work directly with the Joyal homotopy equalizer, so the successor maps
need not be categorical fibrations.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open MorphismProperty Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

noncomputable section

private abbrev J := SSet.coherentIso.{u}

private abbrev start (X : SSet.{u}) : (ihom J).obj X ⟶ X :=
  evalAtVertex SSet.coherentIso.x₀ X

private abbrev finish (X : SSet.{u}) : (ihom J).obj X ⟶ X :=
  evalAtVertex SSet.coherentIso.x₁ X

variable {A B X Z : SSet.{u}}

/-- A point upstairs and a coherent isomorphism ending at its image. -/
private abbrev step (f : X ⟶ Z) : pullback f (finish Z) ⟶ Z :=
  pullback.snd f (finish Z) ≫ start Z

private theorem step_fibration [X.Quasicategory] [Z.Quasicategory] (f : X ⟶ Z) :
    categoricalFibrations (step f) := by
  intro A B i hi
  have hX : categoricalFibrations (terminal.from X) := by
    let := joyalModelCategory.{u}
    rw [← joyalModelCategory_classes.{u}.2.2]
    exact ((joyalModelCategory_isFibrant_iff X).2 inferInstance).mem
  have := hX i hi
  have := categoricalFibrations_coherentEval (X := Z) i hi
  refine ⟨fun {a b} sq => ?_⟩
  have sx : CommSq (a ≫ pullback.fst f (finish Z)) i (terminal.from X) (terminal.from B) :=
    ⟨terminal.hom_ext _ _⟩
  have se : CommSq (a ≫ pullback.snd f (finish Z)) i (lift (start Z) (finish Z))
      (lift b (sx.lift ≫ f)) := by
    constructor
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      exact sq.w
    · simp only [Category.assoc, lift_snd, ← pullback.condition, sx.fac_left_assoc]
  have e : sx.lift ≫ f = se.lift ≫ finish Z := by
    simpa only [Category.assoc, lift_snd] using
      (congrArg (· ≫ snd Z Z) se.fac_right).symm
  refine ⟨⟨pullback.lift sx.lift se.lift e, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, sx.fac_left]
    · rw [Category.assoc, pullback.lift_snd, se.fac_left]
  · rw [step, pullback.lift_snd_assoc]
    simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst Z Z) se.fac_right

private theorem step_trivial [X.Quasicategory] [Z.Quasicategory] {f : X ⟶ Z}
    (hf : categoricalEquivalences f) : (monomorphisms SSet.{u}).rlp (step f) := by
  rw [← categoricalFibrations_inf_categoricalEquivalences]
  refine ⟨step_fibration f, ?_⟩
  have he : (monomorphisms SSet.{u}).rlp (finish Z) :=
    AssociatedRelativeOvercategory.coherentEvaluation_rlp Z _
  have hp := categoricalEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback f (finish Z)).flip he)
  let s := pullback.lift (𝟙 X) (curry (snd J X ≫ f))
    (show 𝟙 X ≫ f = curry (snd J X ≫ f) ≫ finish Z by
      rw [finish, comp_evalAtVertex, uncurry_curry, lift_snd_assoc])
  have hs : categoricalEquivalences s := by
    apply categoricalEquivalences.of_postcomp s _ hp
    rw [show s ≫ pullback.fst f (finish Z) = 𝟙 X from pullback.lift_fst _ _ _]
    exact categoricalEquivalences.of_isIso _
  apply categoricalEquivalences.of_precomp s _ hs
  unfold s step start
  rw [pullback.lift_snd_assoc, comp_evalAtVertex, uncurry_curry, lift_snd_assoc, Category.id_comp]
  exact hf

variable (Y : ℕᵒᵖ ⥤ SSet.{u})

private abbrev tr (n : ℕ) := Y.map (homOfLE (Nat.le_succ n)).op

private abbrev coord (n : ℕ) :=
  Pi.π (fun m : ULift.{u} ℕ => Y.obj (op m.down)) ⟨n⟩

/-- Extend the prescribed points and paths together. Once the point in
degree n has been fixed, a lift against `step` gives both the next point
and its comparison with the one already chosen. -/
private theorem extend (i : A ⟶ B) (h : ∀ n, HasLiftingProperty i (step (tr Y n)))
    (x : ∀ n : ℕ, A ⟶ Y.obj (op n))
    (e : ∀ n : ℕ, A ⟶ (ihom J).obj (Y.obj (op n)))
    (h₀ : ∀ n, e n ≫ start _ = x n)
    (h₁ : ∀ n, e n ≫ finish _ = x (n + 1) ≫ tr Y n)
    (b : B ⟶ Y.obj (op 0)) (hb : i ≫ b = x 0) :
    ∃ (y : ∀ n : ℕ, B ⟶ Y.obj (op n)) (d : ∀ n : ℕ, B ⟶ (ihom J).obj (Y.obj (op n))),
      y 0 = b ∧ (∀ n, i ≫ y n = x n) ∧ (∀ n, i ≫ d n = e n) ∧
      (∀ n, d n ≫ start _ = y n) ∧ (∀ n, d n ≫ finish _ = y (n + 1) ≫ tr Y n) := by
  let P (n : ℕ) := {y : B ⟶ Y.obj (op n) // i ≫ y = x n}
  have nextPoint (n : ℕ) (p : P n) :
      ∃ (q : P (n + 1)) (d : B ⟶ (ihom J).obj (Y.obj (op n))),
        i ≫ d = e n ∧ d ≫ start _ = p.val ∧ d ≫ finish _ = q.val ≫ tr Y n := by
    have := h n
    have sq : CommSq (pullback.lift (x (n + 1)) (e n) (h₁ n).symm) i (step (tr Y n)) p.val :=
      ⟨by rw [step, pullback.lift_snd_assoc, h₀, p.property]⟩
    refine ⟨⟨sq.lift ≫ pullback.fst _ _, ?_⟩, sq.lift ≫ pullback.snd _ _, ?_, ?_, ?_⟩
    · rw [sq.fac_left_assoc, pullback.lift_fst]
    · rw [sq.fac_left_assoc, pullback.lift_snd]
    · rw [Category.assoc]
      exact sq.fac_right
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  choose nextY nextD he hs hf using nextPoint
  let p : ∀ n, P n := Nat.rec (motive := P) ⟨b, hb⟩ nextY
  exact ⟨fun n => (p n).val, fun n => nextD n (p n), rfl, fun n => (p n).property,
    fun n => he n (p n), fun n => hs n (p n), fun n => hf n (p n)⟩

private theorem path_ext {f g : A ⟶ (ihom J).obj (AmbientTower.towerProduct Y)}
    (h : ∀ n, f ≫ (ihom J).map (coord Y n) = g ≫ (ihom J).map (coord Y n)) : f = g := by
  apply uncurry_injective
  apply Pi.hom_ext
  rintro ⟨n⟩
  exact (uncurry_natural_right f (coord Y n)).symm.trans
    ((congrArg uncurry (h n)).trans (uncurry_natural_right g (coord Y n)))

private theorem paths (d : ∀ n : ℕ, B ⟶ (ihom J).obj (Y.obj (op n))) :
    ∃ g : B ⟶ (ihom J).obj (AmbientTower.towerProduct Y),
      ∀ n, g ≫ (ihom J).map (coord Y n) = d n := by
  refine ⟨curry (Pi.lift fun m : ULift.{u} ℕ => uncurry (d m.down)), fun n => ?_⟩
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, coord, Pi.lift_comp_π]

private theorem compatible (x : A ⟶ AmbientTower.towerProduct Y)
    (e : A ⟶ (ihom J).obj (AmbientTower.towerProduct Y)) :
    x ≫ AmbientTower.towerDiagShift Y = e ≫ AmbientTower.towerCoherentEval Y ↔
      (∀ n, (e ≫ (ihom J).map (coord Y n)) ≫ start _ = x ≫ coord Y n) ∧
      (∀ n, (e ≫ (ihom J).map (coord Y n)) ≫ finish _ = (x ≫ coord Y (n + 1)) ≫ tr Y n) := by
  have h (v : J _⦋0⦌) (n : ℕ) :
      (e ≫ (ihom J).map (coord Y n)) ≫ evalAtVertex v _ =
        (e ≫ evalAtVertex v _) ≫ coord Y n := by
    rw [Category.assoc, ihom_map_comp_evalAtVertex, Category.assoc]
  have hs (n : ℕ) : (x ≫ coord Y (n + 1)) ≫ tr Y n =
      (x ≫ AmbientTower.towerShift Y) ≫ coord Y n := by
    rw [Category.assoc, Category.assoc x (AmbientTower.towerShift Y),
      AmbientTower.towerShift, coord, Pi.lift_comp_π]
  simp only [start, finish, h, hs]
  constructor
  · intro w
    have w₀ := congrArg (· ≫ fst _ _) w
    have w₁ := congrArg (· ≫ snd _ _) w
    simp only [Category.assoc, AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval,
      lift_fst, lift_snd, Category.comp_id] at w₀ w₁
    exact ⟨fun n => congrArg (· ≫ coord Y n) w₀.symm, fun n => congrArg (· ≫ coord Y n) w₁.symm⟩
  · rintro ⟨w₀, w₁⟩
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval,
        lift_fst, lift_snd, Category.comp_id]
    · exact Pi.hom_ext _ _ fun m => (w₀ m.down).symm
    · exact Pi.hom_ext _ _ fun m => (w₁ m.down).symm

private abbrev points :=
  pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y)

private abbrev comparisons :=
  pullback.snd (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y)

private theorem lift_head (i : A ⟶ B) (h : ∀ n, HasLiftingProperty i (step (tr Y n))) :
    HasLiftingProperty i (points Y ≫ coord Y 0) := by
  refine ⟨fun {a b} sq => ?_⟩
  have w : (a ≫ points Y) ≫ AmbientTower.towerDiagShift Y =
      (a ≫ comparisons Y) ≫ AmbientTower.towerCoherentEval Y := by
    rw [Category.assoc, Category.assoc, points, comparisons, pullback.condition]
  obtain ⟨w₀, w₁⟩ := (compatible Y _ _).mp w
  obtain ⟨y, d, hy₀, hy, hd, hs, hf⟩ :=
    extend Y i h _ _ w₀ w₁ b (by rw [← sq.w, Category.assoc])
  let z : B ⟶ AmbientTower.towerProduct Y := Pi.lift fun m : ULift.{u} ℕ => y m.down
  have hz (n : ℕ) : z ≫ coord Y n = y n := Pi.lift_comp_π _ _
  obtain ⟨g, hg⟩ := paths Y d
  have wg := (compatible Y z g).mpr
    ⟨fun n => by rw [hg, hz, hs], fun n => by rw [hg, hz, hf]⟩
  refine ⟨⟨pullback.lift z g wg, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply Pi.hom_ext
      rintro ⟨n⟩
      change (i ≫ z) ≫ coord Y n = (a ≫ points Y) ≫ coord Y n
      rw [Category.assoc, hz, hy]
    · rw [Category.assoc, pullback.lift_snd]
      apply path_ext Y
      intro n
      rw [Category.assoc, hg, hd]
  · rw [points, pullback.lift_fst_assoc, hz, hy₀]

variable [∀ n, (Y.obj (op n)).Quasicategory]

/-- Projecting the homotopy limit to degree zero is a categorical fibration,
even if the maps in the tower are arbitrary functors. -/
public theorem categoricalFibrations_towerHead :
    categoricalFibrations
      (pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
        Pi.π (fun m : ULift.{u} ℕ => Y.obj (op m.down)) ⟨0⟩) := by
  intro A B i hi
  exact lift_head Y i fun n => step_fibration (tr Y n) i hi

/-- The Joyal homotopy equalizer of a tower of quasicategories is a quasicategory. -/
public theorem quasicategory_towerHomotopyEqualizer :
    (AmbientTower.towerHomotopyEqualizer Y).Quasicategory := by
  have : InnerFibration (points Y ≫ coord Y 0) :=
    ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).mp
      (categoricalFibrations_towerHead Y)).1
  exact SSet.quasicategory_of_innerFibration (points Y ≫ coord Y 0)

/-- For a tower of categorical equivalences, the first projection is a trivial
Kan fibration. In particular the homotopy limit is equivalent to its first term. -/
public theorem trivialKanFibrations_towerHead
    (h : ∀ n, categoricalEquivalences (Y.map (homOfLE (Nat.le_succ n)).op)) :
    trivialKanFibrations
      (pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
        Pi.π (fun m : ULift.{u} ℕ => Y.obj (op m.down)) ⟨0⟩) := by
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
  intro A B i hi
  exact lift_head Y i fun n => step_trivial (h n) i hi

end

end HigherAlgebra.Limits
