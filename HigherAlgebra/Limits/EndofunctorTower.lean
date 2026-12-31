module

public import HigherToposTheory.Chapter5.AmbientTowerHomotopyEqualizer
public import Mathlib.CategoryTheory.Functor.OfSequence
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory

/-!
# Coordinates of the homotopy limit of an endofunctor tower

For the tower with every transition equal to `f`, the homotopy equalizer
records a sequence of levels and coherent isomorphisms from level `n`
to the image of level `n + 1` under `f`. These coordinates determine a
map into the tower and can be prescribed subject to the two endpoint
conditions. In a quasicategory the first level can be forgotten by a
trivial Kan fibration. This applies in particular to the tower of loop
functors in HA 1.4.2.24.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open SSet Opposite HigherToposTheory
open scoped Simplicial

universe u
namespace HigherAlgebra.Limits.EndofunctorTower
noncomputable section

variable {C B : SSet.{u}}

private abbrev J := SSet.coherentIso.{u}
private abbrev Y (f : C ⟶ C) : ℕᵒᵖ ⥤ SSet.{u} := Functor.ofOpSequence (X := fun _ => C) (fun _ => f)

/-- The ambient homotopy equalizer for the sequence of copies of `f`. -/
public abbrev tower (f : C ⟶ C) : SSet.{u} :=
  AmbientTower.towerHomotopyEqualizer (Functor.ofOpSequence (X := fun _ => C) (fun _ => f))

private abbrev P (f : C ⟶ C) := AmbientTower.towerProduct (Y f)
private abbrev a (f : C ⟶ C) := pullback.fst (AmbientTower.towerDiagShift (Y f))
  (AmbientTower.towerCoherentEval (Y f))
private abbrev b (f : C ⟶ C) := pullback.snd (AmbientTower.towerDiagShift (Y f))
  (AmbientTower.towerCoherentEval (Y f))
private abbrev π (f : C ⟶ C) (n : ℕ) : P f ⟶ C :=
  Pi.π (fun m : ULift.{u} ℕ => (Y f).obj (op m.down)) ⟨n⟩

/-- Projection to the `n`th object in the tower. -/
public abbrev level (f : C ⟶ C) (n : ℕ) : tower f ⟶ C :=
  let F := Functor.ofOpSequence (X := fun _ => C) (fun _ => f)
  pullback.fst (AmbientTower.towerDiagShift F) (AmbientTower.towerCoherentEval F) ≫
    Pi.π (fun m : ULift.{u} ℕ => F.obj (op m.down)) ⟨n⟩

/-- The coherent isomorphism relating the two adjacent levels indexed by `n` and `n + 1`. -/
public abbrev path (f : C ⟶ C) (n : ℕ) : tower f ⟶ (ihom SSet.coherentIso.{u}).obj C :=
  let F := Functor.ofOpSequence (X := fun _ => C) (fun _ => f)
  pullback.snd (AmbientTower.towerDiagShift F) (AmbientTower.towerCoherentEval F) ≫
    (ihom SSet.coherentIso.{u}).map (Pi.π (fun m : ULift.{u} ℕ => F.obj (op m.down)) ⟨n⟩)

private abbrev ev (v : J.{u} _⦋0⦌) (X : SSet.{u}) := evalAtVertex v X

/-- The comparison at `n` starts at level `n`. -/
public theorem path_start (f : C ⟶ C) (n : ℕ) :
    path f n ≫ evalAtVertex SSet.coherentIso.x₀ C = level f n := by
  have h := congrArg (· ≫ fst (P f) (P f))
    (pullback.condition (f := AmbientTower.towerDiagShift (Y f))
      (g := AmbientTower.towerCoherentEval (Y f)))
  erw [Category.assoc, Category.assoc, AmbientTower.towerDiagShift,
    AmbientTower.towerCoherentEval, lift_fst, lift_fst, Category.comp_id] at h
  unfold path level
  erw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, ← h]
  rfl

/-- The comparison at `n` ends at the image of level `n + 1` under `f`. -/
public theorem path_end (f : C ⟶ C) (n : ℕ) :
    path f n ≫ evalAtVertex SSet.coherentIso.x₁ C = level f (n + 1) ≫ f := by
  have h := congrArg (· ≫ snd (P f) (P f))
    (pullback.condition (f := AmbientTower.towerDiagShift (Y f))
      (g := AmbientTower.towerCoherentEval (Y f)))
  erw [Category.assoc, Category.assoc, AmbientTower.towerDiagShift,
    AmbientTower.towerCoherentEval, lift_snd, lift_snd] at h
  have hπ : AmbientTower.towerShift (Y f) ≫ π f n = π f (n + 1) ≫ f := by
    have w : (Y f).map (homOfLE (Nat.le_succ n)).op = f :=
      Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => C) (fun _ => f) n
    unfold π AmbientTower.towerShift
    erw [Pi.lift_comp_π]
    exact congrArg (π f (n + 1) ≫ ·) w
  unfold path level
  erw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, ← h,
    Category.assoc, hπ, Category.assoc]
  rfl

/-- Maps into the tower agree if all their levels and comparison paths agree. -/
public theorem hom_ext {f : C ⟶ C} {x y : B ⟶ tower f}
    (h : ∀ n, x ≫ level f n = y ≫ level f n)
    (k : ∀ n, x ≫ path f n = y ≫ path f n) : x = y := by
  apply pullback.hom_ext
  · apply Pi.hom_ext
    rintro ⟨n⟩
    erw [Category.assoc, Category.assoc]
    exact h n
  · apply uncurry_injective
    apply Pi.hom_ext
    rintro ⟨n⟩
    change uncurry (x ≫ b f) ≫ π f n = uncurry (y ≫ b f) ≫ π f n
    rw [← uncurry_natural_right, ← uncurry_natural_right, Category.assoc, Category.assoc]
    exact congrArg uncurry (k n)

/-- Assemble a map into the tower from a family of levels and coherent isomorphisms
with the prescribed endpoints. -/
public theorem exists_lift (f : C ⟶ C) (x : ℕ → (B ⟶ C)) (g : ℕ → (B ⟶ (ihom SSet.coherentIso.{u}).obj C))
    (h₀ : ∀ n, g n ≫ evalAtVertex SSet.coherentIso.x₀ C = x n)
    (h₁ : ∀ n, g n ≫ evalAtVertex SSet.coherentIso.x₁ C = x (n + 1) ≫ f) :
    ∃ l : B ⟶ tower f, (∀ n, l ≫ level f n = x n) ∧ (∀ n, l ≫ path f n = g n) := by
  let v : B ⟶ P f := Pi.lift fun m : ULift.{u} ℕ => x m.down
  let w : B ⟶ (ihom J).obj (P f) := curry (Pi.lift fun m : ULift.{u} ℕ => uncurry (g m.down))
  have hv (n : ℕ) : v ≫ π f n = x n := Pi.lift_comp_π _ _
  have hw (n : ℕ) : w ≫ (ihom J).map (π f n) = g n := by
    apply uncurry_injective
    unfold w π
    erw [uncurry_natural_right, uncurry_curry, Pi.lift_comp_π]
    rfl
  have endpt (n : ℕ) (j : J _⦋0⦌) : (w ≫ ev j (P f)) ≫ π f n = g n ≫ ev j C := by
    unfold ev
    rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, hw]
  have shift (n : ℕ) : (v ≫ AmbientTower.towerShift (Y f)) ≫ π f n = x (n + 1) ≫ f := by
    have h : AmbientTower.towerShift (Y f) ≫ π f n =
        π f (n + 1) ≫ (Y f).map (homOfLE (Nat.le_succ n)).op := Pi.lift_comp_π _ _
    have e : (Y f).map (homOfLE (Nat.le_succ n)).op = f :=
      Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => C) (fun _ => f) n
    erw [Category.assoc, h, e, ← Category.assoc, hv]
  have h : v ≫ AmbientTower.towerDiagShift (Y f) = w ≫ AmbientTower.towerCoherentEval (Y f) := by
    apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, Category.assoc, AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval,
        lift_fst, lift_fst, Category.comp_id]
      exact Pi.hom_ext _ _ fun m => (hv m.down).trans ((endpt _ _).trans (h₀ _)).symm
    · erw [Category.assoc, Category.assoc, AmbientTower.towerDiagShift, AmbientTower.towerCoherentEval,
        lift_snd, lift_snd]
      exact Pi.hom_ext _ _ fun m => (shift m.down).trans ((endpt _ _).trans (h₁ _)).symm
  refine ⟨pullback.lift v w h, fun n => ?_, fun n => ?_⟩
  · erw [level, pullback.lift_fst_assoc, hv]
  · erw [path, pullback.lift_snd_assoc, hw]

/-- For a quasicategory, dropping the first level and its comparison is a trivial Kan
fibration. To lift across a monomorphism, extend the missing comparison with its
terminal endpoint fixed and take its initial endpoint as the new first level. -/
public theorem exists_shift (f : C ⟶ C) [C.Quasicategory] :
    ∃ r : tower f ⟶ tower f, trivialKanFibrations r ∧
      (∀ n, r ≫ level f n = level f (n + 1)) ∧ (∀ n, r ≫ path f n = path f (n + 1)) := by
  obtain ⟨r, hr, kr⟩ := exists_lift f (fun n => level f (n + 1)) (fun n => path f (n + 1))
    (fun n => path_start f (n + 1)) (fun n => path_end f (n + 1))
  refine ⟨r, ?_, hr, kr⟩
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
  intro A B i hi
  refine ⟨fun {p q} sq => ?_⟩
  have sp (n : ℕ) : i ≫ q ≫ level f n = p ≫ level f (n + 1) := by
    rw [← Category.assoc i, ← sq.w, Category.assoc p, hr]
  have se (n : ℕ) : i ≫ q ≫ path f n = p ≫ path f (n + 1) := by
    rw [← Category.assoc i, ← sq.w, Category.assoc p, kr]
  have hi₁ : HasLiftingProperty i (evalAtVertex SSet.coherentIso.x₁ C) :=
    AssociatedRelativeOvercategory.coherentEvaluation_rlp C _ i hi
  have s : CommSq (p ≫ path f 0) i (evalAtVertex SSet.coherentIso.x₁ C)
      ((q ≫ level f 0) ≫ f) := by
    constructor
    rw [Category.assoc p, path_end, ← Category.assoc i, sp, Category.assoc p]
  let x : ℕ → (B ⟶ C) :=
    fun k => Nat.casesOn k (s.lift ≫ evalAtVertex SSet.coherentIso.x₀ C) (fun n => q ≫ level f n)
  let e : ℕ → (B ⟶ (ihom SSet.coherentIso.{u}).obj C) :=
    fun k => Nat.casesOn k s.lift (fun n => q ≫ path f n)
  have h₀ (n : ℕ) : e n ≫ evalAtVertex SSet.coherentIso.x₀ C = x n := by
    cases n with
    | zero => rfl
    | succ n => exact (Category.assoc q _ _).trans (congrArg (q ≫ ·) (path_start f n))
  have h₁ (n : ℕ) : e n ≫ evalAtVertex SSet.coherentIso.x₁ C = x (n + 1) ≫ f := by
    cases n with
    | zero => exact s.fac_right
    | succ n =>
      change (q ≫ path f n) ≫ _ = (q ≫ level f (n + 1)) ≫ f
      rw [Category.assoc q, path_end, Category.assoc q (level f _)]
  obtain ⟨u, hu, ku⟩ := exists_lift f x e h₀ h₁
  refine ⟨⟨u, ?_, ?_⟩⟩
  · apply hom_ext
    · intro n
      rw [Category.assoc i, hu]
      cases n with
      | zero =>
        change i ≫ s.lift ≫ _ = _
        rw [s.fac_left_assoc, Category.assoc p, path_start]
      | succ n => exact sp n
    · intro n
      rw [Category.assoc i, ku]
      cases n with
      | zero => exact s.fac_left
      | succ n => exact se n
  · apply hom_ext
    · intro n
      rw [Category.assoc u, hr, hu]
    · intro n
      rw [Category.assoc u, kr, ku]

end
end HigherAlgebra.Limits.EndofunctorTower
