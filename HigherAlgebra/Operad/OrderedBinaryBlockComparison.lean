module

public import HigherAlgebra.Operad.StrictConcatenation

/-!
# Ordered binary concatenation

Compare the strict two-input construction with the binary operation of
HA 3.1.1.2. The first block precedes the second, including when either has
arity zero. The comparison identifies the whole projection cylinders, so
reindexing preserves the specified coCartesian legs.
-/

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCocartesianEdge)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad.OrderedBinary

-- At arity two, ordered sigma blocks agree with the left and right sum inclusions.
private theorem finSigmaFinEquiv_left {a : Fin 2 → ℕ} (k : Fin (a 0)) :
    Fin.cast (Fin.sum_univ_two a) (finSigmaFinEquiv ⟨0, k⟩) =
      finSumFinEquiv (Sum.inl k) := by
  apply Fin.ext
  rw [Fin.val_cast, finSigmaFinEquiv_apply, finSumFinEquiv_apply_left]
  simp

private theorem finSigmaFinEquiv_right {a : Fin 2 → ℕ} (k : Fin (a 1)) :
    Fin.cast (Fin.sum_univ_two a) (finSigmaFinEquiv ⟨1, k⟩) =
      finSumFinEquiv (Sum.inr k) := by
  apply Fin.ext
  rw [Fin.val_cast, finSigmaFinEquiv_apply, finSumFinEquiv_apply_right]
  simp

-- The casts on finite pointed sets agree with the ordered binary maps of HA 3.1.1.2.
/-- The left input occupies the initial segment and the right input the remaining segment. -/
public abbrev binConcatObj (M N : FinitePointed.{u}) : FinitePointed.{u} :=
  FinitePointed.obj (M.arity + N.arity)

/-- Apply each pointed map within its own summand, identifying the basepoints. -/
@[expose] public def binConcatMap {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') :
      binConcatObj M N ⟶ binConcatObj M' N' :=
  ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a =>
          match f.toFun (some ⟨a⟩) with
          | none => none
          | some ⟨a'⟩ => some ⟨finSumFinEquiv (Sum.inl a')⟩
        | Sum.inr b =>
          match g.toFun (some ⟨b⟩) with
          | none => none
          | some ⟨b'⟩ => some ⟨finSumFinEquiv (Sum.inr b')⟩, rfl⟩

/-- Collapse the right block to the basepoint. -/
@[expose] public def binProj1 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ M :=
  ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl a => some ⟨a⟩
        | Sum.inr _ => none, rfl⟩

/-- Collapse the left block to the basepoint. -/
@[expose] public def binProj2 (M N : FinitePointed.{u}) : binConcatObj M N ⟶ N :=
  ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        match finSumFinEquiv.symm k with
        | Sum.inl _ => none
        | Sum.inr b => some ⟨b⟩, rfl⟩

private theorem eqToHom_finObj_some {a b : ℕ} (e : a = b) (k : Fin a) :
    (eqToHom (congrArg FinitePointed.obj.{u} e)).toFun (some (ULift.up k)) =
      some (ULift.up (Fin.cast e k)) := by
  subst b
  rfl

/-- Transport along the arity equality for the two ordered blocks. -/
public abbrev twoBlockCast (M : Fin 2 → FinitePointed.{u}) :
    StrictConcatenation.finConcatObj M ⟶ binConcatObj (M 0) (M 1) :=
  eqToHom (congrArg FinitePointed.obj.{u} (Fin.sum_univ_two (fun i ↦ (M i).arity)))

public theorem twoBlockCast_left (M : Fin 2 → FinitePointed.{u}) (k : Fin (M 0).arity) :
    (twoBlockCast M).toFun (some (ULift.up (finSigmaFinEquiv ⟨0, k⟩))) =
      some (ULift.up (finSumFinEquiv (Sum.inl k))) := by
  exact (eqToHom_finObj_some (Fin.sum_univ_two (fun i ↦ (M i).arity))
    (finSigmaFinEquiv ⟨0, k⟩)).trans
    (congrArg (fun v ↦ some (ULift.up v)) (finSigmaFinEquiv_left (a := fun i ↦ (M i).arity) k))

public theorem twoBlockCast_right (M : Fin 2 → FinitePointed.{u}) (k : Fin (M 1).arity) :
    (twoBlockCast M).toFun (some (ULift.up (finSigmaFinEquiv ⟨1, k⟩))) =
      some (ULift.up (finSumFinEquiv (Sum.inr k))) := by
  exact (eqToHom_finObj_some (Fin.sum_univ_two (fun i ↦ (M i).arity))
    (finSigmaFinEquiv ⟨1, k⟩)).trans
    (congrArg (fun v ↦ some (ULift.up v)) (finSigmaFinEquiv_right (a := fun i ↦ (M i).arity) k))

/-- The arity cast intertwines the indexed and binary actions on pointed maps. -/
public theorem twoBlockMap {M N : Fin 2 → FinitePointed.{u}} (f : ∀ i, M i ⟶ N i) :
    StrictConcatenation.finConcatMap f ≫ twoBlockCast N =
      twoBlockCast M ≫ binConcatMap (f 0) (f 1) := by
  apply Pointed.Hom.ext
  funext x
  rcases x with _ | k
  · rw [Pointed.Hom.map_point, Pointed.Hom.map_point]
  · rcases k with ⟨k⟩
    let ij : Σ i : Fin 2, Fin (M i).arity := finSigmaFinEquiv.symm k
    have hk : finSigmaFinEquiv ij = k := Equiv.apply_symm_apply _ _
    rw [← hk]
    rcases ij with ⟨i, k⟩
    fin_cases i
    · change (twoBlockCast N).toFun ((StrictConcatenation.finConcatMap f).toFun
          (some ⟨finSigmaFinEquiv ⟨0, k⟩⟩)) = (binConcatMap (f 0) (f 1)).toFun
          ((twoBlockCast M).toFun (some ⟨finSigmaFinEquiv ⟨0, k⟩⟩))
      rw [twoBlockCast_left]
      unfold StrictConcatenation.finConcatMap binConcatMap
      dsimp only
      have hsrc := (finSigmaFinEquiv (n := fun i ↦ (M i).arity)).symm_apply_apply ⟨0, k⟩
      have hord := (finSumFinEquiv (m := (M 0).arity) (n := (M 1).arity)).symm_apply_apply
        (Sum.inl k)
      erw [hsrc, hord]
      dsimp only
      cases h : (f 0).toFun (some ⟨k⟩) with
      | none => exact (twoBlockCast N).map_point
      | some v => rcases v with ⟨v⟩; exact twoBlockCast_left N v
    · change (twoBlockCast N).toFun ((StrictConcatenation.finConcatMap f).toFun
          (some ⟨finSigmaFinEquiv ⟨1, k⟩⟩)) = (binConcatMap (f 0) (f 1)).toFun
          ((twoBlockCast M).toFun (some ⟨finSigmaFinEquiv ⟨1, k⟩⟩))
      rw [twoBlockCast_right]
      unfold StrictConcatenation.finConcatMap binConcatMap
      dsimp only
      have hsrc := (finSigmaFinEquiv (n := fun i ↦ (M i).arity)).symm_apply_apply ⟨1, k⟩
      have hord := (finSumFinEquiv (m := (M 0).arity) (n := (M 1).arity)).symm_apply_apply
        (Sum.inr k)
      erw [hsrc, hord]
      dsimp only
      cases h : (f 1).toFun (some ⟨k⟩) with
      | none => exact (twoBlockCast N).map_point
      | some v => rcases v with ⟨v⟩; exact twoBlockCast_right N v

public theorem twoBlockProj_left (M : Fin 2 → FinitePointed.{u}) :
    StrictConcatenation.orderedBlockProjection M 0 = twoBlockCast M ≫ binProj1 (M 0) (M 1) := by
  apply Pointed.Hom.ext
  funext x
  rcases x with _ | k
  · rw [Pointed.Hom.map_point, Pointed.Hom.map_point]
  · rcases k with ⟨k⟩
    let ij : Σ i : Fin 2, Fin (M i).arity := finSigmaFinEquiv.symm k
    have hk : finSigmaFinEquiv ij = k := Equiv.apply_symm_apply _ _
    rw [← hk]
    rcases ij with ⟨i, k⟩
    fin_cases i
    · change (StrictConcatenation.orderedBlockProjection M 0).toFun
          (some ⟨finSigmaFinEquiv ⟨0, k⟩⟩) =
        (binProj1 (M 0) (M 1)).toFun ((twoBlockCast M).toFun (some ⟨finSigmaFinEquiv ⟨0, k⟩⟩))
      rw [twoBlockCast_left]
      unfold StrictConcatenation.orderedBlockProjection binProj1
      dsimp only
      erw [(finSigmaFinEquiv (n := fun i ↦ (M i).arity)).symm_apply_apply ⟨0, k⟩,
        (finSumFinEquiv (m := (M 0).arity) (n := (M 1).arity)).symm_apply_apply (Sum.inl k)]
      rfl
    · change (StrictConcatenation.orderedBlockProjection M 0).toFun
          (some ⟨finSigmaFinEquiv ⟨1, k⟩⟩) =
        (binProj1 (M 0) (M 1)).toFun ((twoBlockCast M).toFun (some ⟨finSigmaFinEquiv ⟨1, k⟩⟩))
      rw [twoBlockCast_right]
      unfold StrictConcatenation.orderedBlockProjection binProj1
      dsimp only
      erw [(finSigmaFinEquiv (n := fun i ↦ (M i).arity)).symm_apply_apply ⟨1, k⟩,
        (finSumFinEquiv (m := (M 0).arity) (n := (M 1).arity)).symm_apply_apply (Sum.inr k)]
      rfl

public theorem twoBlockProj_right (M : Fin 2 → FinitePointed.{u}) :
    StrictConcatenation.orderedBlockProjection M 1 = twoBlockCast M ≫ binProj2 (M 0) (M 1) := by
  apply Pointed.Hom.ext
  funext x
  rcases x with _ | k
  · rw [Pointed.Hom.map_point, Pointed.Hom.map_point]
  · rcases k with ⟨k⟩
    let ij : Σ i : Fin 2, Fin (M i).arity := finSigmaFinEquiv.symm k
    have hk : finSigmaFinEquiv ij = k := Equiv.apply_symm_apply _ _
    rw [← hk]
    rcases ij with ⟨i, k⟩
    fin_cases i
    · change (StrictConcatenation.orderedBlockProjection M 1).toFun
          (some ⟨finSigmaFinEquiv ⟨0, k⟩⟩) =
        (binProj2 (M 0) (M 1)).toFun ((twoBlockCast M).toFun (some ⟨finSigmaFinEquiv ⟨0, k⟩⟩))
      rw [twoBlockCast_left]
      unfold StrictConcatenation.orderedBlockProjection binProj2
      dsimp only
      erw [(finSigmaFinEquiv (n := fun i ↦ (M i).arity)).symm_apply_apply ⟨0, k⟩,
        (finSumFinEquiv (m := (M 0).arity) (n := (M 1).arity)).symm_apply_apply (Sum.inl k)]
      rfl
    · change (StrictConcatenation.orderedBlockProjection M 1).toFun
          (some ⟨finSigmaFinEquiv ⟨1, k⟩⟩) =
        (binProj2 (M 0) (M 1)).toFun ((twoBlockCast M).toFun (some ⟨finSigmaFinEquiv ⟨1, k⟩⟩))
      rw [twoBlockCast_right]
      unfold StrictConcatenation.orderedBlockProjection binProj2
      dsimp only
      erw [(finSigmaFinEquiv (n := fun i ↦ (M i).arity)).symm_apply_apply ⟨1, k⟩,
        (finSumFinEquiv (m := (M 0).arity) (n := (M 1).arity)).symm_apply_apply (Sum.inr k)]
      rfl

/-- List the two inputs in order, with the left input in slot zero. -/
@[expose] public noncomputable def pairToFinTwo (X : SSet.{u}) :
    X ⊗ X ⟶ ∏ᶜ fun _ : Fin 2 ↦ X :=
  Pi.lift (fun i ↦ if i = 0 then fst _ _ else snd _ _)

public theorem pairToFinTwo_zero (X : SSet.{u}) :
    pairToFinTwo X ≫ Pi.π (fun _ : Fin 2 ↦ X) 0 = fst X X := by
  simp [pairToFinTwo]

public theorem pairToFinTwo_one (X : SSet.{u}) :
    pairToFinTwo X ≫ Pi.π (fun _ : Fin 2 ↦ X) 1 = snd X X := by
  simp [pairToFinTwo]

/-- Fixing the right slot before the comparison gives the original
left-varying family of input maps. -/
public theorem lift_const_pairToFinTwo (A : SSet.{u}) (c : A _⦋0⦌) :
    lift (𝟙 A) (SSet.const c) ≫ pairToFinTwo A =
      Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 A else SSet.const c) := by
  apply Pi.hom_ext
  intro i
  fin_cases i
  · change (lift (𝟙 A) (SSet.const c) ≫ pairToFinTwo A) ≫ Pi.π (fun _ : Fin 2 ↦ A) 0 = _
    rw [Category.assoc, pairToFinTwo_zero, CartesianMonoidalCategory.lift_fst]
    simp
  · change (lift (𝟙 A) (SSet.const c) ≫ pairToFinTwo A) ≫ Pi.π (fun _ : Fin 2 ↦ A) 1 = _
    rw [Category.assoc, pairToFinTwo_one, CartesianMonoidalCategory.lift_snd]
    simp

/-- The diagram used in the weak colimit test fixes the right input and varies
the left input along the given diagram. -/
public theorem fixedRight {K A : SSet.{u}} (d : K ⟶ A) (c : A _⦋0⦌)
    (F : (∏ᶜ fun _ : Fin 2 ↦ A) ⟶ A) :
    d ≫ lift (𝟙 A) (SSet.const c) ≫ pairToFinTwo A ≫ F =
      Pi.lift (fun i : Fin 2 ↦ if i = 0 then d else SSet.const c) ≫ F := by
  rw [← Category.assoc _ (pairToFinTwo A), lift_const_pairToFinTwo, ← Category.assoc]
  congr 1
  apply Pi.hom_ext
  intro i
  fin_cases i <;> simp

public theorem pairToFinTwo_naturality {A B : SSet.{u}} (a : A ⟶ B) :
    pairToFinTwo A ≫ Limits.Pi.map (fun _ : Fin 2 ↦ a) = (a ⊗ₘ a) ≫ pairToFinTwo B := by
  apply Pi.hom_ext
  intro i
  fin_cases i
  · change (pairToFinTwo A ≫ Limits.Pi.map (fun _ : Fin 2 ↦ a)) ≫ Pi.π (fun _ : Fin 2 ↦ B) 0 =
        ((a ⊗ₘ a) ≫ pairToFinTwo B) ≫ Pi.π (fun _ : Fin 2 ↦ B) 0
    simp only [Category.assoc, Pi.map_π]
    rw [← Category.assoc (pairToFinTwo A), pairToFinTwo_zero A, pairToFinTwo_zero B]
    rfl
  · change (pairToFinTwo A ≫ Limits.Pi.map (fun _ : Fin 2 ↦ a)) ≫ Pi.π (fun _ : Fin 2 ↦ B) 1 =
        ((a ⊗ₘ a) ≫ pairToFinTwo B) ≫ Pi.π (fun _ : Fin 2 ↦ B) 1
    simp only [Category.assoc, Pi.map_π]
    rw [← Category.assoc (pairToFinTwo A), pairToFinTwo_one A, pairToFinTwo_one B]
    rfl

/-- Recover the pair by evaluating at zero and one, respectively. -/
@[expose] public noncomputable def finTwoToPair (X : SSet.{u}) :
    (∏ᶜ fun _ : Fin 2 ↦ X) ⟶ X ⊗ X :=
  lift (Pi.π (fun _ : Fin 2 ↦ X) 0) (Pi.π (fun _ : Fin 2 ↦ X) 1)

public theorem finTwoToPair_pairToFinTwo (X : SSet.{u}) :
    finTwoToPair X ≫ pairToFinTwo X = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  fin_cases i
  · change (finTwoToPair X ≫ pairToFinTwo X) ≫ Pi.π (fun _ : Fin 2 ↦ X) 0 = _
    rw [Category.assoc, pairToFinTwo_zero]
    simp [finTwoToPair]
  · change (finTwoToPair X ≫ pairToFinTwo X) ≫ Pi.π (fun _ : Fin 2 ↦ X) 1 = _
    rw [Category.assoc, pairToFinTwo_one]
    simp [finTwoToPair]

public theorem pairToFinTwo_finTwoToPair (X : SSet.{u}) :
    pairToFinTwo X ≫ finTwoToPair X = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [finTwoToPair, pairToFinTwo_zero, pairToFinTwo_one]

public theorem finTwoToPair_naturality {A B : SSet.{u}} (a : A ⟶ B) :
    finTwoToPair A ≫ (a ⊗ₘ a) = Limits.Pi.map (fun _ : Fin 2 ↦ a) ≫ finTwoToPair B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [finTwoToPair]
  · simp [finTwoToPair]

/-- The categorical cylinder from the ordered sum to the chosen summand. -/
@[expose] public def binConcatHomotopy (which : Fin 2) :
    ((FinitePointed.{u} × FinitePointed.{u}) × ULift.{u} (Fin 2)) ⥤ FinitePointed.{u} :=
  { obj p :=
      match p.2.down, which with
      | 0, _ => binConcatObj p.1.1 p.1.2
      | 1, 0 => p.1.1
      | 1, 1 => p.1.2
    map {p q} f :=
      match p, q, f, which with
      | ⟨⟨_, _⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ => binConcatMap f.1.1 f.1.2
      | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => binProj1 M N ≫ f.1.1
      | ⟨⟨M, N⟩, ⟨0⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => binProj2 M N ≫ f.1.2
      | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 0 => f.1.1
      | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨1⟩⟩, f, 1 => f.1.2
      | ⟨⟨_, _⟩, ⟨1⟩⟩, ⟨⟨_, _⟩, ⟨0⟩⟩, f, _ =>
          absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
    map_id p := by
      rcases p with ⟨⟨M, N⟩, ⟨i⟩⟩
      fin_cases i <;> fin_cases which <;> dsimp only
      case _ | _ =>
        apply Pointed.Hom.ext; funext x; cases x with
        | none => rfl
        | some k =>
          rcases k with ⟨k⟩
          dsimp only [binConcatMap]
          cases h : finSumFinEquiv.symm k with
          | inl a =>
            change some (ULift.up (finSumFinEquiv (Sum.inl a))) = some (ULift.up k)
            rw [← h, Equiv.apply_symm_apply]
          | inr b =>
            change some (ULift.up (finSumFinEquiv (Sum.inr b))) = some (ULift.up k)
            rw [← h, Equiv.apply_symm_apply]
      · rfl
      · rfl
    map_comp {p q r} f g := by
      rcases p with ⟨⟨M₁, N₁⟩, ⟨i⟩⟩
      rcases q with ⟨⟨M₂, N₂⟩, ⟨j⟩⟩
      rcases r with ⟨⟨M₃, N₃⟩, ⟨k⟩⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases which <;> dsimp only at f g ⊢
      all_goals try exact absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
      all_goals try exact absurd (show (1 : ℕ) ≤ 0 from g.2.down.down) (by decide)
      all_goals try rfl
      case _ | _ =>
        apply Pointed.Hom.ext; funext x; cases x with
        | none => rfl
        | some t =>
          rcases t with ⟨t⟩
          change (binConcatMap (f.1.1 ≫ g.1.1) (f.1.2 ≫ g.1.2)).toFun (some ⟨t⟩) =
            (binConcatMap g.1.1 g.1.2).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩))
          dsimp only [binConcatMap]
          cases h : finSumFinEquiv.symm t with
          | inl a =>
            dsimp only
            have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨a⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨a⟩)) := rfl
            rw [hfg]
            cases hf : f.1.1.toFun (some ⟨a⟩) with
            | none => dsimp only; rw [g.1.1.map_point]
            | some a' =>
              rcases a' with ⟨a'⟩
              dsimp only
              rw [Equiv.symm_apply_apply]
          | inr b =>
            dsimp only
            have hfg : (f.1.2 ≫ g.1.2).toFun (some ⟨b⟩) = g.1.2.toFun (f.1.2.toFun (some ⟨b⟩)) := rfl
            rw [hfg]
            cases hf : f.1.2.toFun (some ⟨b⟩) with
            | none => dsimp only; rw [g.1.2.map_point]
            | some b' =>
              rcases b' with ⟨b'⟩
              dsimp only
              rw [Equiv.symm_apply_apply]
      · apply Pointed.Hom.ext; funext x; cases x with
        | none =>
          exact ((binProj1 M₁ N₁ ≫ (f ≫ g).1.1).map_point).trans
            ((binConcatMap f.1.1 f.1.2 ≫ binProj1 M₂ N₂ ≫ g.1.1).map_point).symm
        | some t =>
          rcases t with ⟨t⟩
          change g.1.1.toFun (f.1.1.toFun ((binProj1 M₁ N₁).toFun (some ⟨t⟩))) =
            g.1.1.toFun ((binProj1 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
          dsimp only [binConcatMap, binProj1]
          cases h : finSumFinEquiv.symm t with
          | inl a =>
            dsimp only
            cases hf : f.1.1.toFun (some ⟨a⟩) with
            | none => rfl
            | some a' =>
              rcases a' with ⟨a'⟩
              dsimp only
              rw [Equiv.symm_apply_apply]
          | inr b =>
            dsimp only
            rw [f.1.1.map_point]
            cases hf : f.1.2.toFun (some ⟨b⟩) with
            | none => rfl
            | some b' =>
              rcases b' with ⟨b'⟩
              dsimp only
              rw [Equiv.symm_apply_apply]
      · apply Pointed.Hom.ext; funext x; cases x with
        | none =>
          exact ((binProj2 M₁ N₁ ≫ (f ≫ g).1.2).map_point).trans
            ((binConcatMap f.1.1 f.1.2 ≫ binProj2 M₂ N₂ ≫ g.1.2).map_point).symm
        | some t =>
          rcases t with ⟨t⟩
          change g.1.2.toFun (f.1.2.toFun ((binProj2 M₁ N₁).toFun (some ⟨t⟩))) =
            g.1.2.toFun ((binProj2 M₂ N₂).toFun ((binConcatMap f.1.1 f.1.2).toFun (some ⟨t⟩)))
          dsimp only [binConcatMap, binProj2]
          cases h : finSumFinEquiv.symm t with
          | inl a =>
            dsimp only
            rw [f.1.2.map_point]
            cases hf : f.1.1.toFun (some ⟨a⟩) with
            | none => rfl
            | some a' =>
              rcases a' with ⟨a'⟩
              dsimp only
              rw [Equiv.symm_apply_apply]
          | inr b =>
            dsimp only
            cases hf : f.1.2.toFun (some ⟨b⟩) with
            | none => rfl
            | some b' =>
              rcases b' with ⟨b'⟩
              dsimp only
              rw [Equiv.symm_apply_apply] }

/-- The simplicial cylinder projecting onto the specified input block. -/
@[expose] public def binProjNerve (which : Fin 2) :
    (FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
  { app n := TypeCat.ofHom fun x ↦
      let a : ComposableArrows FinitePointed.{u} n.unop.len := x.1.1
      let b : ComposableArrows FinitePointed.{u} n.unop.len := x.1.2
      let c : Fin (n.unop.len + 1) ⥤ ULift.{u} (Fin 2) :=
        Monotone.functor (f := fun i ↦ ULift.up ((stdSimplex.asOrderHom x.2) i))
          (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
      ((a.prod' b).prod' c) ⋙ binConcatHomotopy which
    naturality {n m} g := by
      ext x; rfl }

/-- Binary concatenation is the initial endpoint of the first projection cylinder. -/
@[expose] public noncomputable def binConcatNerve :
    FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
  ι₀ ≫ binProjNerve 0

private def orderedEval : ((Fin 2 → FinitePointed.{u}) × ULift.{u} (Fin 2)) ⥤
    ((FinitePointed.{u} × FinitePointed.{u}) × ULift.{u} (Fin 2)) where
  obj x := ⟨⟨x.1 0, x.1 1⟩, x.2⟩
  map f := ⟨⟨f.1 0, f.1 1⟩, f.2⟩

private theorem orderedEval_obj_eq (i : Fin 2)
    (x : (Fin 2 → FinitePointed.{u}) × ULift.{u} (Fin 2)) :
    (StrictConcatenation.finConcatHomotopy 2 i).obj x = (orderedEval ⋙ binConcatHomotopy i).obj x := by
  rcases x with ⟨M, ⟨j⟩⟩
  fin_cases j
  · exact congrArg FinitePointed.obj.{u} (Fin.sum_univ_two (fun k ↦ (M k).arity))
  · fin_cases i <;> rfl

private theorem orderedEval_cylinder (i : Fin 2) :
    StrictConcatenation.finConcatHomotopy.{u} 2 i = orderedEval.{u} ⋙ binConcatHomotopy i := by
  refine CategoryTheory.Functor.ext (orderedEval_obj_eq i) ?_
  intro x y f
  rcases x with ⟨M, ⟨j⟩⟩
  rcases y with ⟨N, ⟨k⟩⟩
  fin_cases j <;> fin_cases k
  · fin_cases i <;>
      change StrictConcatenation.finConcatMap f.1 = twoBlockCast M ≫
        binConcatMap (f.1 0) (f.1 1) ≫
          eqToHom (congrArg FinitePointed.obj.{u} (Fin.sum_univ_two (fun j ↦ (N j).arity))).symm <;>
      rw [← Category.assoc, ← twoBlockMap, Category.assoc] <;>
      simp [twoBlockCast]
  · fin_cases i
    · change StrictConcatenation.orderedBlockProjection M 0 ≫ f.1 0 = twoBlockCast M ≫
          (binProj1 (M 0) (M 1) ≫ f.1 0) ≫ eqToHom (rfl : N 0 = N 0)
      rw [eqToHom_refl, Category.comp_id, twoBlockProj_left, Category.assoc]
    · change StrictConcatenation.orderedBlockProjection M 1 ≫ f.1 1 = twoBlockCast M ≫
          (binProj2 (M 0) (M 1) ≫ f.1 1) ≫ eqToHom (rfl : N 1 = N 1)
      rw [eqToHom_refl, Category.comp_id, twoBlockProj_right, Category.assoc]
  · exact (show False from Nat.not_succ_le_zero 0 f.2.down.down).elim
  · fin_cases i
    · change f.1 0 = eqToHom (rfl : M 0 = M 0) ≫ f.1 0 ≫ eqToHom (rfl : N 0 = N 0)
      simp
    · change f.1 1 = eqToHom (rfl : M 1 = M 1) ≫ f.1 1 ≫ eqToHom (rfl : N 1 = N 1)
      simp

/-- The indexed and binary projections agree on the entire cylinder. -/
public theorem orderedProjNerve (i : Fin 2) :
    (pairToFinTwo FinitePointed.nerve.{u} ▷ Δ[1]) ≫ StrictConcatenation.finProjNerve 2 i =
      binProjNerve i := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  let B := FinitePointed.nerve.{u}
  let c : Fin (n.unop.len + 1) ⥤ ULift.{u} (Fin 2) :=
    Monotone.functor (f := fun j ↦ ULift.up ((stdSimplex.asOrderHom x.2) j))
      (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
  let y (j : Fin 2) := ((pairToFinTwo B) ≫ Pi.π (fun _ : Fin 2 ↦ B) j).app n x.1
  have hy₀ : y 0 = x.1.1 := by
    dsimp only [y]
    rw [pairToFinTwo_zero]
    rfl
  have hy₁ : y 1 = x.1.2 := by
    dsimp only [y]
    rw [pairToFinTwo_one]
    rfl
  change (Functor.pi' y).prod' c ⋙ StrictConcatenation.finConcatHomotopy 2 i =
    (x.1.1.prod' x.1.2).prod' c ⋙ binConcatHomotopy i
  rw [orderedEval_cylinder, ← CategoryTheory.Functor.assoc]
  congr 1
  have hf : (Functor.pi' y).prod' c ⋙ orderedEval = ((y 0).prod' (y 1)).prod' c := rfl
  rw [hf, hy₀, hy₁]

/-- Reindexing the strict concatenation gives the binary base map on the nose. -/
public theorem orderedConcatNerve :
    pairToFinTwo FinitePointed.nerve.{u} ≫ StrictConcatenation.finConcatNerve 2 = binConcatNerve := by
  rw [binConcatNerve, ← orderedProjNerve 0]
  change pairToFinTwo FinitePointed.nerve.{u} ≫ StrictConcatenation.finConcatNerve 2 =
    (pairToFinTwo FinitePointed.nerve.{u} ≫ ι₀) ≫ StrictConcatenation.finProjNerve 2 0
  rw [Category.assoc]
  congr 1

/-- Reindex a strict two-input concatenation along the ordered pair comparison. -/
public theorem strictlyOrdered {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (F : (∏ᶜ fun _ : Fin 2 ↦ (StrictConcatenation.actSub p : SSet.{u})) ⟶
      (StrictConcatenation.actSub p : SSet.{u}))
    (hF : StrictConcatenation.IsConcat 2 p F) :
    let A := (StrictConcatenation.actSub p : SSet.{u})
    let j := (StrictConcatenation.actSub p).ι
    let pAct := j ≫ p
    let F' := pairToFinTwo A ≫ F
    F' ≫ pAct = (pAct ⊗ₘ pAct) ≫ binConcatNerve ∧
    ∀ i : Fin 2, ∃ H : (A ⊗ A) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = F' ≫ j ∧
      ι₁ ≫ H = (if i = 0 then fst A A else snd A A) ≫ j ∧
      H ≫ p = ((pAct ⊗ₘ pAct) ⊗ₘ 𝟙 _) ≫ binProjNerve i ∧
      ∀ x, HigherToposTheory.IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H) := by
  intro A j pAct F'
  refine ⟨?_, fun i ↦ ?_⟩
  · change (pairToFinTwo A ≫ F) ≫ pAct = _
    rw [Category.assoc, hF.1, ← Category.assoc, pairToFinTwo_naturality, Category.assoc, orderedConcatNerve]
  · obtain ⟨H, h₀, h₁, hp, hco⟩ := hF.2 i
    refine ⟨(pairToFinTwo A ▷ Δ[1]) ≫ H, ?_, ?_, ?_, fun x ↦ ?_⟩
    · change (pairToFinTwo A ≫ ι₀) ≫ H = _
      rw [Category.assoc, h₀, ← Category.assoc]
    · change (pairToFinTwo A ≫ ι₁) ≫ H = _
      rw [Category.assoc, h₁, ← Category.assoc]
      fin_cases i
      · change (pairToFinTwo A ≫ Pi.π (fun _ : Fin 2 ↦ A) 0) ≫ j = fst A A ≫ j
        rw [pairToFinTwo_zero]
      · change (pairToFinTwo A ≫ Pi.π (fun _ : Fin 2 ↦ A) 1) ≫ j = snd A A ≫ j
        rw [pairToFinTwo_one]
    · rw [Category.assoc, hp, ← Category.assoc]
      change ((pairToFinTwo A ▷ Δ[1]) ≫ (Limits.Pi.map (fun _ : Fin 2 ↦ pAct) ▷ Δ[1])) ≫
        StrictConcatenation.finProjNerve 2 i = _
      rw [← comp_whiskerRight, pairToFinTwo_naturality, comp_whiskerRight, Category.assoc, orderedProjNerve]
      rfl
    · rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact hco _

/-- An ordered binary witness gives the same strict concatenation on the
Fin 2 product by the inverse product comparison. -/
public theorem strictFinTwo_of_ordered {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (b : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u})
    (Hbase : ∀ _ : Fin 2, (FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}) ⊗ Δ[1] ⟶
      FinitePointed.nerve.{u})
    (hb : pairToFinTwo FinitePointed.nerve.{u} ≫ StrictConcatenation.finConcatNerve 2 = b)
    (hH : ∀ i, (pairToFinTwo FinitePointed.nerve.{u} ▷ Δ[1]) ≫
      StrictConcatenation.finProjNerve 2 i = Hbase i) :
    let A := (StrictConcatenation.actSub p : SSet.{u})
    let j := (StrictConcatenation.actSub p).ι
    let pAct := j ≫ p
    ∀ G : A ⊗ A ⟶ A, G ≫ pAct = (pAct ⊗ₘ pAct) ≫ b →
      (∀ i : Fin 2, ∃ H : (A ⊗ A) ⊗ Δ[1] ⟶ X,
        ι₀ ≫ H = G ≫ j ∧
        ι₁ ≫ H = (if i = 0 then fst A A else snd A A) ≫ j ∧
        H ≫ p = ((pAct ⊗ₘ pAct) ⊗ₘ 𝟙 _) ≫ Hbase i ∧
        ∀ x, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H)) →
      StrictConcatenation.IsConcat 2 p (finTwoToPair A ≫ G) := by
  intro A j pAct G hG hlegs
  refine ⟨?_, fun i ↦ ?_⟩
  · change (finTwoToPair A ≫ G) ≫ pAct = Limits.Pi.map (fun _ : Fin 2 ↦ pAct) ≫ _
    rw [Category.assoc, hG, ← Category.assoc, finTwoToPair_naturality,
      Category.assoc, ← hb, ← Category.assoc (finTwoToPair _) (pairToFinTwo _),
      finTwoToPair_pairToFinTwo, Category.id_comp]
  · obtain ⟨H, h₀, h₁, hp, hco⟩ := hlegs i
    refine ⟨(finTwoToPair A ▷ Δ[1]) ≫ H, ?_, ?_, ?_, fun x ↦ ?_⟩
    · change (finTwoToPair A ≫ ι₀) ≫ H = _
      rw [Category.assoc, h₀, Category.assoc]
    · change (finTwoToPair A ≫ ι₁) ≫ H = _
      rw [Category.assoc, h₁, ← Category.assoc]
      fin_cases i <;> simp [finTwoToPair, A, j]
    · rw [Category.assoc, hp, ← Category.assoc]
      change ((finTwoToPair A ▷ Δ[1]) ≫ ((pAct ⊗ₘ pAct) ▷ Δ[1])) ≫ Hbase i =
        (Limits.Pi.map (fun _ : Fin 2 ↦ pAct) ▷ Δ[1]) ≫ StrictConcatenation.finProjNerve 2 i
      rw [← comp_whiskerRight, finTwoToPair_naturality, comp_whiskerRight, Category.assoc, ← hH,
        ← Category.assoc (finTwoToPair _ ▷ Δ[1]), ← comp_whiskerRight, finTwoToPair_pairToFinTwo,
        id_whiskerRight, Category.id_comp]
    · rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact hco _

end HigherAlgebra.Operad.OrderedBinary
