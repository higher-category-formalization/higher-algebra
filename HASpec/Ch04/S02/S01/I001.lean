module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.2.1.1 (p. 505), together with Remarks 4.2.1.2, 4.2.1.3, and
4.2.1.5. The colored operad `LM` has two colors `a` (`⟨false⟩`) and `m` (`⟨true⟩`). For a finite
family `{X_i}_{i ∈ I}` of colors and a target color `Y`:
- if `Y = a`, `Mul_LM({X_i}, a)` is the set of linear orderings on `I` when every `X_i = a`, and
  empty otherwise;
- if `Y = m`, `Mul_LM({X_i}, m)` is the set of linear orderings on `I` for which there exists a
  unique `m ∈ I` with `X_m = m`, every other `X_i = a`, and `m` is maximal in the linear ordering
  (in particular, empty when `I` is empty).
Composition is given by lexicographical composition of linear orderings, as in Definition 4.1.1.1.

Linear orderings on `I` are represented extensionally as reflexive, transitive, antisymmetric,
total binary relations `r : I → I → Prop`. `IsColoredOperad` follows Definition 2.1.1.1.

The six clauses state:
1. `LM` satisfies the axioms of a colored operad.
2. `Mul_LM({X_i}, a)` is empty whenever some `X_i = m`, and `Mul_LM(∅, m)` is empty.
3. There is a unique binary operation in `Mul_LM({a, m}, m)` (Remark 4.2.1.3).
4. `Assoc` satisfies the axioms of a colored operad (Definition 4.1.1.1).
5. Restricting `LM` to color `a` identifies with `Assoc` via `φ ↦ φ.1`, preserving identities and
   composition (Remark 4.2.1.2).
6. Forgetting colors via `φ ↦ φ.1` defines a map of colored operads `LM → Assoc` (Remark 4.2.1.5).
-/
def leftModuleColoredOperad : Prop :=
  let IsLinOrd {I : Type u} (r : I → I → Prop) : Prop :=
    (∀ a, r a a) ∧
    (∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b, r a b → r b a → a = b) ∧
    (∀ a b, r a b ∨ r b a)
  let LinOrd (I : Type u) : Type u := { r : I → I → Prop // IsLinOrd r }
  let assocMul (I : Type u) [Finite I] (_ : I → PUnit.{u + 1}) (_ : PUnit.{u + 1}) : Type u :=
    LinOrd I
  let assocOne (_ : PUnit.{u + 1}) : LinOrd PUnit.{u + 1} :=
    ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial,
      fun _ _ _ _ ↦ rfl, fun _ _ ↦ Or.inl trivial⟩⟩
  let assocComp {I J : Type u} [Finite I] [Finite J] {F : J → Type u} [∀ j, Finite (F j)]
      (e : (Σ j, F j) ≃ I) {X : I → PUnit.{u + 1}} {W : ∀ j, F j → PUnit.{u + 1}}
      {Y : J → PUnit.{u + 1}} {Z : PUnit.{u + 1}} (_ : ∀ j a, W j a = X (e ⟨j, a⟩))
      (φ : ∀ j, LinOrd (F j)) (ψ : LinOrd J) : LinOrd I :=
    ⟨fun a b ↦
        ψ.1 (e.symm a).1 (e.symm b).1 ∧
          ∀ h : (e.symm a).1 = (e.symm b).1, (φ (e.symm b).1).1 (h ▸ (e.symm a).2) (e.symm b).2,
      ⟨fun a ↦ ⟨ψ.2.1 _, fun _ ↦ (φ _).2.1 _⟩,
       fun a b c ⟨h1, h1'⟩ ⟨h2, h2'⟩ ↦ ⟨ψ.2.2.1 _ _ _ h1 h2, fun hac ↦ by
         have hjb : (e.symm b).1 = (e.symm c).1 := ψ.2.2.2.1 _ _ h2 (hac ▸ h1)
         generalize e.symm a = pa at h1 h1' hac ⊢
         generalize e.symm b = pb at h1 h1' h2 h2' hjb
         generalize e.symm c = pc at h2 h2' hac hjb ⊢
         rcases pa with ⟨ja, xa⟩; rcases pb with ⟨jb, xb⟩; rcases pc with ⟨jc, xc⟩
         dsimp at h1' h2' hac hjb ⊢
         subst hac; subst hjb
         exact (φ _).2.2.1 _ _ _ (h1' rfl) (h2' rfl)⟩,
       fun a b ⟨h1, h1'⟩ ⟨h2, h2'⟩ ↦ by
         apply e.symm.injective
         generalize e.symm a = pa at h1 h1' h2 h2' ⊢
         generalize e.symm b = pb at h1 h1' h2 h2' ⊢
         rcases pa with ⟨ja, xa⟩; rcases pb with ⟨jb, xb⟩
         dsimp at h1 h1' h2 h2' ⊢
         have hjb : ja = jb := ψ.2.2.2.1 _ _ h1 h2
         subst hjb
         exact congrArg (Sigma.mk ja) ((φ ja).2.2.2.1 _ _ (h1' rfl) (h2' rfl)),
       fun a b ↦ by
         dsimp only
         generalize e.symm a = pa
         generalize e.symm b = pb
         rcases pa with ⟨ja, xa⟩; rcases pb with ⟨jb, xb⟩
         dsimp only
         rcases ψ.2.2.2.2 ja jb with h1 | h2
         · by_cases h12 : ja = jb
           · subst h12
             rcases (φ ja).2.2.2.2 xa xb with hxa | hxb
             · exact Or.inl ⟨h1, fun _ ↦ hxa⟩
             · exact Or.inr ⟨h1, fun _ ↦ hxb⟩
           · exact Or.inl ⟨h1, fun h ↦ False.elim (h12 h)⟩
         · by_cases h21 : jb = ja
           · subst h21
             rcases (φ jb).2.2.2.2 xb xa with hxb | hxa
             · exact Or.inr ⟨h2, fun _ ↦ hxb⟩
             · exact Or.inl ⟨h2, fun _ ↦ hxa⟩
           · exact Or.inr ⟨h2, fun h ↦ False.elim (h21 h)⟩⟩⟩
  let LMColor : Type u := ULift.{u} Bool
  let colA : LMColor := ⟨false⟩
  let colM : LMColor := ⟨true⟩
  let lmMul (I : Type u) [Finite I] (X : I → LMColor) (Y : LMColor) : Type u :=
    { r : LinOrd I //
      (Y = colA → ∀ i, X i = colA) ∧
      (Y = colM → ∃ m : I, X m = colM ∧ (∀ i, i ≠ m → X i = colA) ∧ ∀ i, r.1 i m) }
  let lmOne (X : LMColor) : lmMul PUnit.{u + 1} (fun _ ↦ X) X :=
    ⟨assocOne ⟨⟩,
      ⟨fun h _ ↦ h,
       fun h ↦ ⟨⟨⟩, h, fun i hi ↦ False.elim (hi rfl), fun _ ↦ trivial⟩⟩⟩
  let lmComp {I J : Type u} [Finite I] [Finite J] {F : J → Type u} [∀ j, Finite (F j)]
      (e : (Σ j, F j) ≃ I) {X : I → LMColor} {W : ∀ j, F j → LMColor}
      {Y : J → LMColor} {Z : LMColor} (hW : ∀ j a, W j a = X (e ⟨j, a⟩))
      (φ : ∀ j, lmMul (F j) (W j) (Y j)) (ψ : lmMul J Y Z) : lmMul I X Z :=
    ⟨assocComp e (X := fun _ ↦ ⟨⟩) (W := fun _ _ ↦ ⟨⟩) (Y := fun _ ↦ ⟨⟩) (Z := ⟨⟩)
      (fun _ _ ↦ rfl) (fun j ↦ (φ j).1) ψ.1,
      ⟨fun hZ i ↦ by
        have hY : Y (e.symm i).1 = colA := ψ.2.1 hZ (e.symm i).1
        have h1 : W (e.symm i).1 (e.symm i).2 = colA := (φ (e.symm i).1).2.1 hY (e.symm i).2
        have h2 := hW (e.symm i).1 (e.symm i).2
        rw [e.apply_symm_apply] at h2
        exact h2.symm.trans h1,
       fun hZ ↦ by
        obtain ⟨jm, hYjm, hYother, hjmMax⟩ := ψ.2.2 hZ
        obtain ⟨am, hWam, hWother, hamMax⟩ := (φ jm).2.2 hYjm
        refine ⟨e ⟨jm, am⟩, (hW jm am).symm.trans hWam, ?_, ?_⟩
        · intro i hi
          have hi' : e.symm i ≠ ⟨jm, am⟩ := fun h ↦ hi (by rw [← e.apply_symm_apply i, h])
          have h2 : W (e.symm i).1 (e.symm i).2 = X i := by
            have := hW (e.symm i).1 (e.symm i).2
            rwa [e.apply_symm_apply] at this
          rw [← h2]
          generalize e.symm i = p at hi' ⊢
          rcases p with ⟨j, a⟩
          dsimp at hi' ⊢
          by_cases hj : j = jm
          · subst hj
            exact hWother a fun ha ↦ hi' (congrArg (Sigma.mk j) ha)
          · exact (φ j).2.1 (hYother j hj) a
        · intro i
          refine ⟨by rw [e.symm_apply_apply]; exact hjmMax (e.symm i).1, fun h ↦ ?_⟩
          have heq : e.symm (e ⟨jm, am⟩) = ⟨jm, am⟩ := e.symm_apply_apply _
          generalize e.symm i = p at h ⊢
          generalize e.symm (e ⟨jm, am⟩) = q at heq h ⊢
          subst heq
          rcases p with ⟨j, a⟩
          dsimp at h ⊢
          subst h
          exact hamMax a⟩⟩
  let IsColoredOperad (O : Type u) (Mul : ∀ (I : Type u) [Finite I], (I → O) → O → Type u)
      (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type u} [Finite I] [Finite J] {F : J → Type u} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z) :
      Prop :=
    (∀ {I : Type u} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ) (one Y) = φ) ∧
    (∀ {I : Type u} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) (fun i ↦ one (X i)) φ = φ) ∧
    ∀ {I J K : Type u} [Finite I] [Finite J] [Finite K] {G : J → Type u} {F H : K → Type u}
      [∀ j, Finite (G j)] [∀ k, Finite (F k)] [∀ k, Finite (H k)]
      (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
      (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
      (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
      {W : I → O} {X : J → O} {Y : K → O} {Z : O} (φ : ∀ j, Mul (G j) (fun x ↦ W (g ⟨j, x⟩)) (X j))
      (ψ : ∀ k, Mul (F k) (fun a ↦ X (f ⟨k, a⟩)) (Y k)) (χ : Mul K Y Z),
      comp h (fun _ _ ↦ rfl) (fun k ↦
        comp (r k) (fun a x ↦ congrArg W (hr k a x)) (fun a ↦ φ (f ⟨k, a⟩)) (ψ k)) χ =
      comp g (fun _ _ ↦ rfl) φ (comp f (fun _ _ ↦ rfl) ψ χ)
  IsColoredOperad LMColor lmMul lmOne lmComp ∧
  (∀ (I : Type u) [Finite I] (X : I → LMColor), (∃ i, X i = colM) → IsEmpty (lmMul I X colA)) ∧
  IsEmpty (lmMul PEmpty.{u + 1} PEmpty.elim colM) ∧
  (∃! _ : lmMul (ULift.{u} Bool) (fun b ↦ b) colM, True) ∧
  IsColoredOperad PUnit.{u + 1} assocMul assocOne assocComp ∧
  (∀ (I : Type u) [Finite I],
    Function.Bijective
      (fun φ : lmMul I (fun _ ↦ colA) colA ↦ (φ.1 : assocMul I (fun _ ↦ ⟨⟩) ⟨⟩))) ∧
  (∀ X : LMColor, (lmOne X).1 = assocOne ⟨⟩) ∧
  (∀ {I J : Type u} [Finite I] [Finite J] {F : J → Type u} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) {X : I → LMColor} {W : ∀ j, F j → LMColor}
    {Y : J → LMColor} {Z : LMColor} (hW : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, lmMul (F j) (W j) (Y j)) (ψ : lmMul J Y Z),
    (lmComp e hW φ ψ).1 =
      assocComp e (X := fun _ ↦ ⟨⟩) (W := fun _ _ ↦ ⟨⟩) (Y := fun _ ↦ ⟨⟩) (Z := ⟨⟩)
        (fun _ _ ↦ rfl) (fun j ↦ (φ j).1) ψ.1)

end HASpec
