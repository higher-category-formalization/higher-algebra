module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalProducts

/-!
# Splitting a factor from a product of simplicial sets

Let `I` be the disjoint union of a point `i` and a set `J`. Then a product of simplicial sets over
`I` is the product of the factor at `i` and of the product over `J` (`isIso_lift_of_bijective`). By
splitting two factors we obtain a criterion for a simplicial set to be categorically equivalent to
a product over `I` (`exists_map_pi`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet

universe u

namespace HigherAlgebra.SimplicialSet

/-- A product over `I` is the product of one factor and of the product of the other factors. -/
theorem isIso_lift_of_bijective {I J : Type u} (Z : I → SSet.{u}) {i : I} {σ : J → I}
    (hσ : Function.Bijective fun j : Option J ↦ j.elim i σ) :
    IsIso (lift (Pi.π Z i) (Pi.lift fun j ↦ Pi.π Z (σ j))) := by
  refine isIso_iff_yoneda_map_bijective _ |>.2 fun T ↦ ⟨fun f g h ↦ ?_, fun f ↦ ?_⟩
  · have h₁ := congrArg (· ≫ fst _ _) h
    have h₂ (j) := congrArg (· ≫ snd _ _ ≫ Pi.π _ j) h
    simp only [Category.assoc, lift_fst, lift_snd_assoc, Pi.lift_comp_π] at h₁ h₂
    refine Pi.hom_ext _ _ fun k ↦ ?_
    obtain ⟨j | j, rfl⟩ := hσ.2 k
    exacts [h₁, h₂ j]
  · let E := Equiv.ofBijective _ hσ
    let c (j : Option J) : T ⟶ Z (E j) := match j with
      | none => f ≫ fst _ _
      | some j => f ≫ snd _ _ ≫ Pi.π _ j
    refine ⟨Pi.lift (E.piCongrLeft (fun k ↦ T ⟶ Z k) c), ?_⟩
    have H (j) : Pi.lift (E.piCongrLeft (fun k ↦ T ⟶ Z k) c) ≫ Pi.π Z (E j) =
        c j := by
      rw [Pi.lift_comp_π]
      exact E.piCongrLeft_apply_apply (fun k ↦ T ⟶ Z k) c j
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]
      exact H none
    · refine Pi.hom_ext _ _ fun j ↦ ?_
      rw [Category.assoc, Category.assoc, lift_snd_assoc, Pi.lift_comp_π, Category.assoc]
      exact H (some j)

/-- The elements of `Fin (n + 1)` are `0` and the successors of the elements of `Fin n`. -/
theorem bijective_elim_zero (n : ℕ) : Function.Bijective fun j : Option (ULift.{u} (Fin n)) ↦
    j.elim (⟨0⟩ : ULift.{u} (Fin (n + 1))) fun j ↦ ⟨j.down.succ⟩ := by
  convert ((Equiv.ulift.optionCongr.trans (finSuccEquiv n).symm).trans
    Equiv.ulift.{u}.symm).bijective with j
  cases j <;> rfl

/-- The elements of `Fin (n + 1)` are the last one and those of `Fin n`. -/
theorem bijective_elim_last (n : ℕ) : Function.Bijective fun j : Option (ULift.{u} (Fin n)) ↦
    j.elim (⟨Fin.last n⟩ : ULift.{u} (Fin (n + 1))) fun j ↦ ⟨j.down.castSucc⟩ := by
  convert ((Equiv.ulift.optionCongr.trans finSuccEquivLast.symm).trans
    Equiv.ulift.{u}.symm).bijective with j
  cases j <;> simp

/-- Up to categorical equivalence, let `A` be a product of the factor `Z i`, of the factor `Z (σ k)`
and of a simplicial set `B` that is the product of the other factors. Then `A` is categorically
equivalent to the product of all factors. -/
theorem exists_map_pi {A B : SSet.{u}} {I J K : Type u} {Z : I → SSet.{u}} {i : I} {σ : J → I}
    (hσ : Function.Bijective fun j : Option J ↦ j.elim i σ) {k : J} {τ : K → J}
    (hτ : Function.Bijective fun j : Option K ↦ j.elim k τ) {N : SSet.{u}} {Y : K → SSet.{u}}
    {a : A ⟶ Z i} {b : A ⟶ N} {c : A ⟶ B} {V : ∀ j, B ⟶ Y j}
    (h : categoricalEquivalences (lift a (lift b c)))
    (hV : categoricalEquivalences (Pi.lift V)) (e₁ : N = Z (σ k))
    (e₂ : ∀ j, Y j = Z (σ (τ j))) :
    ∃ E : A ⟶ ∏ᶜ Z, categoricalEquivalences E ∧ E ≫ Pi.π Z i = a ∧
      E ≫ Pi.π Z (σ k) = b ≫ eqToHom e₁ ∧
      ∀ j, E ≫ Pi.π Z (σ (τ j)) = c ≫ V j ≫ eqToHom (e₂ j) := by
  subst e₁
  obtain rfl : Y = Z ∘ σ ∘ τ := funext e₂
  have h₁ := isIso_lift_of_bijective Z hσ
  have h₂ := isIso_lift_of_bijective (Z ∘ σ) hτ
  let u : ∏ᶜ Z ⟶ Z i ⊗ ∏ᶜ (Z ∘ σ) :=
    lift (Pi.π Z i) (Pi.lift fun j ↦ Pi.π Z (σ j))
  let v : ∏ᶜ (Z ∘ σ) ⟶ Z (σ k) ⊗ ∏ᶜ (Z ∘ σ ∘ τ) :=
    lift (Pi.π (Z ∘ σ) k) (Pi.lift fun j ↦ Pi.π (Z ∘ σ) (τ j))
  have hu : IsIso u := h₁
  have hv : IsIso v := h₂
  let d : A ⟶ Z i ⊗ Z (σ k) ⊗ ∏ᶜ (Z ∘ σ ∘ τ) := lift a (lift b c) ≫ _ ◁ _ ◁ Pi.lift V
  have key : (d ≫ inv (u ≫ _ ◁ v)) ≫ u ≫ _ ◁ v = d := by simp
  refine ⟨d ≫ inv (u ≫ _ ◁ v), categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.comp_mem _ _ h ((hV.whiskerLeft _).whiskerLeft _))
    (categoricalEquivalences.of_isIso _), ?_, ?_, fun j ↦ ?_⟩
  · simpa only [u, d, Category.assoc, whiskerLeft_fst, lift_fst] using congrArg (· ≫ fst _ _) key
  · simpa only [u, v, d, Category.assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, lift_fst,
      lift_snd_assoc, Pi.lift_comp_π, eqToHom_refl, Category.comp_id] using
      congrArg (· ≫ snd _ _ ≫ fst _ _) key
  · simpa only [u, v, d, Category.assoc, whiskerLeft_snd_assoc, lift_snd, lift_snd_assoc,
      Pi.lift_comp_π, eqToHom_refl, Category.comp_id] using
      congrArg (· ≫ snd _ _ ≫ snd _ _ ≫ Pi.π _ j) key

end HigherAlgebra.SimplicialSet
