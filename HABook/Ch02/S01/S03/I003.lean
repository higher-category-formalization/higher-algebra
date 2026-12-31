module

public import HASpec.Ch02.S01.S03.I003
import HigherAlgebra.Operad.CommutativeAlgebras

public section

open CategoryTheory MonoidalCategory
open HigherAlgebra ColoredOperad ColoredOperad.Operators FinitePointed ListTensor

universe u v

namespace HABook

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `split` in terms of the recursor of lists. -/
private lemma split_eq_rec {I : Type max u v} (X : I → C) (l l' : List I) : split X l l' =
    List.rec (motive := fun l ↦ listTensor X (l ++ l') ⟶ listTensor X l ⊗ listTensor X l')
      (λ_ _).inv (fun i _ m ↦ X i ◁ m ≫ (α_ _ _ _).inv) l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (X i ◁ · ≫ (α_ _ _ _).inv) ih

/-- `join` in terms of the recursor of lists. -/
private lemma join_eq_rec {I J : Type max u v} (X : I → C) {Y : J → C} {l : J → List I}
    (φ : ∀ j, listTensor X (l j) ⟶ Y j) (m : List J) : join X φ m =
      List.rec (motive := fun m ↦ listTensor X (m.flatMap l) ⟶ listTensor Y m) (𝟙 _)
        (fun j m g ↦ List.rec (motive := fun l' ↦ listTensor X (l' ++ m.flatMap l) ⟶
          listTensor X l' ⊗ listTensor X (m.flatMap l)) (λ_ _).inv
            (fun i _ m ↦ X i ◁ m ≫ (α_ _ _ _).inv) (l j) ≫ (φ j ⊗ₘ g)) m := by
  induction m with
  | nil => rfl
  | cons j m ih => exact congrArg₂ (fun a b ↦ a ≫ (φ j ⊗ₘ b)) (split_eq_rec X _ _) ih

/-- `iteratedMul` in terms of the recursor of lists. -/
private lemma iteratedMul_eq_rec {I : Type max u v} {M : C} (e : 𝟙_ C ⟶ M) (m : M ⊗ M ⟶ M)
    (l : List I) : iteratedMul e m l =
      List.rec (motive := fun l ↦ listTensor (fun _ ↦ M) l ⟶ M) e (fun _ _ g ↦ M ◁ g ≫ m) l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (M ◁ · ≫ m) ih

/-- The composition of the category of operators in terms of `tensorEquiv`. -/
private lemma comp_eq_symm [SymmetricCategory C]
    {A B D : (ofSymmetricMonoidal.{max u v} C).Operators} (f : A ⟶ B) (g : B ⟶ D) :
    f ≫ g = ofTensor ((tensorEquiv A B f).1 ≫ (tensorEquiv B D g).1) fun k ↦
      permute A.2 _ _ (perm_fiberList_comp _ _ k)
        (nodup_flatMap_fiberList _ (nodup_fiberList _ k)) ≫
          join A.2 (tensorEquiv A B f).2 _ ≫ (tensorEquiv B D g).2 k :=
  (congrArg₂ (· ≫ ·) ((tensorEquiv A B).symm_apply_apply f).symm
    ((tensorEquiv B D).symm_apply_apply g).symm).trans (ofTensor_comp _ _ _ _)

end

-- The specification writes iterated tensor products and the maps between them with the recursors of
-- lists. The library uses recursive definitions. The two are definitionally equal. The elaborator
-- sees this only if it unfolds the recursors. This option changes elaboration alone. The kernel
-- checks the result as usual.
set_option smartUnfolding false in
/-- Higher Algebra, Example 2.1.3.3. The commutative algebra objects of a symmetric monoidal
category are its commutative monoid objects. -/
theorem commutativeAlgebrasNerve : HASpec.commutativeAlgebrasNerve.{u, v} := by
  intro C _ _ _
  obtain ⟨Φ, hΦ, hsect, hev⟩ := Operad.exists_categoricalEquivalence_nerve_commMon C
  refine ⟨fun {_} X {l l'} h p ↦ permute X l l' p (p.nodup_iff.1 h),
    fun {_} X ↦ ⟨fun l h ↦ permute_self X l _ _,
    fun l l' l'' h h' p q ↦ (permute_trans X p _ q _).symm, fun a l l' h p ↦ permute_cons X a p _,
    fun a b l h ↦ ?_⟩, Operators.category (C := ofSymmetricMonoidal.{max u v} C),
    fun A B ↦ tensorEquiv A B, fun A ↦ ?_, fun A B D f g ↦ ?_, Φ, hΦ, fun M S T α ↦ ?_,
    fun M N f ↦ ?_⟩
  · exact (permute_swap X _ (.refl _) _ (.head b a l)).trans
      ((congrArg (_ ≫ ·) (permute_self X _ _ _)).trans (Category.comp_id _))
  · refine (Equiv.eq_symm_apply _).1 (ofFamily_id.symm.trans
      (congrArg (ofTensor (A := A) (B := A) (𝟙 A.1)) (funext fun j ↦ ?_)))
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · have h := comp_eq_symm (A := A) (B := B) (D := D) f g
    simp only [join_eq_rec] at h
    exact (Equiv.eq_symm_apply _).1 h
  · exact (congrArg (fun G : FinitePointed.nerve ⟶ nerve (ofSymmetricMonoidal C).Operators ↦
      G.app (Opposite.op (SimplexCategory.mk 1)) (ComposableArrows.mk₁ α)) (hsect M)).trans
        ((nerveMap_app_mk₁ _ α).trans (congrArg ComposableArrows.mk₁ (congrArg
          (ofTensor (A := of _ S fun _ ↦ M.X) (B := of _ T fun _ ↦ M.X) α)
            (funext fun j ↦ iteratedMul_eq_rec _ _ _))))
  · exact hev (FinitePointed.obj 1) f

end HABook
