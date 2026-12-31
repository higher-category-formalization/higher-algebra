module

public import HigherAlgebra.DGCategory.Nerve.Basic
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
import HigherAlgebra.DGCategory.Nerve.ModelMaps
import Mathlib.Tactic.LinearCombination

/-!
# The opposite of a differential graded nerve

A contravariant functor of differential graded categories reverses the order of composition. In our
convention it adds no sign to a composite, and it commutes with the differential on elements of
degree `m` up to the sign `-(-1) ^ m`.

Such a functor acts on the families of the differential graded nerve. The element of the new family
for a subset `I` is the image of the old element for the reversed subset. The sign in the
differential is the one that comes from counting the elements of `I` above and below a given
element. So the new family is coherent if the old one is.

If the functor is bijective on objects and on morphisms, then we get an isomorphism from the
opposite of the nerve of the first category to the nerve of the second category.
-/

@[expose] public section

open CategoryTheory Finset
open scoped Simplicial

universe w v u

namespace HigherAlgebra

open DGCategory DGNerve

variable {k : Type u} [CommRing k] {C C' : Type w}

/-- A contravariant functor of differential graded categories. -/
structure ContravariantDGFunctor (D : DGCategory.{w, v} k C) (E : DGCategory.{w, v} k C') where
  /-- The function on objects. -/
  obj : C → C'
  /-- The maps on elements of degree `m`. -/
  map : ∀ {X Y : C} (m : ℤ), (D.Map X Y).X m →ₗ[k] (E.Map (obj Y) (obj X)).X m
  /-- Identities are preserved. -/
  map_one : ∀ X : C, map 0 (D.one X) = E.one (obj X)
  /-- The order of composition is reversed. -/
  map_comp : ∀ {X Y Z : C} {p q n : ℤ} (h : p + q = n) (h' : q + p = n) (g : (D.Map Y Z).X p)
    (f : (D.Map X Y).X q), map n (D.comp h g f) = E.comp h' (map q f) (map p g)
  /-- The differential is preserved up to a sign. -/
  diff_map : ∀ {X Y : C} {m : ℤ} (f : (D.Map X Y).X m),
    E.diff (map m f) = (-m.negOnePow : ℤ) • map (m - 1) (D.diff f)

namespace DGNerve

variable {n : ℕ} {I : Finset (Fin (n + 1))} {a b i : Fin (n + 1)} {m : ℤ}

/-- The ends and the degree of a reversed subset. -/
theorem HasEnds.image_rev (h : HasEnds I a b m) : HasEnds (I.image Fin.rev) b.rev a.rev m := by
  grind [card_image_of_injective, Fin.rev_injective]

private theorem image_rev_image_rev (I : Finset (Fin (n + 1))) :
    (I.image Fin.rev).image Fin.rev = I := by
  ext; simp

private theorem hasEnds_image_rev_iff :
    HasEnds (I.image Fin.rev) b.rev a.rev m ↔ HasEnds I a b m :=
  ⟨fun h => by simpa only [image_rev_image_rev, Fin.rev_rev] using h.image_rev, HasEnds.image_rev⟩

private theorem above_image_rev (I : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    above (I.image Fin.rev) i.rev = (below I i).image Fin.rev := by
  ext x
  obtain ⟨x, rfl⟩ := Fin.rev_surjective x
  simp

private theorem below_image_rev (I : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    below (I.image Fin.rev) i.rev = (above I i).image Fin.rev := by
  ext x
  obtain ⟨x, rfl⟩ := Fin.rev_surjective x
  simp

private theorem signAt_image_rev (h : HasEnds I a b m) (hi : i ∈ I) :
    signAt I i = -m.negOnePow * signAt (I.image Fin.rev) i.rev := by
  have h₁ := card_above_add_card_below hi
  have h₂ := h.2.2.2.2
  rw [signAt_eq_neg_pow hi, signAt_eq_neg_pow (mem_image_of_mem _ hi), above_image_rev,
    card_image_of_injective _ Fin.rev_injective]
  obtain rfl : m = #(above I i) + #(below I i) - 3 := by lia
  generalize #(above I i) = p
  generalize #(below I i) = q
  have hz (r : ℕ) : (((r : ℤ).negOnePow : ℤˣ) : ℤ) = (-1) ^ r := by simp [Int.negOnePow]
  have hq : ((-1 : ℤ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
  rw [Int.negOnePow_sub, Int.negOnePow_add, Int.negOnePow_odd 3 (by decide)]
  push_cast [hz]
  linear_combination ((-1 : ℤ) ^ p) * hq

end DGNerve

namespace ContravariantDGFunctor

variable {D : DGCategory.{w, v} k C} {E : DGCategory.{w, v} k C'}
  (F : ContravariantDGFunctor D E) {n : ℕ}

/-- The reversed family. Its element for `I` is the image of the element for the reversed
subset. -/
def reverseFamily (x : D.Family n) : E.Family n :=
  ⟨fun i => F.obj (x.1 i.rev), fun I {_ _ m} h => F.map m (x.2 (I.image Fin.rev) h.image_rev)⟩

private theorem coeff_reverseFamily (x : D.Family n) (I : Finset (Fin (n + 1)))
    (a b : Fin (n + 1)) (m : ℤ) : E.coeff (F.reverseFamily x) I a b m =
      F.map m (D.coeff x (I.image Fin.rev) b.rev a.rev m) := by
  by_cases h : HasEnds I a b m
  · rw [coeff_of _ h, coeff_of _ h.image_rev]
    rfl
  · exact (dite_eq_right h).trans ((congrArg (F.map m)
      (dite_eq_right (mt hasEnds_image_rev_iff.1 h))).trans (map_zero _)).symm

private theorem map_compose {X Y Z : C} {p q m : ℤ} (g : (D.Map Y Z).X p)
    (f : (D.Map X Y).X q) :
    F.map m (D.compose m g f) = E.compose m (F.map q f) (F.map p g) := by
  by_cases h : p + q = m
  · rw [compose_of h, compose_of (by lia), F.map_comp]
  · rw [compose, compose, dite_eq_right h, dite_eq_right (by lia), map_zero]

private theorem boundary_reverseFamily (x : D.Family n) {I : Finset (Fin (n + 1))}
    {a b : Fin (n + 1)} {m : ℤ} (h : HasEnds I a b m) :
    E.boundary (F.reverseFamily x).1 (E.coeff (F.reverseFamily x)) I a b m =
      (-m.negOnePow : ℤ) • F.map (m - 1)
        (D.boundary x.1 (D.coeff x) (I.image Fin.rev) b.rev a.rev m) := by
  rw [boundary, boundary, map_sum, smul_sum]
  refine sum_nbij' Fin.rev Fin.rev (fun i hi => ?_) (fun i hi => ?_) (fun i _ => Fin.rev_rev i)
    (fun i _ => Fin.rev_rev i) fun i hi => ?_
  · grind
  · grind
  · rw [map_zsmul, smul_smul, ← signAt_image_rev h (by grind), map_sub, map_compose,
      coeff_reverseFamily, coeff_reverseFamily, coeff_reverseFamily, above_image_rev,
      below_image_rev, card_image_of_injective _ Fin.rev_injective,
      card_image_of_injective _ Fin.rev_injective, image_erase Fin.rev_injective]
    rfl

/-- The reversed family of a coherent family is coherent. -/
theorem isCoherent_reverseFamily {x : D.Family n} (hx : D.IsCoherent x) :
    E.IsCoherent (F.reverseFamily x) := by
  refine (isCoherent_iff _).2 fun I a b m h => ?_
  rw [boundary_reverseFamily F x h, coeff_reverseFamily,
    ← (isCoherent_iff x).1 hx _ _ _ _ h.image_rev]
  exact F.diff_map _

/-- If the functor is injective on morphisms, then a family is coherent as soon as the reversed
family is coherent. -/
theorem isCoherent_of_reverseFamily
    (hF : ∀ (X Y : C) (m : ℤ), Function.Injective (F.map (X := X) (Y := Y) m)) {x : D.Family n}
    (hx : E.IsCoherent (F.reverseFamily x)) : D.IsCoherent x := by
  refine (isCoherent_iff _).2 fun I a b m h => ?_
  obtain ⟨I, rfl⟩ : ∃ J : Finset (Fin (n + 1)), I = J.image Fin.rev :=
    ⟨_, (image_rev_image_rev I).symm⟩
  obtain ⟨a, rfl⟩ := Fin.rev_surjective a
  obtain ⟨b, rfl⟩ := Fin.rev_surjective b
  have h' := hasEnds_image_rev_iff.1 h
  have H := (isCoherent_iff _).1 hx I b a m h'
  rw [boundary_reverseFamily F x h', coeff_reverseFamily] at H
  have hu : IsUnit (-m.negOnePow : ℤ) := (m.negOnePow.isUnit).neg
  refine hF _ _ _ (hu.smul_left_cancel.1 ((F.diff_map _).symm.trans H))

private theorem map_castOne {X Y : C} {m : ℤ} (h : X = Y ∧ m = 0) :
    F.map m (D.castOne X Y m h) =
      E.castOne (F.obj Y) (F.obj X) m ⟨congrArg F.obj h.1.symm, h.2⟩ := by
  obtain ⟨rfl, rfl⟩ := h
  exact F.map_one X

private theorem heq_castOne {X X' Y Y' : C'} (hX : X = X') (hY : Y = Y') {m : ℤ}
    (h : X = Y ∧ m = 0) (h' : X' = Y' ∧ m = 0) :
    HEq (E.castOne X Y m h) (E.castOne X' Y' m h') := by
  subst hX hY; rfl

private theorem heq_zero {X X' Y Y' : C'} (hX : X = X') (hY : Y = Y') {m : ℤ} :
    HEq (0 : (E.Map X Y).X m) (0 : (E.Map X' Y').X m) := by
  subst hX hY; rfl

private theorem heq_map (x : D.Family n) {I I' : Finset (Fin (n + 1))} {a b a' b' : Fin (n + 1)}
    {m : ℤ} (s : HasEnds I a b m) (s' : HasEnds I' a' b' m) (h₁ : I = I') (h₂ : a = a')
    (h₃ : b = b') : HEq (F.map m (x.2 I s)) (F.map m (x.2 I' s')) := by
  subst h₁ h₂ h₃; rfl

/-- Reversal of families commutes with the action of monotone maps. The monotone map `β` is the
reversal of `α`. -/
theorem pullback_reverseFamily {m : ℕ} (α β : Fin (m + 1) →o Fin (n + 1))
    (h : ∀ i, β i = (α i.rev).rev) (x : D.Family n) :
    F.reverseFamily (D.pullback β x) = E.pullback α (F.reverseFamily x) := by
  have h₀ (i : Fin (m + 1)) : β i.rev = (α i).rev := by rw [h, Fin.rev_rev]
  refine family_ext (funext fun i => congrArg (fun j => F.obj (x.1 j)) (h₀ i)) fun J a b q s => ?_
  have hJ : (J.image Fin.rev).image β = (J.image α).image Fin.rev := by
    simp only [image_image]
    exact image_congr fun i _ => h₀ i
  have hi : Set.InjOn β (J.image Fin.rev) ↔ Set.InjOn α J := by
    refine ⟨fun H i hi j hj e => Fin.rev_injective (H (mem_coe.2 (mem_image_of_mem _ hi))
      (mem_coe.2 (mem_image_of_mem _ hj)) (by rw [h₀, h₀, e])), fun H => ?_⟩
    intro i hi j hj e
    obtain ⟨i, hi', rfl⟩ := mem_image.1 (mem_coe.1 hi)
    obtain ⟨j, hj', rfl⟩ := mem_image.1 (mem_coe.1 hj)
    rw [h₀, h₀] at e
    rw [H hi' hj' (Fin.rev_injective e)]
  by_cases h₁ : Set.InjOn α J
  · refine (heq_of_eq (congrArg (F.map q)
      (pullback_snd_of_injOn β x s.image_rev (hi.2 h₁)))).trans ?_
    refine HEq.trans ?_ (heq_of_eq (pullback_snd_of_injOn α (F.reverseFamily x) s h₁).symm)
    exact F.heq_map x _ _ hJ (h₀ b) (h₀ a)
  · by_cases h₂ : α a = α b ∧ q = 0
    · refine (heq_of_eq ((congrArg (F.map q) ((pullback_snd s.image_rev).trans
        (pullbackCoeff_of_eq β x s.image_rev (by rw [h₀, h₀, h₂.1]) h₂.2))).trans
          (F.map_castOne _))).trans ?_
      refine HEq.trans ?_ (heq_of_eq ((pullback_snd s).trans
        (pullbackCoeff_of_eq α (F.reverseFamily x) s h₂.1 h₂.2)).symm)
      exact heq_castOne (congrArg (fun j => F.obj (x.1 j)) (h₀ a))
        (congrArg (fun j => F.obj (x.1 j)) (h₀ b)) _ _
    · refine (heq_of_eq ((congrArg (F.map q) ((pullback_snd s.image_rev).trans
        (pullbackCoeff_eq_zero β x (mt hi.1 h₁) fun h => h₂ ⟨Fin.rev_injective
          (by rw [← h₀, ← h₀, h.1]), h.2⟩))).trans (map_zero _))).trans ?_
      refine HEq.trans ?_ (heq_of_eq ((pullback_snd s).trans
        (pullbackCoeff_eq_zero α (F.reverseFamily x) h₁ h₂)).symm)
      exact heq_zero (congrArg (fun j => F.obj (x.1 j)) (h₀ a))
        (congrArg (fun j => F.obj (x.1 j)) (h₀ b))

/-- If the functor is bijective on objects and on morphisms, then so is the reversal of
families. -/
theorem reverseFamily_bijective (hobj : Function.Bijective F.obj)
    (hF : ∀ (X Y : C) (m : ℤ), Function.Bijective (F.map (X := X) (Y := Y) m)) :
    Function.Bijective (F.reverseFamily (n := n)) := by
  constructor
  · rintro ⟨X, f⟩ ⟨Y, g⟩ h
    obtain rfl : X = Y := funext fun i => hobj.1 (by
      simpa only [reverseFamily, Fin.rev_rev] using congrFun (congrArg Sigma.fst h) i.rev)
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext I a b m s
    obtain ⟨I, rfl⟩ : ∃ J : Finset (Fin (n + 1)), I = J.image Fin.rev :=
      ⟨_, (image_rev_image_rev I).symm⟩
    obtain ⟨a, rfl⟩ := Fin.rev_surjective a
    obtain ⟨b, rfl⟩ := Fin.rev_surjective b
    exact (hF _ _ _).1 (congrFun (congrFun (congrFun (congrFun (congrFun
      (eq_of_heq (Sigma.mk.inj h).2) I) b) a) m) (hasEnds_image_rev_iff.1 s))
  · rintro ⟨Y, g⟩
    obtain ⟨X, rfl⟩ : ∃ X : Fin (n + 1) → C, (fun i => F.obj (X i.rev)) = Y := by
      choose X hX using fun i : Fin (n + 1) => hobj.2 (Y i.rev)
      exact ⟨X, funext fun i => by rw [hX, Fin.rev_rev]⟩
    have key (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (s : HasEnds I a b m) :
        ∃ z : (D.Map (X a) (X b)).X m, ∀ (J : Finset (Fin (n + 1))) (c d : Fin (n + 1))
          (t : HasEnds J c d m), I = J.image Fin.rev → a = d.rev → b = c.rev →
            HEq (F.map m z) (g J t) := by
      obtain ⟨I, rfl⟩ : ∃ J : Finset (Fin (n + 1)), I = J.image Fin.rev :=
        ⟨_, (image_rev_image_rev I).symm⟩
      obtain ⟨a, rfl⟩ := Fin.rev_surjective a
      obtain ⟨b, rfl⟩ := Fin.rev_surjective b
      obtain ⟨z, hz⟩ := (hF _ _ _).2 (g I (hasEnds_image_rev_iff.1 s))
      refine ⟨z, fun J c d t h₁ h₂ h₃ => ?_⟩
      obtain rfl := image_injective Fin.rev_injective h₁
      obtain rfl := Fin.rev_injective h₂
      obtain rfl := Fin.rev_injective h₃
      exact heq_of_eq hz
    choose z hz using key
    refine ⟨⟨X, fun I {a b m} s => z I a b m s⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
    funext J c d m t
    exact eq_of_heq (hz _ _ _ _ _ J c d t rfl rfl rfl)

/-- Let the functor be bijective on objects and on morphisms. Then the reversal of families gives an
isomorphism from the opposite of the nerve of `D` to the nerve of `E`. -/
theorem existsUnique_iso_op (M : D.NerveModel) (N : E.NerveModel)
    (hobj : Function.Bijective F.obj)
    (hF : ∀ (X Y : C) (m : ℤ), Function.Bijective (F.map (X := X) (Y := Y) m)) :
    ∃! Φ : M.toSSet.op ≅ N.toSSet, ∀ (n : ℕ) (s : M.toSSet.op _⦋n⦌),
      (N.equiv n (Φ.hom.app (.op ⦋n⦌) s)).1 =
        F.reverseFamily (M.equiv n (SSet.opObjEquiv s)).1 := by
  have hb (n : ℕ) := F.reverseFamily_bijective (n := n) hobj hF
  obtain ⟨Φ, h, h'⟩ := N.existsUnique_iso (K := M.toSSet.op)
    (fun n s => ⟨F.reverseFamily (M.equiv n (SSet.opObjEquiv s)).1,
      F.isCoherent_reverseFamily (M.equiv n (SSet.opObjEquiv s)).2⟩)
    (fun m n α s => (congrArg F.reverseFamily (M.equiv_map m n (SimplexCategory.rev.map α)
      (SSet.opObjEquiv s))).trans (F.pullback_reverseFamily _ _ (fun _ => rfl) _))
    fun n => ⟨fun s t h => SSet.opObjEquiv.injective ((M.equiv n).injective
      (Subtype.ext ((hb n).1 (congrArg Subtype.val h)))), fun y => by
        obtain ⟨x, hx⟩ := (hb n).2 y.1
        refine ⟨SSet.opObjEquiv.symm ((M.equiv n).symm ⟨x, F.isCoherent_of_reverseFamily
          (fun X Y m => (hF X Y m).1) (hx ▸ y.2)⟩), Subtype.ext (Eq.trans ?_ hx)⟩
        exact congrArg (fun z => F.reverseFamily z.1) ((congrArg (M.equiv n)
          (SSet.opObjEquiv.apply_symm_apply _)).trans ((M.equiv n).apply_symm_apply _))⟩
  exact ⟨Φ, fun n s => congrArg Subtype.val (h n s),
    fun Ψ hΨ => h' Ψ fun n s => Subtype.ext (hΨ n s)⟩

end ContravariantDGFunctor

end HigherAlgebra
