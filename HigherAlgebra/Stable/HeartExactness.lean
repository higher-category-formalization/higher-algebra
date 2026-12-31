module

public import HigherAlgebra.Stable.HeartFunctors
public import Mathlib.Algebra.Homology.ExactSequence
import HigherAlgebra.Stable.HeartAbelian
import HigherAlgebra.Stable.HomExactness
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationSequence
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# The functor to the heart sends fiber sequences to exact sequences

Let `P` and `Q` be the two halves `C≥0` and `C≤0` of a t-structure on a stable quasicategory `C`,
and let `π₀` be the truncation to `C≥0` followed by the truncation to `C≤0`. We prove that `π₀`
sends a fiber sequence `a ⟶ x ⟶ b` to an exact sequence in the heart.

Write `r x` for the truncation of `x` to `C≥0`, with the map `u : r x ⟶ π₀ x`. Let `τ : t ⟶ π₀ x` be
a map from an object of the heart whose composite with `π₀ x ⟶ π₀ b` is zero. There is an object `v`
of `C≥0` with maps `β : v ⟶ t` and `v ⟶ r x` that agree in `π₀ x`, such that `β` is an epimorphism
for maps to `C≤0`. The composite of `v ⟶ r x` with `r x ⟶ r b` is zero in `π₀ b`. So it becomes zero
on an object `w` of `C≥0` with a map `w ⟶ v` that is also an epimorphism for maps to `C≤0`. Now the
map from `w` to `x` factors through `a`, and therefore through `r a`. The truncation of `w` to `C≤0`
is in the heart. It has an epimorphism to `t` and a map to `π₀ a` that agree in `π₀ x`.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Quasicategories
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe w v u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

private theorem bijective_comp_counit {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
    {G : B ⥤ A} (adj : F ⊣ G) (hF : F.FullyFaithful) (X : A) (Y : B) :
    Function.Bijective fun φ : F.obj X ⟶ F.obj (G.obj Y) => φ ≫ adj.counit.app Y := by
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((adj.homEquiv X Y).symm.bijective.comp
      (hF.homEquiv (X := X) (Y := G.obj Y)).symm.bijective)
  simp [Adjunction.homEquiv_counit, Functor.FullyFaithful.homEquiv]

private theorem bijective_unit_comp {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
    {G : B ⥤ A} (adj : F ⊣ G) (hG : G.FullyFaithful) (X : A) (Y : B) :
    Function.Bijective fun φ : G.obj (F.obj X) ⟶ G.obj Y => adj.unit.app X ≫ φ := by
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((adj.homEquiv X Y).bijective.comp
      (hG.homEquiv (X := F.obj X) (Y := Y)).symm.bijective)
  simp [Adjunction.homEquiv_unit, Functor.FullyFaithful.homEquiv]

private theorem mapHomotopyCategory_comp {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

/-- A double truncation is computed by a functor `R` with values in `C≥0`. There are natural maps
from `R` to the identity and to the double truncation. They are universal among the maps from
objects of `C≥0` and among the maps to objects of `C≤0`. -/
private theorem IsDoubleTruncation.exists_roof {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})}
    (hπ : IsDoubleTruncation P Q π₀) :
    ∃ (R : C.HomotopyCategory ⥤ C.HomotopyCategory) (a : R ⟶ 𝟭 _)
      (u : R ⟶ mapHomotopyCategory π₀ ⋙ mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι),
      (∀ X, P (R.obj X)) ∧
        (∀ X t, P t → Function.Bijective fun φ : t ⟶ R.obj X => φ ≫ a.app X) ∧
          ∀ X t, Q t → Function.Bijective fun φ : _ ⟶ t => u.app X ≫ φ := by
  obtain ⟨L, R, hL, hR, h⟩ := hπ
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  obtain ⟨ε, hε⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hR
  obtain ⟨adjL, -, -⟩ := exists_adjunction_natTransComponent hη
  obtain ⟨adjR, -, -⟩ := exists_adjunction_natTransComponent hε
  obtain ⟨hP⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  obtain ⟨hQ⟩ := (isFullyFaithful_fullSubcategory_ι Q).ordinary
  let R' := mapHomotopyCategory R ⋙ mapHomotopyCategory (fullSubcategory C P).ι
  have e : R' ⋙ mapHomotopyCategory L ⋙ mapHomotopyCategory (fullSubcategory C Q).ι =
      mapHomotopyCategory π₀ ⋙ mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι := by
    have := congrArg mapHomotopyCategory h
    simp only [mapHomotopyCategory_comp] at this
    exact this.symm
  have hobj {V : ObjectProperty C.HomotopyCategory} (t : C.HomotopyCategory) (ht : V t) :
      ∃ s, (mapHomotopyCategory (fullSubcategory C V).ι).obj s = t := by
    induction t using SSet.HomotopyCategory.rec with
    | mk t => exact ⟨mk ⟨t, (mem_fullSubcategory_obj_zero _ _).2 ht⟩, rfl⟩
  refine ⟨R', adjR.counit, Functor.whiskerLeft R' adjL.unit ≫ eqToHom e, fun X => ?_,
    fun X t ht => ?_, fun X t ht => ?_⟩
  · induction X using SSet.HomotopyCategory.rec with
    | mk x => exact (mem_fullSubcategory_obj_zero _ _).1 (R.app (op ⦋0⦌) x).2
  · obtain ⟨s, rfl⟩ := hobj t ht
    exact bijective_comp_counit adjR hP s X
  · obtain ⟨s, rfl⟩ := hobj t ht
    have key : (fun φ => (Functor.whiskerLeft R' adjL.unit ≫ eqToHom e).app X ≫ φ) =
        (fun φ => adjL.unit.app (R'.obj X) ≫ φ) ∘ fun φ : _ ⟶
          (mapHomotopyCategory (fullSubcategory C Q).ι).obj s => (eqToHom e).app X ≫ φ :=
      funext fun φ => Category.assoc _ _ _
    rw [key]
    exact (bijective_unit_comp adjL hQ (R'.obj X) s).comp
      ⟨fun φ ψ h => (cancel_epi _).1 h, fun φ => ⟨inv ((eqToHom e).app X) ≫ φ, by simp⟩⟩

section Roofs

variable [Preadditive C.HomotopyCategory] {r y t : C.HomotopyCategory} {u : r ⟶ y}

/-- Let `u : r ⟶ y` be the truncation of `r` to `C≤0`. A map from an object `t` of `C≥0` to `y`
lifts to `r` on an object of `C≥0` with a map to `t` that is an epimorphism for maps to `C≤0`. -/
private theorem IsTStructure.exists_lift (hC : IsStable C) (h : IsTStructure P Q) (hy : Q y)
    (hu : ∀ w, Q w → Function.Bijective fun φ : y ⟶ w => u ≫ φ) (ht : P t) (τ : t ⟶ y) :
    ∃ (v : C.HomotopyCategory) (β : v ⟶ t) (b : v ⟶ r), P v ∧ b ≫ u = β ≫ τ ∧
      ∀ w, Q w → ∀ φ : t ⟶ w, β ≫ φ = 0 → φ = 0 := by
  induction r using SSet.HomotopyCategory.rec with | mk r => ?_
  induction t using SSet.HomotopyCategory.rec with | mk t => ?_
  induction y using SSet.HomotopyCategory.rec with | mk y => ?_
  have hp := h.isTruncationPair_left hC
  have hq := h.isTruncationPair_right hC
  obtain ⟨t₁, c, i, j, hij, ht₁, hc⟩ := hq.exists_hasFiberSequence r
  obtain ⟨e, he⟩ := (hu _ hc).2 (homMk j)
  obtain ⟨e', he'⟩ := (hq.bijective_homMk_comp hC hij ht₁ hc hy).2 u
  dsimp only at he he'
  have hee : e ≫ e' = 𝟙 (mk y) := (hu _ hy).1 (by
    dsimp only
    rw [← Category.assoc, he, Category.comp_id]
    exact he')
  obtain ⟨c', δ, hδ, hs⟩ := hij.exists_rotate hC
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Edge t c', homMk ρ = (τ ≫ e) ≫ homMk δ :=
    exists_edge_of_homotopyCategory_hom ((τ ≫ e) ≫ homMk δ)
  obtain ⟨v, β, hβ⟩ := hC.exists_hasFiberSequence_left ρ
  obtain ⟨b, hb⟩ := hδ.exists_comp_eq (φ := homMk β ≫ τ ≫ e) (by
    rw [Category.assoc, ← hρ, hβ.comp_eq_zero])
  have hc' : shift P 1 (mk c') := (hs.shift_one_iff hC h.1).2 (h.2.2.2.1.1 _ ht₁)
  obtain ⟨d, k, hk, hd⟩ := hβ.exists_rotate_back hC
  refine ⟨mk v, homMk β, b, hp.left_of_hasFiberSequence hC hk ((hd.shift_one_iff hC h.1).1 hc') ht,
    ?_, fun w hw φ hφ => ?_⟩
  · calc b ≫ u = b ≫ homMk j ≫ e' := congrArg _ he'.symm
      _ = homMk β ≫ τ := by rw [← Category.assoc, hb, Category.assoc, Category.assoc, hee,
        Category.comp_id]
  · induction w using SSet.HomotopyCategory.rec with | mk w => ?_
    obtain ⟨χ, rfl⟩ := hβ.exists_eq_comp hC hφ
    have := hq.subsingleton_hom hc' hw
    rw [Subsingleton.elim χ 0, Limits.comp_zero]

/-- Let `u : r ⟶ y` be the truncation of `r` to `C≤0`. If a map from an object `v` of `C≥0` to `r`
is zero in `y`, then it is zero on an object of `C≥0` with a map to `v` that is an epimorphism for
maps to `C≤0`. -/
private theorem IsTStructure.exists_comp_eq_zero (hC : IsStable C) (h : IsTStructure P Q)
    (hu : ∀ w, Q w → Function.Bijective fun φ : y ⟶ w => u ≫ φ) {v : C.HomotopyCategory}
    (hv : P v) {m : v ⟶ r} (hm : m ≫ u = 0) :
    ∃ (w : C.HomotopyCategory) (γ : w ⟶ v), P w ∧ γ ≫ m = 0 ∧
      ∀ w, Q w → ∀ φ : v ⟶ w, γ ≫ φ = 0 → φ = 0 := by
  induction r using SSet.HomotopyCategory.rec with | mk r => ?_
  induction v using SSet.HomotopyCategory.rec with | mk v => ?_
  have hq := h.isTruncationPair_right hC
  obtain ⟨t, c, i, j, hij, ht, hc⟩ := hq.exists_hasFiberSequence r
  obtain ⟨e, he⟩ := (hu _ hc).2 (homMk j)
  dsimp only at he
  obtain ⟨k, rfl⟩ := hij.exists_comp_eq (φ := m) (by
    rw [← he, ← Category.assoc, hm, Limits.zero_comp])
  obtain ⟨k, rfl⟩ : ∃ l : Edge v t, homMk l = k := exists_edge_of_homotopyCategory_hom k
  obtain ⟨w, γ, hγ⟩ := hC.exists_hasFiberSequence_left k
  obtain ⟨d, l, hl, hd⟩ := hγ.exists_rotate_back hC
  refine ⟨mk w, homMk γ, (h.isTruncationPair_left hC).left_of_hasFiberSequence hC hl
    ((hd.shift_one_iff hC h.1).1 ht) hv, ?_, fun w hw φ hφ => ?_⟩
  · rw [← Category.assoc, hγ.comp_eq_zero, Limits.zero_comp]
  · induction w using SSet.HomotopyCategory.rec with | mk w => ?_
    obtain ⟨χ, rfl⟩ := hγ.exists_eq_comp hC hφ
    have := hq.subsingleton_hom ht hw
    rw [Subsingleton.elim χ 0, Limits.comp_zero]

end Roofs

/-- **The functor to the heart is exact.** Let `π₀` be the truncation to `C≥0` followed by the
truncation to `C≤0`, and let `E` be an equivalence from the homotopy category of the heart to an
abelian category. A fiber sequence `a ⟶ x ⟶ b` gives an exact sequence `π₀ a ⟶ π₀ x ⟶ π₀ b`. -/
theorem IsDoubleTruncation.exact (hC : IsStable C) (h : IsTStructure P Q)
    {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})} (hπ : IsDoubleTruncation P Q π₀)
    {A : Type w} [Category.{v} A] [Abelian A]
    (E : (fullSubcategory C (P ⊓ Q) : SSet.{u}).HomotopyCategory ⥤ A) [E.IsEquivalence]
    {a x b : C _⦋0⦌} {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g) :
    (ComposableArrows.mk₂ ((mapHomotopyCategory π₀ ⋙ E).map (homMk f))
      ((mapHomotopyCategory π₀ ⋙ E).map (homMk g))).Exact := by
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  obtain ⟨hJ⟩ := (isFullyFaithful_fullSubcategory_ι (P ⊓ Q)).ordinary
  obtain ⟨R, ε, u, hR, hε, hu⟩ := hπ.exists_roof
  have hJobj (X) : (P ⊓ Q) ((mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι).obj X) := by
    induction X using SSet.HomotopyCategory.rec with
    | mk x => exact (mem_fullSubcategory_obj_zero _ _).1 x.2
  have hJ' (c : C _⦋0⦌) (hc : (P ⊓ Q) (mk c)) :
      ∃ X, (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι).obj X = mk c :=
    ⟨mk ⟨c, (mem_fullSubcategory_obj_zero _ _).2 hc⟩, rfl⟩
  generalize mapHomotopyCategory π₀ = F at *
  generalize mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι = J at *
  have := hJ.full
  have := hJ.faithful
  let := Preadditive.ofFullyFaithful hJ
  have hR₀ (X Y : C.HomotopyCategory) : R.map (0 : X ⟶ Y) = 0 := (hε Y _ (hR X)).1 (by
    simp [ε.naturality (0 : X ⟶ Y)])
  have hF₀ (X Y : C.HomotopyCategory) : F.map (0 : X ⟶ Y) = 0 := J.map_injective
    ((hu X _ (hJobj _).2).1 (by simpa [hR₀] using (u.naturality (0 : X ⟶ Y)).symm))
  have w : F.map (homMk f) ≫ F.map (homMk g) = 0 := by
    rw [← F.map_comp, hfg.comp_eq_zero, hF₀]
  refine ComposableArrows.exact₂_mk _ (by
    change E.map (F.map (homMk f)) ≫ E.map (F.map (homMk g)) = 0
    rw [← E.map_comp, w, E.map_zero]) ?_
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T' τ' hτ'
  change τ' ≫ E.map (F.map (homMk g)) = 0 at hτ'
  -- We replace the test object by an object of the heart.
  obtain ⟨τ, hτ⟩ := E.map_surjective ((E.objObjPreimageIso T').hom ≫ τ')
  have hτ₀ : τ ≫ F.map (homMk g) = 0 := E.map_injective (by
    rw [E.map_comp, hτ, Category.assoc, hτ', Limits.comp_zero, E.map_zero])
  suffices ∃ (W : _) (p : W ⟶ E.objPreimage T') (_ : Epi p) (y : W ⟶ F.obj (mk a)),
      p ≫ τ = y ≫ F.map (homMk f) by
    obtain ⟨W, p, _, y, hy⟩ := this
    refine ⟨E.obj W, E.map p ≫ (E.objObjPreimageIso T').hom, inferInstance, E.map y, ?_⟩
    change _ = E.map y ≫ E.map (F.map (homMk f))
    rw [Category.assoc, ← hτ, ← E.map_comp, ← E.map_comp, hy]
  obtain ⟨V, β, m, hV, hm, hβ⟩ := h.exists_lift hC (hJobj _).2 (hu (mk x))
    (hJobj (E.objPreimage T')).1 (J.map τ)
  obtain ⟨W, γ, hW, hγm, hγ⟩ := h.exists_comp_eq_zero hC (hu (mk b)) hV (m := m ≫ R.map (homMk g))
    (by
      have := u.naturality (homMk g)
      dsimp at this
      rw [Category.assoc, this, reassoc_of% hm, ← J.map_comp, hτ₀, J.map_zero, Limits.comp_zero])
  induction W using SSet.HomotopyCategory.rec with | mk W => ?_
  have hεf := ε.naturality (homMk f)
  have hεg := ε.naturality (homMk g)
  dsimp at hεf hεg
  obtain ⟨l, hl⟩ := hfg.exists_comp_eq (φ := (γ ≫ m) ≫ ε.app (mk x)) (by
    have := congrArg (· ≫ ε.app (mk b)) hγm
    simp only [Category.assoc, hεg, Limits.zero_comp] at this
    simpa only [Category.assoc] using this)
  obtain ⟨n, hn⟩ := (hε (mk a) _ hW).2 l
  dsimp only at hn
  have hnf : n ≫ R.map (homMk f) = γ ≫ m := (hε (mk x) _ hW).1 (by
    dsimp only
    rw [Category.assoc, hεf, ← Category.assoc, hn, hl])
  obtain ⟨t, c, i, j, hij, ht, hc⟩ := (h.isTruncationPair_right hC).exists_hasFiberSequence W
  have hjc (w : C.HomotopyCategory) (hw : Q w) :
      Function.Bijective fun φ : mk c ⟶ w => homMk j ≫ φ := by
    induction w using SSet.HomotopyCategory.rec with
    | mk w => exact (h.isTruncationPair_right hC).bijective_homMk_comp hC hij ht hc hw
  obtain ⟨c', hc'⟩ := hJ' c ⟨h.left_cofiber hC hij (h.2.2.2.1.1 _ ht) hW, hc⟩
  generalize homMk j = j' at hjc
  revert j'
  rw [← hc']
  intro j hjc
  obtain ⟨p', hp⟩ := (hjc _ (hJobj (E.objPreimage T')).2).2 (γ ≫ β)
  obtain ⟨p, rfl⟩ := J.map_surjective p'
  obtain ⟨y', hy⟩ := (hjc _ (hJobj (F.obj (mk a))).2).2 (n ≫ u.app (mk a))
  obtain ⟨y, rfl⟩ := J.map_surjective y'
  dsimp only at hp hy
  have huf := u.naturality (homMk f)
  dsimp at huf
  refine ⟨c', p, Preadditive.epi_of_cancel_zero _ fun {Z} s hs => ?_, y, J.map_injective
    ((hjc _ (hJobj _).2).1 ?_)⟩
  · refine J.map_injective
      ((hβ _ (hJobj Z).2 _ (hγ _ (hJobj Z).2 _ ?_)).trans (J.map_zero _ _).symm)
    rw [← Category.assoc, ← hp, Category.assoc, ← J.map_comp, hs, J.map_zero, Limits.comp_zero]
  · dsimp only
    rw [J.map_comp, J.map_comp, ← Category.assoc, hp, ← Category.assoc, hy, Category.assoc, ← hm,
      Category.assoc, ← huf, ← Category.assoc, ← Category.assoc, hnf]

end HigherAlgebra.Stable
