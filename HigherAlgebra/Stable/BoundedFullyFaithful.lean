module

public import HigherAlgebra.Stable.ExtVanishing
public import HigherAlgebra.Stable.TExact
public import HigherAlgebra.Stable.FiberSequences
public import HigherAlgebra.Stable.TStructure
import HigherAlgebra.CategoryTheory.BijectiveOnMaps
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.TriangulatedTStructure
import HigherAlgebra.Triangulated.FullyFaithfulOnBounded

/-!
# Full faithfulness of t-exact functors on bounded objects

Let `C` and `D` be stable quasicategories with t-structures and let `F` be an exact functor from `C`
to `D` that is t-exact. We give a criterion for `F` to be bijective on the maps `x ⟶ y` in the
homotopy category, where `x` is in `C≥n` and `y` is in `C≤m` for some `n` and `m`.

The criterion uses a class `K` of objects of `C≥0`, called cells, such that every object of `C≥0`
has a map from a cell whose cofiber is in `C≥1`. It is enough that `F` is
bijective on the maps from the cells to the heart, and that all extensions of positive degree of a
cell by an object of the heart vanish, both in `C` and after applying `F`.

## Main result

* `HigherAlgebra.Stable.IsTExact.bijective_map_of_cells`
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open HigherAlgebra.Triangulated
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

variable {P Q K : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory}

/-- **Full faithfulness on bounded objects.** Let `F` be a t-exact functor between stable
quasicategories with t-structures. Let `K` be a class of objects of `C≥0`, called
cells, such that every object of `C≥0` has a map from a cell whose cofiber is in `C≥1`. Suppose that
`F` is bijective on the maps from a cell to an object of the heart and that all extensions of
positive degree of a cell by an object of the heart vanish, both in `C` and after applying `F`. Then
`F` is bijective on the maps `x ⟶ y` for all `x` in `C≥n` and all `y` in `C≤m`. -/
theorem IsTExact.bijective_map_of_cells {F : C ⟶ D} (hF : IsTExact P Q P' Q' F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q') (hK : K ≤ P)
    (hcell : ∀ x : C _⦋0⦌, P (mk x) → ∃ (k z : C _⦋0⦌) (f : Edge k x) (g : Edge x z),
      HasFiberSequence f g ∧ K (mk k) ∧ shift P 1 (mk z))
    (hheart : ∀ X Y, K X → (P ⊓ Q) Y →
      Function.Bijective ((mapHomotopyCategory F).map : (X ⟶ Y) → _))
    (hext : ∀ X Y, K X → (P ⊓ Q) Y → ∀ n > 0, ExtVanishes n X Y)
    (hext' : ∀ X Y, K X → (P ⊓ Q) Y → ∀ n > 0,
      ExtVanishes n ((mapHomotopyCategory F).obj X) ((mapHomotopyCategory F).obj Y))
    {X Y : C.HomotopyCategory} {n m : ℤ} (hX : shift P n X) (hY : shift Q m Y) :
    Function.Bijective ((mapHomotopyCategory F).map : (X ⟶ Y) → _) := by
  obtain ⟨σ, _, _, _, e, _, _, hσ, _, H⟩ := hC.exists_isSuspensionTriangulation_hasShift
  obtain ⟨σ', _, _, _, e', _, _, hσ', _, H'⟩ := hD.exists_isSuspensionTriangulation_hasShift
  obtain ⟨t, ht, ht', htn⟩ := H.exists_tStructure hC hσ h
  obtain ⟨s, hs, hs', hsn⟩ := H'.exists_tStructure hD hσ' h'
  have hS (x y : C _⦋0⦌) (h : IsSuspension x y) := h.nonempty_iso_shift hC hσ e
  have hle (X : C.HomotopyCategory) (n : ℤ) : t.IsLE X n ↔ shift P (-n) X := by
    rw [← t.le_iff_isLE, ← (htn (-n)).1, neg_neg]
  have hge (X : C.HomotopyCategory) (n : ℤ) : t.IsGE X n ↔ shift Q (-n) X := by
    rw [← t.ge_iff_isGE, ← (htn (-n)).2, neg_neg]
  have hle' (X : D.HomotopyCategory) (n : ℤ) : s.IsLE X n ↔ shift P' (-n) X := by
    rw [← s.le_iff_isLE, ← (hsn (-n)).1, neg_neg]
  have hge' (X : D.HomotopyCategory) (n : ℤ) : s.IsGE X n ↔ shift Q' (-n) X := by
    rw [← s.ge_iff_isGE, ← (hsn (-n)).2, neg_neg]
  have : t.IsLE X (-n) := (hle _ _).2 (by rwa [neg_neg])
  have : t.IsGE Y (-m) := (hge _ _).2 (by rwa [neg_neg])
  refine bijective_map_of_isLE_of_isGE (t := t) (t' := s) (n := -n) (m := -m) K (fun T hT ↦ ?_)
    (fun X n hX ↦ (hle' _ _).2 (by
      induction X using SSet.HomotopyCategory.rec
      exact hF.shift_left hC hD h'.1 ((hle _ _).1 hX)))
    (fun X n hX ↦ (hge' _ _).2 (by
      induction X using SSet.HomotopyCategory.rec
      exact hF.shift_right hC hD h'.2.1 ((hge _ _).1 hX)))
    (fun X hX ↦ (t.le_iff_isLE X 0).1 (ht ▸ hK X hX)) (fun X hX ↦ ?_) fun X Y hX hY a b hab ↦ ?_
  · obtain ⟨X, Y, Z, f, g, δ⟩ := T
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    induction Z using SSet.HomotopyCategory.rec with | mk z => ?_
    obtain ⟨a, b, hab, rfl, rfl⟩ := (H.exists_distinguished_iff hC hσ f g).1 ⟨δ, hT⟩
    exact (H'.exists_distinguished_iff hD hσ' _ _).2 ⟨_, _, hab.map hF.1, rfl, rfl⟩
  · induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    obtain ⟨k, z, f, g, hfg, hk, hz⟩ := hcell x (by rwa [← ht, t.le_iff_isLE])
    obtain ⟨δ, hδ⟩ := (H.exists_distinguished_iff hC hσ _ _).2 ⟨f, g, hfg, rfl, rfl⟩
    exact ⟨mk k, mk z, homMk f, homMk g, δ, hk, (hle _ _).2 (by rwa [neg_neg]), hδ⟩
  · rw [t.mem_heart_iff, ← t.le_iff_isLE, ← t.ge_iff_isGE, ht, ht'] at hY
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    obtain ⟨u, hu, rfl⟩ := hC.exists_isSuspensionFamily x 0
    obtain ⟨v, hv, rfl⟩ := hC.exists_isSuspensionFamily y 0
    refine (bijective_map_iff_of_iso _ (hu.nonempty_iso_shift hS 0 a).some
      (hv.nonempty_iso_shift hS 0 b).some).1 ?_
    obtain rfl | hab := hab.eq_or_lt
    · exact (hF.1.bijective_map_iff_of_isSuspensionFamily hC hD hu hv 0 0 a).1 (hheart _ _ hX hY)
    · have hb : 0 + (b - a) + a = 0 + b := by lia
      have h₁ := (extVanishes_iff hC hu hv ⟨Iso.refl _⟩ ⟨Iso.refl _⟩).1
        (hext _ _ hX hY (b - a) (by lia))
      have h₂ := (extVanishes_iff hD (hu.map hC hD hF.1) (hv.map hC hD hF.1) ⟨Iso.refl _⟩
        ⟨Iso.refl _⟩).1 (hext' _ _ hX hY (b - a) (by lia))
      rw [hu.subsingleton_iff hC hv _ _ a, hb] at h₁
      rw [(hu.map hC hD hF.1).subsingleton_iff hD (hv.map hC hD hF.1) _ _ a, hb] at h₂
      exact ⟨Function.injective_of_subsingleton _, fun f ↦ ⟨0, h₂.elim _ _⟩⟩

end HigherAlgebra.Stable
