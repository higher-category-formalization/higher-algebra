module

public import HigherAlgebra.Stable.ExtVanishing
public import HigherAlgebra.Stable.LeftCompleteFunctors
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Limits.FullyFaithfulFiniteColimits
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.BoundedFullyFaithful
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.TruncationSequence

/-!
# Fully faithful t-exact functors between left complete stable quasicategories

Let `C` and `D` be stable quasicategories with left complete t-structures and let `F` be a t-exact
functor from `C` to `D`. Suppose that every object of `C` lies in `C≥n` for some `n`. We give a
criterion for `F` to be fully faithful, and we compute the essential image of a fully faithful `F`
whose essential image contains the heart of `D`.

The criterion uses a class of cells in `C≥0` as in
`HigherAlgebra.Stable.IsTExact.bijective_map_of_cells`, which gives the statement for the homotopy
category and for targets that are bounded above. The objects of `C` that are bounded above form a
stable subcategory, and an exact functor on a stable quasicategory is fully faithful if the functor
of homotopy categories is. The step to all objects uses the towers of truncations.

The essential image of a fully faithful exact functor is closed under extensions. So it contains
all bounded objects if it contains the heart, and then all objects of `D≥n`, because their
truncations are bounded.

## Main results

* `HigherAlgebra.Stable.IsTExact.isFullyFaithful_of_cells`
* `HigherAlgebra.Stable.IsTExact.essImage_iff_exists_shift`
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {P Q K : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory}
  {F : C ⟶ D}

/-- **Full faithfulness of t-exact functors.** Let `F` be a t-exact functor between stable
quasicategories with left complete t-structures, and suppose that each object of `C`
lies in `C≥n` for some `n`. Let `K` be a class of objects of `C≥0`, called cells, such that every
object of `C≥0` has a map from a cell whose cofiber is in `C≥1`. Suppose that `F` is bijective on
the maps from a cell to an object of the heart and that all extensions of positive degree of a cell
by an object of the heart vanish, both in `C` and after applying `F`. Then `F` is fully
faithful. -/
theorem IsTExact.isFullyFaithful_of_cells (hF : IsTExact P Q P' Q' F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    (hc : IsLeftComplete Q) (hc' : IsLeftComplete Q') (hb : ∀ X, ∃ n, shift P n X) (hK : K ≤ P)
    (hcell : ∀ x : C _⦋0⦌, P (mk x) → ∃ (k z : C _⦋0⦌) (f : Edge k x) (g : Edge x z),
      HasFiberSequence f g ∧ K (mk k) ∧ shift P 1 (mk z))
    (hheart : ∀ X Y, K X → (P ⊓ Q) Y →
      Function.Bijective ((mapHomotopyCategory F).map : (X ⟶ Y) → _))
    (hext : ∀ X Y, K X → (P ⊓ Q) Y → ∀ n > 0, ExtVanishes n X Y)
    (hext' : ∀ X Y, K X → (P ⊓ Q) Y → ∀ n > 0,
      ExtVanishes n ((mapHomotopyCategory F).obj X) ((mapHomotopyCategory F).obj Y)) :
    SimplicialMap.IsFullyFaithful F := by
  refine hF.isFullyFaithful_of_isLeftComplete hC hD h h' hc hc' ?_
  let B := fullSubcategory C (bounded Q)
  have hQ := h.isClosedUnderFiberSequences_bounded_right hC
  have hB : IsStable (B : SSet.{u}) := hQ.isStable_fullSubcategory hC
  have key (X Y : (B : SSet.{u}).HomotopyCategory) :
      Function.Bijective ((mapHomotopyCategory (B.ι ≫ F)).map : (X ⟶ Y) → _) := by
    rw [mapHomotopyCategory_comp_eq_comp]
    obtain ⟨n, hX⟩ := hb ((mapHomotopyCategory B.ι).obj X)
    obtain ⟨m, hY⟩ := mapHomotopyCategory_fullSubcategory_ι_obj_mem (P := bounded Q) Y
    exact (hF.bijective_map_of_cells hC hD h h' hK hcell hheart hext hext' hX hY).comp
      (isFullyFaithful_fullSubcategory_ι (bounded Q)).ordinary.some.homEquiv.bijective
  have : (mapHomotopyCategory (B.ι ≫ F)).Full := ⟨(key _ _).2⟩
  have : (mapHomotopyCategory (B.ι ≫ F)).Faithful := ⟨fun h ↦ (key _ _).1 h⟩
  exact isFullyFaithful_of_preservesFiniteColimits hB.admitsFiniteColimits
    ((preservesFiniteColimits_iff_isExact hB hD).2 ((hQ.isExact_ι hC).comp hF.1))

section EssentialImage

/-- The essential image of an exact functor that is full on homotopy categories is closed under
extensions. -/
theorem IsExact.essImage_of_hasFiberSequence (hC : IsStable C) (hD : IsStable D) (hF : IsExact F)
    [(mapHomotopyCategory F).Full] {a x b : D _⦋0⦌} {f : Edge a x} {g : Edge x b}
    (hfg : HasFiberSequence f g) (ha : (mapHomotopyCategory F).essImage (mk a))
    (hb : (mapHomotopyCategory F).essImage (mk b)) : (mapHomotopyCategory F).essImage (mk x) := by
  obtain ⟨c, k, ⟨σ, z, p, q, hσ, hs⟩, hc⟩ := hfg.exists_rotate hD
  obtain ⟨A, ⟨i⟩⟩ := ha
  obtain ⟨B, ⟨j⟩⟩ := hb
  induction A using SSet.HomotopyCategory.rec with | mk a' => ?_
  induction B using SSet.HomotopyCategory.rec with | mk b' => ?_
  obtain ⟨c', hc'⟩ := hC.exists_isSuspension a'
  obtain ⟨(l : (mapHomotopyCategory F).obj (mk c') ≅ mk c)⟩ :=
    (hc'.map hC hD hF).nonempty_iso_right hD hc i
  obtain ⟨φ, hφ⟩ := (mapHomotopyCategory F).map_surjective (j.hom ≫ homMk k ≫ l.inv)
  obtain ⟨m, rfl⟩ : ∃ m : Edge b' c', homMk m = φ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨u, n, hn⟩ := hC.exists_hasFiberSequence_left m
  obtain ⟨τ, z', p', q', hτ, ht⟩ := hn.map hF
  have hm : (mapHomotopyCategory F).map (homMk m) ≫ l.hom = j.hom ≫ homMk k := by
    rw [hφ, Category.assoc, Category.assoc, l.inv_hom_id, Category.comp_id]
  obtain ⟨r⟩ := nonempty_iso_of_isFiberSequence hτ hσ ht hs j l hm
  exact ⟨mk u, ⟨r⟩⟩

variable [(mapHomotopyCategory F).Full]

/-- If the essential image of an exact functor contains the heart, then it contains all bounded
objects. -/
private theorem IsExact.essImage_of_bounded (hC : IsStable C) (hD : IsStable D) (hF : IsExact F)
    (h' : IsTStructure P' Q') (hheart : P' ⊓ Q' ≤ (mapHomotopyCategory F).essImage) (m : ℤ) (d : ℕ)
    {y : D _⦋0⦌} (hy : shift P' (m + 1 - d) (mk y)) (hy' : shift Q' m (mk y)) :
    (mapHomotopyCategory F).essImage (mk y) := by
  induction d generalizing y with
  | zero =>
    obtain ⟨z, hz⟩ := hC.1
    obtain ⟨i⟩ := nonempty_iso_of_isZero (hF.isZero_app hz)
      (h'.isZero hD (by lia : m < m + 1 - (0 : ℕ)) hy hy')
    exact ⟨mk z, ⟨i⟩⟩
  | succ d ih =>
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = m + 1 - (d + 1 : ℕ) := ⟨_, rfl⟩
    rw [← hn] at hy
    obtain ⟨a, c, f, g, hfg, ha, hc⟩ :=
      (h'.isTruncationPair_add_one hD n).exists_hasFiberSequence y
    refine hF.essImage_of_hasFiberSequence hC hD hfg
      (ih (by rwa [show m + 1 - (d : ℤ) = n + 1 by lia])
        (h'.shift_right_first hD hfg hy' (h'.shift_right_mono hD (by lia) _ hc))) ?_
    have hc' : shift P' n (mk c) := by
      have := h'.shift_last hD (n := n - 1) hfg (h'.shift_le_shift hD (by lia) _ ha)
        (by rwa [sub_add_cancel])
      rwa [sub_add_cancel] at this
    obtain ⟨s, hs, hs'⟩ := hD.exists_isSuspensionFamily c (0 + n)
    rw [← hs', hs.shift_iff hD] at hc hc'
    · obtain ⟨X, ⟨i⟩⟩ := hheart _ ⟨hc', hc⟩
      induction X using SSet.HomotopyCategory.rec with | mk x => ?_
      obtain ⟨u, hu, rfl⟩ := hC.exists_isSuspensionFamily x 0
      obtain ⟨j⟩ := (hu.map hC hD hF).nonempty_iso hD hs (m := 0) (n := 0) ⟨i⟩ n
      exact ⟨mk (u (0 + n)), ⟨j ≪≫ eqToIso (congrArg mk hs')⟩⟩
    · exact h'.1
    · exact h'.2.1

omit [(mapHomotopyCategory F).Full] in
/-- **The essential image of a fully faithful t-exact functor.** Let `F` be a fully faithful t-exact
functor between stable quasicategories with left complete t-structures. Suppose that each object of
`C` lies in `C≥n` for some `n` and that every object of the heart of `D` is in the essential image.
Then the essential image consists of the objects that lie in `D≥n` for some `n`. -/
theorem IsTExact.essImage_iff_exists_shift (hF : IsTExact P Q P' Q' F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    (hc : IsLeftComplete Q) (hc' : IsLeftComplete Q') (hb : ∀ X, ∃ n, shift P n X)
    (hf : SimplicialMap.IsFullyFaithful F) (hheart : P' ⊓ Q' ≤ (mapHomotopyCategory F).essImage)
    (Y : D.HomotopyCategory) : (mapHomotopyCategory F).essImage Y ↔ ∃ n, shift P' n Y := by
  constructor
  · rintro ⟨X, ⟨i⟩⟩
    obtain ⟨n, hn⟩ := hb X
    induction X using SSet.HomotopyCategory.rec
    exact ⟨n, (isClosedUnderIsomorphisms_shift hD h'.1 n).of_iso i (hF.shift_left hC hD h'.1 hn)⟩
  · rintro ⟨n, hn⟩
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    have := hf.ordinary.some.full
    refine hF.essImage_of_isLeftComplete hC hD h h' hc hc' hf fun m b g hg ↦ ?_
    obtain ⟨a, f, hfg⟩ := hD.exists_hasFiberSequence_left g
    have ha := (h'.isTruncationPair_add_one hD m).left_of_isLocalizationMorphism hD hfg hg
    -- The truncation of an object of `D≥n` is bounded.
    have hb := h'.shift_last hD (n := min (n - 1) (m + 1)) hfg
      (h'.shift_le_shift hD (min_le_right _ _) _ ha) (h'.shift_le_shift hD (by lia) _ hn)
    exact hF.1.essImage_of_bounded hC hD h' hheart m (m - min (n - 1) (m + 1)).toNat.succ
      (h'.shift_le_shift hD (by lia) _ hb) hg.prop_target

end EssentialImage

end HigherAlgebra.Stable
