module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.TruncationPair
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.HomExactness
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.TExactFunctor
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import Mathlib.CategoryTheory.Localization.Bousfield

/-!
# Right t-exact functors and truncation

Let `G : C ⟶ D` be an exact functor between stable quasicategories with t-structures, and suppose
that `G` sends `C≥0` to `D≥0`. For an object `x` of `C` the map `x ⟶ τ≤0 x` has its fiber in `C≥1`.
Its image under `G` has its fiber in `D≥1`, and so it is an isomorphism after truncation to `D≤0`.
Hence `τ≤0 (G x)` and `τ≤0 (G (τ≤0 x))` are naturally isomorphic. We prove this for every functor in
place of `τ≤0 ∘ G` that inverts the maps with fiber in `C≥1`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory HigherAlgebra.Quasicategories
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- Let `(A, B)` be a truncation pair and `a ⟶ x ⟶ b` a fiber sequence with `a` in `A`. Then
composition with `x ⟶ b` is bijective on the maps to objects of `B`. -/
private theorem IsTruncationPair.bijective_homMk_comp_of_left
    {A B : ObjectProperty C.HomotopyCategory} (hC : IsStable C) (h : IsTruncationPair A B)
    {a b x : C _⦋0⦌} {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g) (ha : A (mk a))
    {W : C.HomotopyCategory} (hW : B W) :
    Function.Bijective fun φ : mk b ⟶ W ↦ homMk g ≫ φ := by
  induction W using SSet.HomotopyCategory.rec with | mk w => ?_
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  refine ⟨fun φ ψ hφ ↦ sub_eq_zero.1 (hfg.eq_zero_of_homMk_comp_eq_zero hC (t := w)
    (fun c hc ↦ h.subsingleton_hom (h.left_of_isSuspension hc ha) hW) ?_), fun φ ↦
      hfg.exists_eq_comp hC ?_⟩
  · rw [Preadditive.comp_sub]
    exact sub_eq_zero.2 hφ
  · have := h.subsingleton_hom ha hW
    exact Subsingleton.elim _ _

variable {P Q : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory}
  {G : C ⟶ D} {τ : C ⟶ (fullSubcategory C Q : SSet.{u})}
  {τ' : D ⟶ (fullSubcategory D Q' : SSet.{u})}

/-- Let `(P, Q)` be a t-structure and `τ` the truncation to `Q`. Let `L` be a functor on the
homotopy category that sends `x ⟶ b` to an isomorphism for every fiber sequence `a ⟶ x ⟶ b` with
`a` in `shift P 1`. Then `L x` and `L (τ x)` are naturally isomorphic. -/
theorem IsTStructure.nonempty_iso_truncation_comp (hC : IsStable C) (h : IsTStructure P Q)
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι) {E : Type*} [Category* E]
    (L : C.HomotopyCategory ⥤ E) (hL : ∀ {a x b : C _⦋0⦌} {f : Edge a x} {g : Edge x b},
      HasFiberSequence f g → shift P 1 (mk a) → IsIso (L.map (homMk g))) :
    Nonempty (L ≅ mapHomotopyCategory (τ ≫ (fullSubcategory C Q).ι) ⋙ L) := by
  obtain ⟨adj⟩ := hτ.nonempty_adjunction
  have : IsIso (Functor.whiskerRight adj.unit L) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    obtain ⟨a, b, f, g, hfg, ha, hb⟩ := (h.isTruncationPair_right hC).exists_hasFiberSequence x
    have h₁ : IsIso ((mapHomotopyCategory τ).map (homMk g)) :=
      (ObjectProperty.isLocal_iff_isIso_map adj _).1 fun _ ⟨W, hW⟩ ↦
        hW ▸ (h.isTruncationPair_right hC).bijective_homMk_comp hC hfg ha hb
          (mapHomotopyCategory_fullSubcategory_ι_obj_mem W)
    have h₂ : IsIso (L.map (homMk g)) := hL hfg ha
    obtain ⟨b', hb'⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq hb
    have h₃ : IsIso (adj.unit.app (mk b)) := hb' ▸ inferInstance
    have e := congrArg L.map (adj.unit.naturality (homMk g))
    rw [L.map_comp, L.map_comp] at e
    have h₄ : IsIso (L.map (adj.unit.app (mk x)) ≫ L.map ((mapHomotopyCategory τ ⋙
        mapHomotopyCategory (fullSubcategory C Q).ι).map (homMk g))) := by
      rw [← e]
      exact inferInstanceAs (IsIso (L.map (homMk g) ≫ L.map (adj.unit.app (mk b))))
    have h₅ : IsIso (L.map ((mapHomotopyCategory τ ⋙
        mapHomotopyCategory (fullSubcategory C Q).ι).map (homMk g))) :=
      inferInstanceAs (IsIso (L.map ((mapHomotopyCategory (fullSubcategory C Q).ι).map
        ((mapHomotopyCategory τ).map (homMk g)))))
    exact IsIso.of_isIso_comp_right (L.map (adj.unit.app (mk x)))
      (L.map ((mapHomotopyCategory τ ⋙ mapHomotopyCategory (fullSubcategory C Q).ι).map
        (homMk g)))
  rw [mapHomotopyCategory_comp_eq_comp]
  exact ⟨asIso (Functor.whiskerRight adj.unit L)⟩

/-- Let `G` be an exact functor between stable quasicategories with t-structures `(P, Q)` and
`(P', Q')`, and suppose that `G` sends `P` to `P'`. Let `τ` and `τ'` be the truncations to `Q` and
`Q'`. Then `τ' (G x)` and `τ' (G (τ x))` are naturally isomorphic. -/
theorem IsTStructure.nonempty_truncation_comp_iso (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q') (hG : IsExact G)
    (hGP : ∀ X, P X → P' ((mapHomotopyCategory G).obj X))
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι)
    (hτ' : IsQuasicategoryLeftAdjoint τ' (fullSubcategory D Q').ι) :
    Nonempty (mapHomotopyCategory (G ≫ τ' ≫ (fullSubcategory D Q').ι) ≅
      mapHomotopyCategory ((τ ≫ (fullSubcategory C Q).ι) ≫ G ≫ τ' ≫ (fullSubcategory D Q').ι)) := by
  obtain ⟨adj⟩ := hτ'.nonempty_adjunction
  obtain ⟨i⟩ := h.nonempty_iso_truncation_comp hC hτ
    (mapHomotopyCategory G ⋙ mapHomotopyCategory τ') fun {_ _ _ _ g} hfg ha ↦ by
      refine (ObjectProperty.isLocal_iff_isIso_map adj
        ((mapHomotopyCategory G).map (homMk g))).1 fun _ ⟨W, hW⟩ ↦ hW ▸ ?_
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact (h'.isTruncationPair_right hD).bijective_homMk_comp_of_left hD (hfg.map hG)
        ((restrictsTo_iff_map_objects _ _ _).1
          ((restrictsTo_suspension_shifts_iff hC hD hG P P').1 hGP 1) _ ha)
          (mapHomotopyCategory_fullSubcategory_ι_obj_mem W)
  simp only [mapHomotopyCategory_comp_eq_comp] at i ⊢
  exact ⟨Functor.isoWhiskerRight i (mapHomotopyCategory (fullSubcategory D Q').ι)⟩

end HigherAlgebra.Stable
