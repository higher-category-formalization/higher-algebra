module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.HeartFunctors
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Preadditive.FullyFaithful
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.HeartExactness
import HigherAlgebra.Stable.TriangulatedTStructure
import HigherAlgebra.Triangulated.HomologicalHeart
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Exactness of the functor between hearts

Let `F : D ⟶ C` be an exact functor between stable quasicategories with t-structures, and suppose
that `F` is right t-exact. Let `A` be an abelian category that is equivalent to the heart of `D`. An
object of the heart of `D` is sent to `C≥0` by `F`, and then to the heart of `C` by the truncation
`τ` to `C≤0`. This gives a functor from `A` to the heart of `C`, which is determined up to
isomorphism. We show that it is right exact.

We also give a criterion for `F` to be left t-exact. Suppose that every object of `D` lies in
`shift D≥0 (-n)` for some `n`, that only the zero objects of `C` lie in `shift C≥0 n` for all `n`,
that `A` has enough projectives, and that `F` sends the projective objects of the heart to the
heart. Then `F` is left t-exact if and only if it sends the heart to the heart, and if and only if
the functor between the hearts is left exact.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open HigherToposTheory HigherAlgebra.Quasicategories MonoidalCategory
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe w v u

namespace HigherAlgebra.Stable

section Truncation

variable {C : SSet.{u}} [C.Quasicategory] {A B : ObjectProperty C.HomotopyCategory}

/-- On the objects of the first class, a double truncation is homotopic to every left adjoint of the
inclusion of the second class. -/
theorem IsDoubleTruncation.areHomotopic_comp_leftAdjoint
    {π : C ⟶ (fullSubcategory C (A ⊓ B) : SSet.{u})} (hπ : IsDoubleTruncation A B π)
    {τ : C ⟶ (fullSubcategory C B : SSet.{u})}
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C B).ι) {K : SSet.{u}} {T : K ⟶ C}
    (hT : SSet.Subcomplex.range T ≤ fullSubcategory C A) :
    AreHomotopic (T ≫ π ≫ (fullSubcategory C (A ⊓ B)).ι) (T ≫ τ ≫ (fullSubcategory C B).ι) := by
  obtain ⟨L, R, hL, hR, h⟩ := hπ
  have h₁ := (areHomotopic_ι_comp_rightAdjoint le_rfl hR).comp_left (SSet.Subcomplex.lift T hT)
  have h₂ := h₁.comp_right (L ≫ (fullSubcategory C B).ι)
  have h₃ := ((hL.areHomotopic_leftAdjoint_of_universe hτ).comp_right
    (fullSubcategory C B).ι).comp_left T
  simp only [Category.assoc, SSet.Subcomplex.lift_ι_assoc] at h₂
  rw [h, Category.assoc]
  exact h₂.trans h₃

end Truncation

section Zero

variable {C : SSet.{u}} [C.Quasicategory]

private theorem isZero_of_isZero_mk (hC : IsStable C) {x : C _⦋0⦌} (h : IsZero (mk x)) :
    LeanFormalizations.Quasicategories.IsZero C x :=
  hC.isZero_of_subsingleton ⟨fun _ _ ↦ h.eq_of_src _ _⟩

end Zero

section Exactness

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {P Q : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory}
  {A : Type w} [Category.{v} A]
  {Φ : (fullSubcategory D (P' ⊓ Q') : SSet.{u}).HomotopyCategory ⥤ A} {F : D ⟶ C}
  {τ : C ⟶ (fullSubcategory C Q : SSet.{u})}
  {π : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})}

omit [D.Quasicategory] in
/-- The functors `f` that are compatible with `F` and the truncation `τ` are the functors isomorphic
to the one given by a double truncation. -/
private theorem nonempty_iso_iff [Φ.IsEquivalence] (hπ : IsDoubleTruncation P Q π)
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι)
    (hF : ∀ X, P' X → P ((mapHomotopyCategory F).obj X))
    (f : A ⥤ (fullSubcategory C (P ⊓ Q) : SSet.{u}).HomotopyCategory) :
    Nonempty (mapHomotopyCategory
        ((fullSubcategory D (P' ⊓ Q')).ι ≫ F ≫ τ ≫ (fullSubcategory C Q).ι) ≅
          Φ ⋙ f ⋙ mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι) ↔
      Nonempty (((Φ.inv ⋙ mapHomotopyCategory (fullSubcategory D (P' ⊓ Q')).ι) ⋙
        mapHomotopyCategory F ⋙ mapHomotopyCategory π) ≅ f) := by
  obtain ⟨hJ⟩ := (isFullyFaithful_fullSubcategory_ι (P ⊓ Q)).ordinary
  have := hJ.full
  have := hJ.faithful
  let T := mapHomotopyCategory (fullSubcategory D (P' ⊓ Q')).ι ⋙ mapHomotopyCategory F ⋙
    mapHomotopyCategory π
  have hT : SSet.Subcomplex.range ((fullSubcategory D (P' ⊓ Q')).ι ≫ F) ≤ fullSubcategory C P :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦
      hF _ ((mem_fullSubcategory_obj_zero _ _).1 x.2).1
  obtain ⟨i⟩ := (hπ.areHomotopic_comp_leftAdjoint hτ hT).nonempty_mapHomotopyCategory_iso
  simp only [Category.assoc] at i
  let j : mapHomotopyCategory ((fullSubcategory D (P' ⊓ Q')).ι ≫ F ≫ π ≫
      (fullSubcategory C (P ⊓ Q)).ι) ≅ T ⋙ mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι :=
    eqToIso (by simp only [mapHomotopyCategory_comp_eq_comp, T, Functor.assoc])
  constructor
  · rintro ⟨k⟩
    let l : T ≅ Φ ⋙ f := Functor.fullyFaithfulCancelRight
      (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι) (j.symm ≪≫ i ≪≫ k)
    exact ⟨Functor.isoWhiskerLeft Φ.inv l ≪≫
      Functor.isoWhiskerRight Φ.asEquivalence.counitIso f ≪≫ f.leftUnitor⟩
  · rintro ⟨k⟩
    let l : T ≅ Φ ⋙ f := T.leftUnitor.symm ≪≫
      Functor.isoWhiskerRight Φ.asEquivalence.unitIso T ≪≫ Functor.isoWhiskerLeft Φ k
    exact ⟨i.symm ≪≫ j ≪≫ Functor.isoWhiskerRight l _⟩

omit [D.Quasicategory] in
/-- Let `F` be a functor which sends `P'` to `P`, and let `Φ` be an equivalence from the full
subcategory on `P' ⊓ Q'` to `A`. For a t-structure `P`, `Q` there is, up to isomorphism, exactly one
functor `f` from `A` to the heart that is given by `F` followed by the truncation `τ`. -/
theorem IsTStructure.exists_heart_functor (hC : IsStable C) (h : IsTStructure P Q) [Φ.IsEquivalence]
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι)
    (hFP : ∀ X, P' X → P ((mapHomotopyCategory F).obj X)) :
    ∃ f : A ⥤ (fullSubcategory C (P ⊓ Q) : SSet.{u}).HomotopyCategory,
      ∀ g : A ⥤ (fullSubcategory C (P ⊓ Q) : SSet.{u}).HomotopyCategory,
        Nonempty (mapHomotopyCategory
          ((fullSubcategory D (P' ⊓ Q')).ι ≫ F ≫ τ ≫ (fullSubcategory C Q).ι) ≅
            Φ ⋙ g ⋙ mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι) ↔ Nonempty (f ≅ g) := by
  obtain ⟨π, hπ⟩ := (h.isTruncationPair_left hC).exists_isDoubleTruncation hC
    (h.isTruncationPair_right hC) (.inl h.2.2.2.1.2)
  exact ⟨_, nonempty_iso_iff hπ hτ hFP⟩

variable [Abelian A] [Abelian (fullSubcategory C (P ⊓ Q) : SSet.{u}).HomotopyCategory]

/-- Let `F` be an exact and right t-exact functor from `D` to `C`, and let `Φ` be an equivalence
from the heart of `D` to an abelian category `A`. Let `f` be a functor from `A` to the heart of `C`
that is given by `F` followed by the truncation `τ` to `C≤0`. Then `f` is right exact.

Suppose in addition that every object of `D` lies in `shift P' (-n)` for some `n`, that only the
zero objects of `C` lie in `shift P n` for all `n`, that `A` has enough projectives, and that `F`
sends the projective objects of the heart to the heart. Then `F` is left t-exact if and only if it
sends the heart to the heart, and if and only if `f` is left exact. -/
theorem IsTStructure.preservesFiniteColimits_and_leftTExact_tfae (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q') [Φ.IsEquivalence]
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q).ι) (hF : IsExact F)
    (hFP : ∀ X, P' X → P ((mapHomotopyCategory F).obj X))
    {f : A ⥤ (fullSubcategory C (P ⊓ Q) : SSet.{u}).HomotopyCategory}
    (hf : Nonempty (mapHomotopyCategory
        ((fullSubcategory D (P' ⊓ Q')).ι ≫ F ≫ τ ≫ (fullSubcategory C Q).ι) ≅
          Φ ⋙ f ⋙ mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι)) :
    PreservesFiniteColimits f ∧ ([EnoughProjectives A] →
      (∀ X, ∃ n, shift P' (-n) X) →
      (∀ x : C _⦋0⦌, (∀ n, shift P n (mk x)) → LeanFormalizations.Quasicategories.IsZero C x) →
      (∀ X, Projective (Φ.obj X) → Q ((mapHomotopyCategory F).obj
        ((mapHomotopyCategory (fullSubcategory D (P' ⊓ Q')).ι).obj X))) →
      [∀ X, Q' X → Q ((mapHomotopyCategory F).obj X),
        ∀ X, (P' ⊓ Q') X → Q ((mapHomotopyCategory F).obj X), PreservesFiniteLimits f].TFAE) := by
  obtain ⟨π, hπ⟩ := (h.isTruncationPair_left hC).exists_isDoubleTruncation hC
    (h.isTruncationPair_right hC) (.inl h.2.2.2.1.2)
  obtain ⟨i⟩ := (nonempty_iso_iff hπ hτ hFP f).1 hf
  obtain ⟨σ, _, _, _, e, _, _, hσ, _, H⟩ := hC.exists_isSuspensionTriangulation_hasShift
  obtain ⟨σ', _, _, _, e', _, _, hσ', _, H'⟩ := hD.exists_isSuspensionTriangulation_hasShift
  obtain ⟨s, rfl, rfl, hs⟩ := H.exists_tStructure hC hσ h
  obtain ⟨t, rfl, rfl, ht⟩ := H'.exists_tStructure hD hσ' h'
  obtain ⟨hJ⟩ := (isFullyFaithful_fullSubcategory_ι (s.le 0 ⊓ s.ge 0)).ordinary
  obtain ⟨hJ'⟩ := (isFullyFaithful_fullSubcategory_ι (t.le 0 ⊓ t.ge 0)).ordinary
  have := hJ.full
  have := hJ.faithful
  have := hJ'.full
  have := hJ'.faithful
  let ι := Φ.inv ⋙ mapHomotopyCategory (fullSubcategory D (t.le 0 ⊓ t.ge 0)).ι
  let K := mapHomotopyCategory π
  let G := mapHomotopyCategory F
  have : ι.Full := inferInstanceAs (Φ.inv ⋙ _).Full
  have : ι.Faithful := inferInstanceAs (Φ.inv ⋙ _).Faithful
  have : ι.Additive := additive_of_fullyFaithful ι
  have hι : ι.essImage = t.heart := by
    ext X
    constructor
    · rintro ⟨a, ⟨k⟩⟩
      exact ObjectProperty.prop_of_iso _ k (mapHomotopyCategory_fullSubcategory_ι_obj_mem
        (P := t.le 0 ⊓ t.ge 0) (Φ.inv.obj a))
    · intro hX
      obtain ⟨Y, rfl⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq hX
      exact ⟨Φ.obj Y, ⟨(mapHomotopyCategory _).mapIso (Φ.asEquivalence.unitIso.app Y).symm⟩⟩
  have hK : K.IsHomological := H.isHomological hC K fun hfg ↦ hπ.exact hC h (𝟭 _) hfg
  have hGK : (G ⋙ K).IsHomological := H'.isHomological hD (G ⋙ K) fun hfg ↦
    hπ.exact hC h (𝟭 _) (hfg.map hF)
  have hzero (x : C _⦋0⦌)
      (hx : LeanFormalizations.Quasicategories.IsZero C (π.app (op ⦋0⦌) x).val) :
      IsZero (K.obj (mk x)) :=
    (IsZero.iff_id_eq_zero _).2 (hJ.map_injective (hom_ext_of_isZero_left hx _ _))
  have h₁ (X) (hX : s.le (-1) X) : IsZero (K.obj X) := by
    induction X using SSet.HomotopyCategory.rec with
    | mk x => exact hzero x (hπ.isZero_of_left hC (h.isTruncationPair_right hC) h.2.2.2.1.1
        ((hs 1).1 ▸ hX))
  have h₂ (X) (hX : s.ge 1 X) : IsZero (K.obj X) := by
    induction X using SSet.HomotopyCategory.rec with
    | mk x => exact hzero x (hπ.isZero_of_right hC (h.isTruncationPair_left hC) h.2.2.2.1.2
        ((hs (-1)).2 ▸ hX))
  have h₀ (X) (hX : s.heart X) (hX' : IsZero (K.obj X)) : IsZero X := by
    obtain ⟨Y, rfl⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq (P := s.le 0 ⊓ s.ge 0) hX
    obtain ⟨k⟩ := hπ.areHomotopic_ι_comp.nonempty_mapHomotopyCategory_iso
    rw [mapHomotopyCategory_comp_eq_comp] at k
    exact Functor.map_isZero _ (hX'.of_iso ((k ≪≫ eqToIso (congrArg Cat.Hom.toFunctor
      (SSet.hoFunctor.map_id _))).app Y).symm)
  have hG (X : D.HomotopyCategory) (n : ℤ) : Nonempty (G.obj (X⟦n⟧) ≅ (G.obj X)⟦n⟧) := by
    induction X using SSet.HomotopyCategory.rec with
    | mk x =>
      obtain ⟨r, hr, rfl⟩ := hD.exists_isSuspensionFamily x 0
      obtain ⟨k⟩ := hr.nonempty_iso_shift (fun x y h ↦ h.nonempty_iso_shift hD hσ' e') 0 n
      have hr' : IsSuspensionFamily fun k ↦ F.app (op ⦋0⦌) (r k) := fun k ↦ (hr k).map hD hC hF
      obtain ⟨l⟩ := hr'.nonempty_iso_shift (fun x y h ↦ h.nonempty_iso_shift hC hσ e) 0 n
      exact ⟨G.mapIso k.symm ≪≫ l⟩
  refine ⟨?_, fun hb hsep hP ↦ ?_⟩
  · have := Triangulated.preservesFiniteColimits_comp_of_isHomological (K := G ⋙ K) hι
      fun X hX ↦ h₁ _ ?_
    · exact preservesFiniteColimits_of_natIso i
    · have : s.IsLE ((G.obj X)⟦(-1 : ℤ)⟧) 0 :=
        ⟨(s.le 0).prop_of_iso (hG X (-1)).some (hFP _ (t.le_shift (-1) (-1) 0 (by lia) _ hX))⟩
      exact (s.isLE_of_shift (G.obj X) (-1) (-1) 0).le
  · have key := Triangulated.leftTExact_tfae hι (fun X ↦ ?_) (fun X hX ↦ ?_) h₁ h₂ h₀ G hG
      fun a ha ↦ hP _ (Projective.of_iso (Φ.asEquivalence.counitIso.app a).symm ha)
    · have h₁₂ := key.out 1 2
      have h₁₃ := key.out 1 3
      tfae_have 1 ↔ 3 := h₁₃.trans
        ⟨fun h ↦ preservesFiniteLimits_of_natIso i, fun h ↦ preservesFiniteLimits_of_natIso i.symm⟩
      tfae_have 1 → 2 := fun h X hX ↦ h X hX.2
      tfae_have 2 → 1 := fun h ↦ h₁₂.2 fun a ↦ h _ (hι.le _ (ι.obj_mem_essImage a))
      tfae_finish
    · obtain ⟨n, hn⟩ := hb X
      exact ⟨n, by rwa [← (ht (-n)).1, neg_neg] at hn⟩
    · induction X using SSet.HomotopyCategory.rec with
      | mk x => exact Pointed.isZero_homotopyCategory (hsep x fun n ↦ (hs n).1 ▸ hX _)

end Exactness

end HigherAlgebra.Stable
