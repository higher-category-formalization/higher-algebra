module

public import HigherAlgebra.DGCategory.Nerve.UniversalProperty
public import Mathlib.CategoryTheory.Abelian.LeftDerived
import HigherAlgebra.CategoryTheory.UniqueUpToIso
import HigherAlgebra.DGCategory.Nerve.DerivedHeartFunctor
import HigherAlgebra.DGCategory.Nerve.DerivedShift
import HigherAlgebra.DGCategory.Nerve.HomologyTriangles
import HigherAlgebra.Homology.LeftDerivedShift
import HigherAlgebra.Preadditive.FullyFaithful
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.ExactFunctorSuspension
import HigherAlgebra.Stable.RightTExactTruncation
import HigherAlgebra.Stable.TriangulatedTStructure
import HigherAlgebra.Triangulated.DimensionShifting
import HigherAlgebra.Triangulated.HeartShortExact
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Left derived functors on derived quasicategories

Let `A` and `B` be abelian categories with enough projective objects, and let `M` and `N` be the
nerves of the complexes of projective objects of `A` and `B` that vanish in low degrees. We consider
the right t-exact functors `F` from `M` to `N` that send the objects of the heart with projective
homology to the heart.

* Every right exact functor `f` from `A` to `B` is induced by such a functor `F` on homology in
  degree zero of the objects of the heart. The functor `F` is unique up to a unique isomorphism that
  is compatible with `f` (`IsDeterminedByTruncation.existsUnique_iso`). For this we identify the
  heart of `N` with `B` and use that homology in degree zero does not change under truncation.
* On homology in degree `n` of the objects of the heart, `F` induces the left derived functor of `f`
  in degree `n` (`nonempty_iso_leftDerived`). Both sequences of functors vanish on projective
  objects in positive degrees and have connecting maps for short exact sequences. So they agree by
  induction on `n`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HigherToposTheory
open HigherAlgebra.Homology HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HomologicalComplex (homologyMap)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A B : Type u} [Category.{v} A] [Abelian A] [EnoughProjectives A] [Category.{v} B]
  [Abelian B] [EnoughProjectives B]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}
  {N : (fullChainComplexDGCategory (boundedBelow (isProjective B).FullSubcategory)).NerveModel}
  {H : M.toSSet.HomotopyCategory ⥤ A}

/-- The functor `H` on the homotopy category is homology in degree `n`. -/
private abbrev IsHomology (n : ℤ) (H : M.toSSet.HomotopyCategory ⥤ A) : Prop :=
  ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y), ComposableArrows.mk₁ (H.map (homMk t)) =
    ComposableArrows.mk₁ (homologyMap (complexMap t) n)

omit [EnoughProjectives A] in
private theorem arrow_eq {n : ℤ} (hH : IsHomology n H) (x y : M.toSSet _⦋0⦌) (t : Edge x y) :
    Arrow.mk (H.map (homMk t)) = Arrow.mk (homologyMap (complexMap t) n) :=
  congrArg ComposableArrows.arrowEquiv (hH x y t)

/-- Homology in degree zero does not change under the truncation `τ` to the coconnective
objects. -/
private theorem nonempty_homology_iso_truncation_comp
    (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y), ComposableArrows.mk₁ (H.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
    {τ : M.toSSet ⟶ (fullSubcategory M.toSSet M.coconnective : SSet.{max u v})}
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory M.toSSet M.coconnective).ι) :
    Nonempty (H ≅
      mapHomotopyCategory (τ ≫ (fullSubcategory M.toSSet M.coconnective).ι) ⋙ H) := by
  have := M.quasicategory
  have hM := M.isStable_of_projective
  refine M.isTStructure_of_projective.nonempty_iso_truncation_comp hM hτ H
    fun {a x b f g} h ha ↦ ?_
  obtain ⟨σ, _, _, _, e, _, _, hσ, _, T⟩ := hM.exists_isSuspensionTriangulation_hasShift
  have : H.IsHomological := T.isHomological hM H fun h ↦
    exact_homology_of_hasFiberSequence (arrow_eq hH) h
  obtain ⟨d, hd⟩ := (T.exists_distinguished_iff hM hσ (homMk f) (homMk g)).2 ⟨f, g, h, rfl, rfl⟩
  rw [shift_connective_mk_iff] at ha
  have hobj := obj_mk_eq_homology (arrow_eq hH)
  have h₁ : IsZero (H.obj (SSet.HomotopyCategory.mk a)) := hobj a ▸ ha 0 (by lia)
  obtain ⟨a', ha'⟩ := hM.exists_isSuspension a
  obtain ⟨i⟩ := ha'.nonempty_iso_shift hM hσ e
  obtain ⟨j⟩ := nonempty_homology_iso_of_isSuspension ha' 0
  have h₂ : IsZero (H.obj ((SSet.HomotopyCategory.mk a)⟦(1 : ℤ)⟧)) :=
    (hobj a' ▸ (ha _ (by lia)).of_iso j : IsZero (H.obj (SSet.HomotopyCategory.mk a'))).of_iso
      (H.mapIso i.symm)
  have : Mono (H.map (homMk g)) :=
    (H.map_distinguished_exact _ hd).mono_g (h₁.eq_of_src _ _)
  have : Epi (H.map (homMk g)) :=
    (H.map_distinguished_exact _ (rot_of_distTriang _ hd)).epi_f (h₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

omit [EnoughProjectives B] in
/-- **Left derived functors.** Let `F` be a right t-exact functor between derived quasicategories
that sends the objects of the heart with projective homology to the heart. Suppose that `F` induces
the right exact functor `f` on homology in degree zero of the objects of the heart. Then `F` induces
the left derived functors of `f` on homology in the other degrees. -/
theorem nonempty_iso_leftDerived
    (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y), ComposableArrows.mk₁ (H.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
    {H' : ℤ → N.toSSet.HomotopyCategory ⥤ B}
    (hH' : ∀ (n : ℤ) (x y : N.toSSet _⦋0⦌) (t : Edge x y),
      ComposableArrows.mk₁ ((H' n).map (homMk t)) =
        ComposableArrows.mk₁ (homologyMap (complexMap t) n))
    {F : M.toSSet ⟶ N.toSSet}
    (hF : derivedFunctors H N.connective N.coconnective (functorHomotopyObj F))
    (f : A ⥤ B) [f.Additive] [PreservesFiniteColimits f]
    (h₀ : Nonempty (mapHomotopyCategory (fullSubcategory M.toSSet
      (M.connective ⊓ M.coconnective)).ι ⋙ mapHomotopyCategory F ⋙ H' 0 ≅
        mapHomotopyCategory (fullSubcategory M.toSSet
          (M.connective ⊓ M.coconnective)).ι ⋙ H ⋙ f)) (n : ℕ) :
    Nonempty (mapHomotopyCategory (fullSubcategory M.toSSet
      (M.connective ⊓ M.coconnective)).ι ⋙ mapHomotopyCategory F ⋙ H' n ≅
        mapHomotopyCategory (fullSubcategory M.toSSet
          (M.connective ⊓ M.coconnective)).ι ⋙ H ⋙ f.leftDerived n) := by
  have := M.quasicategory
  have := N.quasicategory
  have hM := M.isStable_of_projective
  have hN := N.isStable_of_projective
  obtain ⟨⟨hF₁, -⟩, hF₂⟩ := derivedFunctors_functorHomotopyObj.1 hF
  obtain ⟨σ, _, _, _, e, _, _, hσ, _, T⟩ := hM.exists_isSuspensionTriangulation_hasShift
  obtain ⟨σ', hσ'⟩ := exists_isSuspensionSection hN.1 hN.hasCofiber
  obtain ⟨t, ht₁, ht₂, -⟩ := T.exists_tStructure hM hσ M.isTStructure_of_projective
  have ht {X} : t.heart X ↔ (M.connective ⊓ M.coconnective) X :=
    and_congr (Iff.of_eq (congrFun ht₁ X)) (Iff.of_eq (congrFun ht₂ X))
  let ι := mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι
  let Φ := ι ⋙ H
  have : Φ.IsEquivalence := isEquivalence_heart_homology hH
  obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι (M.connective ⊓ M.coconnective)).ordinary
  let J := Φ.inv ⋙ ι
  have : J.Additive := additive_of_fullyFaithful J
  have hJ : J.essImage = t.heart := by
    ext X
    constructor
    · rintro ⟨a, ⟨k⟩⟩
      exact t.heart.prop_of_iso k
        (ht.2 (mapHomotopyCategory_fullSubcategory_ι_obj_mem (Φ.inv.obj a)))
    · intro hX
      obtain ⟨Y, rfl⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq
        (ht.1 hX)
      exact ⟨Φ.obj Y, ⟨ι.mapIso (Φ.asEquivalence.unitIso.app Y).symm⟩⟩
  let G (n : ℤ) := mapHomotopyCategory F ⋙ H' n
  have hG (n : ℤ) : (G n).IsHomological := T.isHomological hM _ fun h ↦ by
    have := exact_homology_of_hasFiberSequence (arrow_eq (hH' n)) (h.map hF₁)
    exact this
  -- The functor `F` commutes with the shift.
  have hs (n : ℤ) : Nonempty (CategoryTheory.shiftFunctor _ (1 : ℤ) ⋙ G (n + 1) ≅ G n) := by
    obtain ⟨a⟩ := (hF₁.areHomotopic_suspension_comp hM hN hσ hσ').nonempty_mapHomotopyCategory_iso
    obtain ⟨b⟩ := nonempty_suspension_comp_homology_iso hσ' (arrow_eq (hH' n))
      (arrow_eq (hH' (n + 1)))
    rw [mapHomotopyCategory_comp_eq_comp, mapHomotopyCategory_comp_eq_comp] at a
    exact ⟨Functor.isoWhiskerRight e (G (n + 1)) ≪≫ Functor.isoWhiskerRight a (H' (n + 1)) ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory F) b⟩
  have hz (n : ℕ) (X : A) (hX : Projective X) : IsZero ((G (n + 1)).obj (J.obj X)) := by
    have := (hF₂ _ (mapHomotopyCategory_fullSubcategory_ι_obj_mem (Φ.inv.obj X))
      (.of_iso (Φ.asEquivalence.counitIso.app X).symm hX)).2
    change IsZero ((H' (n + 1)).obj ((mapHomotopyCategory F).obj (J.obj X)))
    change N.coconnective ((mapHomotopyCategory F).obj (J.obj X)) at this
    generalize (mapHomotopyCategory F).obj (J.obj X) = Y at this ⊢
    induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
    rw [obj_mk_eq_homology (arrow_eq (hH' _))]
    exact coconnective_mk_iff.1 this _ (by lia)
  obtain ⟨a₀⟩ := h₀
  obtain ⟨i⟩ := nonempty_iso_of_dimensionShift (f := f) (G := fun n : ℕ ↦ J ⋙ G n)
    (G' := f.leftDerived) ⟨Functor.isoWhiskerLeft Φ.inv a₀ ≪≫
      Functor.isoWhiskerRight Φ.asEquivalence.counitIso f ≪≫ f.leftUnitor⟩
    (fun n ↦ Triangulated.nonempty_dimensionShift_comp J
      (fun S hS ↦ Triangulated.exists_distinguished_of_shortExact hJ hS) (hs n).some (hz n))
    ⟨f.leftDerivedZeroIsoSelf⟩ (fun n ↦ nonempty_dimensionShift_leftDerived f n) n
  exact ⟨Functor.isoWhiskerRight Φ.asEquivalence.unitIso (ι ⋙ G n) ≪≫ Functor.isoWhiskerLeft Φ i⟩

/-- **Extension of right exact functors.** Let `f` be a right exact functor between abelian
categories with enough projective objects. There is a right t-exact functor `F` between the derived
quasicategories that sends the objects of the heart with projective homology to the heart and that
induces `f` on homology in degree zero of the objects of the heart. It is unique up to a unique
isomorphism that is compatible with `f`. -/
theorem IsDeterminedByTruncation.existsUnique_iso
    (hH : ∀ (x y : M.toSSet _⦋0⦌) (t : Edge x y), ComposableArrows.mk₁ (H.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
    {H' : N.toSSet.HomotopyCategory ⥤ B}
    (hH' : ∀ (x y : N.toSSet _⦋0⦌) (t : Edge x y), ComposableArrows.mk₁ (H'.map (homMk t)) =
      ComposableArrows.mk₁ (homologyMap (complexMap t) 0))
    {τ : N.toSSet ⟶ (fullSubcategory N.toSSet N.coconnective : SSet.{max u v})}
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory N.toSSet N.coconnective).ι)
    {T : (fullSubcategory _ (derivedFunctors H N.connective N.coconnective)
      : SSet.{max u v}).HomotopyCategory ⥤ (A ⥤ᵣ (fullSubcategory N.toSSet
        (N.connective ⊓ N.coconnective) : SSet.{max u v}).HomotopyCategory)}
    (hT : IsDeterminedByTruncation H τ T) [T.IsEquivalence] (f : A ⥤ B)
    [PreservesFiniteColimits f] :
    let k := mapHomotopyCategory (fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)).ι
    let R := restrictAlong (derivedFunctors H N.connective N.coconnective) k H'
    (∃ F, Nonempty (R.obj F ≅ k ⋙ H ⋙ f)) ∧
      ∀ F F' (α : R.obj F ≅ k ⋙ H ⋙ f) (α' : R.obj F' ≅ k ⋙ H ⋙ f),
        ∃! β : F ≅ F', R.map β.hom ≫ α'.hom = α.hom := by
  intro k R
  have : (k ⋙ H).IsEquivalence := isEquivalence_heart_homology hH
  let Ψ := mapHomotopyCategory
    (fullSubcategory N.toSSet (N.connective ⊓ N.coconnective)).ι ⋙ H'
  have : Ψ.IsEquivalence := isEquivalence_heart_homology hH'
  obtain ⟨t⟩ := nonempty_homology_iso_truncation_comp hH' hτ
  obtain ⟨i⟩ := id hT
  let W := RightExactFunctor.forget A (fullSubcategory N.toSSet
      (N.connective ⊓ N.coconnective) : SSet.{max u v}).HomotopyCategory ⋙
    (Functor.whiskeringLeft _ _ _).obj (k ⋙ H) ⋙ (Functor.whiskeringRight _ _ _).obj Ψ
  have hW : W.Full ∧ W.Faithful := ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := hW
  let j : R ≅ T ⋙ W :=
    Functor.isoWhiskerLeft (mapHomotopyCategory (fullSubcategory _ (derivedFunctors H
      N.connective N.coconnective)).ι ⋙ SSet.homotopyCategoryFunctionSpaceComparison _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj k) ((Functor.whiskeringRight _ _ _).mapIso t) ≪≫
      Functor.isoWhiskerRight i ((Functor.whiskeringRight _ _ _).obj H')
  exact existsUnique_iso_of_iso_comp j (b := ⟨f ⋙ Ψ.inv, inferInstance⟩)
    (Functor.isoWhiskerLeft (k ⋙ H ⋙ f) Ψ.asEquivalence.counitIso ≪≫
      Functor.rightUnitor (k ⋙ H ⋙ f))

end HigherAlgebra.DGCategory.NerveModel
