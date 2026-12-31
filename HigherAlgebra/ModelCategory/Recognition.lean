module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory

import HigherToposTheory.Chapter1.WeakSaturationMinimality
import Mathlib.AlgebraicTopology.ModelCategory.Transport
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Combinatorial model structures with given weak equivalences and fibrations

Let `W` and `F` be classes of morphisms of a locally presentable category. Suppose that `W` has the
two out of three property, that the classes `F ⊓ W` and `F` are the right lifting classes of small
sets, and that every morphism with the left lifting property with respect to `F` is in `W`. We
construct a combinatorial model structure with weak equivalences `W` and fibrations `F`.

We also show that a combinatorial model structure can be transported along an equivalence of
categories.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra HigherToposTheory

universe w v v' u u'

namespace HigherAlgebra

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]

/-- A small set of morphisms of a locally presentable category generates a weak factorization
system. -/
theorem isWeakFactorizationSystem_llp_rlp [IsLocallyPresentable.{w} A] (I : MorphismProperty A)
    [IsSmall.{w} I] : IsWeakFactorizationSystem I.rlp.llp I.rlp := by
  let := hasFunctorialFactorization_smallObject I
  rw [← weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  exact .mk' _ _ (fun i p hi hp => weakSaturation_le_llp_rlp I i hi p hp)

/-- If the class `F.llp` is contained in `W`, then it consists of the morphisms of `W` with the left
lifting property with respect to `F ⊓ W`. -/
theorem llp_inf_eq_llp {W F : MorphismProperty A} [W.HasTwoOutOfThreeProperty]
    [IsWeakFactorizationSystem F.llp F] (h : F.llp ≤ W) : (F ⊓ W).llp ⊓ W = F.llp := by
  refine le_antisymm ?_ (le_inf (antitone_llp inf_le_left) h)
  intro X Y f ⟨hf, hfw⟩
  let d := factorizationData F.llp F f
  have := hf d.p ⟨d.hp, W.of_precomp d.i d.p (h _ d.hi) (by rw [d.fac]; exact hfw)⟩
  exact of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi

/-- The model structure with weak equivalences `W` and fibrations `F`, if `I` and `J` are small sets
of generating cofibrations and generating trivial cofibrations. -/
@[implicit_reducible]
noncomputable def modelCategoryOfRLP [IsLocallyPresentable.{w} A] (W F : MorphismProperty A)
    [W.HasTwoOutOfThreeProperty] (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = F ⊓ W) (hJ : J.rlp = F) (h : F.llp ≤ W) : ModelCategory A :=
  letI : CategoryWithCofibrations A := ⟨(F ⊓ W).llp⟩
  letI : CategoryWithFibrations A := ⟨F⟩
  letI : CategoryWithWeakEquivalences A := ⟨W⟩
  have : (weakEquivalences A).HasTwoOutOfThreeProperty := ‹W.HasTwoOutOfThreeProperty›
  have hI' : IsWeakFactorizationSystem (F ⊓ W).llp (F ⊓ W) :=
    hI ▸ isWeakFactorizationSystem_llp_rlp I
  have hJ' : IsWeakFactorizationSystem F.llp F := hJ ▸ isWeakFactorizationSystem_llp_rlp J
  have hJ'' : IsWeakFactorizationSystem ((F ⊓ W).llp ⊓ W) F := (llp_inf_eq_llp h).symm ▸ hJ'
  have : IsWeakFactorizationSystem (cofibrations A) (trivialFibrations A) := hI'
  have : IsWeakFactorizationSystem (trivialCofibrations A) (fibrations A) := hJ''
  have := hasLimitsOfSize_of_isLocallyPresentable.{w} (C := A)
  have : HasFiniteLimits A := hasFiniteLimits_of_hasLimitsOfSize.{w, w} A
  ModelCategory.mk' _

/-- The model structure given by small sets of generating cofibrations and generating trivial
cofibrations is combinatorial. -/
theorem isCombinatorialModelCategory_modelCategoryOfRLP [IsLocallyPresentable.{w} A]
    (W F : MorphismProperty A) [W.HasTwoOutOfThreeProperty] (I J : MorphismProperty A)
    [IsSmall.{w} I] [IsSmall.{w} J] (hI : I.rlp = F ⊓ W) (hJ : J.rlp = F) (h : F.llp ≤ W) :
    letI := modelCategoryOfRLP W F I J hI hJ h
    IsCombinatorialModelCategory.{w} A :=
  letI := modelCategoryOfRLP W F I J hI hJ h
  IsCombinatorialModelCategory.of_rlp (I := I) (J := J) hI hJ

/-- The inverse image of the right lifting class of a small set under a right adjoint functor is the
right lifting class of a small set. -/
theorem exists_rlp_eq_inverseImage {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) (I : MorphismProperty B)
    [IsSmall.{w} I] :
    ∃ I' : MorphismProperty A, IsSmall.{w} I' ∧ I'.rlp = I.rlp.inverseImage R := by
  refine ⟨ofHoms fun f : I.toSet => L.map f.1.hom, isSmall_ofHoms _, ?_⟩
  ext X Y p
  refine ⟨fun h S T f hf => ?_, fun h S T f hf => ?_⟩
  · exact (adj.hasLiftingProperty_iff f p).1 (h _ (.mk (⟨Arrow.mk f, hf⟩ : I.toSet)))
  · obtain ⟨f⟩ := hf
    exact (adj.hasLiftingProperty_iff _ p).2 (h _ f.2)

/-- A combinatorial model structure can be transported along an equivalence of categories. -/
theorem exists_modelCategory_of_equivalence (e : A ≌ B) (M : ModelCategory B)
    (hM : IsCombinatorialModelCategory.{w} B) :
    ∃ M' : ModelCategory A,
      (letI := M'; weakEquivalences A) = (weakEquivalences B).inverseImage e.functor ∧
      (letI := M'; fibrations A) = (fibrations B).inverseImage e.functor ∧
      letI := M'; IsCombinatorialModelCategory.{w} A := by
  let : CategoryWithCofibrations A := ⟨(cofibrations B).inverseImage e.functor⟩
  let : CategoryWithFibrations A := ⟨(fibrations B).inverseImage e.functor⟩
  let : CategoryWithWeakEquivalences A := ⟨(weakEquivalences B).inverseImage e.functor⟩
  let M' : ModelCategory A := ModelCategory.transport e rfl rfl rfl
  have := hM.isLocallyPresentable
  have : IsLocallyPresentable.{w} A := e.symm.isLocallyPresentable
  obtain ⟨I, J, _, _, -, -, hI, hJ⟩ := hM.exists_generators
  obtain ⟨I', _, hI'⟩ := exists_rlp_eq_inverseImage.{w} e.symm.toAdjunction I
  obtain ⟨J', _, hJ'⟩ := exists_rlp_eq_inverseImage.{w} e.symm.toAdjunction J
  exact ⟨M', rfl, rfl, .of_rlp (hI'.trans (by rw [hI]; rfl)) (hJ'.trans (by rw [hJ]; rfl))⟩

end HigherAlgebra
