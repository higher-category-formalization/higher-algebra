module

public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
import HigherAlgebra.Quasicategory.FullyFaithfulLeftAdjoint
import HigherToposTheory.Chapter4.NerveFunctorInvariance

/-!
# Fully faithful left adjoints of coherent nerves

Let `G : B ⟶ A` be a simplicial functor between simplicial categories whose mapping spaces are Kan
complexes. Let `P` be a property of objects of `B` such that `G` induces weak homotopy equivalences
on the mapping spaces out of every object with `P`, and such that every object of `A` is isomorphic
to `G.obj b` for an object `b` with `P`. Then the coherent nerve of `G` has a left adjoint
(`exists_isQuasicategoryLeftAdjoint`). Every left adjoint is fully faithful, and its essential image
consists of the objects that are equivalent to an object with `P`
(`isFullyFaithful_and_essImage_iff`).

The existence is a case of the criterion with universal units. For the other claims we apply the
criterion of `HigherAlgebra.Quasicategory.FullyFaithfulLeftAdjoint` to the full simplicial
subcategory of the objects with `P`.
-/

public section

open CategoryTheory HigherToposTheory LeanFormalizations.Quasicategories Opposite SSet
open HigherToposTheory.SimplicialMap (IsFullyFaithful)
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialCategory

variable {A B : SmallSimplicialCategory.{u}} [∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex]
  [∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex] {G : B ⟶ A} {P : B → Prop}

omit [∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex] [∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex] in
/-- An isomorphism `a ≅ G.obj b` is a universal unit if `G` induces weak homotopy equivalences on
the mapping spaces out of `b`. -/
private theorem universalUnit {a : A} {b : B}
    (hb : ∀ b', simplicialGeometricWeakEquivalences (G.map b b'))
    (i : ForgetEnrichment.of SSet.{u} a ≅ ForgetEnrichment.of SSet.{u} (G.obj b)) (b' : B) :
    simplicialGeometricWeakEquivalences (G.map b b' ≫ eHomWhiskerRight SSet.{u}
      (ForgetEnrichment.homOf SSet.{u} (ForgetEnrichment.homTo SSet.{u} i.hom))
      (ForgetEnrichment.of SSet.{u} (G.obj b'))) := by
  rw [ForgetEnrichment.homOf_homTo]
  have : IsIso (eHomWhiskerRight SSet.{u} i.hom (ForgetEnrichment.of SSet.{u} (G.obj b'))) :=
    ⟨eHomWhiskerRight SSet.{u} i.inv _,
      by rw [← eHomWhiskerRight_comp, i.inv_hom_id, eHomWhiskerRight_id],
      by rw [← eHomWhiskerRight_comp, i.hom_inv_id, eHomWhiskerRight_id]⟩
  exact MorphismProperty.comp_mem _ _ _ (hb b') (MorphismProperty.of_isIso _ _)

omit [∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex] in
private theorem homMk_homTo_comp {a a' : A}
    (f : ForgetEnrichment.of SSet.{u} a ⟶ ForgetEnrichment.of SSet.{u} a')
    (g : ForgetEnrichment.of SSet.{u} a' ⟶ ForgetEnrichment.of SSet.{u} a) (h : f ≫ g = 𝟙 _) :
    SimplicialComponents.homMk (SSet.unitHomEquiv _ (ForgetEnrichment.homTo SSet.{u} f)) ≫
      SimplicialComponents.homMk (SSet.unitHomEquiv _ (ForgetEnrichment.homTo SSet.{u} g)) =
        𝟙 (SimplicialComponents.of a) := by
  refine (SimplicialComponents.homMk_comp _ _).trans
    (Eq.trans (congrArg SimplicialComponents.homMk ?_) (SimplicialComponents.homMk_id a))
  exact congrArg (SSet.unitHomEquiv _) ((ForgetEnrichment.homTo_comp SSet.{u} f g).symm.trans
    ((congrArg (ForgetEnrichment.homTo SSet.{u}) h).trans (ForgetEnrichment.homTo_id SSet.{u} _)))

omit [∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex] in
/-- Isomorphic objects of a simplicial category are isomorphic in the category of components. -/
private def componentIso {a a' : A}
    (i : ForgetEnrichment.of SSet.{u} a ≅ ForgetEnrichment.of SSet.{u} a') :
    SimplicialComponents.of a ≅ SimplicialComponents.of a' where
  hom := SimplicialComponents.homMk (SSet.unitHomEquiv _ (ForgetEnrichment.homTo SSet.{u} i.hom))
  inv := SimplicialComponents.homMk (SSet.unitHomEquiv _ (ForgetEnrichment.homTo SSet.{u} i.inv))
  hom_inv_id := homMk_homTo_comp i.hom i.inv i.hom_inv_id
  inv_hom_id := homMk_homTo_comp i.inv i.hom i.inv_hom_id

/-- The coherent nerve of `G` has a left adjoint. -/
theorem exists_isQuasicategoryLeftAdjoint
    (hP : ∀ b, P b → ∀ b', simplicialGeometricWeakEquivalences (G.map b b'))
    (h : ∀ a : A, ∃ b, P b ∧
      Nonempty (ForgetEnrichment.of SSet.{u} a ≅ ForgetEnrichment.of SSet.{u} (G.obj b))) :
    ∃ L : simplicialNerveFunctor.obj A ⟶ simplicialNerveFunctor.obj B,
      IsQuasicategoryLeftAdjoint L (simplicialNerveFunctor.map G) := by
  choose F hF i using h
  obtain ⟨L, hL, -⟩ :=
    CocompletionInclusionAdjoint.exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits G F
      (fun a ↦ ForgetEnrichment.homTo SSet.{u} (i a).some.hom)
      fun a ↦ universalUnit (hP _ (hF a)) (i a).some
  exact ⟨L, hL⟩

/-- Every left adjoint of the coherent nerve of `G` is fully faithful. Its essential image consists
of the objects that are equivalent to an object with `P`. -/
theorem isFullyFaithful_and_essImage_iff
    (hP : ∀ b, P b → ∀ b', simplicialGeometricWeakEquivalences (G.map b b'))
    (h : ∀ a : A, ∃ b, P b ∧
      Nonempty (ForgetEnrichment.of SSet.{u} a ≅ ForgetEnrichment.of SSet.{u} (G.obj b)))
    {L : simplicialNerveFunctor.obj A ⟶ simplicialNerveFunctor.obj B}
    (hL : IsQuasicategoryLeftAdjoint L (simplicialNerveFunctor.map G)) :
    IsFullyFaithful L ∧ ∀ b, (mapHomotopyCategory L).essImage
        (HomotopyCategory.mk ((coherentNerveVertexEquiv B).symm b)) ↔
      ∃ b', P b' ∧ Nonempty (HomotopyCategory.mk ((coherentNerveVertexEquiv B).symm b') ≅
        HomotopyCategory.mk ((coherentNerveVertexEquiv B).symm b)) := by
  let I := fullSimplicialInclusion B P
  have : ∀ x y : fullSimplicialSubcategory B P, (x ⟶[SSet.{u}] y).KanComplex :=
    fun x y ↦ inferInstanceAs ((x.val : B) ⟶[SSet.{u}] y.val).KanComplex
  have h₁ : SimplicialFunctor.IsFullyFaithful I := fun x y ↦
    Localization.inverts simplicialGeometricWeakEquivalences.Q simplicialGeometricWeakEquivalences
      (I.map x y) (MorphismProperty.of_isIso _ (𝟙 _))
  have h₂ : SimplicialFunctor.IsFullyFaithful (I ≫ G) := fun x y ↦
    Localization.inverts simplicialGeometricWeakEquivalences.Q simplicialGeometricWeakEquivalences
      ((I ≫ G).map x y) (MorphismProperty.comp_mem _ (𝟙 _) _ (MorphismProperty.of_isIso _ (𝟙 _))
        (hP _ x.property y.val))
  have h₃ : SimplicialFunctor.IsEssentiallySurjective (I ≫ G) := by
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨b, hb, ⟨i⟩⟩ := h a
    exact ⟨SimplicialComponents.of (⟨b, hb⟩ : fullSimplicialSubcategory B P),
      ⟨componentIso i.symm⟩⟩
  have hv (b : fullSimplicialSubcategory B P) :
      (mapHomotopyCategory (simplicialNerveFunctor.map I)).obj
        (HomotopyCategory.mk ((coherentNerveVertexEquiv _).symm b)) =
          HomotopyCategory.mk ((coherentNerveVertexEquiv B).symm b.val) := by
    refine congrArg (HomotopyCategory.mk (X := simplicialNerveFunctor.obj B)) ?_
    refine (coherentNerveVertexEquiv B).injective ?_
    exact (coherentNerveVertexEquiv_naturality I _).trans ((congrArg I.obj
      (Equiv.apply_symm_apply _ b)).trans (Equiv.apply_symm_apply _ b.val).symm)
  have : (simplicialNerveFunctor.obj A).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} A) _ _ ‹_›
  have : (simplicialNerveFunctor.obj B).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} B) _ _ ‹_›
  obtain ⟨h₄, h₅⟩ := Quasicategory.isFullyFaithful_and_essImage_eq_of_isQuasicategoryLeftAdjoint hL
    ((SimplicialFunctor.isFullyFaithful_iff_coherentNerve I).1 h₁)
    (by rw [← Functor.map_comp]
        exact (SimplicialFunctor.isFullyFaithful_iff_coherentNerve (I ≫ G)).1 h₂)
    (by rw [← Functor.map_comp]
        exact (SimplicialFunctor.isEssentiallySurjective_iff_coherentNerve (I ≫ G)).1 h₃)
    fun x ↦ by
      induction x using SSet.HomotopyCategory.rec with
      | mk x =>
        obtain ⟨a, rfl⟩ := (coherentNerveVertexEquiv A).symm.surjective x
        obtain ⟨b, hb, ⟨i⟩⟩ := h a
        open CocompletionInclusionAdjoint in
        obtain ⟨j⟩ := quasicategoryLeftAdjoint_objIso_of_simplicialUniversalUnit hL a b
          (ForgetEnrichment.homTo SSet.{u} i.hom) (universalUnit (hP b hb) i)
        exact ⟨_, ⟨eqToIso (hv ⟨b, hb⟩) ≪≫ j.symm⟩⟩
  refine ⟨h₄, fun b ↦ ?_⟩
  rw [h₅]
  constructor
  · rintro ⟨x, ⟨i⟩⟩
    induction x using SSet.HomotopyCategory.rec with
    | mk x =>
      obtain ⟨b', rfl⟩ := (coherentNerveVertexEquiv _).symm.surjective x
      exact ⟨b'.val, b'.property, ⟨eqToIso (hv b').symm ≪≫ i⟩⟩
  · rintro ⟨b', hb', ⟨i⟩⟩
    exact ⟨_, ⟨eqToIso (hv ⟨b', hb'⟩) ≪≫ i⟩⟩

end HigherAlgebra.SimplicialCategory
