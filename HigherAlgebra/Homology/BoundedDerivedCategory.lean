module

public import HigherAlgebra.Homology.BoundedChainComplex
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.Homology.CochainRegrading
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.ProjectiveReplacement
import HigherToposTheory.Chapter4.ChainComplexMappingGroups
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.FullSubcategory
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The bounded part of the derived category and complexes of projective objects

Let `A` be an abelian category. We study the functor from the homotopy category of chain complexes
of projective objects of `A` to the derived category of `A`.

A bounded below complex of projective objects is K-projective. So the functor is bijective on the
morphisms from such a complex to any complex. If `A` has enough projective objects, then every
bounded below chain complex has a projective replacement. So the bounded below complexes of
projective objects give all objects of the derived category whose homology is bounded below.

Mathlib's derived category uses cochain complexes. We turn a chain complex into a cochain complex by
changing the sign of the degree. Hence the homology of a bounded below chain complex vanishes in all
sufficiently large cohomological degrees.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace HigherAlgebra.Homology

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The functor that sends a chain complex to its object of the derived category. -/
noncomputable abbrev chainComplexToDerived : ChainComplex A ℤ ⥤ DerivedCategory A :=
  (ChainComplex.cochainComplexEquivalence A).functor ⋙ DerivedCategory.Q

variable {A}

/-- Homotopic chain maps give the same morphism of the derived category. -/
theorem chainComplexToDerived_map_eq_of_homotopy {K L : ChainComplex A ℤ} {f g : K ⟶ L}
    (h : Homotopy f g) : (chainComplexToDerived A).map f = (chainComplexToDerived A).map g :=
  DerivedCategory.Q_map_eq_of_homotopy A
    (HigherToposTheory.ChainComplexMappingGroups.negToCochainHomotopy h)

variable (A) in
/-- The functor from the homotopy category of chain complexes of projective objects to the derived
category. -/
noncomputable def projectiveComplexesToDerived :
    HomotopyCategory (isProjective A).FullSubcategory (.down ℤ) ⥤ DerivedCategory A :=
  CategoryTheory.Quotient.lift _
    ((isProjective A).ι.mapHomologicalComplex (.down ℤ) ⋙ chainComplexToDerived A)
    fun _ _ _ _ ⟨h⟩ => chainComplexToDerived_map_eq_of_homotopy ((isProjective A).ι.mapHomotopy h)

/-- Morphisms of the derived category from a K-projective complex are homotopy classes of maps. -/
private theorem Q_map_of_isKProjective (K L : CochainComplex A ℤ) [K.IsKProjective] :
    (∀ y : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L,
      ∃ f : K ⟶ L, DerivedCategory.Q.map f = y) ∧
    ∀ f g : K ⟶ L, DerivedCategory.Q.map f = DerivedCategory.Q.map g →
      Nonempty (Homotopy f g) := by
  let i := DerivedCategory.quotientCompQhIso A
  have hb := CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient _ _).obj L)
  refine ⟨fun y => ?_, fun f g h => ⟨HomotopyCategory.homotopyOfEq _ _ (hb.1 ?_)⟩⟩
  · obtain ⟨z, hz⟩ := hb.2 (i.hom.app K ≫ y ≫ i.inv.app L)
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective z
    refine ⟨f, (cancel_epi (i.hom.app K)).1 ?_⟩
    rw [← DerivedCategory.quotientCompQhIso_hom_naturality, hz]
    simp [i]
  · rw [← cancel_mono (i.hom.app L), DerivedCategory.quotientCompQhIso_hom_naturality,
      DerivedCategory.quotientCompQhIso_hom_naturality, h]

omit [HasDerivedCategory.{w} A] in
private theorem isZero_obj_iff {P : ObjectProperty A} (X : P.FullSubcategory) :
    IsZero X.obj ↔ IsZero X := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨ObjectProperty.hom_ext _, congrArg fun f : X ⟶ X => f.hom⟩

/-- The functor from complexes of projective objects to the derived category is bijective on the
morphisms from a bounded below complex to any complex. -/
theorem projectiveComplexesToDerived_map_bijective
    {K : ChainComplex (isProjective A).FullSubcategory ℤ} (hK : boundedBelow _ K)
    (L : ChainComplex (isProjective A).FullSubcategory ℤ) :
    Function.Bijective ((projectiveComplexesToDerived A).map :
      ((HomotopyCategory.quotient _ _).obj K ⟶ (HomotopyCategory.quotient _ _).obj L) → _) := by
  let ι := (isProjective A).ι.mapHomologicalComplex (.down ℤ)
  obtain ⟨a, ha⟩ := (boundedBelow_iff K).1 hK
  have : ((ChainComplex.cochainComplexEquivalence A).functor.obj (ι.obj K)).IsKProjective :=
    isKProjective_cochainComplex_of_projective (fun n => (K.X n).property) a
      fun n hn => (isZero_obj_iff _).2 (ha n hn)
  obtain ⟨h₁, h₂⟩ := Q_map_of_isKProjective
    ((ChainComplex.cochainComplexEquivalence A).functor.obj (ι.obj K))
    ((ChainComplex.cochainComplexEquivalence A).functor.obj (ι.obj L))
  constructor
  · intro f g h
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
    obtain ⟨H⟩ := h₂ _ _ h
    let H' : Homotopy (ι.map f) (ι.map g) :=
      HigherToposTheory.ChainComplexMappingGroups.cochainHomotopyToChain H
    refine HomotopyCategory.eq_of_homotopy _ _
      { hom := fun i j => ObjectProperty.homMk (H'.hom i j)
        zero := fun i j hij => ObjectProperty.hom_ext _ (H'.zero i j hij)
        comm := fun i => ObjectProperty.hom_ext _ ((H'.comm i).trans ?_) }
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp),
      dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    rfl
  · intro y
    obtain ⟨f, hf⟩ := h₁ y
    obtain ⟨f, rfl⟩ := (ChainComplex.cochainComplexEquivalence A).functor.map_surjective f
    exact ⟨(HomotopyCategory.quotient _ _).map
      { f := fun i => ObjectProperty.homMk (f.f i)
        comm' := fun i j h => ObjectProperty.hom_ext _ (f.comm i j) }, hf⟩

/-- Every bounded below chain complex is isomorphic in the derived category to a bounded below
complex of projective objects. -/
theorem exists_projective_iso_derived [EnoughProjectives A] {K : ChainComplex A ℤ}
    (hK : boundedBelow A K) :
    ∃ P : ChainComplex (isProjective A).FullSubcategory ℤ, boundedBelow _ P ∧
      Nonempty ((projectiveComplexesToDerived A).obj ((HomotopyCategory.quotient _ _).obj P) ≅
        (chainComplexToDerived A).obj K) := by
  obtain ⟨a, ha⟩ := (boundedBelow_iff K).1 hK
  obtain ⟨P, f, hP, hPa, _⟩ := exists_quasiIso_projective K a ha
  refine ⟨HomologicalComplex.liftObjectProperty _ P hP, (boundedBelow_iff _).2
    ⟨a, fun n hn => (isZero_obj_iff _).1 (hPa n hn)⟩, ⟨?_⟩⟩
  have := quasiIso_cochainComplex_map f
  have : IsIso ((chainComplexToDerived A).map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).2 this
  exact (asIso ((chainComplexToDerived A).map f) :)

/-- An object of the derived category comes from a bounded below chain complex exactly when its
homology vanishes in all sufficiently large cohomological degrees. -/
theorem exists_boundedBelow_iso_iff (X : DerivedCategory A) :
    (∃ K : ChainComplex A ℤ, boundedBelow A K ∧
      Nonempty ((chainComplexToDerived A).obj K ≅ X)) ↔
      ∀ᶠ n : ℤ in Filter.atTop, IsZero ((DerivedCategory.homologyFunctor A n).obj X) := by
  constructor
  · rintro ⟨K, hK, ⟨i⟩⟩
    obtain ⟨a, ha⟩ := (boundedBelow_iff K).1 hK
    have := (isStrictlyLE_cochainComplex_iff K a).2 ha
    have h : ((chainComplexToDerived A).obj K).IsLE (-a) :=
      (DerivedCategory.isLE_Q_obj_iff _ _).2 inferInstance
    exact Filter.eventually_atTop.2 ⟨-a + 1, fun n hn =>
      ((DerivedCategory.isLE_iff _ _).1 h n (by lia)).of_iso
        ((DerivedCategory.homologyFunctor A n).mapIso i.symm)⟩
  · intro h
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 h
    have : X.IsLE a := (DerivedCategory.isLE_iff X a).2 fun i hi => ha i hi.le
    obtain ⟨K, hK, ⟨i⟩⟩ := X.exists_iso_Q_obj_of_isLE a
    refine ⟨(ChainComplex.cochainComplexEquivalence A).inverse.obj K, (boundedBelow_iff _).2
      ⟨-a, fun n hn => K.isZero_of_isStrictlyLE a (-n) (by lia)⟩, ⟨DerivedCategory.Q.mapIso
        ((ChainComplex.cochainComplexEquivalence A).counitIso.app K) ≪≫ i.symm⟩⟩

end HigherAlgebra.Homology
