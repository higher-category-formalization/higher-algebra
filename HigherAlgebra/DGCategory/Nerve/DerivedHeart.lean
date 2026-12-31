module

public import HigherAlgebra.DGCategory.Nerve.DerivedTStructure
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.Nerve.HomotopyCategoryFunctors
import HigherAlgebra.Projective.RightExactExtension
import HigherAlgebra.Stable.HeartNerve
import HigherToposTheory.Chapter5.PresheafRecognition
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The heart of the nerve of complexes of projective objects

Let `A` be an abelian category with enough projective objects. We consider the differential graded
nerve of the bounded below chain complexes of projective objects of `A`, with its t-structure. We
prove that homology in degree zero gives an equivalence from the heart to the nerve of `A`.

On homotopy categories, homology in degree zero is fully faithful on the heart, because every object
of the heart is isomorphic to one whose complex vanishes in negative degrees. It is essentially
surjective, because every object of `A` has a projective resolution. The result follows, because the
heart of a t-structure is equivalent to the nerve of its homotopy category.

The inverse functor can be chosen with values in the complexes that vanish in negative degrees.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HomologicalComplex (homologyMap)
open HigherAlgebra.Homology
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]
  (M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel)

/-- The heart: the full subcategory on the objects whose homology vanishes in nonzero degrees. -/
noncomputable abbrev heart : M.toSSet.Subcomplex :=
  fullSubcategory M.toSSet (M.connective ⊓ M.coconnective)

variable {M}

private theorem heart_vertex (x : (M.heart : SSet) _⦋0⦌) :
    (∀ n < 0, IsZero ((M.complex x.1).homology n)) ∧
      ∀ n > 0, IsZero ((M.complex x.1).homology n) :=
  have h := (mem_fullSubcategory_obj_zero _ _).1 x.2
  ⟨connective_mk_iff.1 h.1, coconnective_mk_iff.1 h.2⟩

private theorem nonempty_fullyFaithful_ι :
    Nonempty (mapHomotopyCategory M.heart.ι).FullyFaithful :=
  have := M.quasicategory
  (isFullyFaithful_fullSubcategory_ι _).ordinary

/-- Every object of the heart is isomorphic in the homotopy category of the heart to one whose
complex vanishes in negative degrees. -/
private theorem exists_iso_heart [EnoughProjectives A] (x : (M.heart : SSet) _⦋0⦌) :
    ∃ p : (M.heart : SSet) _⦋0⦌, (∀ n < 0, IsZero ((M.vertex p.1).obj.X n)) ∧
      Nonempty (SSet.HomotopyCategory.mk p ≅ SSet.HomotopyCategory.mk x) := by
  obtain ⟨p, hp, ⟨e⟩⟩ := exists_iso_of_isZero_homology (heart_vertex x).1
  have hp' : p ∈ M.heart.obj (op ⦋0⦌) := (mem_fullSubcategory_obj_zero _ _).2
    ⟨connective_mk_iff.2 fun n hn => isZero_homology_of_isZero (hp n hn),
      coconnective_mk_iff.2 fun n hn =>
        ((heart_vertex x).2 n hn).of_iso (nonempty_homology_iso ⟨e⟩ n).some⟩
  obtain ⟨h⟩ := nonempty_fullyFaithful_ι (M := M)
  exact ⟨⟨p, hp'⟩, hp, ⟨h.preimageIso e⟩⟩

variable (M) in
/-- Homology in degree zero is an equivalence from the homotopy category of the heart to `A`. -/
theorem exists_isEquivalence_homotopyCategory_heart [EnoughProjectives A] :
    ∃ H : (M.heart : SSet).HomotopyCategory ⥤ A, H.IsEquivalence ∧
      ∀ t : (M.heart : SSet) _⦋1⦌, ComposableArrows.mk₁ (H.map (homMk (Edge.mk' t))) =
        ComposableArrows.mk₁ (homologyMap (complexMap (Edge.mk' t.1)) 0) := by
  obtain ⟨G, hG, hG'⟩ := M.exists_homologyFunctor 0
  obtain ⟨hι⟩ := nonempty_fullyFaithful_ι (M := M)
  let H := mapHomotopyCategory M.heart.ι ⋙ G
  have key (p y : (M.heart : SSet) _⦋0⦌) (hp : ∀ n < 0, IsZero ((M.vertex p.1).obj.X n)) :
      Function.Bijective
        (H.map : (SSet.HomotopyCategory.mk p ⟶ SSet.HomotopyCategory.mk y) → _) :=
    (homologyFunctor_map_bijective hG' hp (heart_vertex y).2).comp (hι.map_bijective _ _)
  have bij (X Y : (M.heart : SSet).HomotopyCategory) :
      Function.Bijective (H.map : (X ⟶ Y) → _) := by
    obtain ⟨x, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective X
    obtain ⟨y, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective Y
    obtain ⟨p, hp, ⟨e⟩⟩ := exists_iso_heart x
    refine ⟨fun f g h => (cancel_epi e.hom).1 ((key p y hp).1 ?_), fun f => ?_⟩
    · rw [H.map_comp, H.map_comp, h]
    · obtain ⟨g, hg⟩ := (key p y hp).2 (H.map e.hom ≫ f)
      exact ⟨e.inv ≫ g, (cancel_epi (H.map e.hom)).1
        (by rw [← H.map_comp, e.hom_inv_id_assoc, hg])⟩
  have : H.Faithful := ⟨fun h => (bij _ _).1 h⟩
  have : H.Full := ⟨fun f => (bij _ _).2 f⟩
  have : H.EssSurj := ⟨fun a => by
    obtain ⟨p, f, hp, hf⟩ := M.exists_vertex_isIso_homologyMap
      ((HomologicalComplex.single A (.down ℤ) 0).obj a) 0
    have hp' : p ∈ M.heart.obj (op ⦋0⦌) := (mem_fullSubcategory_obj_zero _ _).2
      ⟨connective_mk_iff.2 fun n hn => isZero_homology_of_isZero (hp n hn),
        coconnective_mk_iff.2 fun n hn =>
          have := hf n hn.le
          (HomologicalComplex.isZero_single_obj_homology (.down ℤ) 0 a n hn.ne').of_iso
            (asIso (homologyMap f n))⟩
    have := hf 0 le_rfl
    exact ⟨SSet.HomotopyCategory.mk ⟨p, hp'⟩, ⟨eqToIso (hG p) ≪≫ asIso (homologyMap f 0) ≪≫
      (HomologicalComplex.homologyFunctorSingleIso A (.down ℤ) 0).app a⟩⟩⟩
  exact ⟨H, { }, fun t => ComposableArrows.arrowEquiv.injective (hG' _ _ (Edge.mk' t.1))⟩

variable (M) in
/-- There is exactly one map from the heart to the nerve of `A` that sends each edge to the map on
homology in degree zero. -/
theorem existsUnique_hom_nerve_heart [EnoughProjectives A] :
    ∃! Φ : (M.heart : SSet) ⟶ CategoryTheory.nerve A,
      ∀ t : (M.heart : SSet) _⦋1⦌, Φ.app (op ⦋1⦌) t =
        ComposableArrows.mk₁ (homologyMap (complexMap (Edge.mk' t.1)) 0) := by
  obtain ⟨H, -, hH⟩ := M.exists_isEquivalence_homotopyCategory_heart
  simpa only [hH] using existsUnique_hom_nerve H

/-- Homology in degree zero is an equivalence from the heart to the nerve of `A`. -/
theorem categoricalEquivalences_heart [EnoughProjectives A]
    {Φ : (M.heart : SSet) ⟶ CategoryTheory.nerve A}
    (hΦ : ∀ t : (M.heart : SSet) _⦋1⦌, Φ.app (op ⦋1⦌) t =
      ComposableArrows.mk₁ (homologyMap (complexMap (Edge.mk' t.1)) 0)) :
    SSet.categoricalEquivalences Φ := by
  obtain ⟨H, _, hH⟩ := M.exists_isEquivalence_homotopyCategory_heart
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  obtain ⟨_, hC⟩ := quasicategory_and_isStable_of_boundedBelow M
  exact categoricalEquivalences_of_hom_nerve
    (M.isTStructure_of_projective.categoricalEquivalences_nerveAdjunction_unit hC) H
    fun t => (hΦ t).trans (hH t).symm

/-- An equivalence from the heart to the nerve of `A` has an inverse whose values are complexes that
vanish in negative degrees. -/
theorem exists_inverse_heart [EnoughProjectives A] {Φ : (M.heart : SSet) ⟶ CategoryTheory.nerve A}
    (hΦ : SSet.categoricalEquivalences Φ) :
    ∃ Ψ : CategoryTheory.nerve A ⟶ (M.heart : SSet),
      (∀ (X : (CategoryTheory.nerve A) _⦋0⦌), ∀ n < 0,
        IsZero ((M.vertex (Ψ.app (op ⦋0⦌) X).1).obj.X n)) ∧
      AreHomotopic (Ψ ≫ Φ) (𝟙 _) ∧ AreHomotopic (Φ ≫ Ψ) (𝟙 _) := by
  have := M.quasicategory
  have : (M.heart : SSet).Quasicategory := fullSubcategory_quasicategory _
  let Q : ObjectProperty (M.heart : SSet).HomotopyCategory := fun X =>
    ∃ x, SSet.HomotopyCategory.mk x = X ∧ ∀ n < 0, IsZero ((M.vertex x.1).obj.X n)
  let K := fullSubcategory (M.heart : SSet) Q
  have : (K : SSet).Quasicategory := fullSubcategory_quasicategory _
  have hK (x : (K : SSet) _⦋0⦌) : ∀ n < 0, IsZero ((M.vertex x.1.1).obj.X n) := by
    obtain ⟨y, hy, h⟩ := (mem_fullSubcategory_obj_zero _ _).1 x.2
    exact SSet.HomotopyCategory.objEquiv.symm.injective hy ▸ h
  have hj : SSet.categoricalEquivalences K.ι :=
    categoricalEquivalences_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) ⟨fun X => by
      obtain ⟨x, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective X
      obtain ⟨p, hp, h⟩ := exists_iso_heart x
      exact ⟨SSet.HomotopyCategory.mk
        ⟨p, (mem_fullSubcategory_obj_zero _ _).2 ⟨p, rfl, hp⟩⟩, h⟩⟩
  obtain ⟨g, hg, hg'⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1
    (MorphismProperty.comp_mem _ _ _ hj hΦ)
  obtain ⟨h, hh, -⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 hΦ
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at hg' hh
  have e : AreHomotopic (g ≫ K.ι) h := by
    simpa using (hh.symm.comp_left (g ≫ K.ι)).trans (by simpa using hg'.comp_right h)
  exact ⟨g ≫ K.ι, fun X => hK (g.app _ X), by simpa using hg', (e.comp_left Φ).trans hh⟩

end HigherAlgebra.DGCategory.NerveModel
