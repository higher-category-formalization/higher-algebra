module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
import all HigherAlgebra.Fibrations.CocartesianSections
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherToposTheory.Chapter3.MarkedMappingSpaces
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# CoCartesian sections and left anodyne maps

Let `q : E ⟶ B` be a coCartesian fibration and let `i : A' ⟶ A` be a left anodyne map over `B`. We
show that restriction along `i` is a trivial Kan fibration from the coCartesian sections of `q` over
`A` to those over `A'`. In particular, if `A` has an initial vertex `a`, then a coCartesian section
over `A` is determined by its value at `a`.

The statement is HTT, Remark 3.1.3.4, for the sharp marking, stated for the simplicial sets
`mapsOverSubcomplex`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories (leftAnodyneExtensions)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A A' B E K L : SSet.{u}} {q : E ⟶ B}

/-- A family of coCartesian sections over `A'` with parameters in `L` extends along a left anodyne
map `A' ⟶ A`, relative to a given extension over `K ⊆ L`. -/
private theorem exists_sectionFamily_extension (hq : IsCartesianFibration (opFunctor.map q))
    {i : A' ⟶ A} (hi : leftAnodyneExtensions i) (b : A ⟶ B) (m : K ⟶ L) [Mono m]
    {φ : A ⊗ K ⟶ E} (hφ : IsSectionFamily q b φ) {ψ : A' ⊗ L ⟶ E}
    (hψ : IsSectionFamily q (i ≫ b) ψ) (w : i ▷ K ≫ φ = A' ◁ m ≫ ψ) :
    ∃ χ : A ⊗ L ⟶ E, IsSectionFamily q b χ ∧ A ◁ m ≫ χ = φ ∧ i ▷ L ≫ χ = ψ := by
  obtain ⟨g, rfl⟩ := exists_sectionFamily_eq hq b hφ
  obtain ⟨g', rfl⟩ := exists_sectionFamily_eq hq (i ≫ b) hψ
  have ht : trivialKanFibrations (cocartesianSectionsOpRestriction hq b i) :=
    trivialKanFibrations_flatMapOverPrecomp_natural _ (markedAnodyne_sharp_map_of_rightAnodyne
      ((LeanFormalizations.Quasicategories.leftAnodyneExtensions_iff_op_rightAnodyneExtensions
        i).1 hi)) hq
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  have sq : CommSq g (opFunctor.map m) (cocartesianSectionsOpRestriction hq b i) g' :=
    ⟨sectionFamily_injective hq (i ≫ b) (by
      rw [sectionFamily_restriction, sectionFamily_comp, w])⟩
  have : Mono (opFunctor.map m) := SSet.opEquivalence.functor.map_mono m
  have : HasLiftingProperty (opFunctor.map m) (cocartesianSectionsOpRestriction hq b i) :=
    ht _ (monomorphisms.infer_property _)
  exact ⟨sectionFamily hq b sq.lift, isSectionFamily_sectionFamily hq b _, by
    rw [← sectionFamily_comp, sq.fac_left], by rw [← sectionFamily_restriction, sq.fac_right]⟩

private theorem isSectionFamily_iff {a : A ⟶ B} {φ : A ⊗ K ⟶ E} :
    IsSectionFamily q a φ ↔ φ ≫ q = fst _ _ ≫ a ∧ ∀ x : K _⦋0⦌, ∀ e : (Δ[1] : SSet.{u}) ⟶ A,
      IsCocartesianEdge q (e ≫ lift (𝟙 A) (SSet.const x) ≫ φ) := by
  refine and_congr_right fun _ ↦ ⟨fun h x e ↦ ?_, fun h e x ↦ ?_⟩
  · have := h e x
    rwa [show lift e (SSet.const x) = e ≫ lift (𝟙 A) (SSet.const x) by
      rw [comp_lift, Category.comp_id, SSet.comp_const], Category.assoc] at this
  · rw [show lift e (SSet.const x) = e ≫ lift (𝟙 A) (SSet.const x) by
      rw [comp_lift, Category.comp_id, SSet.comp_const], Category.assoc]
    exact h x e

/-- Restriction along a left anodyne map `i : A' ⟶ A` is a trivial Kan fibration from the
coCartesian sections over `A` to those over `A'`. -/
theorem trivialKanFibrations_mapsOver_of_leftAnodyneExtensions (hq : IsCocartesianFibration q)
    {i : A' ⟶ A} (hi : leftAnodyneExtensions i) {b : A ⟶ B}
    {θ : (mapsOverSubcomplex b q (fun F ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ A,
        IsCocartesianEdge q (e ≫ F)) : SSet.{u}) ⟶
      (mapsOverSubcomplex (i ≫ b) q (fun F ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ A',
        IsCocartesianEdge q (e ≫ F)) : SSet.{u})}
    (hθ : θ ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre i).app E) :
    trivialKanFibrations θ := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro K L m hm
  have : Mono m := hm
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hf := (exists_comp_mapsOverInclusion_iff (uncurry (f ≫ mapsOverInclusion _ _ _))).1
    ⟨f, (curry_uncurry _).symm⟩
  have hg := (exists_comp_mapsOverInclusion_iff (uncurry (g ≫ mapsOverInclusion _ _ _))).1
    ⟨g, (curry_uncurry _).symm⟩
  obtain ⟨χ, hχ, h₁, h₂⟩ := exists_sectionFamily_extension hq hi b m
    (isSectionFamily_iff.2 hf) (isSectionFamily_iff.2 hg) (by
      rw [← uncurry_natural_left, ← uncurry_pre_app, Category.assoc, ← hθ, ← Category.assoc,
        ← Category.assoc, sq.w])
  obtain ⟨l, hl⟩ := (exists_comp_mapsOverInclusion_iff (a := b) (p := q)
    (Q := fun F ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ A, IsCocartesianEdge q (e ≫ F)) χ).2
      (isSectionFamily_iff.1 hχ)
  refine ⟨⟨l, ?_, ?_⟩⟩
  · rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, hl, ← curry_natural_left, h₁,
      curry_uncurry]
  · rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, hθ, ← Category.assoc, hl,
      curry_pre_app, h₂, curry_uncurry]

end HigherAlgebra.Quasicategory
