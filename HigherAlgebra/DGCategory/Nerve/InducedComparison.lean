module

public import HigherAlgebra.DGCategory.Nerve.Comparison
public import HigherAlgebra.DGCategory.Nerve.Induced
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter6.ColimitPreservingFunctorAccessibility
import HigherToposTheory.Chapter6.HypercompleteModelPresentation

/-!
# The comparison map to a full subcategory of the differential graded nerve

Let `D` be a differential graded category and let `f` be an injective map from a type `C'` to the
objects of `D`. Let `S` be a simplicial model of the differential graded category `D.induced f` with
the objects `C'`. The comparison map of `S` followed by the inclusion of nerves is a map from the
homotopy coherent nerve of `S` to the nerve of `D`.

Let `P` be a property of the vertices of the nerve of `D` that holds for the objects in the image of
`f`. We show that there is exactly one map from the homotopy coherent nerve of `S` to the full
subcategory given by `P` with the formula of the comparison map. It is fully faithful. It is a
categorical equivalence if every vertex with the property `P` is isomorphic in the homotopy category
to one whose object is in the image of `f`.
-/

public section

open CategoryTheory Finset HigherToposTheory Opposite SimplicialThickening
open HigherAlgebra.DGNerve HigherToposTheory.AccessibleLocalization
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory.SimplicialModel

variable {k : Type u} [CommRing k] {C C' : Type w} {D : DGCategory.{w, v} k C} {f : C' → C}
  [Category.{v} C'] [SimplicialCategory C'] (S : (D.induced f).SimplicialModel) (M : D.NerveModel)

/-- The formula of the comparison map determines the family of a simplex of the nerve of `D`. -/
theorem eq_ofInduced_coherentFamily_iff {n : ℕ} (F : (SimplicialNerve C') _⦋n⦌) (x : D.Family n) :
    x = ofInduced (S.coherentFamily F).1 ↔
      ∃ g : ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)} {m : ℤ}, HasEnds I a b m →
          (D.Map (f (EnrichedFunctor.obj F (vertex a)))
            (f (EnrichedFunctor.obj F (vertex b)))).X m,
        x = ⟨fun j => f (EnrichedFunctor.obj F (vertex j)), g⟩ ∧
        ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℕ) (h : HasEnds I a b (m : ℤ))
          (e : Fin m → Fin (n + 1)) (he : Enumerates I a b e),
          g I h = ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
            S.chain ((EnrichedFunctor.map F (vertex a) (vertex b)).app (op ⦋m⦌)
              (flagSimplex (fun l => e (σ l)) h.2.2.1.le fun l => he.between (σ l))) := by
  constructor
  · rintro rfl
    exact ⟨(S.coherentFamily F).1.2, rfl, fun I a b m h e he => S.coherentFamily_apply F h he⟩
  · rintro ⟨g, rfl, hg⟩
    refine (rfl : _ = ofInduced (D := D) (f := f)
      ⟨fun j => EnrichedFunctor.obj F (vertex j), g⟩).trans (congrArg ofInduced
        (family_ext rfl fun I a b z hI => heq_of_eq ?_))
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hI.nonneg
    obtain ⟨e, he⟩ := hI.exists_enumerates
    exact (hg I a b m hI e he).trans (S.coherentFamily_apply F hI he).symm

/-- Let `f` be injective, and let the property `P` hold for the objects in the image of `f`. There
is a fully faithful map from the homotopy coherent nerve of a simplicial model of `D.induced f` to
the full subcategory given by `P`. It is the only map that is given by the coherent families of the
model. -/
theorem exists_comparison_fullSubcategory (hf : Function.Injective f)
    (P : ObjectProperty M.toSSet.HomotopyCategory)
    (hP : ∀ x : M.toSSet _⦋0⦌, M.vertex x ∈ Set.range f → P (SSet.HomotopyCategory.mk x)) :
    ∃ Φ : SimplicialNerve C' ⟶ (fullSubcategory M.toSSet P : SSet.{max w v}),
      (∀ Θ : SimplicialNerve C' ⟶ (fullSubcategory M.toSSet P : SSet.{max w v}),
        Θ = Φ ↔ ∀ (n : ℕ) (F : (SimplicialNerve C') _⦋n⦌),
          (M.equiv n (Θ.app (op ⦋n⦌) F).1).1 = ofInduced (S.coherentFamily F).1) ∧
      SimplicialMap.IsFullyFaithful Φ ∧
      ((∀ x : M.toSSet _⦋0⦌, P (SSet.HomotopyCategory.mk x) → ∃ y : M.toSSet _⦋0⦌,
        M.vertex y ∈ Set.range f ∧
          Nonempty (SSet.HomotopyCategory.mk y ≅ SSet.HomotopyCategory.mk x)) →
        SSet.categoricalEquivalences Φ) := by
  let N := (D.induced f).nerveModel
  have := M.quasicategory
  have := N.quasicategory
  have := S.quasicategory_simplicialNerve
  have : (fullSubcategory M.toSSet P : SSet.{max w v}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨j, hj, hj', h⟩ := M.exists_mono_of_injective N hf
  have hr : SSet.Subcomplex.range j = fullSubcategory M.toSSet (M.inRange f) := by
    ext ⟨⟨n⟩⟩ t
    refine (h n t).trans ⟨fun H v => ?_, fun H i => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋n⦌ i :=
        ⟨v.toOrderHom 0, SimplexCategory.Hom.ext_zero_left _ _ rfl⟩
      exact (congrArg (· ∈ Set.range f) (M.vertex_map_const t i)).mpr (H i)
    · exact (congrArg (· ∈ Set.range f) (M.vertex_map_const t i)).mp
        (H (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
  have hjf : SimplicialMap.IsFullyFaithful j := by
    have h₁ : SimplicialMap.IsFullyFaithful (SSet.Subcomplex.range j).ι :=
      hr ▸ isFullyFaithful_fullSubcategory_ι _
    exact isFullyFaithful_comp (isFullyFaithful_of_categoricalEquivalences
      (MorphismProperty.of_isIso _ (SSet.Subcomplex.toRange j))) h₁
  have hle : SSet.Subcomplex.range (S.comparison N ≫ j) ≤ fullSubcategory M.toSSet P := by
    rintro _ _ ⟨F, rfl⟩ v
    have : j.app _ (S.comparison N |>.app _ F) ∈ (SSet.Subcomplex.range j).obj _ := ⟨_, rfl⟩
    rw [hr] at this
    exact hP _ (this v)
  let Φ : SimplicialNerve C' ⟶ (fullSubcategory M.toSSet P : SSet.{max w v}) :=
    SSet.Subcomplex.lift (S.comparison N ≫ j) hle
  have hΦ (n : ℕ) (F : (SimplicialNerve C') _⦋n⦌) :
      (M.equiv n (Φ.app (op ⦋n⦌) F).1).1 = ofInduced (S.coherentFamily F).1 :=
    (hj' n _).trans (congrArg (fun x => ofInduced x.1) (S.equiv_comparison N F))
  have hι := isFullyFaithful_fullSubcategory_ι (C := M.toSSet) P
  have hc : SimplicialMap.IsFullyFaithful (Φ ≫ (fullSubcategory M.toSSet P).ι) :=
    isFullyFaithful_comp (f := S.comparison N) (g := j)
      (isFullyFaithful_of_categoricalEquivalences (S.categoricalEquivalences_comparison N)) hjf
  refine ⟨Φ, fun Θ => ⟨fun h => h ▸ hΦ, fun H => ?_⟩,
    HypercompletePresentation.isFullyFaithful_of_comp hι hc, fun H => ?_⟩
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun F => Subtype.ext ?_)
    exact (M.equiv _).injective (Subtype.ext ((H _ F).trans (hΦ _ F).symm))
  · refine categoricalEquivalences_of_isFullyFaithful_comp hι hc fun x => ?_
    have hx : P (SSet.HomotopyCategory.mk x.1) := (mem_fullSubcategory_obj_zero _ _).1 x.2
    obtain ⟨y, ⟨X, hX⟩, e⟩ := H x.1 hx
    obtain ⟨s, rfl⟩ := (h 0 y).2 fun i =>
      ⟨X, hX.trans (congrArg _ (Subsingleton.elim (α := Fin 1) 0 i))⟩
    obtain ⟨F, rfl⟩ := (S.comparison_bijective N (n := 0) (by lia)).2 s
    exact ⟨F, e⟩

end HigherAlgebra.DGCategory.SimplicialModel
