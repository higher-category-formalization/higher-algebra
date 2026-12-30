module

public import HigherAlgebra.DGCategory.Nerve.DerivedTStructure
public import HigherAlgebra.DoldKan.EnrichedFunctor
public import HigherAlgebra.Projective.RightExactExtension
import HigherAlgebra.DGCategory.Nerve.InducedComparison
import HigherAlgebra.DoldKan.EnrichedFunctorEquivalence
import HigherAlgebra.Quasicategories.ExtensionAlongEquivalence

/-!
# Connective complexes of projective objects and simplicial projective objects

Let `A` be an abelian category with enough projective objects. We consider the differential graded
nerve of the bounded below chain complexes of projective objects of `A`, and its full subcategory
`M.connective` on the complexes whose homology vanishes in negative degrees.

Let `S` be a simplicial category of the complexes of projective objects in degrees `≥ 0`. The
comparison map from the homotopy coherent nerve of `S` to `M.connective` is a categorical
equivalence (`exists_comparison_connective`), because a bounded below complex of projective objects
without homology in negative degrees is homotopy equivalent to a complex in degrees `≥ 0`.

The Dold–Kan functor is an equivalence from `S` to the simplicial category of simplicial projective
objects. So there is an equivalence from `M.connective` to the homotopy coherent nerve of the
simplicial projective objects that extends the Dold–Kan functor. It is unique up to homotopy
(`exists_equivalence_simplicialObject`).
-/

public section

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory Opposite SimplicialThickening
open HigherAlgebra.DGNerve HigherAlgebra.DoldKan HigherAlgebra.Homology
open scoped Simplicial

universe v u

namespace HigherAlgebra

/-- Idempotents split in the category of projective objects. -/
instance isIdempotentComplete_isProjective (A : Type u) [Category.{v} A] [IsIdempotentComplete A] :
    IsIdempotentComplete (isProjective A).FullSubcategory where
  idempotents_split X p hp := by
    obtain ⟨Y, i, r, h, h'⟩ := IsIdempotentComplete.idempotents_split X.obj p.hom
      (congrArg (fun f => f.hom) hp)
    have : Projective X.obj := X.property
    have hY : Projective Y := Retract.projective ⟨i, r, h⟩
    exact ⟨⟨Y, hY⟩, ObjectProperty.homMk i, ObjectProperty.homMk r, ObjectProperty.hom_ext _ h,
      ObjectProperty.hom_ext _ h'⟩

/-- A complex in degrees `≥ 0` is bounded below. -/
theorem Homology.nonnegative_le_boundedBelow (A : Type u) [Category.{v} A] [Preadditive A] :
    nonnegative A ≤ boundedBelow A :=
  fun M hM => (boundedBelow_iff M).2 ⟨0, hM⟩

namespace DGCategory.SimplicialModel

variable {A : Type u} [Category.{v} A] [Abelian A]
  [SimplicialCategory (nonnegative (isProjective A).FullSubcategory).FullSubcategory]
  (S : (fullChainComplexDGCategory (nonnegative (isProjective A).FullSubcategory)).SimplicialModel)
  (M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel)

/-- There is exactly one map from the homotopy coherent nerve of the complexes of projective objects
in degrees `≥ 0` to the connective objects that keeps the complexes and is given by the formula of
the comparison map. This map is a categorical equivalence. -/
theorem exists_comparison_connective [EnoughProjectives A] :
    ∃ Φ : SimplicialNerve (nonnegative (isProjective A).FullSubcategory).FullSubcategory ⟶
        (fullSubcategory M.toSSet M.connective : SSet.{max u v}),
      (∀ Θ, Θ = Φ ↔ ∀ (n : ℕ) (F : (SimplicialNerve
          (nonnegative (isProjective A).FullSubcategory).FullSubcategory) _⦋n⦌),
        ∃ g : ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)} {m : ℤ}, HasEnds I a b m →
            MappingComplex.Family (EnrichedFunctor.obj F (vertex a)).obj
              (EnrichedFunctor.obj F (vertex b)).obj m,
          (M.equiv n (Θ.app (op ⦋n⦌) F).1).1 = ⟨fun j => ⟨(EnrichedFunctor.obj F (vertex j)).obj,
            nonnegative_le_boundedBelow _ _ (EnrichedFunctor.obj F (vertex j)).property⟩, g⟩ ∧
          ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℕ) (h : HasEnds I a b (m : ℤ))
            (e : Fin m → Fin (n + 1)) (he : Enumerates I a b e),
            g I h = ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
              S.chain ((EnrichedFunctor.map F (vertex a) (vertex b)).app (op ⦋m⦌)
                (flagSimplex (fun l => e (σ l)) h.2.2.1.le fun l => he.between (σ l)))) ∧
      SSet.categoricalEquivalences Φ := by
  let f (K : (nonnegative (isProjective A).FullSubcategory).FullSubcategory) :
      (boundedBelow (isProjective A).FullSubcategory).FullSubcategory :=
    ⟨K.obj, nonnegative_le_boundedBelow _ _ K.property⟩
  have hf : Function.Injective f := fun K L h =>
    fullSubcategory_obj_injective _ (congrArg (fun L => L.obj) h)
  let S' : ((fullChainComplexDGCategory
    (boundedBelow (isProjective A).FullSubcategory)).induced f).SimplicialModel := S
  have hP (x : M.toSSet _⦋0⦌) (hx : M.vertex x ∈ Set.range f) :
      M.connective (SSet.HomotopyCategory.mk x) := by
    obtain ⟨K, hK⟩ := hx
    refine NerveModel.connective_mk_iff.2 fun n hn => NerveModel.isZero_homology_of_isZero ?_
    rw [← hK]
    exact K.property n hn
  obtain ⟨Φ, h, -, h'⟩ := S'.exists_comparison_fullSubcategory M hf M.connective hP
  refine ⟨Φ, fun Θ => (h Θ).trans ?_, h' fun x hx => ?_⟩
  · exact forall₂_congr fun n F => S'.eq_ofInduced_coherentFamily_iff F _
  · obtain ⟨y, hy, e⟩ := NerveModel.exists_iso_of_isZero_homology
      (NerveModel.connective_mk_iff.1 hx)
    exact ⟨y, ⟨⟨(M.vertex y).obj, hy⟩, rfl⟩, e⟩

/-- An equivalence from the homotopy coherent nerve of the complexes of projective objects in
degrees `≥ 0` to the connective objects gives an equivalence from the connective objects to the
homotopy coherent nerve of the simplicial projective objects. It extends the Dold–Kan functor, and
it is unique up to homotopy with this property. -/
theorem exists_equivalence_simplicialObject
    {Φ : SimplicialNerve (nonnegative (isProjective A).FullSubcategory).FullSubcategory ⟶
      (fullSubcategory M.toSSet M.connective : SSet.{max u v})}
    (hΦ : SSet.categoricalEquivalences Φ) :
    ∃ E : (fullSubcategory M.toSSet M.connective : SSet.{max u v}) ⟶
        SimplicialNerve (SimplicialObject (isProjective A).FullSubcategory),
      SSet.categoricalEquivalences E ∧
      AreHomotopic (Φ ≫ E) (SimplicialNerve.map (enrichedFunctor S)) ∧
      ∀ E', AreHomotopic (Φ ≫ E') (SimplicialNerve.map (enrichedFunctor S)) →
        AreHomotopic E' E := by
  have := M.quasicategory
  have := S.quasicategory_simplicialNerve
  have : (fullSubcategory M.toSSet M.connective : SSet.{max u v}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨E, h, h'⟩ := exists_extension_along_categoricalEquivalence hΦ
    (SimplicialNerve.map (enrichedFunctor S))
  exact ⟨E, categoricalEquivalences_of_areHomotopic_comp hΦ
    (isCategoricalEquivalence_simplicialNerve_enrichedFunctor S).categoricalEquivalences h, h, h'⟩

end DGCategory.SimplicialModel

end HigherAlgebra
