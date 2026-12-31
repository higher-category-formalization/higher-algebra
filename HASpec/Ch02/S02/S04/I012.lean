module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsQuasicategoryLeftAdjoint fullSubcategory)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.2.4.12 (pp. 214–215), with a strict-fiber qualification.
For a coCartesian fibration, suppose the full subcategory is reflective in every fiber
and every transport preserves the classes inverted by the fiber reflectors. Then the
full subcategory is reflective in the total space and the projection takes every arrow
inverted by the total reflector to an equivalence.

Conversely, assume the full subcategory is closed under equivalences. This ensures that
the replacement of a localization by one over an identity on p. 214 keeps its target
in the specified subcategory. The fibers and transport data are those of Lemma 2.2.4.11.

For arbitrary vertex subsets, the unqualified converse fails for strict fibers. Take
the identity of the nerve of the groupoid with two objects and one arrow between each
ordered pair. The full subcategory on one object is reflective and all arrows project
to equivalences. Its fiber over the other object is empty inside a nonempty fiber. -/
def reflectiveSubcategoryFiberwise : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D), IsCocartesianFibration p →
    ∀ P : ObjectProperty C.HomotopyCategory,
      let C' : C.Subcomplex := fullSubcategory C P
      let fiber (d : D _⦋0⦌) : SSet.{u} := pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)
      let inc (d : D _⦋0⦌) : fiber d ⟶ C := pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)
      let part (d : D _⦋0⦌) : ObjectProperty (fiber d).HomotopyCategory :=
        fun c ↦ P (HomotopyCategory.mk ((inc d).app (op ⦋0⦌) (HomotopyCategory.objEquiv c)))
      let fiber' (d : D _⦋0⦌) : (fiber d).Subcomplex := fullSubcategory (fiber d) (part d)
      let isTransport {d d' : D _⦋0⦌} (g : Edge d d') (F : fiber d ⟶ fiber d')
          (H : fiber d ⊗ (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
        ι₀ ≫ H = inc d ∧ ι₁ ≫ H = F ≫ inc d' ∧
        H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
        ∀ c : (fiber d) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
      let fiberwise : Prop :=
        ∃ L : ∀ d : D _⦋0⦌, fiber d ⟶ (fiber' d : SSet.{u}),
          (∀ d : D _⦋0⦌, IsQuasicategoryLeftAdjoint (L d) (fiber' d).ι) ∧
          ∀ (d d' : D _⦋0⦌) (g : Edge d d') (F : fiber d ⟶ fiber d')
            (H : fiber d ⊗ (Δ[1] : SSet.{u}) ⟶ C), isTransport g F H →
            ∀ f : (Δ[1] : SSet.{u}) ⟶ fiber d,
              IsEquivalenceEdge (f ≫ L d) → IsEquivalenceEdge ((f ≫ F) ≫ L d')
      let total : Prop :=
        ∃ L : C ⟶ (C' : SSet.{u}), IsQuasicategoryLeftAdjoint L C'.ι ∧
          ∀ f : (Δ[1] : SSet.{u}) ⟶ C,
            IsEquivalenceEdge (f ≫ L) → IsEquivalenceEdge (f ≫ p)
      (fiberwise → total) ∧ (P.IsClosedUnderIsomorphisms → total → fiberwise)

end HASpec
