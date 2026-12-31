module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.SiftedSimplicialSets

@[expose] public section

open CategoryTheory Limits SSet
open HigherToposTheory (IsColimitDiagram IsSifted simplicialRightCone simplicialRightConeDiagram)
open scoped Classical Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 3.2.3.6 (p. 367). For a sifted simplicial set `K`, suppose each
factor and the target admit `K`-indexed colimits. If a functor out of the finite product
preserves these colimits in each variable with all other objects fixed arbitrarily, it
takes every colimit cone of shape `K` to a colimit cone. The family may be empty. -/
def jointPreservationOfSiftedColimits : Prop :=
  let AdmitsColimitsOfShape (K A : SSet.{u}) : Prop :=
    ∀ p : K ⟶ A, ∃ c : simplicialRightCone K ⟶ A,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c
  let PreservesColimitsOfShape (K : SSet.{u}) {A B : SSet.{u}} (G : A ⟶ B) : Prop :=
    ∀ c : simplicialRightCone K ⟶ A, IsColimitDiagram c → IsColimitDiagram (c ≫ G)
  ∀ (K : SSet.{u}), IsSifted K →
    ∀ (I : Type u) [Finite I] (C : I → SSet.{u}) [∀ i, (C i).Quasicategory]
      (D : SSet.{u}) [D.Quasicategory] (F : (∏ᶜ C) ⟶ D),
      (∀ i, AdmitsColimitsOfShape K (C i)) → AdmitsColimitsOfShape K D →
      (∀ (i : I) (x : ∀ j, j ≠ i → (C j) _⦋0⦌),
        let sliceMap : C i ⟶ ∏ᶜ C := Pi.lift fun j ↦
          if h : j = i then eqToHom (congrArg C h.symm) else SSet.const (x j h)
        PreservesColimitsOfShape K (sliceMap ≫ F)) →
      PreservesColimitsOfShape K F

end HASpec
