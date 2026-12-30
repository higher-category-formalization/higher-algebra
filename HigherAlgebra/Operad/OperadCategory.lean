module

public import HigherAlgebra.Operad.NaturalPreoperad
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherAlgebra.Operad.AlgebraCore

/-!
# The simplicial category of ∞-operads

The type `SmallInfinityOperad` consists of the small ∞-operads. The mapping space from `P` to `Q` is
the mapping space of the corresponding marked simplicial sets over `N(Fin∗)`, in which the inert
edges are marked. Its vertices are the maps of ∞-operads from `P` to `Q`. The mapping spaces are Kan
complexes. After a change of universe we get a small simplicial category
`SmallInfinityOperad.simplicialCategory`, and its simplicial nerve is the ∞-category of ∞-operads.
-/

@[expose] public section

open CategoryTheory Limits SSet

universe u

namespace HigherAlgebra.Operad

/-- The type of small ∞-operads. -/
abbrev SmallInfinityOperad : Type (u + 1) :=
  {P : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} //
    ∃ _ : P.1.Quasicategory, IsInfinityOperad P.2}

namespace SmallInfinityOperad

instance (P : SmallInfinityOperad.{u}) : P.1.1.Quasicategory := P.2.choose

/-- The structure map of a small ∞-operad is an ∞-operad. -/
theorem isInfinityOperad (P : SmallInfinityOperad.{u}) : IsInfinityOperad P.1.2 := P.2.choose_spec

/-- The marked simplicial set over `N(Fin∗)` of an ∞-operad. -/
noncomputable abbrev preoperad (P : SmallInfinityOperad.{u}) : MarkedOver inertEdges.{u} :=
  naturalPreoperad P.1.2

/-- The enrichment of small ∞-operads in simplicial sets. -/
noncomputable instance : EnrichedCategory SSet.{u} SmallInfinityOperad.{u} where
  Hom P Q := P.preoperad ⟶[SSet.{u}] Q.preoperad
  id P := eId SSet.{u} P.preoperad
  comp P Q R := eComp SSet.{u} P.preoperad Q.preoperad R.preoperad
  id_comp P Q := e_id_comp SSet.{u} P.preoperad Q.preoperad
  comp_id P Q := e_comp_id SSet.{u} P.preoperad Q.preoperad
  assoc P Q R S := e_assoc SSet.{u} P.preoperad Q.preoperad R.preoperad S.preoperad

/-- The simplicial category of small ∞-operads. Its mapping spaces are lifted to the universe of its
objects. -/
noncomputable abbrev simplicialCategory : HigherToposTheory.SmallSimplicialCategory.{u + 1} :=
  HigherToposTheory.simplicialEnrichmentULift.{u, u + 1} SmallInfinityOperad.{u}

/-- The mapping spaces into an ∞-operad are Kan complexes. -/
theorem kanComplex_hom_preoperad (X : MarkedOver inertEdges.{u}) (Q : SmallInfinityOperad.{u}) :
    (X ⟶[SSet.{u}] Q.preoperad).KanComplex :=
  (isMarkedOperad_naturalPreoperad Q.isInfinityOperad).kanComplex_hom X

/-- The mapping spaces of the simplicial category of ∞-operads are Kan complexes. -/
instance kanComplex_hom (P Q : simplicialCategory.{u}) : (P ⟶[SSet.{u + 1}] Q).KanComplex :=
  (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2 (kanComplex_hom_preoperad _ Q)

end SmallInfinityOperad

end HigherAlgebra.Operad
