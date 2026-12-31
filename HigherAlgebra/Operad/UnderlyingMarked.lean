module

public import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
public import HigherAlgebra.Operad.TrivialOperad
public import HigherAlgebra.Operad.UnderlyingCategory
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import HigherAlgebra.MarkedSimplicialSet.AbsoluteEquivalences
import HigherAlgebra.Operad.PowerOperad

/-!
# Weak equivalences over the object `⟨1⟩`

A marked simplicial set `X` gives an object of `MarkedOver inertEdges` with the constant map to
`⟨1⟩`. This file shows that a map `X ⟶ X'` is a weak equivalence for ∞-operads if and only if it is
a weak equivalence of marked simplicial sets
(`forall_isMarkedOperad_precomp_const_iff`).

The maps from the constant object of `X` to an ∞-operad `P` are the maps from `X` to the fiber of
`P` over `⟨1⟩`. This fiber is the underlying ∞-category of `P` with its equivalences marked
(`SmallInfinityOperad.fiberObj_preoperad`), and every ∞-category is of this form
(`SmallInfinityOperad.exists_underlying_iso`). So the fibers of ∞-operads over `⟨1⟩` are, up to
isomorphism, the ∞-categories with marked equivalences
(`SmallInfinityOperad.exists_iso_fiberObj_preoperad_iff`).
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory MonoidalClosed SSet
open HigherToposTheory (MarkedSSet simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

namespace SmallInfinityOperad

/-- The fiber over `⟨1⟩` of the marked simplicial set of an ∞-operad is the underlying ∞-category
with its equivalences marked. -/
theorem fiberObj_preoperad (P : SmallInfinityOperad.{u}) :
    letI := P.underlying.2
    fiberObj vertexOne P.preoperad = equivalenceMarking P.underlying.1 := by
  have := P.underlying.2
  exact eq_equivalenceMarking _ P.mem_marked_fiberObj_iff

/-- Every ∞-category is the underlying ∞-category of an ∞-operad over the trivial ∞-operad. -/
theorem exists_underlying_iso (C : SSet.{u}) [C.Quasicategory] :
    ∃ P : SmallInfinityOperad.{u}, (∃ q, q ≫ trivialOperad.{u} = P.1.2) ∧
      Nonempty (C ≅ P.underlying.1) := by
  obtain ⟨O, _, p, hp, ⟨i⟩⟩ := exists_isInfinityOperad_comp_trivialOperad C
  exact ⟨⟨⟨O, p ≫ trivialOperad⟩, ‹_›, hp⟩, ⟨p, rfl⟩, ⟨i⟩⟩

/-- A marked simplicial set is isomorphic to the fiber over `⟨1⟩` of an ∞-operad if and only if it
is isomorphic to an ∞-category with its equivalences marked. -/
theorem exists_iso_fiberObj_preoperad_iff (Y : MarkedSSet.{u}) :
    (∃ P : SmallInfinityOperad.{u}, Nonempty (Y ≅ fiberObj vertexOne P.preoperad)) ↔
      ∃ (C : SSet.{u}) (_ : C.Quasicategory), Nonempty (Y ≅ equivalenceMarking C) := by
  constructor
  · rintro ⟨P, h⟩
    exact ⟨P.underlying.1, P.underlying.2, P.fiberObj_preoperad ▸ h⟩
  · rintro ⟨C, _, ⟨i⟩⟩
    obtain ⟨P, -, ⟨j⟩⟩ := exists_underlying_iso C
    have := P.underlying.2
    exact ⟨P, ⟨i ≪≫ equivalenceMarkingIso j ≪≫ eqToIso P.fiberObj_preoperad.symm⟩⟩

end SmallInfinityOperad

open SmallInfinityOperad

/-- A map of marked simplicial sets, with the constant maps to `⟨1⟩`, induces weak homotopy
equivalences on the mapping spaces into all ∞-operads if and only if it is a weak equivalence of
marked simplicial sets. -/
theorem forall_isMarkedOperad_precomp_const_iff {X X' : MarkedSSet.{u}} (α : X ⟶ X') :
    (∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences
      (precomp ((const (const_mem_inertEdges vertexOne.{u})).map α) Z)) ↔
        absoluteCartesianEquivalences α := by
  let hs := const_mem_inertEdges vertexOne.{u}
  have key (N : MarkedSSet.{u}) (Z : MarkedOver inertEdges.{u}) (e : fiberObj vertexOne Z ≅ N) :
      simplicialGeometricWeakEquivalences (precomp ((const hs).map α) Z) ↔
        simplicialGeometricWeakEquivalences (markedCoreMap ((pre α).app N)) :=
    (nonempty_precomp_const_map_iso hs α e).elim
      simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
  rw [absoluteCartesianEquivalences_iff]
  refine ⟨fun h C _ ↦ ?_, fun h Z hZ ↦ ?_⟩
  · obtain ⟨P, -, ⟨i⟩⟩ := exists_underlying_iso C
    have := P.underlying.2
    exact (key _ _ (eqToIso P.fiberObj_preoperad ≪≫ (equivalenceMarkingIso i).symm)).1
      (h _ (isMarkedOperad_naturalPreoperad P.2.choose_spec))
  · obtain ⟨O, _, p, hp, rfl⟩ := hZ.exists_eq_naturalPreoperad
    let P : SmallInfinityOperad.{u} := ⟨⟨O, p⟩, ‹_›, hp⟩
    have := P.underlying.2
    exact (key _ _ (eqToIso P.fiberObj_preoperad)).2 (h _)

end HigherAlgebra.Operad
