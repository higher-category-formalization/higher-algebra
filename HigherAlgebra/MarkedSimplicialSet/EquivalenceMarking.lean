module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter5.FactorizationLocalization

/-!
# ∞-categories with marked equivalences

An ∞-category `C` gives the marked simplicial set `equivalenceMarking C`, whose marked edges are the
equivalences of `C`. An edge is an equivalence if and only if it is invertible
(`isEquivalenceEdge_iff_nonempty_invStruct`). So a marked ∞-category is of this form if and only if
its marked edges are the invertible edges (`eq_equivalenceMarking`).
-/

public section

open CategoryTheory SSet
open HigherToposTheory (IsEquivalenceEdge MarkedSSet SmallQuasicategory isEquivalenceEdge_const)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- A small ∞-category is a quasicategory. -/
instance quasicategory_smallQuasicategory (C : SmallQuasicategory.{u}) : C.1.Quasicategory := C.2

/-- An edge of an ∞-category is an equivalence if and only if it is invertible. -/
theorem isEquivalenceEdge_iff_nonempty_invStruct {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge e ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct :=
  HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _

/-- The marked simplicial set of an ∞-category with its equivalences marked. -/
abbrev equivalenceMarking (C : SSet.{u}) [C.Quasicategory] : MarkedSSet.{u} where
  obj := C
  marked := {e | IsEquivalenceEdge e}
  const_mem x := isEquivalenceEdge_const x

/-- A marked ∞-category in which the marked edges are the invertible edges is `equivalenceMarking`
of its underlying ∞-category. -/
theorem eq_equivalenceMarking (X : MarkedSSet.{u}) [X.obj.Quasicategory]
    (h : ∀ e, e ∈ X.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    X = equivalenceMarking X.obj := by
  obtain ⟨C, m, hm⟩ := X
  obtain rfl : m = {e | IsEquivalenceEdge e} :=
    Set.ext fun e ↦ (h e).trans (isEquivalenceEdge_iff_nonempty_invStruct e).symm
  rfl

/-- Maps of ∞-categories preserve equivalences. -/
@[expose]
def equivalenceMarkingMap {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) :
    equivalenceMarking C ⟶ equivalenceMarking D where
  hom := f
  map_mem {e} he := (isEquivalenceEdge_iff_nonempty_invStruct _).2
    (((isEquivalenceEdge_iff_nonempty_invStruct e).1 he).map fun J ↦
      (J.map f).ofEq (SSet.yonedaEquiv_comp _ _).symm)

/-- Isomorphic ∞-categories with marked equivalences are isomorphic. -/
@[expose]
def equivalenceMarkingIso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (i : C ≅ D) :
    equivalenceMarking C ≅ equivalenceMarking D where
  hom := equivalenceMarkingMap i.hom
  inv := equivalenceMarkingMap i.inv
  hom_inv_id := MarkedSSet.hom_ext i.hom_inv_id
  inv_hom_id := MarkedSSet.hom_ext i.inv_hom_id

/-- The identity as a map from an ∞-category with only its degenerate edges marked to the
∞-category with its equivalences marked. -/
@[expose]
def flatToEquivalenceMarking (C : SSet.{u}) [C.Quasicategory] :
    MarkedSSet.flat.obj C ⟶ equivalenceMarking C where
  hom := 𝟙 C
  map_mem {e} he := by
    obtain ⟨x, rfl⟩ := he
    exact (equivalenceMarking C).const_mem x

end HigherAlgebra
