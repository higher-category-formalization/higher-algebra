module

public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
public import HigherToposTheory.Chapter6.UniversalArrows
import all HigherAlgebra.Adjunction.FiberUniversalArrow
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.RightMappingSpaceFibrations

/-!
# Restricting universal arrows

For [HA 2.3.4.9](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=279), the adjoint
of a given arrow is specified by a triangle with the unit. We test its invertibility
by universality of the original arrow. To test universality on a family of restrictions,
it suffices to construct one locally universal arrow from the given source and prove
that locally universal arrows are universal. Uniqueness supplies the converse.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Adjunction

attribute [local instance] LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {U : D ⟶ C}

/-- A universal arrow from an object to a functor is a universal arrow to the
corresponding object in the opposite quasicategory. -/
public theorem isUniversalArrow_iff_op (x : C _⦋0⦌) (y : D _⦋0⦌)
    (a : Edge x (U.app (op ⦋0⦌) y)) :
    letI : C.op.Quasicategory := quasicategory_op
    IsUniversalArrow U x y a ↔
      IsUniversalArrowTo (opFunctor.map U) (w := opObjEquiv.symm y) (opEdge a) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  constructor
  · intro h z
    obtain ⟨v, rfl⟩ := (opObjEquiv (X := D)).symm.surjective z
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan (UniversalMappingMap U x y v a)).1 (h v)
  · intro h z
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan (UniversalMappingMap U x y z a)).2
      (h (opObjEquiv.symm z))

/-- In a triangle exhibiting `g` as adjoint to `a`, the edge `g` is an equivalence
exactly when `a` is universal. -/
public theorem isEquivalenceEdge_iff_isUniversalArrow {F : C ⟶ D}
    {η : AdjunctionUnitTransformation F U} (hη : η.IsUnit)
    {x : C _⦋0⦌} {y : D _⦋0⦌} (a : Edge x (U.app (op ⦋0⦌) y))
    (g : Edge (F.app (op ⦋0⦌) x) y) (hg : Nonempty (Edge.CompStruct (η.component x) (g.map U) a)) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm g.edge) ↔ IsUniversalArrow U x y a := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  have hv := (isUniversalArrow_iff_op (U := U) x _ (η.component x)).mp (hη x)
  have h := hv.iff_isIso ((universalArrow_triangle_iff U g (η.component x) a).mpr hg)
  refine Iff.trans ?_ (h.symm.trans (isUniversalArrow_iff_op (U := U) x y a).symm)
  rw [HigherToposTheory.isIso_homMk_opEdge_iff, EdgeClass.isEquivalenceEdge_edge_iff]

private theorem edge_ndrec_eq {X : SSet.{u}} {x y z : X _⦋0⦌} (a : Edge x y) (h : y = z) :
    a.edge = (Eq.ndrec (motive := fun t ↦ Edge x t) a h).edge := by
  cases h
  rfl

/-- If a commuting square takes one universal arrow from `x` to a universal arrow,
then it takes every universal arrow from `x` to a universal arrow. -/
public theorem isUniversalArrow_restrict_of_exists
    {C' D' : SSet.{u}} [C'.Quasicategory] [D'.Quasicategory] {V : D' ⟶ C'}
    (R : D ⟶ D') (S : C ⟶ C') (w : U ≫ S = R ≫ V) {x : C _⦋0⦌}
    (hExists : ∃ (z : D _⦋0⦌) (b : Edge x (U.app (op ⦋0⦌) z)),
      IsUniversalArrow U x z b ∧ IsUniversalArrow V (S.app (op ⦋0⦌) x) (R.app (op ⦋0⦌) z)
        (Eq.ndrec (motive := fun t ↦ Edge _ t) (b.map S)
          (congrArg (fun H : D ⟶ C' ↦ H.app (op ⦋0⦌) z) w)))
    {y : D _⦋0⦌} (a : Edge x (U.app (op ⦋0⦌) y)) (ha : IsUniversalArrow U x y a) :
    IsUniversalArrow V (S.app (op ⦋0⦌) x) (R.app (op ⦋0⦌) y)
      (Eq.ndrec (motive := fun t ↦ Edge _ t) (a.map S)
        (congrArg (fun H : D ⟶ C' ↦ H.app (op ⦋0⦌) y) w)) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : C'.op.Quasicategory := quasicategory_op
  let : D'.op.Quasicategory := quasicategory_op
  obtain ⟨z, b, hb, hr⟩ := hExists
  have hb' := (isUniversalArrow_iff_op (U := U) x z b).mp hb
  obtain ⟨e, he, hw⟩ := hb'.exists_isIso ((isUniversalArrow_iff_op (U := U) x y a).mp ha)
  obtain ⟨f, rfl⟩ := Quasicategories.opEdge_surjective (x := z) (y := y) e
  obtain ⟨τ⟩ := (universalArrow_triangle_iff U f b a).mp hw
  -- Restrict the comparison triangle, transporting only the endpoints of its edges.
  have hr' := (isUniversalArrow_iff_op (U := V) _ _ _).mp hr
  apply (isUniversalArrow_iff_op (U := V) _ _ _).mpr
  refine (hr'.iff_exists_isIso _).mpr ⟨opEdge (f.map R), ?_, ?_⟩
  · exact (mapHomotopyCategory (opFunctor.map R)).map_isIso (homMk (opEdge f))
  · apply (universalArrow_triangle_iff V (f.map R) _ _).mpr
    exact ⟨(τ.map S).ofEq (edge_ndrec_eq _ _)
      (congrArg (fun H : D ⟶ C' ↦ H.app (op ⦋1⦌) f.edge) w) (edge_ndrec_eq _ _)⟩

/-- Suppose some arrow from `x` restricts to a universal arrow at every index and
every such arrow is universal. Then universality from `x` is detected by restriction. -/
public theorem isUniversalArrow_iff_forall_restrict
    {ι : Type v} {C' D' : ι → SSet.{u}} [∀ i, (C' i).Quasicategory] [∀ i, (D' i).Quasicategory]
    (V : ∀ i, D' i ⟶ C' i) (R : ∀ i, D ⟶ D' i) (S : ∀ i, C ⟶ C' i)
    (w : ∀ i, U ≫ S i = R i ≫ V i) (x : C _⦋0⦌) :
    let localUniversal (y : D _⦋0⦌) (a : Edge x (U.app (op ⦋0⦌) y)) : Prop :=
      ∀ i, IsUniversalArrow (V i) ((S i).app (op ⦋0⦌) x) ((R i).app (op ⦋0⦌) y)
        (Eq.ndrec (motive := fun t ↦ Edge _ t) (a.map (S i))
          (congrArg (fun H : D ⟶ C' i ↦ H.app (op ⦋0⦌) y) (w i)))
    (∃ y a, localUniversal y a) →
      (∀ y a, localUniversal y a → IsUniversalArrow U x y a) →
      ∀ y a, IsUniversalArrow U x y a ↔ localUniversal y a := by
  rintro localUniversal ⟨z, b, hb⟩ hGlobal y a
  refine ⟨fun ha i ↦ ?_, hGlobal y a⟩
  exact isUniversalArrow_restrict_of_exists (R i) (S i) (w i)
    ⟨z, b, hGlobal z b hb, hb i⟩ a ha

end HigherAlgebra.Adjunction
