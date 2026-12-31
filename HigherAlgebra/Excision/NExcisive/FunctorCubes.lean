module

public import HigherAlgebra.Excision.Cubes
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter1.FinitePosetAttachment
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
# Cubes of functors

A cube of functors `A ⟶ C` is Cartesian or strongly cocartesian if its value at every object of `A`
has this property. The converse holds if `C` has finite limits or finite colimits. We also show that
taking the union with a fixed subset preserves strongly cocartesian cubes.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Limits
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits
  admitsFiniteLimits_iff_exists_isLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S : Type u} {A C : SSet.{u}} [C.Quasicategory]

/-- A cube of functors is Cartesian if all its values are Cartesian cubes. -/
theorem IsCartesianCube.of_evalAtVertex {X : nerve (Set S) ⟶ (ihom A).obj C}
    (h : ∀ a, IsCartesianCube (X ≫ evalAtVertex a C)) : IsCartesianCube X := by
  have hR (T : Set S) (_ : T.Nonempty) : ∅ ≤ T := bot_le
  obtain ⟨c, ⟨hl, hr⟩, -⟩ := existsUnique_leftCone hR
  refine ⟨c, hl, hr, isLimitDiagram_functor_of_pointwise _ fun a ↦ ?_⟩
  exact (congrArg IsLimitDiagram (Category.assoc _ _ _)).mpr
    ((isLimitOver_iff_of_cone hR hl hr _).1 (h a))

/-- The values of a Cartesian cube of functors are Cartesian cubes if `C` has finite limits. -/
theorem IsCartesianCube.comp_evalAtVertex [Finite S] (hC : AdmitsFiniteLimits C)
    {X : nerve (Set S) ⟶ (ihom A).obj C} (h : IsCartesianCube X) (a : A _⦋0⦌) :
    IsCartesianCube (X ≫ evalAtVertex a C) := by
  obtain ⟨c, hl, hr, hc⟩ := h
  have : (nerve {T : Set S // T.Nonempty}).Finite := FinitePosetAttachment.nerveFin
  refine ⟨c, hl, hr, ?_⟩
  exact (congrArg IsLimitDiagram (Category.assoc _ _ _)).mp ((isLimitDiagram_functor_iff _ fun _ ↦
    (admitsFiniteLimits_iff_exists_isLimitDiagram C).1 hC (nerve {T : Set S // T.Nonempty}) _).1
      hc a)

/-- A cube of functors is strongly cocartesian if all its values are strongly cocartesian cubes. -/
theorem IsStronglyCocartesianCube.of_evalAtVertex {X : nerve (Set S) ⟶ (ihom A).obj C}
    (h : ∀ a, IsStronglyCocartesianCube (X ≫ evalAtVertex a C)) : IsStronglyCocartesianCube X := by
  intro T
  have hR (T' : Set S) (h : T' ⊆ T ∧ T'.encard ≤ 1) : T' ≤ T := h.1
  obtain ⟨c, ⟨hl, hr⟩, -⟩ := existsUnique_rightCone hR
  have key (a) : IsColimitDiagram ((c ≫ X) ≫ evalAtVertex a C) :=
    (congrArg IsColimitDiagram (Category.assoc _ _ _)).mpr
      ((isColimitOver_iff_of_cone hR hl hr _).1 (h a T))
  exact ⟨c, hl, hr, (isColimitDiagram_functorSimplicialSet_iff _ fun a ↦
    ⟨_, (Category.assoc _ _ _).symm, key a⟩).2 key⟩

/-- The values of a strongly cocartesian cube of functors are strongly cocartesian cubes if `C` has
finite colimits. -/
theorem IsStronglyCocartesianCube.comp_evalAtVertex [Finite S] (hC : AdmitsFiniteColimits C)
    {X : nerve (Set S) ⟶ (ihom A).obj C} (h : IsStronglyCocartesianCube X) (a : A _⦋0⦌) :
    IsStronglyCocartesianCube (X ≫ evalAtVertex a C) := by
  intro T
  obtain ⟨c, hl, hr, hc⟩ := h T
  have : (nerve {T' : Set S // T' ⊆ T ∧ T'.encard ≤ 1}).Finite := FinitePosetAttachment.nerveFin
  exact ⟨c, hl, hr, (congrArg IsColimitDiagram (Category.assoc _ _ _)).mp
    ((isColimitDiagram_functorSimplicialSet_iff _ fun _ ↦
      hC (nerve {T' : Set S // T' ⊆ T ∧ T'.encard ≤ 1}) _).1 hc a)⟩

/-- The map of cubes given by the union with `T`. -/
@[expose] def unionMap (T : Set S) : Set S →o Set S where
  toFun U := T ∪ U
  monotone' _ _ h := Set.union_subset_union_right T h

/-- The union with a fixed subset preserves strongly cocartesian cubes. -/
theorem IsStronglyCocartesianCube.union [Finite S] {X : nerve (Set S) ⟶ C}
    (h : IsStronglyCocartesianCube X) (T : Set S) :
    IsStronglyCocartesianCube (nerveMap (unionMap T).monotone.functor ≫ X) := by
  rw [isStronglyCocartesianCube_iff_isColimitOver_union] at h ⊢
  intro U U'
  have h' := h (T ∪ U) (T ∪ U')
  rw [show T ∪ U ∪ (T ∪ U') = unionMap T (U ∪ U') from (Set.union_union_distrib_left ..).symm] at h'
  refine (isColimitOver_comp_iff (unionMap T) (fun x hx ↦ ?_) (fun b hb ↦ ?_) (fun x hx ↦ ?_)
    (fun b hb ↦ ?_) X).2 h'
  · exact hx.elim (·.trans Set.subset_union_left) (·.trans Set.subset_union_right)
  · exact hb.elim (·.trans ((unionMap T).monotone Set.subset_union_left))
      (·.trans ((unionMap T).monotone Set.subset_union_right))
  · exact hx.imp (fun h ↦ (unionMap T).monotone h) fun h ↦ (unionMap T).monotone h
  · have hm : b \ T ∈ {x | (x ≤ U ∨ x ≤ U') ∧ b ≤ unionMap T x} :=
      ⟨hb.imp (fun h ↦ Set.sdiff_subset_iff.2 h) (fun h ↦ Set.sdiff_subset_iff.2 h),
        Set.sdiff_subset_iff.1 le_rfl⟩
    exact ⟨⟨_, hm⟩, .inr fun x hx y hy ↦
      ⟨_, hm, Set.sdiff_subset_iff.2 hx.2, Set.sdiff_subset_iff.2 hy.2⟩⟩

end HigherAlgebra.Excision
