module

public import HigherAlgebra.FinitePointed.InverseImageMaps
public import HigherAlgebra.Nerve.ReflectionHomotopy
import HigherAlgebra.Operad.Examples

/-!
# Maps between the reflections of chosen subsets

An inert map with full inverse image from a finite pointed set with a chosen subset to a finite
pointed set with all elements chosen is a reflection. We describe the maps between the reflections.
Maps with full inverse images give active maps, and inert maps give inert maps. The elements of the
reflection are the chosen elements.
-/

public section

open CategoryTheory
open HigherAlgebra.Nerve (StrictReflection)
open HigherAlgebra.FinitePointed.ChosenSubset (allInputs IsInverseImageMap)

universe u

namespace HigherAlgebra.FinitePointed

variable {M N L : FinitePointed.{u}}

/-- If the composite of two maps of finite pointed sets is active, then the first map is active. -/
theorem IsActive.of_comp {f : M ⟶ N} {g : N ⟶ L} (h : IsActive (f ≫ g)) : IsActive f :=
  Set.ext fun x ↦ ⟨fun hx ↦ (Set.ext_iff.1 h x).1 ((congrArg g.toFun hx).trans g.map_point),
    fun hx ↦ (congrArg f.toFun hx).trans f.map_point⟩

/-- If a composite and its first map are inert, then the second map is inert. -/
theorem IsInert.of_comp {f : M ⟶ N} {g : N ⟶ L} (hf : IsInert f) (h : IsInert (f ≫ g)) :
    IsInert g := by
  intro z
  obtain ⟨x, hx, hx'⟩ := h z
  refine ⟨f.toFun x, hx, fun y hy ↦ ?_⟩
  rcases y with _ | y
  · exact absurd (g.map_point.symm.trans hy) (by simp)
  · obtain ⟨x', h', -⟩ := hf y
    rw [← hx' x' ((congrArg g.toFun h').trans hy)]
    exact h'.symm

section

variable (R : StrictReflection allInputs.{u})
  (hR : ∀ x, IsInert (R.unit x).1 ∧ IsInverseImageMap (R.unit x)) {A B : ChosenSubset.{u}}

private theorem unit_comp_map (f : A ⟶ B) :
    R.unit A ≫ allInputs.map (R.functor.map f) = f ≫ R.unit B :=
  (R.unitNatTrans.naturality f).symm

include hR

/-- A map with full inverse image gives an active map between the reflections. -/
theorem isActive_reflection_map {f : A ⟶ B} (hf : IsInverseImageMap f) :
    IsActive (R.functor.map f) := by
  rw [← ChosenSubset.isInverseImageMap_allInputs_iff]
  refine IsInverseImageMap.of_inert_comp (g := R.unit A) ?_ (hR A).2 (hR A).1
  exact (congrArg (fun t ↦ IsInverseImageMap t) (unit_comp_map R f)).mpr (hf.comp (hR B).2)

/-- An inert map gives an inert map between the reflections. -/
theorem isInert_reflection_map {f : A ⟶ B} (hf : IsInert f.1) :
    IsInert (R.functor.map f) :=
  (hR A).1.of_comp (g := R.functor.map f)
    ((congrArg (fun t : A ⟶ _ ↦ IsInert t.1) (unit_comp_map R f)).mpr
      (inert.comp_mem _ _ hf (hR B).1))

private theorem nonempty_unique {X : FinitePointed.{u}} (x : ULift.{u} (Fin X.arity)) :
    Nonempty (Unique (ULift.{u} (Fin (R.obj (ChosenSubset.mk X {x})).arity))) := by
  obtain ⟨δ, -⟩ := (hR (ChosenSubset.mk X {x})).2.exists_equiv (hR _).1
  exact ⟨(((Equiv.Set.univ _).symm.trans δ.symm : _ ≃ ({x} : Set _))).unique⟩

/-- The reflection of a subset with one element has one element. -/
theorem arity_reflection_eq_one {X : FinitePointed.{u}} {S : Set (ULift.{u} (Fin X.arity))}
    (hS : ∃ x, S = {x}) : (R.obj (ChosenSubset.mk X S)).arity = 1 := by
  obtain ⟨x, rfl⟩ := hS
  simpa using Fintype.card_eq_one_iff_nonempty_unique.2 (nonempty_unique R hR x)

/-- The elements of the reflection of a subset `S` are the elements of the reflections of the
subsets with one element of `S`. -/
theorem exists_reflection_equiv {X : FinitePointed.{u}} {S : Set (ULift.{u} (Fin X.arity))}
    (f : ∀ s : S, ChosenSubset.mk X S ⟶ ChosenSubset.mk X {s.1}) (hf : ∀ s, (f s).1 = 𝟙 X) :
    ∃ α : (Σ s : S, ULift.{u} (Fin (R.obj (ChosenSubset.mk X {s.1})).arity)) ≃
        ULift.{u} (Fin (R.obj (ChosenSubset.mk X S)).arity),
      ∀ t, (R.functor.map (f t.1)).toFun (some (α t)) = some t.2 := by
  obtain ⟨ε, hε⟩ := (hR (ChosenSubset.mk X S)).2.exists_equiv (hR _).1
  choose δ hδ using fun s : S ↦ (hR (ChosenSubset.mk X {s.1})).2.exists_equiv (hR _).1
  have (s : S) := (nonempty_unique R hR s.1).some
  refine ⟨(Equiv.sigmaUnique _ _).trans (ε.trans (Equiv.Set.univ _)), fun t ↦ ?_⟩
  have h := congrArg (fun g ↦ g.1.toFun (some t.1.1)) (unit_comp_map R (f t.1))
  change (R.functor.map (f t.1)).toFun ((R.unit (ChosenSubset.mk X S)).1.toFun (some t.1.1)) =
    (R.unit (ChosenSubset.mk X {t.1.1})).1.toFun ((f t.1).1.toFun (some t.1.1)) at h
  rw [hε t.1, hf] at h
  exact h.trans ((hδ t.1 ⟨t.1.1, rfl⟩).trans (congrArg some ((this t.1).eq_default _ |>.trans
    ((this t.1).eq_default _).symm)))

end

end HigherAlgebra.FinitePointed
