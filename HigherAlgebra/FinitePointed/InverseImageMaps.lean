module

public import HigherAlgebra.FinitePointed.SubsetReflection
public import HigherAlgebra.Quasicategory.NerveCommaObject

/-!
# Maps with a full inverse image

A map `(M, S) ⟶ (N, T)` of finite pointed sets with chosen subsets is a map `α : M ⟶ N` such that
`S` contains the inverse image of `T`. The predicate `IsInverseImageMap` says that `S` is equal to
the inverse image. We prove the rules for composites and describe inert and active maps in these
terms. An inert map with full inverse image to an object with all elements chosen is a reflection.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (nerveEdge nerveVertex)

universe u

namespace HigherAlgebra.FinitePointed

/-- A map of finite pointed sets is active if it sends only the basepoint to the basepoint. -/
def IsActive {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}

namespace ChosenSubset

variable {M N L : FinitePointed.{u}} {A B B' : ChosenSubset.{u}}

/-- The chosen subset of the source is the inverse image of the chosen subset of the target. -/
def IsInverseImageMap (g : A ⟶ B) : Prop :=
  ∀ x, x ∈ A.2 ↔ ∃ y ∈ B.2, g.1.toFun (some x) = some y

/-- The chosen lift of a map has a full inverse image. -/
theorem isInverseImageMap_lift (B : ChosenSubset.{u}) (f : M ⟶ B.1) :
    IsInverseImageMap (lift B f) := fun _ ↦ Iff.rfl

/-- To prove a statement for all maps to `B` with full inverse image, it is enough to prove it for
the chosen lifts of maps of finite pointed sets. -/
theorem IsInverseImageMap.induction {motive : ∀ A : ChosenSubset.{u}, (A ⟶ B) → Prop}
    (H : ∀ (M : FinitePointed.{u}) (f : M ⟶ B.1), motive _ (lift B f)) {A : ChosenSubset.{u}}
    {g : A ⟶ B} (hg : IsInverseImageMap g) : motive A g := by
  have aux (M : FinitePointed.{u}) (f : M ⟶ B.1) (S : Set (ULift.{u} (Fin M.arity)))
      (hS : S = {x | ∃ y ∈ B.2, f.toFun (some x) = some y})
      (h : ∀ x y, f.toFun (some x) = some y → y ∈ B.2 → x ∈ S) :
      motive (mk M S) (⟨f, h⟩ : mk M S ⟶ B) := by
    subst hS
    exact H M f
  exact aux A.1 g.1 A.2 (Set.ext hg) g.2

/-- The composite of two maps sends an element to `z` if and only if it factors through some
element. -/
theorem comp_toFun_eq_some_iff (f : M ⟶ N) (g : N ⟶ L) (x : ULift.{u} (Fin M.arity)) (z) :
    (f ≫ g).toFun (some x) = some z ↔
      ∃ y, f.toFun (some x) = some y ∧ g.toFun (some y) = some z := by
  change g.toFun (f.toFun (some x)) = some z ↔ _
  cases h : f.toFun (some x) with
  | none =>
    rw [show g.toFun none = none from g.map_point]
    simp
  | some y => simp

/-- Maps with full inverse images are closed under composition. -/
theorem IsInverseImageMap.comp {g : A ⟶ B} {g' : B ⟶ B'} (h : IsInverseImageMap g)
    (h' : IsInverseImageMap g') : IsInverseImageMap (g ≫ g') := fun x ↦ by
  rw [h x]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨z, hz, hyz⟩ := (h' y).1 hy
    exact ⟨z, hz, (comp_toFun_eq_some_iff g.1 g'.1 x z).2 ⟨y, hxy, hyz⟩⟩
  · rintro ⟨z, hz, hxz⟩
    obtain ⟨y, hxy, hyz⟩ := (comp_toFun_eq_some_iff g.1 g'.1 x z).1 hxz
    exact ⟨y, (h' y).2 ⟨z, hz, hyz⟩, hxy⟩

/-- If a composite and its second map have full inverse images, then so does the first map. -/
theorem IsInverseImageMap.of_comp {g : A ⟶ B} {g' : B ⟶ B'} (h : IsInverseImageMap (g ≫ g'))
    (h' : IsInverseImageMap g') : IsInverseImageMap g := fun x ↦ by
  rw [h x]
  constructor
  · rintro ⟨z, hz, hxz⟩
    obtain ⟨y, hxy, hyz⟩ := (comp_toFun_eq_some_iff g.1 g'.1 x z).1 hxz
    exact ⟨y, (h' y).2 ⟨z, hz, hyz⟩, hxy⟩
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨z, hz, hyz⟩ := (h' y).1 hy
    exact ⟨z, hz, (comp_toFun_eq_some_iff g.1 g'.1 x z).2 ⟨y, hxy, hyz⟩⟩

/-- If a composite and its first map have full inverse images and the first map is inert, then the
second map has a full inverse image. -/
theorem IsInverseImageMap.of_inert_comp {g : A ⟶ B} {g' : B ⟶ B'}
    (h : IsInverseImageMap (g ≫ g')) (hg : IsInverseImageMap g) (hα : IsInert g.1) :
    IsInverseImageMap g' := fun y ↦ by
  refine ⟨fun hy ↦ ?_, fun ⟨z, hz, hyz⟩ ↦ g'.2 y z hyz hz⟩
  obtain ⟨x, hx, -⟩ := hα y
  rcases x with _ | x
  · exact absurd (hx.symm.trans g.1.map_point) (by simp)
  · obtain ⟨z, hz, hxz⟩ := (h x).1 ((hg x).2 ⟨y, hy, hx⟩)
    obtain ⟨y', hy', hz'⟩ := (comp_toFun_eq_some_iff g.1 g'.1 x z).1 hxz
    obtain rfl := Option.some.inj (hx.symm.trans hy')
    exact ⟨z, hz, hz'⟩

/-- A map between objects with all elements chosen has a full inverse image if and only if it is
active. -/
theorem isInverseImageMap_allInputs_iff (f : M ⟶ N) :
    IsInverseImageMap (allInputs.map f) ↔ IsActive f := by
  constructor
  · intro h
    refine Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
    · rcases x with _ | x
      · rfl
      · obtain ⟨y, -, hy⟩ := (h x).1 (Set.mem_univ _)
        cases (show f.toFun (some x) = none from hx).symm.trans hy
    · rintro rfl
      exact f.map_point
  · intro h x
    refine iff_of_true (Set.mem_univ _) ?_
    cases hx : f.toFun (some x) with
    | none =>
      have : some x ∈ f.toFun ⁻¹' {none} := hx
      rw [show f.toFun ⁻¹' {none} = {none} from h] at this
      cases this
    | some y => exact ⟨y, Set.mem_univ _, hx⟩

/-- Every object has a map with full inverse image, given by an inert map, to an object with all
elements chosen. -/
theorem exists_isInverseImageMap_allInputs (A : ChosenSubset.{u}) :
    ∃ (N : FinitePointed.{u}) (g : A ⟶ allInputs.obj N), IsInert g.1 ∧ IsInverseImageMap g := by
  obtain ⟨N, α, hα, h⟩ := exists_isInert_inverseImage A
  refine h ▸ ⟨N, lift (allInputs.obj N) α, hα, isInverseImageMap_lift _ _⟩

private theorem existsUnique_factorization_aux {S : Set (ULift.{u} (Fin M.arity))} (α : M ⟶ N)
    (hα : IsInert α) (hS : S = {x | ∃ y ∈ Set.univ, α.toFun (some x) = some y})
    (h : ∀ x y, α.toFun (some x) = some y → y ∈ Set.univ → x ∈ S)
    (g' : mk M S ⟶ allInputs.obj L) :
    ∃! β : N ⟶ L, (⟨α, h⟩ : mk M S ⟶ allInputs.obj N) ≫ allInputs.map β = g' := by
  subst hS
  exact existsUnique_lift_comp hα g'

/-- An inert map with full inverse image to an object with all elements chosen is a reflection:
every other map to such an object factors uniquely through it. -/
theorem IsInverseImageMap.existsUnique_factorization {g : A ⟶ allInputs.obj N}
    (hg : IsInverseImageMap g) (hα : IsInert g.1) (g' : A ⟶ allInputs.obj L) :
    ∃! β : N ⟶ L, g ≫ allInputs.map β = g' := by
  obtain ⟨M, S⟩ := A
  obtain ⟨α, h⟩ := g
  exact existsUnique_factorization_aux α hα (Set.ext hg) h g'

/-- An inert map with full inverse image to an object with all elements chosen is a left anodyne
family, as an arrow of the nerve. -/
theorem IsInverseImageMap.isLeftAnodyneFamily {g : A ⟶ allInputs.obj N}
    (hg : IsInverseImageMap g) (hα : IsInert g.1) :
    IsLeftAnodyneFamily (nerveImage allInputs.{u}) (nerveVertex A)
      fun _ : PUnit.{u + 1} ↦ nerveEdge g := by
  refine isLeftAnodyneFamily_nerveEdge allInputs_obj_injective (c := fun _ ↦ N)
    (fun _ : PUnit.{u + 1} ↦ g) fun L g' ↦ ?_
  obtain ⟨β, hβ, h⟩ := hg.existsUnique_factorization hα g'
  exact ⟨⟨PUnit.unit, β⟩, hβ, fun ⟨_, γ⟩ hγ ↦ by cases h γ hγ; rfl⟩

/-- The map between the chosen elements given by an inert map with full inverse image to an object
with all elements chosen is a bijection. -/
theorem IsInverseImageMap.exists_equiv {g : A ⟶ B} (hg : IsInverseImageMap g) (hα : IsInert g.1) :
    ∃ ε : A.2 ≃ B.2, ∀ x, g.1.toFun (some x.1) = some (ε x).1 := by
  choose ε hε hε' using fun x : A.2 ↦ (hg x.1).1 x.2
  refine ⟨Equiv.ofBijective (fun x ↦ ⟨ε x, hε x⟩) ⟨fun x x' h ↦ ?_, fun y ↦ ?_⟩, hε'⟩
  · refine Subtype.ext (Option.some.inj ((hα (ε x)).unique (hε' x) ?_))
    rw [hε' x']
    exact congrArg some (congrArg Subtype.val h).symm
  · obtain ⟨x, hx, -⟩ := hα y.1
    rcases x with _ | x
    · exact absurd (hx.symm.trans g.1.map_point) (by simp)
    · let x' : A.2 := ⟨x, (hg x).2 ⟨y.1, y.2, hx⟩⟩
      exact ⟨x', Subtype.ext (Option.some.inj ((hε' x').symm.trans hx))⟩

/-- The identity of a pointed set, as a map from a chosen subset to one of its elements. -/
def toSingleton (A : ChosenSubset.{u}) (j : A.2) : A ⟶ mk A.1 {j.1} :=
  ⟨𝟙 A.1, fun x y hx hy ↦ by
    have hxy : x = y := Option.some.inj hx
    rw [hxy, Set.mem_singleton_iff.1 hy]
    exact j.2⟩

private theorem ρ_some_eq_some_iff (N : FinitePointed.{u}) (i x : ULift.{u} (Fin N.arity)) (y) :
    (ρ N i).toFun (some x) = some y ↔ x = i :=
  (comp_ρ_toFun_eq_some_iff (𝟙 N) i y (some x)).trans Option.some_inj

/-- The map `ρ N i` from the pointed set `N` with the chosen element `i` to the pointed set `⟨1⟩`
with all elements chosen. -/
def ofSingleton (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
    mk N {i} ⟶ allInputs.obj (FinitePointed.obj 1) :=
  ⟨ρ N i, by exact fun x y hx _ ↦ (ρ_some_eq_some_iff N i x y).1 hx⟩

/-- The map `ofSingleton N i` has a full inverse image. -/
theorem isInverseImageMap_ofSingleton (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
    IsInverseImageMap (ofSingleton N i) := fun x ↦
  ⟨fun h ↦ ⟨(⟨0⟩ : ULift (Fin 1)), Set.mem_univ _, (ρ_some_eq_some_iff N i x _).2 h⟩,
    fun ⟨y, hy, hxy⟩ ↦ (ofSingleton N i).2 x y hxy hy⟩

end ChosenSubset

end HigherAlgebra.FinitePointed
