module

public import HigherAlgebra.Operad.Generalized.InertProducts
public import HigherAlgebra.Operad.PointedSetsWithSubset
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import HigherAlgebra.FinitePointed.DisjointMaps
import HigherAlgebra.FinitePointed.Fiber
import HigherAlgebra.FinitePointed.Partition
import HigherAlgebra.Operad.NerveCriterion

/-!
# Injective maps of finite pointed sets

Let `FinitePointed.Inclusion` be the category of injective maps `M' ⟶ M` of finite pointed sets. Its
morphisms are commutative squares. There are two functors to finite pointed sets, the source and the
target of a map. We regard `M'` as a subset of `M`. The morphisms from `M' ⟶ M` to `N' ⟶ N` are
then the maps `M ⟶ N` that send `M'` into `N'`.

* The target functor is faithful, and its nerve is an ∞-operad (`isInfinityOperad_nerveMap_target`).
* A morphism whose source component is inert is strongly coCartesian for the target functor
  (`isStronglyCocartesian_target`), and every inert morphism of targets has such a lift with given
  source (`exists_lift`).
* If a family of inert maps is a partition of `M` and lifts to morphisms with inert source
  components, then these components form a partition of `M'` (`isInertPartition_source`).

The image of `M'` is a subset of `M`. This gives an equivalence over finite pointed sets from
`Inclusion` with its target functor to the category `WithSubset` of finite pointed sets with a
subset (`toWithSubset`, `toWithSubset_comp_forget`). We use `Inclusion` because the source is a
functor on it. For a subset the source is only determined up to isomorphism, and fiber products over
the source functor need the finite pointed set itself.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace FinitePointed

/-- The category of injective maps of finite pointed sets and commutative squares. -/
abbrev Inclusion : Type u :=
  ObjectProperty.FullSubcategory fun a : Arrow FinitePointed.{u} ↦ Function.Injective a.hom.toFun

namespace Inclusion

/-- The injective map `f` as an object of the category of injective maps. -/
abbrev mk {M N : FinitePointed.{u}} (f : M ⟶ N) (hf : Function.Injective f.toFun) :
    Inclusion.{u} :=
  ⟨Arrow.mk f, hf⟩

/-- The source of an injective map. -/
def source : Inclusion.{u} ⥤ FinitePointed.{u} :=
  ObjectProperty.ι _ ⋙ Arrow.leftFunc

/-- The target of an injective map. -/
def target : Inclusion.{u} ⥤ FinitePointed.{u} :=
  ObjectProperty.ι _ ⋙ Arrow.rightFunc

/-- The injective map given by an object. -/
def incl (A : Inclusion.{u}) : source.obj A ⟶ target.obj A :=
  A.obj.hom

/-- The map given by an object is injective. -/
theorem incl_injective (A : Inclusion.{u}) : Function.Injective A.incl.toFun :=
  A.property

variable {A B C : Inclusion.{u}}

/-- The two components of a morphism are compatible with the injective maps. -/
theorem incl_toFun_map (φ : A ⟶ B) (x) :
    B.incl.toFun ((source.map φ).toFun x) = (target.map φ).toFun (A.incl.toFun x) :=
  congrArg (fun t : A.obj.left ⟶ B.obj.right ↦ t.toFun x) (Arrow.w φ.hom)

/-- A map of targets that sends the source into the source comes from a morphism. -/
theorem exists_map_target_eq (f : target.obj A ⟶ target.obj B)
    (h : ∀ x, ∃ y, B.incl.toFun y = f.toFun (A.incl.toFun x)) : ∃ φ : A ⟶ B, target.map φ = f := by
  choose g hg using h
  let g' : source.obj A ⟶ source.obj B := ⟨g, B.incl_injective (by
    change B.incl.toFun (g none) = B.incl.toFun none
    rw [hg]
    rw [A.incl.map_point, B.incl.map_point]
    exact f.map_point)⟩
  exact ⟨ObjectProperty.homMk (Arrow.homMk (u := g') (v := f) (hom_ext hg)), rfl⟩

/-- A morphism is determined by its target component. -/
instance : target.{u}.Faithful where
  map_injective {A B φ ψ} h := by
    refine ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (hom_ext fun x ↦ B.incl_injective ?_) h)
    exact (incl_toFun_map φ x).trans ((congrArg (fun f : target.obj A ⟶ target.obj B ↦
      f.toFun (A.incl.toFun x)) h).trans (incl_toFun_map ψ x).symm)

/-- An inert morphism of finite pointed sets is surjective. -/
theorem _root_.HigherAlgebra.FinitePointed.IsInert.surjective {M N : FinitePointed.{u}}
    {f : M ⟶ N} (hf : IsInert f) : Function.Surjective f.toFun := fun y ↦ by
  cases y with
  | none => exact ⟨none, f.map_point⟩
  | some i => exact (hf i).exists

/-- A morphism whose source component is inert is strongly coCartesian for the target functor. -/
theorem isStronglyCocartesian_target (φ : A ⟶ B) (hφ : IsInert (source.map φ)) :
    target.IsStronglyCocartesian (target.map φ) φ where
  universal_property' {C} g ψ _ := by
    have h : target.map φ ≫ g = target.map ψ :=
      IsHomLift.eq_of_isHomLift target (target.map φ ≫ g) ψ
    obtain ⟨χ, rfl⟩ := exists_map_target_eq (A := B) (B := C) g fun y ↦ by
      obtain ⟨x, rfl⟩ := hφ.surjective y
      refine ⟨(source.map ψ).toFun x, ?_⟩
      rw [incl_toFun_map, incl_toFun_map, ← h]
      rfl
    exact ⟨χ, ⟨inferInstance, target.map_injective ((target.map_comp φ χ).trans h)⟩,
      fun χ' ⟨_, _⟩ ↦ target.map_injective
        (IsHomLift.eq_of_isHomLift target (target.map χ) χ').symm⟩

/-- The source component of a morphism is inert if the target component is inert and the source is
sent onto the source. -/
theorem isInert_source_map (φ : A ⟶ B) (hφ : IsInert (target.map φ))
    (h : ∀ i, ∃ x, (target.map φ).toFun (A.incl.toFun x) = B.incl.toFun (some i)) :
    IsInert (source.map φ) := by
  intro i
  obtain ⟨x, hx⟩ := h i
  refine ⟨x, B.incl_injective ((incl_toFun_map φ x).trans hx), fun y hy ↦ A.incl_injective ?_⟩
  have hy' : (target.map φ).toFun (A.incl.toFun y) = B.incl.toFun (some i) := by
    rw [← incl_toFun_map, hy]
  cases hi : B.incl.toFun (some i) with
  | none => exact absurd (B.incl_injective (hi.trans B.incl.map_point.symm)) (Option.some_ne_none i)
  | some j => exact (hφ j).unique (hy'.trans hi) (hx.trans hi)

/-- Every subset of the ordinary elements is given by an injective map. -/
theorem exists_range_eq (N : FinitePointed.{u}) (T : Set (ULift.{u} (Fin N.arity))) :
    ∃ (S : FinitePointed.{u}) (s : S ⟶ N), Function.Injective s.toFun ∧
      ∀ i : ULift.{u} (Fin N.arity), (∃ x, s.toFun x = some i) ↔ i ∈ T := by
  classical
  let S : Finset (Fin N.arity) := Finset.univ.filter fun i ↦ ULift.up i ∈ T
  refine ⟨_, Partition.enumeration N S, Partition.enumeration_injective S, fun i ↦ ?_⟩
  refine (Set.ext_iff.1 (Partition.enumeration_range S) (some i)).trans ?_
  change i.down ∈ S ↔ _
  simp [S]

/-- The functor that sends an injective map to its target with the image of the source. -/
def toWithSubset : Inclusion.{u} ⥤ WithSubset.{u} where
  obj A := ⟨target.obj A, {i | ∃ x, A.incl.toFun x = some i}⟩
  map {A B} φ := ⟨target.map φ, fun _ ⟨x, hx⟩ _ hi ↦ ⟨(source.map φ).toFun x,
    (incl_toFun_map φ x).trans ((congrArg (target.map φ).toFun hx).trans hi)⟩⟩

/-- The functor to finite pointed sets with a subset is compatible with the functors to finite
pointed sets. -/
theorem toWithSubset_comp_forget : toWithSubset.{u} ⋙ WithSubset.forget = target :=
  rfl

/-- The category of injective maps is equivalent to the category of finite pointed sets with a
subset. -/
instance : toWithSubset.{u}.IsEquivalence where
  faithful := ⟨fun h ↦ target.map_injective (congrArg Subtype.val h)⟩
  full := ⟨fun {A B} f ↦ by
    obtain ⟨φ, hφ⟩ := exists_map_target_eq (A := A) (B := B) f.1 fun x ↦ by
      cases h : A.incl.toFun x with
      | none => exact ⟨none, B.incl.map_point.trans f.1.map_point.symm⟩
      | some i =>
        cases h' : f.1.toFun (some i) with
        | none => exact ⟨none, B.incl.map_point.trans h'.symm⟩
        | some j =>
          obtain ⟨y, hy⟩ := f.2 i ⟨x, h⟩ j h'
          exact ⟨y, hy.trans h'.symm⟩
    exact ⟨φ, Subtype.ext hφ⟩⟩
  essSurj := ⟨fun N ↦ by
    obtain ⟨S, s, hs, h⟩ := exists_range_eq N.base N.subset
    exact ⟨mk s hs, ⟨eqToIso (congrArg (WithSubset.mk N.base) (Set.ext h))⟩⟩⟩

/-- Every inert morphism with source the target of an injective map lifts to a morphism whose
source component is inert. -/
theorem exists_lift (A : Inclusion.{u}) {N : FinitePointed.{u}} (f : target.obj A ⟶ N)
    (hf : IsInert f) : ∃ (S : FinitePointed.{u}) (s : S ⟶ N) (hs : Function.Injective s.toFun)
      (φ : A ⟶ mk s hs), target.map φ = f ∧ IsInert (source.map φ) := by
  obtain ⟨S, s, hs, hB⟩ := exists_range_eq N {i | ∃ x, f.toFun (A.incl.toFun x) = some i}
  obtain ⟨φ, rfl⟩ := exists_map_target_eq (A := A) (B := mk s hs) f fun x ↦ by
    cases h : f.toFun (A.incl.toFun x) with
    | none => exact ⟨none, s.map_point⟩
    | some i => exact (hB i).2 ⟨x, h⟩
  refine ⟨S, s, hs, φ, rfl, isInert_source_map φ hf fun i ↦ ?_⟩
  cases hi : (mk s hs).incl.toFun (some i) with
  | none => exact ⟨none, (congrArg _ A.incl.map_point).trans (target.map φ).map_point⟩
  | some j => exact (hB j).1 ⟨_, hi⟩

/-- Let `e i : A ⟶ Z i` be morphisms with inert source components whose target components form an
inert partition. Then the source components form an inert partition. -/
theorem isInertPartition_source {J : Type u} {Z : J → Inclusion.{u}} (e : ∀ i, A ⟶ Z i)
    (he : ∀ i, IsInert (source.map (e i))) (h : IsInertPartition fun i ↦ target.map (e i)) :
    IsInertPartition fun i ↦ source.map (e i) := by
  refine ⟨he, fun m ↦ ?_⟩
  have key (i) : (source.map (e i)).toFun (some m) ≠ none ↔
      (target.map (e i)).toFun (A.incl.toFun (some m)) ≠ none := by
    rw [← incl_toFun_map, not_iff_not]
    exact ⟨fun h ↦ (congrArg (Z i).incl.toFun h).trans (Z i).incl.map_point,
      fun h ↦ (Z i).incl_injective (h.trans (Z i).incl.map_point.symm)⟩
  simp only [key]
  cases hm : A.incl.toFun (some m) with
  | none => exact absurd (A.incl_injective (hm.trans A.incl.map_point.symm)) (Option.some_ne_none m)
  | some j => exact h.2 j

/-- The morphisms `ρ N i` form an inert partition of `N`. -/
theorem _root_.HigherAlgebra.FinitePointed.isInertPartition_ρ (N : FinitePointed.{u}) :
    IsInertPartition (ρ N) := by
  have key (i j : ULift.{u} (Fin N.arity)) : (ρ N i).toFun (some j) ≠ none ↔ j = i := by
    rw [ρ_toFun]
    split_ifs with h
    · exact iff_of_true (Option.some_ne_none _) (Option.some.inj h)
    · exact iff_of_false (fun h ↦ h rfl) fun h' ↦ h (congrArg some h')
  exact ⟨isInert_ρ N, fun m ↦ ⟨m, (key m m).2 rfl, fun i hi ↦ ((key i m).1 hi).symm⟩⟩

/-- Every family of injective maps to `⟨1⟩` is the restriction of an injective map to `N` along the
morphisms `ρ N i`. -/
theorem exists_family (N : FinitePointed.{u}) (S : ULift.{u} (Fin N.arity) → FinitePointed.{u})
    (s : ∀ i, S i ⟶ FinitePointed.obj 1) (hs : ∀ i, Function.Injective (s i).toFun) :
    ∃ (T : FinitePointed.{u}) (t : T ⟶ N) (ht : Function.Injective t.toFun)
      (e : ∀ i, mk t ht ⟶ mk (s i) (hs i)),
      ∀ i, target.map (e i) = ρ N i ∧ IsInert (source.map (e i)) := by
  obtain ⟨T, t, ht, hA⟩ := exists_range_eq N {i | ∃ x, (s i).toFun x ≠ none}
  have key (i) : ∃ e : mk t ht ⟶ mk (s i) (hs i),
      target.map e = ρ N i ∧ IsInert (source.map e) := by
    have h₁ {x} (hx : (s i).toFun x ≠ none) : (s i).toFun x = some ⟨(0 : Fin 1)⟩ := by
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hx
      exact hj.trans (congrArg some (eq_up_zero j))
    have h₂ : (ρ N i).toFun (some i) = some ⟨(0 : Fin 1)⟩ := ite_eq_left rfl
    obtain ⟨φ, hφ⟩ := exists_map_target_eq (A := mk t ht) (B := mk (s i) (hs i)) (ρ N i) fun x ↦ by
      by_cases hx : t.toFun x = some i
      · obtain ⟨y, hy⟩ := (hA i).1 ⟨x, hx⟩
        exact ⟨y, (h₁ hy).trans ((congrArg (ρ N i).toFun hx).trans h₂).symm⟩
      · exact ⟨none, (s i).map_point.trans (ite_eq_right hx).symm⟩
    refine ⟨φ, hφ, isInert_source_map φ (hφ ▸ isInert_ρ _ i) fun k ↦ ?_⟩
    have hk : (s i).toFun (some k) ≠ none := fun h ↦
      absurd (hs i (h.trans (s i).map_point.symm)) (Option.some_ne_none k)
    obtain ⟨x, hx⟩ := (hA i).2 ⟨_, hk⟩
    refine ⟨x, ?_⟩
    rw [hφ]
    exact (congrArg (ρ N i).toFun hx).trans (h₂.trans (h₁ hk).symm)
  choose e he using key
  exact ⟨T, t, ht, e, he⟩

end Inclusion

end FinitePointed

namespace Operad

open FinitePointed (Inclusion isInert_ρ ρ)
open FinitePointed.Inclusion

/-- The nerve of the target functor on the category of injective maps of finite pointed sets is an
∞-operad. -/
theorem isInfinityOperad_nerveMap_target :
    IsInfinityOperad (nerveMap.{u, u} Inclusion.target) := by
  refine isInfinityOperad_nerveMap _ (fun A N f hf ↦ ?_) (fun B ↦ ?_) (fun N z hz ↦ ?_)
  · obtain ⟨_, _, _, φ, rfl, hφ⟩ := exists_lift A f hf
    exact ⟨_, φ, isStronglyCocartesian_target φ hφ⟩
  · choose S s hs e he he' using fun i ↦ exists_lift B (ρ _ i) (isInert_ρ _ i)
    refine ⟨fun i ↦ mk (s i) (hs i), e, fun i ↦ he i ▸ isStronglyCocartesian_target _ (he' i),
      fun A f g hg ↦ ?_⟩
    have h₁ (i) : f ≫ ρ _ i = target.map (g i) :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ target A (mk (s i) (hs i)) _ (g i) (hg i)
    obtain ⟨φ, rfl⟩ := exists_map_target_eq (A := A) (B := B) f fun x ↦ by
      cases hx : f.toFun (A.incl.toFun x) with
      | none => exact ⟨none, B.incl.map_point⟩
      | some i =>
        -- the component `i` of `x` comes from an element of the source of `B`
        have h₂ : (ρ _ i).toFun (f.toFun (A.incl.toFun x)) = some ⟨(0 : Fin 1)⟩ := by
          rw [hx]
          exact ite_eq_left rfl
        obtain ⟨y, hy⟩ := (he' i).surjective ((source.map (g i)).toFun x)
        refine ⟨y, (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 _) i ⟨(0 : Fin 1)⟩ _).1 ?_⟩
        rw [Category.id_comp, ← he i, ← incl_toFun_map, hy, incl_toFun_map, ← h₁ i]
        exact h₂
    exact ⟨φ, ⟨inferInstance, fun i ↦ target.map_injective (by
        rw [target.map_comp, he i]
        exact h₁ i)⟩,
      fun ψ ⟨_, _⟩ ↦ target.map_injective (IsHomLift.eq_of_isHomLift target (target.map φ) ψ).symm⟩
  · have hz' (i) : ∃ (S : FinitePointed.{u}) (s : S ⟶ FinitePointed.obj 1)
        (hs : Function.Injective s.toFun), z i = mk s hs := by
      have hi := hz i
      generalize z i = b at hi ⊢
      obtain ⟨⟨S, M, s⟩, hs⟩ := b
      obtain rfl : M = FinitePointed.obj 1 := hi
      exact ⟨S, s, hs, rfl⟩
    choose S s hs hz' using hz'
    obtain rfl : z = fun i ↦ mk (s i) (hs i) := funext hz'
    obtain ⟨T, t, ht, e, he⟩ := exists_family N S s hs
    exact ⟨_, e, rfl, fun i ↦ (he i).1 ▸ isStronglyCocartesian_target _ (he i).2⟩

end Operad

end HigherAlgebra
