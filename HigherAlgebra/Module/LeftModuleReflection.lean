module

public import HigherAlgebra.Module.LeftModuleOperad
public import HigherAlgebra.Operad.AlgebraLimits.Reflection
import HigherAlgebra.FinitePointed.DisjointMaps
import HigherAlgebra.Nerve.ReflectionHomotopy
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherToposTheory.Chapter2.NerveSimplices

/-!
# The reflection of the left module operad onto the associative operad

The reflection of an object `(⟨n⟩, S)` of the left module operad onto the associative operad is
given by the elements that do not belong to `S`. The universal morphism is inert and sends the
elements of `S` to the basepoint. For an object with `S = ∅` we choose the identity.

This reflection is operadic: it sends inert decompositions to inert decompositions. The module
color `m` is the only exterior color.
-/

open CategoryTheory HigherAlgebra.Nerve HigherAlgebra.Operad HigherAlgebra.Quasicategory Opposite
open SSet
open HigherToposTheory (simplicialLeftCone simplicialLeftConePoint
  simplicialLeftConeVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace FinitePointed

variable {M N : FinitePointed.{u}}

private theorem exists_eq_some (f : M ⟶ N) {x : Option (ULift.{u} (Fin M.arity))}
    {i : ULift.{u} (Fin N.arity)} (h : f.toFun x = some i) : ∃ j, x = some j :=
  Option.ne_none_iff_exists'.1 fun hx ↦
    Option.some_ne_none i (h.symm.trans ((congrArg f.toFun hx).trans f.map_point))

private theorem IsInert.eq_of_toFun_eq {f : M ⟶ N} (hf : IsInert f) {a b i}
    (ha : f.toFun (some a) = some i) (hb : f.toFun (some b) = some i) : a = b :=
  Option.some.inj ((hf i).unique ha hb)

private theorem IsInert.exists_toFun_eq {f : M ⟶ N} (hf : IsInert f) (i) :
    ∃ a, f.toFun (some a) = some i := by
  obtain ⟨x, hx, -⟩ := hf i
  obtain ⟨a, rfl⟩ := exists_eq_some f hx
  exact ⟨a, hx⟩

end FinitePointed

namespace LeftModuleOperators

open FinitePointed (IsInert ρ isInert_ρ)

variable {x y : LeftModuleOperators.{u}} {z : FiberOrderedOperators.{u}}

/-- An inert morphism to an object of the associative operad that sends exactly the elements of
color `m` to the basepoint. -/
private def IsProjection (u : x ⟶ ofAssociative.obj z) : Prop :=
  IsInert (projection.map u) ∧ ∀ a, (projection.map u).toFun (some a) = none ↔ a ∈ x.2

private theorem exists_isProjection (x : LeftModuleOperators.{u}) :
    ∃ (z : FiberOrderedOperators.{u}) (u : x ⟶ ofAssociative.obj z), IsProjection u := by
  classical
  let e := Fintype.equivFin {a : ULift.{u} (Fin x.1.down) // a ∉ x.2}
  let z : FiberOrderedOperators.{u} := ⟨Fintype.card {a : ULift.{u} (Fin x.1.down) // a ∉ x.2}⟩
  let f : projection.obj x ⟶ projection.obj (ofAssociative.obj z) :=
    ⟨fun a ↦ a.elim none fun a ↦ if h : a ∈ x.2 then none else some ⟨e ⟨a, h⟩⟩, rfl⟩
  have hf (a) : f.toFun (some a) = if h : a ∈ x.2 then none else some ⟨e ⟨a, h⟩⟩ := rfl
  have hi : IsInert f := fun j ↦ by
    refine ⟨some (e.symm j.down).1, ?_, fun b hb ↦ ?_⟩
    · refine (hf _).trans ((dite_eq_right (e.symm j.down).2).trans ?_)
      exact congrArg some (ULift.down_injective (e.apply_symm_apply _))
    · obtain ⟨b, rfl⟩ := FinitePointed.exists_eq_some f hb
      rw [hf] at hb
      split_ifs at hb with h
      rw [← Option.some.inj hb, e.symm_apply_apply]
  obtain ⟨u, hu, -⟩ := exists_map_eq_of_isInert (Y := ofAssociative.obj z) f hi fun a j h ↦ by
    rw [hf] at h
    split_ifs at h with h'
    exact iff_of_false h' (Set.notMem_empty _)
  refine ⟨z, u, hu ▸ hi, fun a ↦ ?_⟩
  rw [hu, hf]
  split_ifs with h <;> simp [h]

private theorem IsProjection.bijective {u : x ⟶ ofAssociative.obj z} (hu : IsProjection u)
    (y : FiberOrderedOperators.{u}) :
    Function.Bijective fun g : z ⟶ y ↦ u ≫ ofAssociative.map g := by
  have hs := isStronglyCocartesian_of_isInert u hu.1
  refine ⟨fun g g' h ↦ ofAssociative.map_injective ?_, fun f ↦ ?_⟩
  · have hp : projection.map (ofAssociative.map g) = projection.map (ofAssociative.map g') := by
      refine FinitePointed.hom_ext fun a ↦ ?_
      cases a with
      | none => exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
      | some a =>
        obtain ⟨b, hb⟩ := hu.1.exists_toFun_eq a
        have h := congrArg (fun k ↦ (projection.map k).toFun (some b)) h
        simp only [Functor.map_comp] at h
        change (projection.map (ofAssociative.map g)).toFun ((projection.map u).toFun (some b)) =
          (projection.map (ofAssociative.map g')).toFun ((projection.map u).toFun (some b)) at h
        rwa [hb] at h
    have hl : projection.IsHomLift (projection.map u ≫ projection.map (ofAssociative.map g))
        (u ≫ ofAssociative.map g) := by
      rw [← Functor.map_comp]
      infer_instance
    exact (hs.universal_property' (projection.map (ofAssociative.map g))
      (u ≫ ofAssociative.map g)).unique
      ⟨inferInstance, rfl⟩ ⟨hp ▸ inferInstance, h.symm⟩
  · choose b hb using fun j ↦ hu.1.exists_toFun_eq j
    let k : projection.obj (ofAssociative.obj z) ⟶ projection.obj (ofAssociative.obj y) :=
      ⟨fun j ↦ j.elim none fun j ↦ (projection.map f).toFun (some (b j)), rfl⟩
    have hk : projection.map u ≫ k = projection.map f := FinitePointed.hom_ext fun a ↦ by
      change k.toFun ((projection.map u).toFun a) = _
      cases a with
      | none => rw [Pointed.Hom.map_point, Pointed.Hom.map_point,
          Pointed.Hom.map_point]
      | some a =>
        cases h : (projection.map u).toFun (some a) with
        | none =>
          rw [Pointed.Hom.map_point]
          cases h' : (projection.map f).toFun (some a) with
          | none => rfl
          | some c => exact (f.2.1 a ((hu.2 a).1 h) c h').elim
        | some j =>
          obtain rfl := hu.1.eq_of_toFun_eq h (hb j)
          rfl
    have hl : projection.IsHomLift (projection.map u ≫ k) f := hk ▸ inferInstance
    obtain ⟨χ, ⟨-, hχ⟩, -⟩ := hs.universal_property' k f
    obtain ⟨χ, rfl⟩ := ofAssociative.map_surjective χ
    exact ⟨χ, hχ⟩

/-! ### Inert edges of nerves -/

private theorem isInertEdge_nerveMap_iff {E : Type u} [SmallCategory E]
    {F : E ⥤ FinitePointed.{u}} {a b : E} (φ : a ⟶ b)
    (hF : IsInert (F.map φ) → F.IsStronglyCocartesian (F.map φ) φ) :
    IsInertEdge (nerveMap.{u, u} F) (HigherToposTheory.nerveEdge φ) ↔ IsInert (F.map φ) := by
  refine ⟨fun ⟨⟨M, N, f, h, hf⟩, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [nerveEdge_comp_nerveMap] at h
    cases HigherToposTheory.NerveSimplices.arrow_eq_of_edge_eq (f := F.map φ) (f' := f) h
    exact hf
  · have := hF h
    exact ⟨⟨_, _, _, nerveEdge_comp_nerveMap F φ, h⟩,
      (isCocartesianLift_nerveMap φ (F.map φ)).2⟩

/-- The strict reflection onto the associative operad. -/
private theorem exists_reflection : ∃ R : StrictReflection ofAssociative.{u},
    ∀ x, IsProjection (R.unit x) :=
  exists_strictReflection ofAssociative (fun _ _ h ↦ congrArg Sigma.fst h) IsProjection
    exists_isProjection (fun _ ↦ ⟨fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩, fun a ↦
      iff_of_false (Option.some_ne_none a) (Set.notMem_empty a)⟩)
    fun _ hu ↦ hu.bijective

/-! ### The reflection of an inert decomposition -/

section Decomposition

variable (R : StrictReflection ofAssociative.{u}) (hR : ∀ x, IsProjection (R.unit x))
  {x : LeftModuleOperators.{u}} {z : ULift.{u} (Fin (projection.obj x).arity) →
    LeftModuleOperators.{u}} (φ : ∀ j, x ⟶ z j)
  (hφ : ∀ j a b, (projection.map (φ j)).toFun (some a) = some b ↔ a = j)
  (hz : ∀ j, projection.obj (z j) = FinitePointed.obj 1)

private theorem toFun_reflection {x y : LeftModuleOperators.{u}} (f : x ⟶ y) {a m}
    (ha : (projection.map (R.unit x)).toFun a = some m) :
    (projection.map (ofAssociative.map (R.functor.map f))).toFun (some m) =
      (projection.map (R.unit y)).toFun ((projection.map f).toFun a) :=
  (congrArg (projection.map (ofAssociative.map (R.functor.map f))).toFun ha).symm.trans
    (congrArg (fun k ↦ (projection.map k).toFun a) (R.unit_lift (f ≫ R.unit y)))

include hφ in
private theorem eq_of_reflection_leg {j a m s}
    (ha : (projection.map (R.unit x)).toFun (some a) = some m)
    (h : (projection.map (ofAssociative.map (R.functor.map (φ j)))).toFun (some m) = some s) :
    a = j := by
  rw [toFun_reflection R (φ j) ha] at h
  obtain ⟨b, hb⟩ := FinitePointed.exists_eq_some _ h
  exact (hφ j a b).1 hb

include hR hφ in
private theorem exists_reflection_leg (j s) : ∃ m,
    (projection.map (R.unit x)).toFun (some j) = some m ∧
      (projection.map (ofAssociative.map (R.functor.map (φ j)))).toFun (some m) = some s := by
  have hi : IsInert (projection.map (φ j)) := fun b ↦ ⟨some j, (hφ j j b).2 rfl, fun a ha ↦ by
    obtain ⟨a, rfl⟩ := FinitePointed.exists_eq_some _ ha
    exact congrArg some ((hφ j a b).1 ha)⟩
  obtain ⟨b, hb⟩ := (hR (z j)).1.exists_toFun_eq s
  have hj := (hφ j j b).2 rfl
  have hn : (projection.map (R.unit x)).toFun (some j) ≠ none := fun h ↦ by
    have := ((hR (z j)).2 b).2 ((mem_iff_of_isInert (φ j) hi hj).1 (((hR x).2 j).1 h))
    exact Option.some_ne_none s (hb.symm.trans this)
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 hn
  exact ⟨m, hm, by rw [toFun_reflection R (φ j) hm, hj]; exact hb⟩

include hR hφ in
private theorem isInert_reflection_leg (j) :
    IsInert (projection.map (ofAssociative.map (R.functor.map (φ j)))) := fun s ↦ by
  obtain ⟨m, hm, hs⟩ := exists_reflection_leg R hR φ hφ j s
  refine ⟨some m, hs, fun m' hm' ↦ ?_⟩
  obtain ⟨m', rfl⟩ := FinitePointed.exists_eq_some _ hm'
  obtain ⟨a, ha⟩ := (hR x).1.exists_toFun_eq m'
  obtain rfl := eq_of_reflection_leg R φ hφ ha hm'
  exact ha.symm.trans hm

include hR hφ hz in
private theorem exists_partition_equiv :
    ∃ α : (Σ j, ULift.{u} (Fin (projection.obj (ofAssociative.obj (R.obj (z j)))).arity)) ≃
        ULift.{u} (Fin (projection.obj (ofAssociative.obj (R.obj x))).arity),
      ∀ s, (projection.map (ofAssociative.map (R.functor.map (φ s.1)))).toFun (some (α s)) =
        some s.2 := by
  choose m hm hm' using exists_reflection_leg R hR φ hφ
  refine ⟨Equiv.ofBijective (fun s ↦ m s.1 s.2) ⟨?_, fun n ↦ ?_⟩, fun s ↦ hm' s.1 s.2⟩
  · rintro ⟨j, s⟩ ⟨j', s'⟩ (h : m j s = m j' s')
    obtain rfl : j = j' := (hR x).1.eq_of_toFun_eq (hm j s) (h ▸ hm j' s')
    exact congrArg (Sigma.mk j) (Option.some.inj ((hm' j s).symm.trans (h ▸ hm' j s')))
  · obtain ⟨a, ha⟩ := (hR x).1.exists_toFun_eq n
    have ho : 0 < (projection.obj (z a)).arity := by rw [hz a]; exact Nat.zero_lt_one
    have hb := (hφ a a ⟨⟨0, ho⟩⟩).2 rfl
    have hi : IsInert (projection.map (φ a)) := fun b ↦ ⟨some a, (hφ a a b).2 rfl, fun a' h ↦ by
      obtain ⟨a', rfl⟩ := FinitePointed.exists_eq_some _ h
      exact congrArg some ((hφ a a' b).1 h)⟩
    have hn : (projection.map (R.unit (z a))).toFun (some ⟨⟨0, ho⟩⟩) ≠ none := fun h ↦ by
      have := ((hR x).2 a).2 ((mem_iff_of_isInert (φ a) hi hb).2 (((hR (z a)).2 _).1 h))
      exact Option.some_ne_none n (ha.symm.trans this)
    obtain ⟨s, -⟩ := Option.ne_none_iff_exists'.1 hn
    exact ⟨⟨a, s⟩, Option.some.inj ((hm a s).symm.trans ha)⟩

end Decomposition

/-! ### The operadic reflection -/

private theorem exists_legs {J : Type u}
    (d : simplicialLeftCone (nerve (Discrete J)) ⟶ nerve LeftModuleOperators.{u}) :
    ∃ (x : LeftModuleOperators.{u}) (z : J → LeftModuleOperators.{u}) (φ : ∀ j, x ⟶ z j),
      d.app (op ⦋0⦌) (simplicialLeftConeVertex _) = ComposableArrows.mk₀ x ∧
        ∀ j, discreteConeLeg j ≫ d = HigherToposTheory.nerveEdge (φ j) := by
  obtain ⟨x, hx⟩ := HigherToposTheory.NerveSimplices.point_surjective
    (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ d)
  have key (j) : ∃ (y : LeftModuleOperators.{u}) (f : x ⟶ y),
      discreteConeLeg j ≫ d = HigherToposTheory.nerveEdge f := by
    obtain ⟨x', y, f, hf⟩ := HigherToposTheory.NerveSimplices.edge_exists (discreteConeLeg j ≫ d)
    have := HigherToposTheory.NerveSimplices.edge_source f
    rw [hf, ← Category.assoc, δ_one_discreteConeLeg, ← hx] at this
    obtain rfl := HigherToposTheory.NerveSimplices.point_injective this
    exact ⟨y, f, hf.symm⟩
  choose z φ hφ using key
  refine ⟨x, z, φ, ?_, hφ⟩
  rw [simplicialLeftConeVertex, ← SSet.yonedaEquiv_comp, ← hx]
  exact Equiv.apply_symm_apply _ _

private theorem toFun_of_nerveEdge_eq {N T : FinitePointed.{u}} {f : N ⟶ T}
    {j : ULift.{u} (Fin N.arity)}
    (h : HigherToposTheory.nerveEdge f = HigherToposTheory.nerveEdge (ρ N j)) :
    T = FinitePointed.obj 1 ∧ ∀ a b, f.toFun (some a) = some b ↔ a = j := by
  cases HigherToposTheory.NerveSimplices.arrow_eq_of_edge_eq (f := f) (f' := ρ N j) h
  exact ⟨rfl, fun a b ↦
    (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) j b _).trans Option.some_inj⟩

private theorem isStronglyCocartesian_comp {a b : FiberOrderedOperators.{u}} (φ : a ⟶ b)
    (h : projection.IsStronglyCocartesian (projection.map (ofAssociative.map φ))
      (ofAssociative.map φ)) :
    (ofAssociative ⋙ projection).IsStronglyCocartesian ((ofAssociative ⋙ projection).map φ) φ where
  universal_property' {c} g ψ hψ := by
    have key {a b : FiberOrderedOperators.{u}} {M N : FinitePointed.{u}} (f : M ⟶ N) (ψ : a ⟶ b) :
        (ofAssociative ⋙ projection).IsHomLift f ψ ↔
          projection.IsHomLift f (ofAssociative.map ψ) := by
      constructor <;> rintro ⟨⟩ <;> exact ⟨_⟩
    have hl : projection.IsHomLift (projection.map (ofAssociative.map φ) ≫ g)
      (ofAssociative.map ψ) := (key _ _).1 hψ
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := h.universal_property' (b' := ofAssociative.obj c) g
      (ofAssociative.map ψ)
    obtain ⟨χ, rfl⟩ := ofAssociative.map_surjective χ
    exact ⟨χ, ⟨(key _ _).2 h₁, ofAssociative.map_injective h₂⟩, fun χ' ⟨h₃, h₄⟩ ↦
      ofAssociative.map_injective (hu _ ⟨(key _ _).1 h₃, congrArg ofAssociative.map h₄⟩)⟩

private theorem mem_or_eq_moduleColor {x : LeftModuleOperators.{u}}
    (hx : projection.obj x = FinitePointed.obj 1) :
    (∃ y, ofAssociative.obj y = x) ∨ x = moduleColor := by
  obtain ⟨⟨n⟩, S⟩ := x
  obtain rfl : n = 1 := congrArg FinitePointed.arity hx
  have key (i : ULift.{u} (Fin 1)) : i = ⟨0⟩ :=
    ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  by_cases h : ⟨0⟩ ∈ S
  · exact .inr (congrArg (Sigma.mk _) (Set.eq_univ_of_forall fun i ↦ key i ▸ h))
  · exact .inl ⟨⟨1⟩, congrArg (Sigma.mk _)
      (Set.eq_empty_of_forall_notMem fun i hi ↦ h (key i ▸ hi)).symm⟩

private theorem isProjection_over_zero_iff {x : LeftModuleOperators.{u}}
    {z : FiberOrderedOperators.{u}} {u : x ⟶ ofAssociative.obj z} (hu : IsProjection u)
    (hx : projection.obj x = FinitePointed.obj 1) :
    projection.obj (ofAssociative.obj z) = FinitePointed.obj 0 ↔ x = moduleColor := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, rfl⟩ | h' := mem_or_eq_moduleColor hx
    · have ho : 0 < (projection.obj (ofAssociative.obj y)).arity := by
        rw [hx]; exact Nat.zero_lt_one
      cases h' : (projection.map u).toFun (some ⟨⟨0, ho⟩⟩) with
      | none => exact ((hu.2 _).1 h').elim
      | some j => exact (Fin.cast (congrArg FinitePointed.arity h) j.down).elim0
    · exact h'
  · subst h
    refine congrArg FinitePointed.obj (Nat.eq_zero_of_not_pos fun h ↦ ?_)
    obtain ⟨a, ha⟩ := hu.1.exists_toFun_eq ⟨⟨0, h⟩⟩
    exact Option.some_ne_none _ (ha.symm.trans ((hu.2 a).2 trivial))

private theorem exists_eq_mk₀ {E : Type u} [SmallCategory E] (x : nerve E _⦋0⦌) :
    ∃ y : E, x = ComposableArrows.mk₀ y :=
  ⟨x.obj 0, ComposableArrows.ext₀ rfl⟩

private theorem mk₀_eq_iff {E : Type u} [SmallCategory E] {x y : E} :
    (ComposableArrows.mk₀ x : nerve E _⦋0⦌) = ComposableArrows.mk₀ y ↔ x = y :=
  ⟨fun h ↦ congrArg (fun t : ComposableArrows E 0 ↦ t.obj 0) h, fun h ↦ h ▸ rfl⟩

/-- The left module operad has an operadic reflection onto the associative operad. -/
public theorem exists_isOperadicReflection :
    ∃ h : ReflectionHomotopy (nerveMap.{u, u} ofAssociative),
      IsOperadicReflection (nerveMap.{u, u} projection) h ∧
      ∀ x : nerve LeftModuleOperators.{u} _⦋0⦌, (nerveMap.{u, u} projection).app (op ⦋0⦌) x =
        ComposableArrows.mk₀ (FinitePointed.obj 1) →
        ((h.retraction ≫ nerveMap.{u, u} ofAssociative ≫ nerveMap.{u, u} projection).app
          (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) ↔
        x = ComposableArrows.mk₀ moduleColor) := by
  obtain ⟨R, hR⟩ := exists_reflection.{u}
  have inertLM {x y : LeftModuleOperators.{u}} (φ : x ⟶ y) :
      IsInertEdge (nerveMap.{u, u} projection) (HigherToposTheory.nerveEdge φ) ↔
        IsInert (projection.map φ) :=
    isInertEdge_nerveMap_iff φ (isStronglyCocartesian_of_isInert φ)
  have inertA {x y : FiberOrderedOperators.{u}} (φ : x ⟶ y) :
      IsInertEdge (nerveMap.{u, u} ofAssociative ≫ nerveMap.{u, u} projection)
        (HigherToposTheory.nerveEdge φ) ↔ IsInert (projection.map (ofAssociative.map φ)) :=
    isInertEdge_nerveMap_iff (F := ofAssociative ⋙ projection) φ fun h ↦ by
      exact isStronglyCocartesian_comp φ (isStronglyCocartesian_of_isInert _ h)
  have val (x : LeftModuleOperators.{u}) :
      (R.reflectionHomotopy.retraction ≫ nerveMap.{u, u} ofAssociative ≫
        nerveMap.{u, u} projection).app (op ⦋0⦌) (ComposableArrows.mk₀ x) =
      ComposableArrows.mk₀ (projection.obj (ofAssociative.obj (R.obj x))) :=
    ComposableArrows.ext₀ rfl
  have over_zero (x : LeftModuleOperators.{u}) (hx : projection.obj x = FinitePointed.obj 1) :=
    isProjection_over_zero_iff (hR x) hx
  refine ⟨R.reflectionHomotopy, ⟨⟨rfl, fun e he ↦ ?_⟩, fun N d hd hd' ↦ ?_, fun x hx ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · obtain ⟨x, y, f, rfl⟩ := HigherToposTheory.NerveSimplices.edge_exists e
    have := (inertLM (ofAssociative.map f)).2 ((inertA f).1 he)
    rwa [← nerveEdge_comp_nerveMap] at this
  · obtain ⟨x, z, φ, hx, hφ⟩ := exists_legs d
    obtain rfl : projection.obj x = N := by
      have h := congrArg SSet.yonedaEquiv (point_inertCone N)
      rw [← hd, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h
      exact mk₀_eq_iff.1 ((nerveMap_app_mk₀ projection x).symm.trans
        ((congrArg _ hx.symm).trans (h.trans (SSet.yonedaEquiv_const _))))
    have hρ (j) := toFun_of_nerveEdge_eq (f := projection.map (φ j)) (j := j) (by
      rw [← nerveEdge_comp_nerveMap, ← hφ, Category.assoc, hd, leg_inertCone])
    obtain ⟨α, hα⟩ := exists_partition_equiv R hR φ (fun j ↦ (hρ j).2) fun j ↦ (hρ j).1
    have hl (j) : discreteConeLeg j ≫ d ≫ R.reflectionHomotopy.retraction =
        HigherToposTheory.nerveEdge (R.functor.map (φ j)) := by
      rw [← Category.assoc, hφ]
      exact nerveEdge_comp_nerveMap R.functor (φ j)
    refine ⟨_, _, fun j ↦ projection.map (ofAssociative.map (R.functor.map (φ j))), α, hα, ?_,
      fun j ↦ ⟨?_, ?_⟩⟩
    · exact (congrArg _ hx).trans (val x)
    · rw [hl]
      exact (inertA _).2 (isInert_reflection_leg R hR φ (fun j ↦ (hρ j).2) j)
    · rw [← nerveEdge_comp_nerveMap, ← nerveEdge_comp_nerveMap, ← hl]
      simp only [Category.assoc]
  · obtain ⟨x, rfl⟩ := exists_eq_mk₀ x
    have hx : projection.obj x = FinitePointed.obj 1 :=
      mk₀_eq_iff.1 ((nerveMap_app_mk₀ projection x).symm.trans hx)
    obtain ⟨y, rfl⟩ | h := mem_or_eq_moduleColor hx
    · exact .inl ⟨ComposableArrows.mk₀ y, nerveMap_app_mk₀ ofAssociative y⟩
    · exact .inr ((val x).trans (mk₀_eq_iff.2 ((over_zero x hx).2 h)))
  · obtain ⟨x, rfl⟩ := exists_eq_mk₀ x
    have hx : projection.obj x = FinitePointed.obj 1 :=
      mk₀_eq_iff.1 ((nerveMap_app_mk₀ projection x).symm.trans hx)
    exact ((iff_of_eq (congrArg (· = _) (val x))).trans mk₀_eq_iff).trans
      ((over_zero x hx).trans mk₀_eq_iff.symm)

end LeftModuleOperators

end HigherAlgebra
