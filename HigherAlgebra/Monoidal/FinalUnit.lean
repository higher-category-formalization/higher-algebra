module

public import HigherAlgebra.FinitePointed.AdjoinLast
public import HigherAlgebra.Monoidal.OperationPairing
import HigherAlgebra.FinitePointed.OrthogonalFactorization
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.OperadMap

/-!
# Symmetric monoidal fibrations with a final unit

Let `π : E ⥤ Fin∗` be a functor of ordinary categories with coCartesian lifts such that objects and
maps decompose into components. A unit is the target of a coCartesian map over `⟨0⟩ ⟶ ⟨1⟩`
(`IsUnitObject`). We suppose that units are final, in the sense that every map to `⟨1⟩` in the base
has a unique lift to each unit with given source. Then a tensor product of units is a unit.

Let `R` be the functor that adds a unit to the list of components of an object, with the natural
transformation `κ` to the identity that forgets the unit (`AdjoinsUnit`). The tensor product of
all components of `R.obj s` is the value at `s` of a functor `Q`. We prove that `Q` inverts each
coCartesian map that forgets only units (`AdjoinsUnit.isIso_map`).
-/

public section

open CategoryTheory Functor
open HigherAlgebra.FinitePointed

universe u v₁ u₁

namespace HigherAlgebra

variable {E : Type u₁} [Category.{v₁} E] {π : E ⥤ FinitePointed.{u}}

variable (π) in
/-- The object `z` is a unit: it is the target of a coCartesian map over `⟨0⟩ ⟶ ⟨1⟩`. -/
@[expose] def IsUnitObject (z : E) : Prop :=
  ∃ (s : E) (k : s ⟶ z), π.IsStronglyCocartesian (toOne (.obj 0)) k

variable (π) in
/-- Every map to `⟨1⟩` in the base has exactly one lift with target `z` and given source. -/
@[expose] def IsFinalOverOne (z : E) : Prop :=
  ∀ ⦃s : E⦄ ⦃M : FinitePointed.{u}⦄ (f : M ⟶ .obj 1), π.obj s = M →
    ∃! a : s ⟶ z, π.IsHomLift f a

variable {M N L : FinitePointed.{u}} {s t y z : E}

/-- A unit goes to a unit along each coCartesian map over the identity. -/
theorem IsUnitObject.of_isStronglyCocartesian {k : s ⟶ t} (hs : IsUnitObject π s)
    (hk : π.IsStronglyCocartesian (𝟙 (FinitePointed.obj.{u} 1)) k) : IsUnitObject π t := by
  obtain ⟨r, a, ha⟩ := hs
  refine ⟨r, a ≫ k, ?_⟩
  simpa using Functor.IsStronglyCocartesian.comp (p := π) (f := toOne (FinitePointed.obj.{u} 0))
    (φ := a) (g := 𝟙 (FinitePointed.obj.{u} 1)) (ψ := k)

/-- Two coCartesian lifts of the same map with the same source go to units, if one of them does. -/
theorem IsUnitObject.of_isStronglyCocartesian_of_isStronglyCocartesian (ht : IsUnitObject π t)
    {f : M ⟶ .obj 1} {k : s ⟶ t} (hk : π.IsStronglyCocartesian f k) {k' : s ⟶ y}
    (hk' : π.IsStronglyCocartesian f k') : IsUnitObject π y := by
  let d : t ⟶ y := IsStronglyCocartesian.map π f k (Category.comp_id _).symm k'
  have hd : k ≫ d = k' := IsStronglyCocartesian.fac ..
  refine IsUnitObject.of_isStronglyCocartesian ht (k := d) ?_
  have : π.IsStronglyCocartesian (f ≫ 𝟙 (FinitePointed.obj.{u} 1)) (k ≫ d) := by
    rwa [hd, Category.comp_id]
  exact Functor.IsStronglyCocartesian.of_comp (p := π) (f := f) (φ := k)

/-- Suppose that units are final. Then a lift of a map to `⟨1⟩` whose target is a unit is
coCartesian as soon as some coCartesian lift with the same source goes to a unit. -/
theorem isStronglyCocartesian_of_isUnitObject (hπ : ∀ z, IsUnitObject π z → IsFinalOverOne π z)
    {f : M ⟶ .obj 1} {k : s ⟶ t} (hk : π.IsStronglyCocartesian f k) (ht : IsUnitObject π t)
    {a : s ⟶ y} (ha : π.IsHomLift f a) (hy : IsUnitObject π y) : π.IsStronglyCocartesian f a := by
  have h₁ := IsHomLift.codomain_eq π f k
  have h₂ := IsHomLift.codomain_eq π f a
  have hs := IsHomLift.domain_eq π f a
  obtain ⟨c, hc, -⟩ := hπ y hy (𝟙 _) h₁
  obtain ⟨d, hd, -⟩ := hπ t ht (𝟙 _) h₂
  have : IsIso c := ⟨d,
    (hπ t ht (𝟙 _) h₁).unique (by simpa using IsHomLift.comp π (𝟙 _) (𝟙 _) c d)
      (IsHomLift.id h₁),
    (hπ y hy (𝟙 _) h₂).unique (by simpa using IsHomLift.comp π (𝟙 _) (𝟙 _) d c) (IsHomLift.id h₂)⟩
  have hkc : k ≫ c = a := (hπ y hy f hs).unique (by
    simpa using IsHomLift.comp π f (𝟙 (FinitePointed.obj.{u} 1)) k c) ha
  have := IsStronglyCocartesian.of_isIso π (𝟙 (FinitePointed.obj.{u} 1)) c
  simpa [hkc] using Functor.IsStronglyCocartesian.comp (p := π) (f := f) (φ := k)
    (g := 𝟙 (FinitePointed.obj.{u} 1)) (ψ := c)

namespace IsSymmetricMonoidalFibration

variable (H : IsSymmetricMonoidalFibration π)
include H

/-- A map with a given source over `M` has a coCartesian lift. -/
theorem exists_isStronglyCocartesian (hs : π.obj s = M) (f : M ⟶ N) :
    ∃ (t : E) (k : s ⟶ t), π.IsStronglyCocartesian f k := by
  subst hs
  exact H.exists_lift s f

/-- An object over `N` has components. -/
theorem exists_components (hs : π.obj s = N) :
    ∃ (z : ULift.{u} (Fin N.arity) → E) (e : ∀ i, s ⟶ z i),
      ∀ i, π.IsStronglyCocartesian (ρ N i) (e i) := by
  choose z e he using fun i ↦ H.exists_isStronglyCocartesian hs (ρ N i)
  exact ⟨z, e, he⟩

/-- Maps to an object over `N` are families of maps to its components. The source is an object
over `M`. -/
theorem existsUnique_isHomLift {z : ULift.{u} (Fin N.arity) → E} {e : ∀ i, y ⟶ z i}
    (he : ∀ i, π.IsStronglyCocartesian (ρ N i) (e i)) (hs : π.obj s = M) (hy : π.obj y = N)
    (f : M ⟶ N) (w : ∀ i, s ⟶ z i) (hw : ∀ i, π.IsHomLift (f ≫ ρ N i) (w i)) :
    ∃! a : s ⟶ y, π.IsHomLift f a ∧ ∀ i, a ≫ e i = w i := by
  subst hs
  exact H.existsUnique_hom e hy he f w hw

/-- A map to an object over `N` is coCartesian if and only if its composites with the projections to
the components are coCartesian. -/
theorem isStronglyCocartesian_iff {z : ULift.{u} (Fin N.arity) → E} {e : ∀ i, y ⟶ z i}
    (he : ∀ i, π.IsStronglyCocartesian (ρ N i) (e i)) (f : M ⟶ N) (a : s ⟶ y)
    (ha : π.IsHomLift f a) :
    π.IsStronglyCocartesian f a ↔ ∀ i, π.IsStronglyCocartesian (f ≫ ρ N i) (a ≫ e i) := by
  refine ⟨fun h i ↦ inferInstance, fun h ↦ ?_⟩
  obtain rfl := IsHomLift.codomain_eq π f a
  obtain ⟨t, k, hk⟩ := H.exists_isStronglyCocartesian (IsHomLift.domain_eq π f a) f
  let c : t ⟶ y := IsStronglyCocartesian.map π f k (Category.comp_id f).symm a
  have hc : k ≫ c = a := IsStronglyCocartesian.fac ..
  have h' i : π.IsStronglyCocartesian (ρ (π.obj y) i) (c ≫ e i) := by
    have h₁ : π.IsStronglyCocartesian (f ≫ ρ _ i) (k ≫ c ≫ e i) := by
      rw [← Category.assoc, hc]
      exact h i
    have h₂ : π.IsHomLift (ρ (π.obj y) i) (c ≫ e i) := by
      simpa using IsHomLift.comp π (𝟙 _) (ρ (π.obj y) i) c (e i)
    exact Functor.IsStronglyCocartesian.of_comp (p := π) (f := f) (φ := k)
  -- The map `c` is an isomorphism, because it is one on all components.
  have hy : π.obj y = π.obj y := rfl
  have ht := IsHomLift.codomain_eq π f k
  obtain ⟨d, ⟨hd, hd'⟩, -⟩ := H.existsUnique_isHomLift h' hy ht (𝟙 _) e fun i ↦ by
    simpa using (he i).toIsHomLift
  have hdc : d ≫ c = 𝟙 y := (H.existsUnique_isHomLift he hy hy (𝟙 _) e fun i ↦ by
    simpa using (he i).toIsHomLift).unique
    ⟨by simpa using IsHomLift.comp π (𝟙 _) (𝟙 (π.obj y)) d c, by simpa using hd'⟩
    ⟨inferInstance, fun i ↦ Category.id_comp _⟩
  have hcd : c ≫ d = 𝟙 t := (H.existsUnique_isHomLift h' ht ht (𝟙 _) _ fun i ↦ by
    simpa using (h' i).toIsHomLift).unique
    ⟨by simpa using IsHomLift.comp π (𝟙 _) (𝟙 (π.obj y)) c d, fun i ↦ by rw [Category.assoc, hd']⟩
    ⟨IsHomLift.id ht, fun i ↦ Category.id_comp _⟩
  have : IsIso c := ⟨d, hcd, hdc⟩
  have := IsStronglyCocartesian.of_isIso π (𝟙 (π.obj y)) c
  simpa [hc] using Functor.IsStronglyCocartesian.comp (p := π) (f := f) (φ := k)
    (g := 𝟙 (π.obj y)) (ψ := c)

/-- Suppose that units are final. The tensor product of units is a unit. -/
theorem isUnitObject_of_forall (hπ : ∀ z, IsUnitObject π z → IsFinalOverOne π z)
    {z : ULift.{u} (Fin N.arity) → E} {e : ∀ i, s ⟶ z i}
    (he : ∀ i, π.IsStronglyCocartesian (ρ N i) (e i)) (hs : π.obj s = N)
    (hz : ∀ i, IsUnitObject π (z i)) {k : s ⟶ t} (hk : π.IsStronglyCocartesian (toOne N) k) :
    IsUnitObject π t := by
  obtain ⟨r, -, hr, -⟩ := H.exists_family (.obj 0) (fun i ↦ i.down.elim0) fun i ↦ i.down.elim0
  let o : FinitePointed.obj.{u} 0 ⟶ N := ⟨fun _ ↦ none, rfl⟩
  have ho i : o ≫ ρ N i = toOne (.obj 0) := zero_isZero_obj.eq_of_src _ _
  choose a ha using fun i ↦ (hπ _ (hz i) (o ≫ ρ N i) hr).exists
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := H.existsUnique_isHomLift he hr hs o a ha
  have := (H.isStronglyCocartesian_iff he o b hb).2 fun i ↦ by
    rw [hb', ho]
    obtain ⟨r', k', hk'⟩ := H.exists_isStronglyCocartesian hr (toOne (.obj 0))
    exact isStronglyCocartesian_of_isUnitObject hπ hk' ⟨r, k', hk'⟩ (ho i ▸ ha i) (hz i)
  refine ⟨r, b ≫ k, ?_⟩
  have h : o ≫ toOne N = toOne (.obj 0) := zero_isZero_obj.eq_of_src _ _
  rw [← h]
  infer_instance

/-- Suppose that units are final. Let `f` be a map to `⟨1⟩` such that all components of `s` that `f`
does not send to the basepoint are units. Then coCartesian lifts of `f` with source `s` go to
units. -/
theorem isUnitObject_of_forall_toFun_ne (hπ : ∀ z, IsUnitObject π z → IsFinalOverOne π z)
    {f : M ⟶ .obj 1} {z : ULift.{u} (Fin M.arity) → E} {e : ∀ i, s ⟶ z i}
    (he : ∀ i, π.IsStronglyCocartesian (ρ M i) (e i))
    (hz : ∀ i, f.toFun (some i) ≠ none → IsUnitObject π (z i)) {k : s ⟶ t}
    (hk : π.IsStronglyCocartesian f k) : IsUnitObject π t := by
  obtain ⟨L, β, γ, hβ, hγ, rfl⟩ := inert_active_factorization_system.1 _ _ f
  obtain rfl := eq_toOne hγ
  have hs := IsHomLift.domain_eq π (β ≫ toOne L) k
  obtain ⟨s', b, hb⟩ := H.exists_isStronglyCocartesian hs β
  have hs' := IsHomLift.codomain_eq π β b
  obtain ⟨t', c, hc⟩ := H.exists_isStronglyCocartesian hs' (toOne L)
  obtain ⟨z', e', he'⟩ := H.exists_components hs'
  have ht' : IsUnitObject π t' := by
    refine H.isUnitObject_of_forall hπ he' hs' (fun i ↦ ?_) hc
    obtain ⟨j, hj⟩ := Operad.exists_comp_ρ_eq hβ i
    have : π.IsStronglyCocartesian (ρ M j) (b ≫ e' i) := by
      rw [← hj]
      infer_instance
    refine (hz j fun h ↦ ?_).of_isStronglyCocartesian_of_isStronglyCocartesian (he j) this
    have h' : β.toFun (some j) = some i :=
      (comp_ρ_toFun_eq_some_iff β i ⟨0⟩ (some j)).1 (by rw [hj, ρ_toFun, ite_eq_left rfl])
    change (toOne L).toFun (β.toFun (some j)) = none at h
    rw [h'] at h
    exact Option.some_ne_none _ h
  exact ht'.of_isStronglyCocartesian_of_isStronglyCocartesian (k := b ≫ c)
    (f := β ≫ toOne L) inferInstance hk

omit H in
/-- Let `x` be an object over `adjoinLast.obj N` with a coCartesian map `e` over `adjoinLastToId` to
`y` and a coCartesian map `d` to its last component. Then the components of `x` are those of `y`
together with the target of `d`. -/
theorem exists_components_of_adjoinLastToId {x y u : E} {e : x ⟶ y} {d : x ⟶ u}
    (he : π.IsStronglyCocartesian (adjoinLastToId.app N) e)
    (hd : π.IsStronglyCocartesian (ρ (adjoinLast.obj N) ⟨Fin.last _⟩) d)
    {z : ULift.{u} (Fin N.arity) → E} {a : ∀ i, y ⟶ z i}
    (ha : ∀ i, π.IsStronglyCocartesian (ρ N i) (a i)) :
    ∃ c : Fin (N.arity + 1) → Σ t : E, (x ⟶ t),
      (∀ i, π.IsStronglyCocartesian (ρ (adjoinLast.obj N) ⟨i⟩) (c i).2) ∧
      c (Fin.last _) = ⟨u, d⟩ ∧ ∀ i, c (Fin.castSucc i) = ⟨z ⟨i⟩, e ≫ a ⟨i⟩⟩ := by
  refine ⟨Fin.lastCases ⟨u, d⟩ fun i ↦ ⟨z ⟨i⟩, e ≫ a ⟨i⟩⟩, fun i ↦ ?_, Fin.lastCases_last ..,
    fun i ↦ Fin.lastCases_castSucc ..⟩
  induction i using Fin.lastCases with
  | last =>
    have hl (c : Σ t : E, (x ⟶ t)) (hc : c = ⟨u, d⟩) :
        π.IsStronglyCocartesian (ρ (adjoinLast.obj N) ⟨Fin.last _⟩) c.2 := by
      subst hc
      exact hd
    exact hl _ (Fin.lastCases_last ..)
  | cast i =>
    have hl (c : Σ t : E, (x ⟶ t)) (hc : c = ⟨z ⟨i⟩, e ≫ a ⟨i⟩⟩) :
        π.IsStronglyCocartesian (ρ (adjoinLast.obj N) ⟨i.castSucc⟩) c.2 := by
      subst hc
      rw [← adjoinLastToId_app_comp_ρ]
      exact Functor.IsStronglyCocartesian.comp (p := π) (f := adjoinLastToId.app N) (φ := e)
        (g := ρ N ⟨i⟩) (ψ := a ⟨i⟩)
    exact hl _ (Fin.lastCases_castSucc ..)

/-- Let `x` be an object over `adjoinLast.obj N`. A map to `x` is coCartesian if and only if its
composites with a coCartesian lift of `adjoinLastToId` and with the projection to the last component
are coCartesian. -/
theorem isStronglyCocartesian_iff_adjoinLastToId {x y u : E} {e : x ⟶ y} {d : x ⟶ u}
    (he : π.IsStronglyCocartesian (adjoinLastToId.app N) e)
    (hd : π.IsStronglyCocartesian (ρ (adjoinLast.obj N) ⟨Fin.last _⟩) d)
    (f : M ⟶ adjoinLast.obj N) (b : s ⟶ x) (hb : π.IsHomLift f b) :
    π.IsStronglyCocartesian f b ↔ π.IsStronglyCocartesian (f ≫ adjoinLastToId.app N) (b ≫ e) ∧
      π.IsStronglyCocartesian (f ≫ ρ (adjoinLast.obj N) ⟨Fin.last _⟩) (b ≫ d) := by
  refine ⟨fun h ↦ ⟨inferInstance, inferInstance⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨z, a, ha⟩ := H.exists_components (IsHomLift.codomain_eq π (adjoinLastToId.app N) e)
  obtain ⟨c, hc, hl, hc'⟩ := exists_components_of_adjoinLastToId he hd ha
  refine (H.isStronglyCocartesian_iff (z := fun i ↦ (c i.down).1) (e := fun i ↦ (c i.down).2)
    (fun i ↦ hc i.down) f b hb).2 ?_
  rintro ⟨i⟩
  induction i using Fin.lastCases with
  | last =>
    have h (c : Σ t : E, (x ⟶ t)) (hc : c = ⟨u, d⟩) : π.IsStronglyCocartesian
        (f ≫ ρ (adjoinLast.obj N) ⟨Fin.last _⟩) (b ≫ c.2) := by
      subst hc
      exact h₂
    exact h _ hl
  | cast i =>
    have h (c : Σ t : E, (x ⟶ t)) (hc : c = ⟨z ⟨i⟩, e ≫ a ⟨i⟩⟩) : π.IsStronglyCocartesian
        (f ≫ ρ (adjoinLast.obj N) ⟨i.castSucc⟩) (b ≫ c.2) := by
      subst hc
      let g : (𝟭 FinitePointed.{u}).obj N ⟶ .obj 1 := ρ N ⟨i⟩
      have : π.IsStronglyCocartesian g (a ⟨i⟩) := ha ⟨i⟩
      rw [← adjoinLastToId_app_comp_ρ, ← Category.assoc, ← Category.assoc b]
      exact Functor.IsStronglyCocartesian.comp (p := π) (f := f ≫ adjoinLastToId.app N) (φ := b ≫ e)
        (g := g) (ψ := a ⟨i⟩)
    exact h _ (hc' i)

end IsSymmetricMonoidalFibration

/-- The functor `R` with the natural transformation `κ` to the identity adds a unit to the
components of each object. It lies over the functor `adjoinLast`. The maps `κ.app s` are coCartesian
over the inert maps `adjoinLastToId`, and the last component of `R.obj s` is a unit. -/
structure AdjoinsUnit (π : E ⥤ FinitePointed.{u}) (R : E ⥤ E) (κ : R ⟶ 𝟭 E) : Prop where
  isHomLift_map {s t : E} (g : s ⟶ t) : π.IsHomLift (adjoinLast.map (π.map g)) (R.map g)
  isStronglyCocartesian_app (s : E) :
    π.IsStronglyCocartesian (adjoinLastToId.app (π.obj s)) (κ.app s)
  exists_isUnitObject (s : E) : ∃ (t : E) (k : R.obj s ⟶ t),
    π.IsStronglyCocartesian (ρ (adjoinLast.obj (π.obj s)) ⟨Fin.last _⟩) k ∧ IsUnitObject π t

namespace AdjoinsUnit

variable {R Q : E ⥤ E} {κ : R ⟶ 𝟭 E} (h : AdjoinsUnit π R κ)
include h

/-- Suppose that units are final. Let `g : s ⟶ t` be a coCartesian map such that all components of
`s` over elements that `π.map g` sends to the basepoint are units. Then `R.map g` is coCartesian. -/
theorem isStronglyCocartesian_map (H : IsSymmetricMonoidalFibration π)
    (hπ : ∀ z, IsUnitObject π z → IsFinalOverOne π z)
    {z : ULift.{u} (Fin (π.obj s).arity) → E} {e : ∀ i, s ⟶ z i}
    (he : ∀ i, π.IsStronglyCocartesian (ρ _ i) (e i)) (g : s ⟶ t)
    (hg : π.IsStronglyCocartesian (π.map g) g)
    (hz : ∀ i, (π.map g).toFun (some i) = none → IsUnitObject π (z i)) :
    π.IsStronglyCocartesian (adjoinLast.map (π.map g)) (R.map g) := by
  obtain ⟨u, k, hk, hu⟩ := h.exists_isUnitObject s
  obtain ⟨u', k', hk', hu'⟩ := h.exists_isUnitObject t
  have hs := h.isStronglyCocartesian_app s
  obtain ⟨c, hc, hl, hc'⟩ :=
    IsSymmetricMonoidalFibration.exists_components_of_adjoinLastToId hs hk he
  have hR := h.isHomLift_map g
  refine (H.isStronglyCocartesian_iff_adjoinLastToId (h.isStronglyCocartesian_app t) hk' _ _ hR).2
    ⟨?_, ?_⟩
  · rw [κ.naturality, Functor.id_map, adjoinLastToId.naturality, Functor.id_map]
    exact Functor.IsStronglyCocartesian.comp (p := π) (f := adjoinLastToId.app (π.obj s))
      (φ := κ.app s) (g := π.map g) (ψ := g)
  · obtain ⟨w, l, hl'⟩ := H.exists_isStronglyCocartesian
      (IsHomLift.domain_eq π (adjoinLast.map (π.map g)) (R.map g))
      (adjoinLast.map (π.map g) ≫ ρ (adjoinLast.obj (π.obj t)) ⟨Fin.last _⟩)
    refine isStronglyCocartesian_of_isUnitObject hπ hl' ?_ inferInstance hu'
    refine H.isUnitObject_of_forall_toFun_ne hπ (z := fun i ↦ (c i.down).1)
      (e := fun i ↦ (c i.down).2) (fun i ↦ hc i.down) ?_ hl'
    rintro ⟨i⟩ hi
    obtain ⟨⟨a⟩, ha⟩ := Option.ne_none_iff_exists'.1 hi
    replace hi := (adjoinLast_map_toFun_eq_last_iff (π.map g) ⟨i⟩).1
      ((comp_ρ_toFun_eq_some_iff _ _ _ _).1 ha)
    change (π.map g).toFun (adjoinLastToIdFun _ i) = none at hi
    induction i using Fin.lastCases with
    | last => exact (congrArg (fun x : Σ t : E, (R.obj s ⟶ t) ↦ IsUnitObject π x.1) hl).mpr hu
    | cast i =>
      rw [adjoinLastToIdFun_castSucc] at hi
      exact (congrArg (fun x : Σ t : E, (R.obj s ⟶ t) ↦ IsUnitObject π x.1) (hc' i)).mpr (hz _ hi)

/-- Suppose that units are final. Let `μ` be a natural transformation with coCartesian components
from `R` to a functor with values over `⟨1⟩`, over the active maps `adjoinLastToOne`. If `g` is a
coCartesian map such that all components of its source over elements that `π.map g` sends to the
basepoint are units, then `Q.map g` is an isomorphism. -/
theorem isIso_map (H : IsSymmetricMonoidalFibration π)
    (hπ : ∀ z, IsUnitObject π z → IsFinalOverOne π z) {μ : R ⟶ Q}
    (hμ : ∀ s, π.IsStronglyCocartesian (adjoinLastToOne.app (π.obj s)) (μ.app s))
    (hQ : ∀ {s t} (g : s ⟶ t), π.IsHomLift (𝟙 (FinitePointed.obj.{u} 1)) (Q.map g))
    {z : ULift.{u} (Fin (π.obj s).arity) → E} {e : ∀ i, s ⟶ z i}
    (he : ∀ i, π.IsStronglyCocartesian (ρ _ i) (e i)) (g : s ⟶ t)
    (hg : π.IsStronglyCocartesian (π.map g) g)
    (hz : ∀ i, (π.map g).toFun (some i) = none → IsUnitObject π (z i)) : IsIso (Q.map g) := by
  have h₁ := h.isStronglyCocartesian_map H hπ he g hg hz
  have h₂ := hμ s
  have h₃ := hμ t
  have h₄ := hQ g
  have h' : adjoinLast.map (π.map g) ≫ adjoinLastToOne.app (π.obj t) =
      adjoinLastToOne.app (π.obj s) ≫ 𝟙 (FinitePointed.obj.{u} 1) :=
    adjoinLastToOne.naturality (π.map g)
  have : π.IsStronglyCocartesian (adjoinLastToOne.app (π.obj s) ≫ 𝟙 (FinitePointed.obj.{u} 1))
      (μ.app s ≫ Q.map g) := by
    rw [← μ.naturality, ← h']
    exact Functor.IsStronglyCocartesian.comp (p := π) (f := adjoinLast.map (π.map g))
      (φ := R.map g) (g := adjoinLastToOne.app (π.obj t)) (ψ := μ.app t)
  have : π.IsStronglyCocartesian (𝟙 (FinitePointed.obj.{u} 1)) (Q.map g) :=
    Functor.IsStronglyCocartesian.of_comp (p := π) (f := adjoinLastToOne.app (π.obj s))
      (φ := μ.app s)
  exact IsStronglyCocartesian.isIso_of_base_isIso π (𝟙 (FinitePointed.obj.{u} 1)) _

end AdjoinsUnit

end HigherAlgebra
