module

public import HigherAlgebra.Operad.AssociativeFiberOrders
-- Use the private descriptions of inert morphisms and of lifts in the associative operad.
import all HigherAlgebra.Operad.Associative

/-!
# The ∞-operad of left modules

The left module operad has two colors, `a` for the algebra and `m` for the module. We describe its
category of operators `LeftModuleOperators`. An object is a natural number `n` with a set `S` of
elements of `⟨n⟩`, the elements of color `m`. A morphism to `(n', S')` is a map of finite pointed
sets with orderings of its fibers. It sends an element of `S` to `S'` or to the basepoint, and each
fiber over an element of `S'` contains exactly one element of `S`, which is the last element of this
fiber.

The nerve of the projection to finite pointed sets is an ∞-operad
(`isInfinityOperad_leftModule`). The objects with `S = ∅` form the associative operad
(`LeftModuleOperators.ofAssociative`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory SSet
open scoped Simplicial

universe u

namespace HigherAlgebra

open FinitePointed (Fiber IsFiberwiseOrder IsInert ρ isInert_ρ comp_ρ_toFun_eq_some_iff)

/-- The objects of the category of operators of the left module operad: a natural number `n` with
the set of the elements of color `m` in `⟨n⟩`. -/
def LeftModuleOperators : Type u :=
  Σ n : FiberOrderedOperators.{u}, Set (ULift.{u} (Fin n.down))

namespace LeftModuleOperators

open FiberOrderedOperators (toFinitePointed toAssociativeOperators)

variable {X Y Z : LeftModuleOperators.{u}}

/-- The condition on a map of finite pointed sets with ordered fibers to be an operation of the left
module operad. -/
def IsOperation (X Y : LeftModuleOperators.{u}) (f : X.1 ⟶ Y.1) : Prop :=
  (∀ i ∈ X.2, ∀ j, f.1.toFun (some i) = some j → j ∈ Y.2) ∧
  ∀ j ∈ Y.2, (∃! i : Fiber f.1 j, i.1 ∈ X.2) ∧
    ∀ i : Fiber f.1 j, i.1 ∈ X.2 → ∀ x : Fiber f.1 j, (f.2 j).1 x i

/-- The same condition in terms of the union of the orderings of the fibers. -/
def IsOperationRel {M N : FinitePointed.{u}} (S : Set (ULift.{u} (Fin M.arity)))
    (T : Set (ULift.{u} (Fin N.arity))) (α : M ⟶ N)
    (le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop) : Prop :=
  (∀ i ∈ S, ∀ j, α.toFun (some i) = some j → j ∈ T) ∧
  ∀ j ∈ T, ∃ i ∈ S, α.toFun (some i) = some j ∧
    (∀ i' ∈ S, α.toFun (some i') = some j → i' = i) ∧ ∀ x, α.toFun (some x) = some j → le x i

/-- The two forms of the condition on operations agree. -/
theorem isOperation_iff (f : X.1 ⟶ Y.1) :
    IsOperation X Y f ↔ IsOperationRel (M := toFinitePointed X.1) (N := toFinitePointed Y.1)
      X.2 Y.2 f.1 (FiberOrderedOperators.Hom.rel f) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨i, hi, hu⟩, h⟩
    exact ⟨i.1, hi, i.2, fun i' hi' h' ↦ congrArg Subtype.val (hu ⟨i', h'⟩ hi'), fun x hx ↦
      (FiberOrderedOperators.Hom.rel_iff f hx i.2).2 (h i hi ⟨x, hx⟩)⟩
  · rintro ⟨i, hi, hij, hu, h⟩
    refine ⟨⟨⟨i, hij⟩, hi, fun i' hi' ↦ Subtype.ext (hu _ hi' i'.2)⟩, fun i' hi' x ↦ ?_⟩
    obtain rfl : i' = ⟨i, hij⟩ := Subtype.ext (hu _ hi' i'.2)
    exact (FiberOrderedOperators.Hom.rel_iff f x.2 hij).1 (h _ x.2)

/-- The condition on operations is stable under composition. -/
theorem IsOperationRel.comp {A B C : AssociativeOperators.{u}} {S : Set (ULift.{u} (Fin A.1.arity))}
    {T : Set (ULift.{u} (Fin B.1.arity))} {U : Set (ULift.{u} (Fin C.1.arity))} {f : A ⟶ B}
    {g : B ⟶ C} (hf : IsOperationRel S T f.1.1 f.1.2) (hg : IsOperationRel T U g.1.1 g.1.2) :
    IsOperationRel S U (f ≫ g).1.1 (f ≫ g).1.2 := by
  have lift (a k) (h : g.1.1.toFun (f.1.1.toFun (some a)) = some k) :
      ∃ i, f.1.1.toFun (some a) = some i ∧ g.1.1.toFun (some i) = some k := by
    obtain ⟨i, hi⟩ := FinitePointed.exists_eq_some g.1.1 h
    exact ⟨i, hi, hi ▸ h⟩
  refine ⟨fun i hi k h ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨j, hj, hk⟩ := lift i k h
    exact hg.1 j (hf.1 i hi j hj) k hk
  · obtain ⟨j, hj, hjk, hju, hjm⟩ := hg.2 k hk
    obtain ⟨i, hi, hij, hiu, him⟩ := hf.2 j hj
    refine ⟨i, hi, (congrArg g.1.1.toFun hij).trans hjk, fun i' hi' h ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨j', hj', hk'⟩ := lift i' k h
      obtain rfl := hju j' (hf.1 i' hi' j' hj') hk'
      exact hiu i' hi' hj'
    · obtain ⟨y, hy, hyk⟩ := lift x k hx
      refine ⟨y, j, hy, hij, hjm y hyk, ?_⟩
      rintro rfl
      exact him x hy

/-- Identities are operations. -/
theorem isOperation_id (X : LeftModuleOperators.{u}) : IsOperation X X (𝟙 X.1) :=
  ⟨fun _ hi _ hj ↦ Option.some.inj hj ▸ hi, fun j hj ↦
    ⟨⟨⟨j, rfl⟩, hj, fun x _ ↦ Subtype.ext (Option.some.inj x.2)⟩, fun _ _ _ ↦ trivial⟩⟩

/-- Composites of operations are operations. -/
theorem IsOperation.comp {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} (hf : IsOperation X Y f)
    (hg : IsOperation Y Z g) : IsOperation X Z (f ≫ g) := by
  rw [isOperation_iff] at hf hg ⊢
  have h := IsOperationRel.comp (f := toAssociativeOperators.map f)
    (g := toAssociativeOperators.map g) hf hg
  rw [← Functor.map_comp] at h
  exact h

/-- The category of operators of the left module operad. -/
instance : SmallCategory LeftModuleOperators.{u} where
  Hom X Y := { f : X.1 ⟶ Y.1 // IsOperation X Y f }
  id X := ⟨𝟙 X.1, isOperation_id X⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The functor to the associative operad that forgets the colors. -/
def toFiberOrderedOperators : LeftModuleOperators.{u} ⥤ FiberOrderedOperators.{u} where
  obj X := X.1
  map f := f.1

/-- The functor from the associative operad to the left module operad. All colors are `a`. -/
def ofAssociative : FiberOrderedOperators.{u} ⥤ LeftModuleOperators.{u} where
  obj n := ⟨n, ∅⟩
  map f := ⟨f, ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩⟩

/-- The inclusion of the associative operad is full. -/
instance : ofAssociative.{u}.Full where
  map_surjective f := ⟨f.1, Subtype.ext rfl⟩

/-- The inclusion of the associative operad is faithful. -/
instance : ofAssociative.{u}.Faithful where
  map_injective h := congrArg Subtype.val h

/-- The projection to finite pointed sets. -/
abbrev projection : LeftModuleOperators.{u} ⥤ FinitePointed.{u} :=
  toFiberOrderedOperators ⋙ FiberOrderedOperators.projection

/-- The object `m`, the color of the module. -/
abbrev moduleColor : LeftModuleOperators.{u} := ⟨⟨1⟩, Set.univ⟩

/-! ### Inert morphisms -/

/-- The functor to the category of operators of the associative operad. -/
private abbrev toAssociative : LeftModuleOperators.{u} ⥤ AssociativeOperators.{u} :=
  toFiberOrderedOperators ⋙ toAssociativeOperators

private theorem toAssociative_injective {f g : X ⟶ Y}
    (h : toAssociative.map f = toAssociative.map g) : f = g :=
  Subtype.ext (toAssociativeOperators.map_injective h)

private theorem isOperationRel_toAssociative (f : X ⟶ Y) :
    IsOperationRel (M := toFinitePointed X.1) (N := toFinitePointed Y.1) X.2 Y.2
      (toAssociative.map f).1.1 (toAssociative.map f).1.2 :=
  (isOperation_iff f.1).1 f.2

private theorem exists_toAssociative_map_eq (φ : toAssociative.obj X ⟶ toAssociative.obj Y)
    (h : IsOperationRel (M := toFinitePointed X.1) (N := toFinitePointed Y.1) X.2 Y.2
      φ.1.1 φ.1.2) : ∃ f : X ⟶ Y, toAssociative.map f = φ := by
  obtain ⟨f, hf⟩ := toAssociativeOperators.map_surjective
    (X := X.1) (Y := Y.1) φ
  refine ⟨⟨f, (isOperation_iff f).2 ?_⟩, hf⟩
  rw [← hf] at h
  exact h

private theorem isHomLift_iff {f : projection.obj X ⟶ projection.obj Y} (φ : X ⟶ Y) :
    projection.IsHomLift f φ ↔ projection.map φ = f :=
  ⟨fun h ↦ (@IsHomLift.eq_of_isHomLift _ _ _ _ projection X Y f φ h).symm,
    fun h ↦ h ▸ IsHomLift.map (p := projection) φ⟩

private theorem eq_of_isInert {A B : AssociativeOperators.{u}} {φ ψ : A ⟶ B} {f : A.1 ⟶ B.1}
    (hf : IsInert f) (h : φ.1.1 = f) (h' : ψ.1.1 = f) : φ = ψ := by
  have key (χ : A ⟶ B) (h : χ.1.1 = f) (a b) :
      χ.1.2 a b ↔ a = b ∧ ∃ i, f.toFun (some a) = some i := by
    subst h
    refine ⟨fun hab ↦ ?_, fun ⟨hab, i, hi⟩ ↦ (χ.2.iff_of_isInert hf hi).2 hab⟩
    obtain ⟨i, hi, -⟩ := χ.2.1 a b hab
    exact ⟨(χ.2.iff_of_isInert hf hi).1 hab, i, hi⟩
  exact AssociativeOperators.hom_ext (h.trans h'.symm) fun a b ↦
    (key φ h a b).trans (key ψ h' a b).symm

private theorem isOperationRel_of_isInert {M N : FinitePointed.{u}}
    {S : Set (ULift.{u} (Fin M.arity))} {T : Set (ULift.{u} (Fin N.arity))} {f : M ⟶ N}
    {le : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop} (hf : IsInert f)
    (hle : IsFiberwiseOrder f le)
    (h : ∀ i j, f.toFun (some i) = some j → (i ∈ S ↔ j ∈ T)) : IsOperationRel S T f le := by
  refine ⟨fun i hi j hj ↦ (h i j hj).1 hi, fun j hj ↦ ?_⟩
  obtain ⟨i, hi⟩ := hf.exists_toFun_eq j
  exact ⟨i, (h i j hi).2 hj, hi, fun i' _ hi' ↦ hf.eq_of_toFun_eq hi' hi,
    fun x hx ↦ (hle.iff_of_isInert hf hx).2 (hf.eq_of_toFun_eq hx hi)⟩

/-- An inert operation preserves the colors. -/
theorem mem_iff_of_isInert (φ : X ⟶ Y) (hφ : IsInert (projection.map φ)) {i j}
    (h : (projection.map φ).toFun (some i) = some j) : i ∈ X.2 ↔ j ∈ Y.2 := by
  refine ⟨fun hi ↦ φ.2.1 i hi j h, fun hj ↦ ?_⟩
  obtain ⟨⟨i', hi', -⟩, -⟩ := φ.2.2 j hj
  obtain rfl := hφ.eq_of_toFun_eq h i'.2
  exact hi'

private theorem IsOperationRel.of_comp {A B C : AssociativeOperators.{u}}
    {S : Set (ULift.{u} (Fin A.1.arity))} {T : Set (ULift.{u} (Fin B.1.arity))}
    {U : Set (ULift.{u} (Fin C.1.arity))} {f : A ⟶ B} {g : B ⟶ C} (hf : IsInert f.1.1)
    (h : ∀ i j, f.1.1.toFun (some i) = some j → (i ∈ S ↔ j ∈ T))
    (hfg : IsOperationRel S U (f ≫ g).1.1 (f ≫ g).1.2) : IsOperationRel T U g.1.1 g.1.2 := by
  refine ⟨fun j hj k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hf.exists_toFun_eq j
    exact hfg.1 i ((h i j hi).2 hj) k ((congrArg g.1.1.toFun hi).trans hk)
  · obtain ⟨i, hi, hik, hu, hm⟩ := hfg.2 k hk
    obtain ⟨j, hj⟩ := FinitePointed.exists_eq_some g.1.1 (x := f.1.1.toFun (some i)) hik
    have hjk : g.1.1.toFun (some j) = some k := (congrArg g.1.1.toFun hj).symm.trans hik
    refine ⟨j, (h i j hj).1 hi, hjk, fun j' hj' hk' ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨i', hi'⟩ := hf.exists_toFun_eq j'
      obtain rfl := hu i' ((h i' j' hi').2 hj') ((congrArg g.1.1.toFun hi').trans hk')
      exact Option.some.inj (hi'.symm.trans hj)
    · obtain ⟨x', hx'⟩ := hf.exists_toFun_eq x
      obtain ⟨x'', j', h₁, h₂, h₃, -⟩ := hm x' ((congrArg g.1.1.toFun hx').trans hx)
      obtain rfl := Option.some.inj (hx'.symm.trans h₁)
      obtain rfl := Option.some.inj (hj.symm.trans h₂)
      exact h₃

/-- Every morphism over an inert morphism is strongly coCartesian. -/
theorem isStronglyCocartesian_of_isInert (φ : X ⟶ Y) (hφ : IsInert (projection.map φ)) :
    projection.IsStronglyCocartesian (projection.map φ) φ where
  universal_property' {Z} g ψ hψ := by
    have hψ := (isHomLift_iff ψ).1 hψ
    have := AssociativeOperators.isStronglyCocartesian_of_isInert (toAssociative.map φ) hφ
    have hl : AssociativeOperators.projection.IsHomLift
        (AssociativeOperators.projection.map (toAssociative.map φ) ≫ g) (toAssociative.map ψ) :=
      (AssociativeOperators.isHomLift_iff _).2 hψ
    obtain ⟨χ, ⟨hχ, hχ'⟩, hu⟩ := @Functor.IsStronglyCocartesian.universal_property'
      _ _ _ _ _ _ _ _ _ _ _ this (toAssociative.obj Z) g (toAssociative.map ψ) hl
    obtain ⟨χ, rfl⟩ := exists_toAssociative_map_eq χ
      (.of_comp (S := X.2) hφ (fun i j h ↦ mem_iff_of_isInert φ hφ h) (by
        rw [hχ']
        exact isOperationRel_toAssociative ψ))
    refine ⟨χ, ⟨(isHomLift_iff χ).2 ((AssociativeOperators.isHomLift_iff _).1 hχ),
      toAssociative_injective ((Functor.map_comp _ _ _).trans hχ')⟩, fun χ' ⟨h, h'⟩ ↦ ?_⟩
    refine toAssociative_injective (hu _ ⟨(AssociativeOperators.isHomLift_iff _).2
      ((isHomLift_iff χ').1 h), ?_⟩)
    rw [← h', Functor.map_comp]

/-- An inert morphism with source `⟨n⟩` lifts to the left module operad if the colors agree. -/
theorem exists_map_eq_of_isInert (f : projection.obj X ⟶ projection.obj Y) (hf : IsInert f)
    (h : ∀ i j, f.toFun (some i) = some j → (i ∈ X.2 ↔ j ∈ Y.2)) :
    ∃ φ : X ⟶ Y, projection.map φ = f ∧ projection.IsStronglyCocartesian f φ := by
  obtain ⟨φ, hφ⟩ := exists_toAssociative_map_eq (X := X) (Y := Y)
    (AssociativeOperators.ofInert f hf) (isOperationRel_of_isInert hf hf.isFiberwiseOrder h)
  obtain rfl : projection.map φ = f := congrArg AssociativeOperators.projection.map hφ
  exact ⟨φ, rfl, isStronglyCocartesian_of_isInert φ hf⟩

/-- The finite pointed set `N` with the set `S` of elements of color `m`. -/
abbrev withColors (N : FinitePointed.{u}) (S : Set (ULift.{u} (Fin N.arity))) :
    LeftModuleOperators.{u} := ⟨⟨N.arity⟩, S⟩

/-- The object of color `a` or `m`, where the color is `m` if `p` holds. -/
private abbrev color (p : Prop) : LeftModuleOperators.{u} :=
  withColors (FinitePointed.obj 1) {_i | p}

private theorem exists_ρ (N : FinitePointed.{u}) (S : Set (ULift.{u} (Fin N.arity)))
    (i : ULift.{u} (Fin N.arity)) :
    ∃ φ : withColors N S ⟶ color (i ∈ S),
      projection.map φ = ρ N i ∧ projection.IsStronglyCocartesian (ρ N i) φ :=
  exists_map_eq_of_isInert (X := withColors N S) (Y := color (i ∈ S)) (ρ N i) (isInert_ρ N i)
    fun k j h ↦ by
      obtain rfl := Option.some.inj ((comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 h)
      exact Iff.rfl

private theorem exists_eq_color {x : LeftModuleOperators.{u}}
    (h : projection.obj x = FinitePointed.obj 1) : ∃ p : Prop, x = color p := by
  obtain ⟨⟨n⟩, S⟩ := x
  obtain rfl : n = 1 := congrArg FinitePointed.arity h
  refine ⟨⟨0⟩ ∈ S, congrArg (Sigma.mk _) (Set.ext fun i ↦ ?_)⟩
  obtain rfl : i = ⟨0⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  exact Iff.rfl

private theorem existsUnique_lift {A : LeftModuleOperators.{u}} {N : FinitePointed.{u}}
    {S : Set (ULift.{u} (Fin N.arity))}
    (e : ∀ i, withColors N S ⟶ color (i ∈ S))
    (he : ∀ i, projection.map (e i) = ρ N i) (f : projection.obj A ⟶ N)
    (g : ∀ i : ULift.{u} (Fin N.arity), A ⟶ color (i ∈ S))
    (hg : ∀ i, projection.map (g i) = f ≫ ρ N i) :
    ∃! h : A ⟶ withColors N S,
      projection.IsHomLift f h ∧ ∀ i, h ≫ e i = g i := by
  have hg' (i a j) : (projection.map (g i)).toFun (some a) = some j ↔
      f.toFun (some a) = some i := by
    rw [hg]
    exact comp_ρ_toFun_eq_some_iff f i j _
  have hf (i) : toAssociative.map (e i) = AssociativeOperators.ofInert (ρ N i) (isInert_ρ N i) :=
    eq_of_isInert (isInert_ρ N i) (he i) rfl
  obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := AssociativeOperators.existsUnique_comp_ofInert
    (A := toAssociative.obj A) f (fun i ↦ toAssociative.map (g i)) hg
  have h₁ := (AssociativeOperators.isHomLift_iff h).1 h₁
  obtain ⟨h, rfl⟩ := exists_toAssociative_map_eq (Y := withColors N S) h (by
    refine ⟨fun a ha i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [h₁] at hi
      exact (g i).2.1 a ha ⟨0⟩ ((hg' i a _).2 hi)
    · obtain ⟨a, ha, ha', hu', hm⟩ := (isOperationRel_toAssociative (g i)).2 ⟨0⟩ hi
      have ha' := (hg' i a _).1 ha'
      refine ⟨a, ha, by rw [h₁]; exact ha', fun a' h₃ h₄ ↦ ?_, fun x hx ↦ ?_⟩
      · rw [h₁] at h₄
        exact hu' a' h₃ ((hg' i a' _).2 h₄)
      · rw [h₁] at hx
        have := hm x ((hg' i x _).2 hx)
        rw [← h₂] at this
        obtain ⟨i₁, i₂, h₃, h₄, -, h₅⟩ := this
        rw [h₁] at h₃ h₄
        exact h₅ (Option.some.inj ((h₃.symm.trans hx).trans (ha'.symm.trans h₄))))
  refine ⟨h, ⟨(isHomLift_iff h).2 h₁, fun i ↦ toAssociative_injective ?_⟩, fun h' ⟨h₃, h₄⟩ ↦
    toAssociative_injective (hu _ ⟨(AssociativeOperators.isHomLift_iff _).2
      ((isHomLift_iff h').1 h₃), fun i ↦ ?_⟩)⟩
  · exact (Functor.map_comp _ _ _).trans ((congrArg (toAssociative.map h ≫ ·) (hf i)).trans (h₂ i))
  · exact (congrArg (toAssociative.map h' ≫ ·) (hf i).symm).trans
      ((Functor.map_comp _ _ _).symm.trans (congrArg toAssociative.map (h₄ i)))

end LeftModuleOperators

open LeftModuleOperators

/-- The nerve of the category of operators of the left module operad is an ∞-operad. -/
theorem Operad.isInfinityOperad_leftModule :
    IsInfinityOperad (nerveMap.{u, u} LeftModuleOperators.projection) := by
  refine isInfinityOperad_nerveMap _ (fun X N f hf ↦ ?_) (fun Y ↦ ?_) (fun N z hz ↦ ?_)
  · let Y : LeftModuleOperators.{u} := ⟨⟨N.arity⟩, {j | ∃ i ∈ X.2, f.toFun (some i) = some j}⟩
    obtain ⟨φ, -, hφ⟩ := exists_map_eq_of_isInert (X := X) (Y := Y) f hf fun i j h ↦
      ⟨fun hi ↦ ⟨i, hi, h⟩, fun ⟨i', hi', h'⟩ ↦ hf.eq_of_toFun_eq h h' ▸ hi'⟩
    exact ⟨Y, φ, hφ⟩
  · choose e he he' using exists_ρ (projection.obj Y) Y.2
    exact ⟨_, e, he', fun A f g hg ↦ existsUnique_lift e he f g fun i ↦
      (isHomLift_iff (g i)).1 (hg i)⟩
  · choose p hp using fun i ↦ exists_eq_color (hz i)
    obtain rfl : z = fun i ↦ color (p i) := funext hp
    choose e he he' using exists_ρ N {i | p i}
    exact ⟨withColors N {i | p i}, e, rfl, he'⟩

end HigherAlgebra
