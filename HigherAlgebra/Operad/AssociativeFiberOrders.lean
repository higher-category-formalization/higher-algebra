module

public import HigherAlgebra.FinitePointed.Fiber
public import HigherAlgebra.Operad.Associative

/-!
# The associative operad with an ordering of each fiber

The category `AssociativeOperators` describes the orderings of the fibers of a map of finite pointed
sets by one relation on the source. Here we use a second model. Its objects are natural numbers,
and a morphism is a map of finite pointed sets with a linear ordering of each single fiber over an
ordinary element (`FiberOrderedOperators`). Composition uses the lexicographic ordering.

The two models are equivalent: the functor `toAssociativeOperators` that takes the union of the
orderings of the fibers is fully faithful, and its values are all objects with underlying finite
pointed set `⟨n⟩`. We use this functor to prove the axioms of a category.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HigherAlgebra

open FinitePointed (Fiber IsFiberwiseOrder)

/-- The linear orderings of a type, as relations. -/
def LinearOrdering (I : Type u) : Type u :=
  { r : I → I → Prop // (∀ a, r a a) ∧ (∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b, r a b → r b a → a = b) ∧ ∀ a b, r a b ∨ r b a }

/-- The objects are natural numbers, which stand for the finite pointed sets `⟨n⟩`. -/
def FiberOrderedOperators : Type u := ULift.{u} ℕ

namespace FiberOrderedOperators

/-- The finite pointed set `⟨n⟩`. -/
abbrev toFinitePointed (n : FiberOrderedOperators.{u}) : FinitePointed.{u} :=
  FinitePointed.obj n.down

/-- A morphism is a map of finite pointed sets with a linear ordering of each fiber over an ordinary
element. -/
abbrev Hom (S T : FiberOrderedOperators.{u}) : Type u :=
  Σ α : toFinitePointed S ⟶ toFinitePointed T, ∀ j, LinearOrdering (Fiber α j)

variable {S T U V : FiberOrderedOperators.{u}}

/-- The union of the orderings of the fibers. -/
def Hom.rel (f : Hom S T) (a b : ULift.{u} (Fin (toFinitePointed S).arity)) : Prop :=
  ∃ (j : _) (ha : f.1.toFun (some a) = some j) (hb : f.1.toFun (some b) = some j),
    (f.2 j).1 ⟨a, ha⟩ ⟨b, hb⟩

/-- The union of the orderings restricts to the ordering of each fiber. -/
theorem Hom.rel_iff (f : Hom S T) {a b : ULift.{u} (Fin (toFinitePointed S).arity)} {j}
    (ha : f.1.toFun (some a) = some j) (hb : f.1.toFun (some b) = some j) :
    f.rel a b ↔ (f.2 j).1 ⟨a, ha⟩ ⟨b, hb⟩ := by
  refine ⟨fun ⟨k, ha', hb', h⟩ ↦ ?_, fun h ↦ ⟨j, ha, hb, h⟩⟩
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  exact h

/-- The union of the orderings of the fibers is a fiberwise ordering. -/
theorem Hom.isFiberwiseOrder_rel (f : Hom S T) : IsFiberwiseOrder f.1 f.rel := by
  refine ⟨fun a b ⟨j, ha, hb, _⟩ ↦ ⟨j, ha, hb⟩, fun a j h ↦ ⟨j, h, h, (f.2 j).2.1 _⟩,
    fun a b c ⟨j, ha, hb, h⟩ hbc ↦ ?_, fun a b ⟨j, ha, hb, h⟩ hba ↦ ?_, fun a b j ha hb ↦ ?_⟩
  · obtain ⟨k, hb', hc, h'⟩ := id hbc
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact ⟨j, ha, hc, (f.2 j).2.2.1 _ _ _ h h'⟩
  · exact congrArg Subtype.val ((f.2 j).2.2.2.1 _ _ h ((f.rel_iff hb ha).1 hba))
  · exact ((f.2 j).2.2.2.2 ⟨a, ha⟩ ⟨b, hb⟩).imp (f.rel_iff ha hb).2 (f.rel_iff hb ha).2

/-- A fiberwise ordering gives an ordering of each fiber. -/
def Hom.ofRel (α : toFinitePointed S ⟶ toFinitePointed T)
    (le : ULift.{u} (Fin (toFinitePointed S).arity) → ULift.{u} (Fin (toFinitePointed S).arity) →
      Prop) (h : IsFiberwiseOrder α le) : Hom S T :=
  ⟨α, fun j ↦ ⟨fun a b ↦ le a.1 b.1, fun a ↦ h.2.1 _ j a.2, fun _ _ _ ↦ h.2.2.1 _ _ _,
    fun _ _ h₁ h₂ ↦ Subtype.ext (h.2.2.2.1 _ _ h₁ h₂), fun a b ↦ h.2.2.2.2 _ _ j a.2 b.2⟩⟩

/-- The orderings of the fibers given by a fiberwise ordering have this ordering as union. -/
theorem Hom.rel_ofRel {α : toFinitePointed S ⟶ toFinitePointed T}
    {le : ULift.{u} (Fin (toFinitePointed S).arity) → ULift.{u} (Fin (toFinitePointed S).arity) →
      Prop} (h : IsFiberwiseOrder α le) (a b) : (Hom.ofRel α le h).rel a b ↔ le a b := by
  refine ⟨fun ⟨_, _, _, h'⟩ ↦ h', fun h' ↦ ?_⟩
  obtain ⟨j, ha, hb⟩ := h.1 a b h'
  exact ⟨j, ha, hb, h'⟩

/-- A morphism is determined by the map of finite pointed sets and the union of the orderings. -/
theorem Hom.ext_rel {f g : Hom S T} (h : f.1 = g.1) (h' : ∀ a b, f.rel a b ↔ g.rel a b) :
    f = g := by
  obtain ⟨α, r⟩ := f
  obtain ⟨β, s⟩ := g
  obtain rfl : α = β := h
  refine congrArg (Sigma.mk α) (funext fun j ↦ Subtype.ext (funext fun a ↦ funext fun b ↦ ?_))
  have := h' a.1 b.1
  rw [Hom.rel_iff _ a.2 b.2, Hom.rel_iff _ a.2 b.2] at this
  exact propext this

/-- The morphism between the corresponding objects of `AssociativeOperators`. -/
def Hom.toAssociative (f : Hom S T) :
    AssociativeOperators.of (toFinitePointed S) ⟶ AssociativeOperators.of (toFinitePointed T) :=
  ⟨(f.1, f.rel), f.isFiberwiseOrder_rel⟩

/-- A morphism is determined by the corresponding morphism of `AssociativeOperators`. -/
theorem Hom.toAssociative_injective :
    Function.Injective (Hom.toAssociative : Hom S T → _) := fun _ _ h ↦
  Hom.ext_rel (congrArg (fun t ↦ t.1.1) h) fun a b ↦
    iff_of_eq (congrFun (congrFun (congrArg (fun t ↦ t.1.2) h) a) b)

/-- The identity, with the only orderings of its fibers. -/
def id (S : FiberOrderedOperators.{u}) : Hom S S :=
  ⟨𝟙 _, fun _ ↦ ⟨fun _ _ ↦ True, fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial,
    fun a b _ _ ↦ Subtype.ext (Option.some.inj (a.2.trans b.2.symm)), fun _ _ ↦ .inl trivial⟩⟩

/-- The identity corresponds to the identity of `AssociativeOperators`. -/
theorem toAssociative_id (S : FiberOrderedOperators.{u}) :
    (id S).toAssociative = 𝟙 (AssociativeOperators.of (toFinitePointed S)) := by
  refine Subtype.ext (Prod.ext rfl (funext fun a ↦ funext fun b ↦ propext ⟨?_, ?_⟩))
  · rintro ⟨j, ha, hb, -⟩
    exact Option.some.inj (ha.trans hb.symm)
  · rintro (rfl : a = b)
    exact ⟨a, rfl, rfl, trivial⟩

/-- The lexicographic ordering of a fiber of a composite, as a relation. -/
def compRel (f : Hom S T) (g : Hom T U) (k : ULift.{u} (Fin (toFinitePointed U).arity))
    (a b : Fiber (f.1 ≫ g.1) k) : Prop :=
  ∃ (ja jb : Fiber g.1 k) (ha : f.1.toFun (some a.1) = some ja.1)
    (hb : f.1.toFun (some b.1) = some jb.1), (g.2 k).1 ja jb ∧
    ∀ h : ja = jb,
      (f.2 jb.1).1 ⟨a.1, ha.trans (congrArg (fun x ↦ some x.1) h)⟩ ⟨b.1, hb⟩

/-- The lexicographic ordering in terms of the unions of the orderings of the fibers. -/
theorem compRel_iff (f : Hom S T) (g : Hom T U) {k} (a b : Fiber (f.1 ≫ g.1) k) :
    compRel f g k a b ↔ ∃ i j, f.1.toFun (some a.1) = some i ∧ f.1.toFun (some b.1) = some j ∧
      g.rel i j ∧ (i = j → f.rel a.1 b.1) := by
  constructor
  · rintro ⟨i, j, hi, hj, h, h'⟩
    refine ⟨i.1, j.1, hi, hj, ⟨k, i.2, j.2, h⟩, fun e ↦ ?_⟩
    have := h' (Subtype.ext e)
    exact ⟨j.1, _, hj, this⟩
  · rintro ⟨i, j, hi, hj, h, h'⟩
    have hi' : g.1.toFun (some i) = some k := by rw [← hi]; exact a.2
    have hj' : g.1.toFun (some j) = some k := by rw [← hj]; exact b.2
    refine ⟨⟨i, hi'⟩, ⟨j, hj'⟩, hi, hj, (g.rel_iff hi' hj').1 h, fun e ↦ ?_⟩
    have e : i = j := congrArg Subtype.val e
    subst e
    exact (f.rel_iff hi hj).1 (h' rfl)

/-- The composite, with the lexicographic orderings of its fibers. -/
def comp (f : Hom S T) (g : Hom T U) : Hom S U :=
  ⟨f.1 ≫ g.1, fun k ↦ ⟨compRel f g k, by
    have h := f.isFiberwiseOrder_rel.comp g.isFiberwiseOrder_rel
    refine ⟨fun a ↦ ?_, fun a b c h₁ h₂ ↦ ?_, fun a b h₁ h₂ ↦ ?_, fun a b ↦ ?_⟩
    · exact (compRel_iff f g a a).2 (h.2.1 _ _ a.2)
    · exact (compRel_iff f g a c).2
        (h.2.2.1 _ _ _ ((compRel_iff f g a b).1 h₁) ((compRel_iff f g b c).1 h₂))
    · exact Subtype.ext
        (h.2.2.2.1 _ _ ((compRel_iff f g a b).1 h₁) ((compRel_iff f g b a).1 h₂))
    · exact (h.2.2.2.2 _ _ k a.2 b.2).imp (compRel_iff f g a b).2 (compRel_iff f g b a).2⟩⟩

/-- The composite corresponds to the composite in `AssociativeOperators`. -/
theorem toAssociative_comp (f : Hom S T) (g : Hom T U) :
    (comp f g).toAssociative = f.toAssociative ≫ g.toAssociative := by
  refine Subtype.ext (Prod.ext rfl (funext fun a ↦ funext fun b ↦ propext ⟨?_, fun h ↦ ?_⟩))
  · rintro ⟨k, ha, hb, h⟩
    exact (compRel_iff f g ⟨a, ha⟩ ⟨b, hb⟩).1 h
  · obtain ⟨k, ha, hb⟩ := (f.isFiberwiseOrder_rel.comp g.isFiberwiseOrder_rel).1 a b h
    exact ⟨k, ha, hb, (compRel_iff f g ⟨a, ha⟩ ⟨b, hb⟩).2 h⟩

/-- Natural numbers with maps of finite pointed sets and orderings of their fibers form a
category. -/
instance : SmallCategory FiberOrderedOperators.{u} where
  Hom := Hom
  id := id
  comp := comp
  id_comp f := Hom.toAssociative_injective (by
    rw [toAssociative_comp, toAssociative_id, Category.id_comp])
  comp_id f := Hom.toAssociative_injective (by
    rw [toAssociative_comp, toAssociative_id, Category.comp_id])
  assoc f g h := Hom.toAssociative_injective (by
    simp only [toAssociative_comp, Category.assoc])

/-- The functor that takes the union of the orderings of the fibers. -/
def toAssociativeOperators : FiberOrderedOperators.{u} ⥤ AssociativeOperators.{u} where
  obj S := AssociativeOperators.of (toFinitePointed S)
  map f := Hom.toAssociative f
  map_id S := toAssociative_id S
  map_comp f g := toAssociative_comp f g

/-- The functor to `AssociativeOperators` is faithful. -/
instance : toAssociativeOperators.{u}.Faithful where
  map_injective h := Hom.toAssociative_injective h

/-- The functor to `AssociativeOperators` is full. -/
instance : toAssociativeOperators.{u}.Full where
  map_surjective f := ⟨Hom.ofRel f.1.1 f.1.2 f.2, Subtype.ext (Prod.ext rfl
    (funext fun a ↦ funext fun b ↦ propext (Hom.rel_ofRel f.2 a b)))⟩

/-- The projection to finite pointed sets. -/
def projection : FiberOrderedOperators.{u} ⥤ FinitePointed.{u} where
  obj S := toFinitePointed S
  map f := f.1

/-- The functor to `AssociativeOperators` is compatible with the projections. -/
theorem toAssociativeOperators_comp_projection :
    toAssociativeOperators.{u} ⋙ AssociativeOperators.projection = projection :=
  rfl

end FiberOrderedOperators

end HigherAlgebra
