module

public import HigherAlgebra.FinitePointed.InverseImageMaps

/-!
# Chosen subsets along a chain of finite pointed sets

Let `γ` be a chain of finite pointed sets. The pairs of an index `l` and a subset of the ordinary
elements of `γ l` form a partially ordered set. Here `(l, S) ≤ (l', S')` if `l ≤ l'` and the subset
`S` contains the inverse image of `S'`. Let `b` be a pair and let `l` be at most the index of `b`.
Then the inverse image of `b` at `l` is the largest pair at the index `l` which lies below `b`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

variable {m : ℕ}

/-- An index of the chain `γ` and a subset of the ordinary elements of the finite pointed set at
this index. -/
@[ext]
structure SubsetLevel (γ : ComposableArrows FinitePointed.{u} m) : Type u where
  /-- The index. -/
  level : Fin (m + 1)
  /-- The chosen subset. -/
  subset : Set (ULift.{u} (Fin (γ.obj level).arity))

namespace SubsetLevel

variable {γ : ComposableArrows FinitePointed.{u} m}

/-- The finite pointed set with chosen subset given by a pair. -/
def toChosenSubset (a : SubsetLevel γ) : ChosenSubset.{u} :=
  ChosenSubset.mk (γ.obj a.level) a.subset

private theorem mem_iff_subset {l : Fin (m + 1)} (h : l ≤ l)
    {S S' : Set (ULift.{u} (Fin (γ.obj l).arity))} :
    (∀ x y, (γ.map (homOfLE h)).toFun (some x) = some y → y ∈ S' → x ∈ S) ↔ S' ⊆ S := by
  rw [show γ.map (homOfLE h) = 𝟙 _ from γ.map_id _]
  exact ⟨fun h x hx ↦ h x x rfl hx, fun h x y hxy hy ↦ h ((Option.some.inj hxy).symm ▸ hy)⟩

/-- A pair is below another pair if its index is not larger and it contains the preimage of the
second subset. -/
instance : PartialOrder (SubsetLevel γ) where
  le a b := ∃ h : a.level ≤ b.level, ∀ x y,
    (γ.map (homOfLE h)).toFun (some x) = some y → y ∈ b.subset → x ∈ a.subset
  le_refl a := ⟨le_rfl, by exact (mem_iff_subset _).2 subset_rfl⟩
  le_trans a b c := fun ⟨h, h'⟩ ⟨k, k'⟩ ↦ ⟨h.trans k, by
    rw [show γ.map (homOfLE (h.trans k)) = γ.map (homOfLE h) ≫ γ.map (homOfLE k) from
      γ.map_comp _ _]
    let f : a.toChosenSubset ⟶ b.toChosenSubset := ⟨_, h'⟩
    let g : b.toChosenSubset ⟶ c.toChosenSubset := ⟨_, k'⟩
    exact (f ≫ g).2⟩
  le_antisymm a b := by
    rintro ⟨h, h'⟩ ⟨k, k'⟩
    obtain ⟨l, S⟩ := a
    obtain ⟨l', S'⟩ := b
    obtain rfl : l = l' := le_antisymm h k
    exact congrArg (SubsetLevel.mk l)
      (Set.Subset.antisymm ((mem_iff_subset _).1 k') ((mem_iff_subset _).1 h'))

/-- Pairs with the same index are ordered by the reverse inclusion of subsets. -/
theorem mk_le_mk_iff {l : Fin (m + 1)} {S S' : Set (ULift.{u} (Fin (γ.obj l).arity))} :
    (⟨l, S⟩ : SubsetLevel γ) ≤ ⟨l, S'⟩ ↔ S' ⊆ S :=
  ⟨fun ⟨_, h⟩ ↦ (mem_iff_subset _).1 h, fun h ↦ ⟨le_rfl, (mem_iff_subset _).2 h⟩⟩

/-- The inverse image of a pair at a smaller index. -/
def restrict (b : SubsetLevel γ) {l : Fin (m + 1)} (h : l ≤ b.level) : SubsetLevel γ :=
  ⟨l, {x | ∃ y ∈ b.subset, (γ.map (homOfLE h)).toFun (some x) = some y}⟩

/-- The restriction of a pair to a smaller index is below the pair. -/
theorem restrict_le (b : SubsetLevel γ) {l : Fin (m + 1)} (h : l ≤ b.level) : b.restrict h ≤ b :=
  ⟨h, fun _ y hxy hy ↦ ⟨y, hy, hxy⟩⟩

/-- A pair below `b` at an index which is at most `l` lies below the restriction of `b` to `l`. -/
theorem le_restrict {a b : SubsetLevel γ} (hab : a ≤ b) {l : Fin (m + 1)} (h : l ≤ b.level)
    (hl : a.level ≤ l) : a ≤ b.restrict h := by
  refine ⟨hl, fun x y hx ⟨z, hz, hy⟩ ↦ hab.2 x z ?_ hz⟩
  have e : γ.map (homOfLE hab.1) = γ.map (homOfLE hl) ≫ γ.map (homOfLE h) :=
    γ.map_comp (homOfLE hl) (homOfLE h)
  rw [e]
  exact (ChosenSubset.comp_toFun_eq_some_iff _ _ _ _).2 ⟨y, hx, hy⟩

/-- The functor to the category of finite pointed sets with a chosen subset. -/
def chosenSubsetFunctor (γ : ComposableArrows FinitePointed.{u} m) :
    SubsetLevel γ ⥤ ChosenSubset.{u} where
  obj := toChosenSubset
  map f := ⟨γ.map (homOfLE (leOfHom f).1), (leOfHom f).2⟩
  map_id a := Subtype.ext (γ.map_id a.level)
  map_comp f g := Subtype.ext (γ.map_comp (homOfLE (leOfHom f).1) (homOfLE (leOfHom g).1))

/-- The map from the restriction of a pair is an inverse image map. -/
theorem isInverseImageMap_restrict (b : SubsetLevel γ) {l : Fin (m + 1)} (h : l ≤ b.level) :
    ChosenSubset.IsInverseImageMap
      ((chosenSubsetFunctor γ).map (homOfLE (b.restrict_le h))) := fun _ ↦ Iff.rfl

end SubsetLevel

end HigherAlgebra.FinitePointed
