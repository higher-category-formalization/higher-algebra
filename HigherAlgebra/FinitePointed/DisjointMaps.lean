module

public import HigherAlgebra.Operad.MultimorphismSpace

/-!
# Families of maps to the pointed set with one ordinary element

A map from a finite pointed set `M` to `⟨n⟩` is the same as a family of `n` maps from `M` to `⟨1⟩`
such that no element has an ordinary value under two of them. The members of the family are the
composites with the morphisms `ρ ⟨n⟩ i`. We prove this and define the operations on maps to `⟨1⟩`
that belong to the map `⟨2⟩ ⟶ ⟨1⟩` and to the map `⟨0⟩ ⟶ ⟨1⟩`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

/-- Two maps with the same source are disjoint if every element is sent to the basepoint by one of
them. -/
def AreDisjoint {M N N' : FinitePointed.{u}} (f : M ⟶ N) (g : M ⟶ N') : Prop :=
  ∀ x, f.toFun x = none ∨ g.toFun x = none

/-- The map to `⟨1⟩` that sends every element to the basepoint. -/
def collapse (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 :=
  ⟨fun _ ↦ none, rfl⟩

/-- The map to `⟨1⟩` that sends an element to the ordinary element if `f` or `g` does. -/
def join {N : FinitePointed.{u}} (f g : N ⟶ FinitePointed.obj 1) : N ⟶ FinitePointed.obj 1 :=
  ⟨fun x ↦ (f.toFun x).or (g.toFun x), by rw [f.map_point, g.map_point]; rfl⟩

variable {M N N' : FinitePointed.{u}}

/-- Two maps of finite pointed sets are equal if they have the same values. -/
theorem hom_ext {f g : M ⟶ N} (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  Pointed.Hom.ext (funext h)

/-- Two maps to `N` are equal if their composites with the morphisms `ρ N i` are. -/
theorem hom_ext_ρ {f g : M ⟶ N} (h : ∀ i, f ≫ ρ N i = g ≫ ρ N i) : f = g :=
  hom_ext fun x ↦ Option.ext fun i ↦ by
    rw [← comp_ρ_toFun_eq_some_iff f i ⟨0⟩, ← comp_ρ_toFun_eq_some_iff g i ⟨0⟩, h i]

/-! ### Disjoint maps -/

namespace AreDisjoint

variable {f : M ⟶ N} {g : M ⟶ N'}

/-- Disjointness is symmetric. -/
theorem symm (h : AreDisjoint f g) : AreDisjoint g f :=
  fun x ↦ (h x).symm

/-- Disjoint maps stay disjoint after composition with a map to the source. -/
theorem precomp (h : AreDisjoint f g) {L : FinitePointed.{u}} (k : L ⟶ M) :
    AreDisjoint (k ≫ f) (k ≫ g) :=
  fun x ↦ h (k.toFun x)

/-- Disjoint maps stay disjoint after composition with maps from the targets. -/
theorem postcomp (h : AreDisjoint f g) {K K' : FinitePointed.{u}} (k : N ⟶ K) (k' : N' ⟶ K') :
    AreDisjoint (f ≫ k) (g ≫ k') :=
  fun x ↦ (h x).imp (fun h ↦ (congrArg k.toFun h).trans k.map_point)
    fun h ↦ (congrArg k'.toFun h).trans k'.map_point

/-- The join of two maps that are disjoint from `h` is disjoint from `h`. -/
theorem join_left {f g : M ⟶ FinitePointed.obj 1} {h : M ⟶ N} (hf : AreDisjoint f h)
    (hg : AreDisjoint g h) : AreDisjoint (join f g) h :=
  fun x ↦ (hf x).elim (fun h₁ ↦ (hg x).imp_left fun h₂ ↦ by
    change (f.toFun x).or (g.toFun x) = none
    rw [h₁, h₂]
    rfl) Or.inr

/-- A map that is disjoint from the join of `f` and `g` is disjoint from `f`. -/
theorem of_join_left {f g : M ⟶ FinitePointed.obj 1} {h : M ⟶ N}
    (H : AreDisjoint (join f g) h) : AreDisjoint f h :=
  fun x ↦ (H x).imp_left fun h ↦ (Option.or_eq_none_iff.1 h).1

end AreDisjoint

/-- The map to the basepoint is disjoint from every map. -/
theorem areDisjoint_collapse (g : N ⟶ N') : AreDisjoint (collapse N) g :=
  fun _ ↦ Or.inl rfl

/-- The morphisms `ρ N i` for different `i` are disjoint. -/
theorem areDisjoint_ρ {i j : ULift.{u} (Fin N.arity)} (h : i ≠ j) :
    AreDisjoint (ρ N i) (ρ N j) := fun x ↦ by
  rw [ρ_toFun, ρ_toFun]
  by_cases hx : x = some i
  · exact Or.inr (ite_eq_right fun hx' ↦ h (Option.some.inj (hx.symm.trans hx')))
  · exact Or.inl (ite_eq_right hx)

/-- A family of maps to `⟨1⟩` that are disjoint in pairs is given by a map to `⟨n⟩`. -/
theorem exists_forall_comp_ρ_eq {n : ℕ} (f : ULift.{u} (Fin n) → (M ⟶ FinitePointed.obj 1))
    (h : ∀ i j, i ≠ j → AreDisjoint (f i) (f j)) :
    ∃ t : M ⟶ FinitePointed.obj n, ∀ i, t ≫ ρ (FinitePointed.obj n) i = f i := by
  classical
  refine ⟨⟨fun x ↦ if h : ∃ i, (f i).toFun x ≠ none then some h.choose else none,
    dite_eq_right fun ⟨i, hi⟩ ↦ hi (f i).map_point⟩, fun i ↦ hom_ext fun x ↦ Option.ext fun j ↦ ?_⟩
  rw [comp_ρ_toFun_eq_some_iff]
  have hj : (f i).toFun x = some j ↔ (f i).toFun x ≠ none := by
    rw [Option.ne_none_iff_exists']
    refine ⟨fun h ↦ ⟨j, h⟩, fun ⟨k, hk⟩ ↦ hk.trans (congrArg some ?_)⟩
    exact ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [hj]
  change (if h : ∃ i, (f i).toFun x ≠ none then some h.choose else none) = some i ↔ _
  split_ifs with hx
  · refine ⟨fun e ↦ Option.some.inj e ▸ hx.choose_spec, fun hi ↦ congrArg some ?_⟩
    by_contra hne
    exact (h _ _ hne x).elim hx.choose_spec hi
  · exact ⟨(nomatch ·), fun hi ↦ (hx ⟨i, hi⟩).elim⟩

/-! ### Joins -/

/-- The composite of a map to `⟨2⟩` with the map to `⟨1⟩` that sends only the basepoint to the
basepoint is the join of the two components. -/
theorem comp_allToOne_eq_join (t : N ⟶ FinitePointed.obj 2) :
    t ≫ allToOne _ = join (t ≫ ρ _ ⟨(0 : Fin 2)⟩) (t ≫ ρ _ ⟨(1 : Fin 2)⟩) := by
  refine hom_ext fun x ↦ ?_
  change Option.map _ (t.toFun x) = ((ρ _ _).toFun (t.toFun x)).or ((ρ _ _).toFun (t.toFun x))
  rcases t.toFun x with _ | i
  · rfl
  · obtain ⟨i⟩ := i
    change Fin 2 at i
    fin_cases i <;> rfl

/-- The join of disjoint maps does not depend on the order. -/
theorem join_comm {f g : N ⟶ FinitePointed.obj 1} (h : AreDisjoint f g) : join f g = join g f :=
  hom_ext fun x ↦ by
    change (f.toFun x).or (g.toFun x) = (g.toFun x).or (f.toFun x)
    rcases h x with h | h <;> rw [h] <;> simp

/-- The join is associative. -/
theorem join_assoc (f g h : N ⟶ FinitePointed.obj 1) :
    join (join f g) h = join f (join g h) :=
  hom_ext fun _ ↦ Option.or_assoc

/-- The map to the basepoint is a left unit for the join. -/
theorem collapse_join (f : N ⟶ FinitePointed.obj 1) : join (collapse N) f = f :=
  hom_ext fun _ ↦ Option.none_or

/-- The map to the basepoint is a right unit for the join. -/
theorem join_collapse (f : N ⟶ FinitePointed.obj 1) : join f (collapse N) = f :=
  hom_ext fun _ ↦ Option.or_none

end HigherAlgebra.FinitePointed
