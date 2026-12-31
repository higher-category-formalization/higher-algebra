module

public import HigherAlgebra.FinitePointed.Defs
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
public import Mathlib.CategoryTheory.Equivalence

/-!
# The category of two pointed summands

HA 2.2.3.1–2 and the ordinary equivalence of 2.2.3.4, pp. 207–208.
A pointed subset is determined by its ordinary elements. In a partition the
second such set is the complement of the first. Both contain the basepoint,
so an arrow can collapse inputs from either side. The two restrictions supply
the indexing functor for Construction 2.2.3.3 and the inert lifts in 2.2.3.5.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

/-- An object of Sub. The two sets of ordinary inputs are `first` and its complement. -/
structure Partition : Type u where
  /-- The ambient object of Fin∗. -/
  ambient : FinitePointed.{u}
  /-- Ordinary inputs of the first pointed subset. -/
  first : Finset (Fin ambient.arity)

namespace Partition

noncomputable section

variable {X : FinitePointed.{u}}

/-- Membership in a pointed subset presented by its set of ordinary indices. -/
def contains (S : Finset (Fin X.arity)) : Option (ULift.{u} (Fin X.arity)) → Prop
  | none => True
  | some i => i.down ∈ S

/-- Omitting the basepoint from a pointed subset loses no information. -/
theorem existsUnique_indices (T : Set (Option (ULift.{u} (Fin X.arity)))) (h : none ∈ T) :
    ∃! S : Finset (Fin X.arity), ∀ x, contains (X := X) S x ↔ x ∈ T := by
  classical
  refine ⟨Finset.univ.filter (fun i ↦ some (ULift.up i) ∈ T), ?_, ?_⟩
  · rintro (_ | i)
    · exact iff_of_true trivial h
    · simp [contains]
  · intro S hS
    ext i
    simpa only [contains, Finset.mem_filter, Finset.mem_univ, true_and] using hS (some (ULift.up i))

/-- Encoding a triple by its first set is reversible for the printed union and intersection. -/
theorem existsUnique_partition (S T : Set (Option (ULift.{u} (Fin X.arity))))
    (hc : S ∪ T = Set.univ) (hd : S ∩ T = {none}) :
    ∃! L : Finset (Fin X.arity),
      {x | contains (X := X) L x} = S ∧ {x | contains (X := X) Lᶜ x} = T := by
  have h : none ∈ S ∩ T := hd.symm ▸ Set.mem_singleton none
  obtain ⟨L, hL, hu⟩ := existsUnique_indices (X := X) S h.1
  refine ⟨L, ⟨Set.ext hL, ?_⟩, fun M hM ↦ hu M (fun x ↦ Set.ext_iff.mp hM.1 x)⟩
  ext x
  cases x with
  | none => exact iff_of_true trivial h.2
  | some i =>
    change i.down ∈ Lᶜ ↔ some i ∈ T
    have he : i.down ∈ L ↔ some i ∈ S := hL (some i)
    rw [Finset.mem_compl, he]
    constructor
    · intro hn
      have hx : some i ∈ S ∪ T := by rw [hc]; trivial
      exact hx.resolve_left hn
    · intro ht hs
      have hx : some i ∈ S ∩ T := ⟨hs, ht⟩
      rw [hd] at hx
      exact Option.some_ne_none i hx

/-- The object [S] for a subset recorded by its ordinary indices. -/
def summand (X : FinitePointed.{u}) (S : Finset (Fin X.arity)) : FinitePointed.{u} := obj S.card

/-- The pointed enumeration preserves the order inherited from the ambient finite set. -/
def enumeration (X : FinitePointed.{u}) (S : Finset (Fin X.arity)) : summand X S ⟶ X :=
  ⟨Option.map (fun i ↦ ULift.up (S.orderEmbOfFin rfl i.down)), rfl⟩

/-- The chosen enumeration is injective on all pointed elements. -/
theorem enumeration_injective (S : Finset (Fin X.arity)) :
    Function.Injective (enumeration X S).toFun := by
  intro x y h
  cases x <;> cases y
  · rfl
  · contradiction
  · contradiction
  · exact congrArg some (ULift.ext ((S.orderEmbOfFin rfl).injective
      (congrArg ULift.down (Option.some.inj h))))

/-- The enumeration takes its values in the given pointed subset. -/
theorem enumeration_mem (S : Finset (Fin X.arity)) (x) :
    contains (X := X) S ((enumeration X S).toFun x) := by
  cases x with
  | none => trivial
  | some i => exact S.orderEmbOfFin_mem rfl i.down

/-- Return a pointed element to its ordinal index, collapsing points outside the subset. -/
def index (X : FinitePointed.{u}) (S : Finset (Fin X.arity)) : X ⟶ summand X S :=
  ⟨fun x ↦ x.bind fun i ↦
    if h : i.down ∈ S then some ⟨(S.orderIsoOfFin rfl).symm ⟨i.down, h⟩⟩ else none, rfl⟩

private theorem enumeration_index (S : Finset (Fin X.arity)) (x) (hx : contains (X := X) S x) :
    (enumeration X S).toFun ((index X S).toFun x) = x := by
  cases x with
  | none => rfl
  | some i =>
    change i.down ∈ S at hx
    simp only [index, Option.bind_some, dite_eq_left hx]
    apply congrArg some
    apply ULift.ext
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i.down, hx⟩)

/-- The image consists of the basepoint and precisely the given ordinary indices. -/
theorem enumeration_range (S : Finset (Fin X.arity)) :
    Set.range (enumeration X S).toFun = {x | contains (X := X) S x} := by
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact enumeration_mem S y,
    fun hx ↦ ⟨(index X S).toFun x, enumeration_index S x hx⟩⟩

/-- Numbering by the ordinary indices gives the order-preserving bijection in HA 2.2.3.1. -/
theorem enumeration_order (S : Finset (Fin X.arity)) :
    ∃ a : Fin S.card → Fin X.arity, StrictMono a ∧ Set.range a = ↑S ∧
      ∀ i, (enumeration X S).toFun (some (ULift.up i)) = some (ULift.up (a i)) :=
  ⟨S.orderEmbOfFin rfl, (S.orderEmbOfFin rfl).strictMono, S.range_orderEmbOfFin rfl, fun _ ↦ rfl⟩

/-- Every orientation-preserving pointed enumeration onto this subset has the same
arity and the same pointed map, including for the singleton consisting of the basepoint. -/
theorem enumeration_unique (S : Finset (Fin X.arity)) {m : ℕ} (e : obj m ⟶ X)
    (a : Fin m → Fin X.arity) (ha : StrictMono a) (hs : Set.range a = ↑S)
    (he : ∀ i, e.toFun (some (ULift.up i)) = some (ULift.up (a i))) :
    m = S.card ∧ HEq e (enumeration X S) := by
  have hc : m = S.card := by
    have h := Fintype.card_congr (Equiv.ofInjective a ha.injective)
    have e : ↥(Set.range a) = ↥S := congrArg (fun t : Set (Fin X.arity) ↦ ↥t) hs
    exact (Fintype.card_fin m).symm.trans
      (h.trans ((Fintype.card_congr' e).trans (Fintype.card_coe S)))
  subst m
  have h := Finset.orderEmbOfFin_unique (s := S) rfl (f := a)
    (fun i ↦ show a i ∈ (S : Set _) from hs ▸ Set.mem_range_self i) ha
  refine ⟨rfl, heq_of_eq (Pointed.Hom.ext (funext fun x ↦ ?_))⟩
  cases x with
  | none => exact e.map_point
  | some i =>
    exact (he i.down).trans (congrArg (fun v ↦ some (ULift.up v)) (congrFun h i.down))

/-- Ordinary inputs of the minus (`true`) or plus (`false`) summand. -/
def part (A : Partition.{u}) (b : Bool) : Finset (Fin A.ambient.arity) :=
  if b then A.first else A.firstᶜ

/-- Arrows preserve the two pointed subsets, including the shared basepoint. -/
def Preserves (A B : Partition.{u}) (f : A.ambient ⟶ B.ambient) : Prop :=
  ∀ b x, contains (X := A.ambient) (A.part b) x → contains (X := B.ambient) (B.part b) (f.toFun x)

instance : SmallCategory Partition.{u} where
  Hom A B := {f : A.ambient ⟶ B.ambient // Preserves A B f}
  id A := ⟨𝟙 A.ambient, fun _ _ h ↦ h⟩
  comp f g := ⟨f.val ≫ g.val, fun b x h ↦ g.property b _ (f.property b x h)⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- The functor π remembers the ambient pointed map. -/
def projection : Partition.{u} ⥤ FinitePointed.{u} where
  obj A := A.ambient
  map f := f.val

variable {A B D : Partition.{u}}

/-- The common point of the two pointed subsets is exactly the basepoint. -/
theorem intersection (A : Partition.{u}) (x) :
    contains (X := A.ambient) (A.part true) x ∧ contains (X := A.ambient) (A.part false) x ↔
      x = none := by
  cases x <;> simp [part, contains]

/-- The inclusion from the chosen side into the ambient pointed set. -/
def inclusion (A : Partition.{u}) (b : Bool) :=
  enumeration A.ambient (A.part b)

private theorem cancel_inclusion {M : FinitePointed.{u}} (B : Partition.{u}) (b : Bool)
    {f g : M ⟶ summand B.ambient (B.part b)}
    (h : f ≫ inclusion B b = g ≫ inclusion B b) : f = g := by
  apply Pointed.Hom.ext
  exact funext fun x ↦ enumeration_injective _ (congrArg (fun k ↦ k.toFun x) h)

/-- Restrict a morphism to one of the two pointed subsets using its increasing numbering. -/
def restrict (b : Bool) (f : A ⟶ B) :
    summand A.ambient (A.part b) ⟶ summand B.ambient (B.part b) :=
  inclusion A b ≫ f.val ≫ index B.ambient (B.part b)

/-- The restriction has the prescribed underlying pointed map on its summand. -/
theorem restrict_inclusion (b : Bool) (f : A ⟶ B) :
    restrict b f ≫ inclusion B b = inclusion A b ≫ f.val := by
  apply Pointed.Hom.ext
  exact funext fun x ↦ enumeration_index _ _ (f.property b _ (enumeration_mem _ x))

/-- The functor that projects to one pointed summand, with its induced maps. -/
def side (b : Bool) : Partition.{u} ⥤ FinitePointed.{u} where
  obj A := summand A.ambient (A.part b)
  map f := restrict b f
  map_id A := by
    apply cancel_inclusion A b
    rw [restrict_inclusion, Category.id_comp]
    exact Category.comp_id _
  map_comp {A B D} f g := by
    apply cancel_inclusion D b
    rw [restrict_inclusion, Category.assoc, restrict_inclusion, ← Category.assoc, restrict_inclusion,
      Category.assoc]
    rfl

/-- The projection π− to the first pointed subset. -/
def minus : Partition.{u} ⥤ FinitePointed.{u} := side true

/-- The projection π+ to the complementary pointed subset. -/
def plus : Partition.{u} ⥤ FinitePointed.{u} := side false

/-- The indexing functor for the fiber product in HA 2.2.3.3. -/
def comparison : Partition.{u} ⥤ FinitePointed.{u} × FinitePointed.{u} := minus.prod' plus

/-- Select one of the two pointed maps in a pair. -/
def piece (f : comparison.obj A ⟶ comparison.obj B) (b : Bool) :
    summand A.ambient (A.part b) ⟶ summand B.ambient (B.part b) :=
  match b with
  | true => f.1
  | false => f.2

/-- A pair induces a pointed map on the ambient sets by testing the ordinary input. -/
def assemble (f : comparison.obj A ⟶ comparison.obj B) : A.ambient ⟶ B.ambient :=
  ⟨fun x ↦ x.bind fun i ↦
    let b := decide (i.down ∈ A.first)
    (index A.ambient (A.part b) ≫ piece f b ≫ inclusion B b).toFun (some i), rfl⟩

private theorem assemble_on (f : comparison.obj A ⟶ comparison.obj B) (b : Bool) (x)
    (hx : contains (X := A.ambient) (A.part b) x) :
    (assemble f).toFun x = (index A.ambient (A.part b) ≫ piece f b ≫ inclusion B b).toFun x := by
  cases x with
  | none => exact (index A.ambient (A.part b) ≫ piece f b ≫ inclusion B b).map_point.symm
  | some i =>
    have hb : decide (i.down ∈ A.first) = b := by
      cases b <;> simp [part, contains] at hx ⊢ <;> exact hx
    subst b
    rfl

/-- Glue a pair of pointed maps. Each input uses the map on its own side. -/
def glue (f : comparison.obj A ⟶ comparison.obj B) : A ⟶ B :=
  ⟨assemble f, by
    intro b x hx
    rw [assemble_on f b x hx]
    exact enumeration_mem _ _⟩

private theorem index_section (S : Finset (Fin X.arity)) :
    enumeration X S ≫ index X S = 𝟙 _ := by
  apply Pointed.Hom.ext
  exact funext fun x ↦ enumeration_injective S (enumeration_index _ _ (enumeration_mem S x))

private theorem restrict_glue (f : comparison.obj A ⟶ comparison.obj B) (b : Bool) :
    restrict b (glue f) = piece f b := by
  apply cancel_inclusion B b
  rw [restrict_inclusion]
  have h : inclusion A b ≫ (glue f).val =
      inclusion A b ≫ index A.ambient (A.part b) ≫ piece f b ≫ inclusion B b := by
    apply Pointed.Hom.ext
    exact funext fun x ↦ assemble_on f b _ (enumeration_mem _ x)
  rw [h, ← Category.assoc, inclusion, index_section, Category.id_comp]

/-- Restriction recovers the two given maps, even if some ordinary inputs are collapsed. -/
theorem comparison_glue (f : comparison.obj A ⟶ comparison.obj B) :
    comparison.map (glue f) = f :=
  CategoryTheory.Prod.hom_ext (restrict_glue f true) (restrict_glue f false)

/-- The two pointed subsets cover the ambient object. -/
theorem exists_side (A : Partition.{u}) (x : Option (ULift.{u} (Fin A.ambient.arity))) :
    ∃ b : Bool, contains (X := A.ambient) (A.part b) x := by
  cases x with
  | none => exact ⟨true, trivial⟩
  | some i =>
    by_cases h : i.down ∈ A.first
    · exact ⟨true, h⟩
    · exact ⟨false, Finset.mem_compl.mpr h⟩

/-- The two inclusions are jointly surjective, and restrictions determine the ambient map. -/
theorem hom_ext {f g : A ⟶ B} (h : restrict true f = restrict true g)
    (k : restrict false f = restrict false g) : f = g := by
  apply Subtype.ext
  apply Pointed.Hom.ext
  funext x
  obtain ⟨b, hb⟩ := exists_side A x
  have eq : restrict b f = restrict b g := by cases b <;> assumption
  have e : inclusion A b ≫ f.val = inclusion A b ≫ g.val := by
    rw [← restrict_inclusion, eq, restrict_inclusion]
  have hx := enumeration_index _ _ hb
  exact (congrArg f.val.toFun hx.symm).trans
    ((congrArg (fun t ↦ t.toFun ((index A.ambient (A.part b)).toFun x)) e).trans
      (congrArg g.val.toFun hx))

/-- The pair of projections is surjective on objects, using a cut after the first block. -/
theorem comparison_surjective : Function.Surjective comparison.{u}.obj := by
  rintro ⟨⟨m⟩, ⟨n⟩⟩
  let S := Finset.univ.map (Fin.castAddEmb (n := m) n)
  have h : S.card = m := by rw [Finset.card_map, Finset.card_fin]
  have k : Sᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, h, Nat.add_sub_cancel_left]
  refine ⟨⟨obj (m + n), S⟩, ?_⟩
  change (obj S.card, obj Sᶜ.card) = (obj m, obj n)
  rw [h, k]

/-- The equivalence Sub → Fin∗ × Fin∗ of HA Remark 2.2.3.4. -/
theorem comparison_isEquivalence : comparison.{u}.IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h ↦ hom_ext (congrArg (fun f ↦ f.1) h) (congrArg (fun f ↦ f.2) h)⟩
  full := ⟨fun f ↦ ⟨glue f, comparison_glue f⟩⟩
  essSurj := comparison.essSurj_of_surj comparison_surjective

end

end Partition

end HigherAlgebra.FinitePointed
