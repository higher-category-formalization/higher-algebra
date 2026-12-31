module

public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Chapter7.PosetConeCofinality
public import HigherToposTheory.Chapter7.SheafLimitEquivalence
import HigherAlgebra.Limits.NerveSquares
import HigherAlgebra.Limits.PosetKanExtensions
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.KSheavesToSheaves
import HigherToposTheory.Chapter7.PosetColimitTransitivity
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Limits and colimits in covariant diagrams on partially ordered sets

Let `X` be a diagram on the nerve of a partially ordered set `P`, let `a` be an element of `P` and
let `R` be a subset of `P`. If all elements of `R` lie above `a`, then `X` gives a cone with cone
point `X(a)` on the restriction of `X` to `R`. The condition `IsLimitOver R a X` says that this is a
limit cone. Dually, if all elements of `R` lie below `a`, then `IsColimitOver R a X` says that
`X(a)` is the colimit of the restriction of `X` to `R`. In both cases there is exactly one cone in
`P` of this form (`existsUnique_leftCone`, `existsUnique_rightCone`).

The library HigherToposTheory treats diagrams on the opposite of a partially ordered set. A diagram
on `P` is a diagram on the opposite of the order dual of `P` (`orderDualNerveIso`), and we translate
the results on changes of the index set and on squares. The condition for `X` is the dual of the
condition for the opposite diagram on the order dual (`oppositeDiagram`). A pushout square is a
colimit over the elements below one of two given elements (`isPushoutSquare_iff_isColimitOver`), and
a pointwise left Kan extension from a full subset is a colimit at every element
(`isPointwiseLeftKan_iff_isColimitOver`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

variable {P P' : Type u} [PartialOrder P] [PartialOrder P'] {C : SSet.{u}}

/-! ### Cones in a partially ordered set -/

/-- The inclusion of a subset in the nerve of a partially ordered set. -/
abbrev subsetInclusion (R : P → Prop) : nerve {x : P // R x} ⟶ nerve P :=
  nerveMap (Subtype.mono_coe R).functor

/-- The value `X(a)` is the limit of the values of `X` at the elements of `R`. -/
@[expose] def IsLimitOver (R : P → Prop) (a : P) (X : nerve P ⟶ C) : Prop :=
  ∃ c : simplicialJoin (Δ[0] : SSet.{u}) (nerve {x : P // R x}) ⟶ nerve P,
    simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex a) ∧
      simplicialJoinInr _ _ ≫ c = subsetInclusion R ∧ IsLimitDiagram (c ≫ X)

/-- The value `X(a)` is the colimit of the values of `X` at the elements of `R`. -/
@[expose] def IsColimitOver (R : P → Prop) (a : P) (X : nerve P ⟶ C) : Prop :=
  ∃ c : simplicialJoin (nerve {x : P // R x}) (Δ[0] : SSet.{u}) ⟶ nerve P,
    simplicialJoinInl _ _ ≫ c = subsetInclusion R ∧
      simplicialJoinInr _ _ ≫ c = SSet.const (nerveVertex a) ∧ IsColimitDiagram (c ≫ X)

/-- The condition `IsLimitOver` depends only on the elements of `R`. -/
theorem isLimitOver_congr {R R' : P → Prop} (h : ∀ x, R x ↔ R' x) (a : P) (X : nerve P ⟶ C) :
    IsLimitOver R a X ↔ IsLimitOver R' a X :=
  iff_of_eq (congrArg (IsLimitOver · a X) (funext fun x ↦ propext (h x)))

/-- The condition `IsColimitOver` depends only on the elements of `R`. -/
theorem isColimitOver_congr {R R' : P → Prop} (h : ∀ x, R x ↔ R' x) (a : P) (X : nerve P ⟶ C) :
    IsColimitOver R a X ↔ IsColimitOver R' a X :=
  iff_of_eq (congrArg (IsColimitOver · a X) (funext fun x ↦ propext (h x)))

/-- The nerve of the opposite of the order dual of `P` is the nerve of `P`. -/
@[expose] def orderDualNerveIso (P : Type u) [PartialOrder P] : nerve (Pᵒᵈ)ᵒᵖ ≅ nerve P where
  hom := nerveMap { obj x := OrderDual.ofDual x.unop, map f := homOfLE (leOfHom f.unop) }
  inv := nerveMap { obj x := op (OrderDual.toDual x), map f := (homOfLE (leOfHom f)).op }
  hom_inv_id := rfl
  inv_hom_id := rfl

private theorem const_comp_orderDualNerveIso (a : P) :
    (SSet.const (posetOpVertex (OrderDual.toDual a)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      (orderDualNerveIso P).hom = SSet.const (nerveVertex a) := by
  rw [SSet.const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- A subset `R` of `P` whose elements all lie above `a`, as a part of the order dual. -/
private def belowDualIso {R : P → Prop} {a : P} (hR : ∀ x, R x → a ≤ x) :
    nerve (posetSubBelow (fun x : Pᵒᵈ ↦ R x.ofDual) (OrderDual.toDual a))ᵒᵖ ≅
      nerve {x : P // R x} where
  hom := nerveMap { obj x := ⟨OrderDual.ofDual x.unop.1, x.unop.2.2⟩
                    map f := homOfLE (leOfHom f.unop) }
  inv := nerveMap { obj x := op ⟨OrderDual.toDual x.1, hR _ x.2, x.2⟩
                    map f := (homOfLE (leOfHom f)).op }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A subset `R` of `P` whose elements all lie below `a`, as a part of the order dual. -/
private def aboveDualIso {R : P → Prop} {a : P} (hR : ∀ x, R x → x ≤ a) :
    nerve (posetSubAbove (fun x : Pᵒᵈ ↦ R x.ofDual) (OrderDual.toDual a))ᵒᵖ ≅
      nerve {x : P // R x} where
  hom := nerveMap { obj x := ⟨OrderDual.ofDual x.unop.1, x.unop.2.2⟩
                    map f := homOfLE (leOfHom f.unop) }
  inv := nerveMap { obj x := op ⟨OrderDual.toDual x.1, hR _ x.2, x.2⟩
                    map f := (homOfLE (leOfHom f)).op }
  hom_inv_id := rfl
  inv_hom_id := rfl

private noncomputable abbrev joinMap {K L K' L' : SSet.{u}} (f : K ⟶ K') (g : L ⟶ L') :
    simplicialJoin K L ⟶ simplicialJoin K' L' :=
  simplicialJoinBifunctor.map (f ×ₘ g)

@[reassoc]
private theorem inl_joinMap {K L K' L' : SSet.{u}} (f : K ⟶ K') (g : L ⟶ L') :
    simplicialJoinInl K L ≫ joinMap f g = f ≫ simplicialJoinInl K' L' :=
  simplicialJoinInl_naturality f g

@[reassoc]
private theorem inr_joinMap {K L K' L' : SSet.{u}} (f : K ⟶ K') (g : L ⟶ L') :
    simplicialJoinInr K L ≫ joinMap f g = g ≫ simplicialJoinInr K' L' :=
  simplicialJoinInr_naturality f g

private instance {K L K' L' : SSet.{u}} (f : K ⟶ K') (g : L ⟶ L') [IsIso f] [IsIso g] :
    IsIso (joinMap f g) :=
  (simplicialJoinBifunctor.mapIso ((asIso f).prod (asIso g))).isIso_hom

private theorem existsUnique_of_isIso {K L M : SSet.{u}} (e : K ⟶ L) [IsIso e]
    {p : (L ⟶ M) → Prop} (c : K ⟶ M) (h : ∀ d, p d ↔ e ≫ d = c) : ∃! d, p d :=
  ⟨inv e ≫ c, (h _).2 (IsIso.hom_inv_id_assoc e c), fun d hd ↦ by
    rw [← (h d).1 hd, IsIso.inv_hom_id_assoc]⟩

private theorem leftCone_iff {R : P → Prop} {a : P} (hR : ∀ x, R x → a ≤ x)
    (c : simplicialJoin (Δ[0] : SSet.{u}) (nerve {x : P // R x}) ⟶ nerve P) :
    (simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex a) ∧
      simplicialJoinInr _ _ ≫ c = subsetInclusion R) ↔
      joinMap (𝟙 (Δ[0] : SSet.{u})) (belowDualIso hR).hom ≫ c =
        posetCone (fun x : Pᵒᵈ ↦ R x.ofDual) (OrderDual.toDual a) ≫
          (orderDualNerveIso P).hom := by
  constructor
  · rintro ⟨h₁, h₂⟩
    apply nerve_poset_join_hom_ext
    · rw [inl_joinMap_assoc, Category.id_comp, h₁, posetCone_inl_assoc,
        const_comp_orderDualNerveIso]
    · rw [inr_joinMap_assoc, h₂, posetCone_inr_assoc]
      rfl
  · intro h
    constructor
    · rw [← Category.id_comp (simplicialJoinInl _ _), ← inl_joinMap _ (belowDualIso hR).hom,
        Category.assoc, h, posetCone_inl_assoc, const_comp_orderDualNerveIso]
    · rw [← cancel_epi (belowDualIso hR).hom, ← inr_joinMap_assoc (𝟙 _), h, posetCone_inr_assoc]
      rfl

private theorem rightCone_iff {R : P → Prop} {a : P} (hR : ∀ x, R x → x ≤ a)
    (c : simplicialJoin (nerve {x : P // R x}) (Δ[0] : SSet.{u}) ⟶ nerve P) :
    (simplicialJoinInl _ _ ≫ c = subsetInclusion R ∧
      simplicialJoinInr _ _ ≫ c = SSet.const (nerveVertex a)) ↔
      joinMap (aboveDualIso hR).hom (𝟙 (Δ[0] : SSet.{u})) ≫ c =
        posetCocone (fun x : Pᵒᵈ ↦ R x.ofDual) (OrderDual.toDual a) ≫
          (orderDualNerveIso P).hom := by
  constructor
  · rintro ⟨h₁, h₂⟩
    apply nerve_poset_join_hom_ext
    · rw [inl_joinMap_assoc, h₁, posetCocone_inl_assoc]
      rfl
    · rw [inr_joinMap_assoc, Category.id_comp, h₂, posetCocone_inr_assoc,
        const_comp_orderDualNerveIso]
  · intro h
    constructor
    · rw [← cancel_epi (aboveDualIso hR).hom, ← inl_joinMap_assoc _ (𝟙 _), h,
        posetCocone_inl_assoc]
      rfl
    · rw [← Category.id_comp (simplicialJoinInr _ _), ← inr_joinMap (aboveDualIso hR).hom,
        Category.assoc, h, posetCocone_inr_assoc, const_comp_orderDualNerveIso]

/-- If all elements of `R` lie above `a`, then there is exactly one cone in `P` with cone point `a`
on the inclusion of `R`. -/
theorem existsUnique_leftCone {R : P → Prop} {a : P} (hR : ∀ x, R x → a ≤ x) :
    ∃! c : simplicialJoin (Δ[0] : SSet.{u}) (nerve {x : P // R x}) ⟶ nerve P,
      simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex a) ∧
        simplicialJoinInr _ _ ≫ c = subsetInclusion R :=
  existsUnique_of_isIso _ _ (leftCone_iff hR)

/-- If all elements of `R` lie below `a`, then there is exactly one cone in `P` with cone point `a`
under the inclusion of `R`. -/
theorem existsUnique_rightCone {R : P → Prop} {a : P} (hR : ∀ x, R x → x ≤ a) :
    ∃! c : simplicialJoin (nerve {x : P // R x}) (Δ[0] : SSet.{u}) ⟶ nerve P,
      simplicialJoinInl _ _ ≫ c = subsetInclusion R ∧
        simplicialJoinInr _ _ ≫ c = SSet.const (nerveVertex a) :=
  existsUnique_of_isIso _ _ (rightCone_iff hR)

/-- The condition `IsLimitOver` can be tested on the unique cone. -/
theorem isLimitOver_iff_of_cone {R : P → Prop} {a : P} (hR : ∀ x, R x → a ≤ x)
    {c : simplicialJoin (Δ[0] : SSet.{u}) (nerve {x : P // R x}) ⟶ nerve P}
    (hl : simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex a))
    (hr : simplicialJoinInr _ _ ≫ c = subsetInclusion R) (X : nerve P ⟶ C) :
    IsLimitOver R a X ↔ IsLimitDiagram (c ≫ X) := by
  refine ⟨fun ⟨d, h₁, h₂, h⟩ ↦ ?_, fun h ↦ ⟨c, hl, hr, h⟩⟩
  rwa [(existsUnique_leftCone hR).unique ⟨h₁, h₂⟩ ⟨hl, hr⟩] at h

/-- The condition `IsColimitOver` can be tested on the unique cone. -/
theorem isColimitOver_iff_of_cone {R : P → Prop} {a : P} (hR : ∀ x, R x → x ≤ a)
    {c : simplicialJoin (nerve {x : P // R x}) (Δ[0] : SSet.{u}) ⟶ nerve P}
    (hl : simplicialJoinInl _ _ ≫ c = subsetInclusion R)
    (hr : simplicialJoinInr _ _ ≫ c = SSet.const (nerveVertex a)) (X : nerve P ⟶ C) :
    IsColimitOver R a X ↔ IsColimitDiagram (c ≫ X) := by
  refine ⟨fun ⟨d, h₁, h₂, h⟩ ↦ ?_, fun h ↦ ⟨c, hl, hr, h⟩⟩
  rwa [(existsUnique_rightCone hR).unique ⟨h₁, h₂⟩ ⟨hl, hr⟩] at h

variable [C.Quasicategory]

/-- The condition `IsLimitOver` for `P` is the corresponding condition for the diagram on the
opposite of the order dual of `P`. -/
theorem isLimitOver_iff_posetCone {R : P → Prop} {a : P} (hR : ∀ x, R x → a ≤ x)
    (X : nerve P ⟶ C) : IsLimitOver R a X ↔
      IsLimitDiagram (posetCone (fun x : Pᵒᵈ ↦ R x.ofDual) (OrderDual.toDual a) ≫
        (orderDualNerveIso P).hom ≫ X) := by
  obtain ⟨c, hc, -⟩ := existsUnique_leftCone hR
  rw [isLimitOver_iff_of_cone hR hc.1 hc.2, ← Category.assoc, ← (leftCone_iff hR c).1 hc,
    Category.assoc]
  exact isLimitDiagram_restrict_iff_of_op_cofinal
    (g := (belowDualIso hR).hom) (isCofinal_of_isIso _) (c ≫ X)

/-- The condition `IsColimitOver` for `P` is the corresponding condition for the diagram on the
opposite of the order dual of `P`. -/
theorem isColimitOver_iff_posetCocone {R : P → Prop} {a : P} (hR : ∀ x, R x → x ≤ a)
    (X : nerve P ⟶ C) : IsColimitOver R a X ↔
      IsColimitDiagram (posetCocone (fun x : Pᵒᵈ ↦ R x.ofDual) (OrderDual.toDual a) ≫
        (orderDualNerveIso P).hom ≫ X) := by
  obtain ⟨c, hc, -⟩ := existsUnique_rightCone hR
  rw [isColimitOver_iff_of_cone hR hc.1 hc.2, ← Category.assoc, ← (rightCone_iff hR c).1 hc,
    Category.assoc]
  exact isColimitDiagram_restrict_iff (isCofinal_of_isIso (aboveDualIso hR).hom) (c ≫ X)

/-! ### Changes of the index set -/

/-- If `a` lies in `R`, then `X(a)` is the limit of `X` over `R`. -/
theorem isLimitOver_of_mem {R : P → Prop} {a : P} (hR : ∀ x, R x → a ≤ x) (ha : R a)
    (X : nerve P ⟶ C) : IsLimitOver R a X :=
  (isLimitOver_iff_posetCone hR X).2
    (isLimitDiagram_posetCone_of_prop _ (Q := fun x : Pᵒᵈ ↦ R x.ofDual) ha)

/-- If `a` lies in `R`, then `X(a)` is the colimit of `X` over `R`. -/
theorem isColimitOver_of_mem {R : P → Prop} {a : P} (hR : ∀ x, R x → x ≤ a) (ha : R a)
    (X : nerve P ⟶ C) : IsColimitOver R a X :=
  (isColimitOver_iff_posetCocone hR X).2
    (isColimitDiagram_posetCocone_of_prop _ (Q := fun x : Pᵒᵈ ↦ R x.ofDual) ha)

/-- **Change of the index set of a limit along a monotone map.** Suppose that `f` maps `R` to `R'`
and that for every `b` in `R'` the elements `x` of `R` with `f x ≤ b` form a nonempty set which is
directed upwards or downwards. Then the limits of `X ∘ f` over `R` and of `X` over `R'` agree. -/
theorem isLimitOver_comp_iff (f : P →o P') {R : P → Prop} {R' : P' → Prop} {a : P}
    (hR : ∀ x, R x → a ≤ x) (hR' : ∀ b, R' b → f a ≤ b) (hf : ∀ x, R x → R' (f x))
    (h : ∀ b, R' b → {x | R x ∧ f x ≤ b}.Nonempty ∧ (DirectedOn (· ≤ ·) {x | R x ∧ f x ≤ b} ∨
      DirectedOn (· ≥ ·) {x | R x ∧ f x ≤ b})) (X : nerve P' ⟶ C) :
    IsLimitOver R a (nerveMap f.monotone.functor ≫ X) ↔ IsLimitOver R' (f a) X := by
  rw [isLimitOver_iff_posetCone hR, isLimitOver_iff_posetCone hR']
  refine isLimitDiagram_posetCone_comp_iff f.dual ((orderDualNerveIso P').hom ≫ X)
    (fun x _ ↦ hf x.ofDual) fun b _ hb ↦ ?_
  obtain ⟨⟨x, hx, hxb⟩, hd⟩ := h b.ofDual hb
  refine ⟨⟨OrderDual.toDual x, hR x hx, hx, hxb⟩, hd.symm.imp (fun hd y hy z hz ↦ ?_)
    fun hd y hy z hz ↦ ?_⟩ <;>
  · obtain ⟨w, hw, h₁, h₂⟩ := hd y.ofDual hy.2 z.ofDual hz.2
    exact ⟨OrderDual.toDual w, ⟨hR w hw.1, hw⟩, h₁, h₂⟩

/-- **Change of the index set of a colimit along a monotone map.** Suppose that `f` maps `R` to `R'`
and that for every `b` in `R'` the elements `x` of `R` with `b ≤ f x` form a nonempty set which is
directed upwards or downwards. Then the colimits of `X ∘ f` over `R` and of `X` over `R'` agree. -/
theorem isColimitOver_comp_iff (f : P →o P') {R : P → Prop} {R' : P' → Prop} {a : P}
    (hR : ∀ x, R x → x ≤ a) (hR' : ∀ b, R' b → b ≤ f a) (hf : ∀ x, R x → R' (f x))
    (h : ∀ b, R' b → {x | R x ∧ b ≤ f x}.Nonempty ∧ (DirectedOn (· ≤ ·) {x | R x ∧ b ≤ f x} ∨
      DirectedOn (· ≥ ·) {x | R x ∧ b ≤ f x})) (X : nerve P' ⟶ C) :
    IsColimitOver R a (nerveMap f.monotone.functor ≫ X) ↔ IsColimitOver R' (f a) X := by
  rw [isColimitOver_iff_posetCocone hR, isColimitOver_iff_posetCocone hR']
  refine isColimitDiagram_posetCocone_comp_iff f.dual ((orderDualNerveIso P').hom ≫ X)
    (fun x _ ↦ hf x.ofDual) fun b _ hb ↦ ?_
  obtain ⟨⟨x, hx, hxb⟩, hd⟩ := h b.ofDual hb
  refine ⟨⟨OrderDual.toDual x, hR x hx, hx, hxb⟩, hd.symm.imp (fun hd y hy z hz ↦ ?_)
    fun hd y hy z hz ↦ ?_⟩ <;>
  · obtain ⟨w, hw, h₁, h₂⟩ := hd y.ofDual hy.2 z.ofDual hz.2
    exact ⟨OrderDual.toDual w, ⟨hR w hw.1, hw⟩, h₁, h₂⟩

/-- An isomorphism of partially ordered sets preserves colimits. -/
theorem isColimitOver_comp_orderIso_iff (e : P ≃o P') {R : P → Prop} {a : P}
    (hR : ∀ x, R x → x ≤ a) (X : nerve P' ⟶ C) :
    IsColimitOver R a (nerveMap e.monotone.functor ≫ X) ↔
      IsColimitOver (fun b ↦ R (e.symm b)) (e a) X :=
  isColimitOver_comp_iff ⟨e, e.monotone⟩ hR (fun b hb ↦ (e.symm_apply_le).1 (hR _ hb))
    (fun x hx ↦ by simpa using hx) (fun b hb ↦ ⟨⟨e.symm b, hb, (e.apply_symm_apply b).ge⟩,
      .inr fun x hx y hy ↦ ⟨e.symm b, ⟨hb, (e.apply_symm_apply b).ge⟩,
        e.symm_apply_le.2 hx.2, e.symm_apply_le.2 hy.2⟩⟩) X

/-- **Transitivity of limits.** Let `R₀` be a subset of `R`. If for every `b` in `R` the value
`X(b)` is the limit of `X` over the elements of `R₀` above `b`, then the limits of `X` over `R` and
over `R₀` agree. -/
theorem isLimitOver_iff_of_forall {R₀ R : P → Prop} {a : P} (hR : ∀ x, R x → a ≤ x)
    (h₀ : ∀ x, R₀ x → R x) (X : nerve P ⟶ C)
    (h : ∀ b, R b → IsLimitOver (fun x ↦ b ≤ x ∧ R₀ x) b X) :
    IsLimitOver R a X ↔ IsLimitOver R₀ a X := by
  rw [isLimitOver_iff_posetCone hR, isLimitOver_iff_posetCone fun x hx ↦ hR x (h₀ x hx)]
  refine isLimitDiagram_posetCone_iff_of_middle _ (fun x _ ↦ h₀ x.ofDual) fun b _ hb ↦ ?_
  refine (isLimitDiagram_posetCone_congr (fun x hx ↦ ?_) _).1
    ((isLimitOver_iff_posetCone (fun _ hx ↦ hx.1) X).1 (h b.ofDual hb))
  exact and_iff_right hx

/-- **Transitivity of colimits.** Let `R₀` be a subset of `R`. If for every `b` in `R` the value
`X(b)` is the colimit of `X` over the elements of `R₀` below `b`, then the colimits of `X` over `R`
and over `R₀` agree. -/
theorem isColimitOver_iff_of_forall {R₀ R : P → Prop} {a : P} (hR : ∀ x, R x → x ≤ a)
    (h₀ : ∀ x, R₀ x → R x) (X : nerve P ⟶ C)
    (h : ∀ b, R b → IsColimitOver (fun x ↦ x ≤ b ∧ R₀ x) b X) :
    IsColimitOver R a X ↔ IsColimitOver R₀ a X := by
  rw [isColimitOver_iff_posetCocone hR, isColimitOver_iff_posetCocone fun x hx ↦ hR x (h₀ x hx)]
  refine isColimitDiagram_posetCocone_iff_of_middle _ (fun x _ ↦ h₀ x.ofDual) fun b _ hb ↦ ?_
  refine (isColimitDiagram_posetCocone_congr (fun x hx ↦ ?_) _).1
    ((isColimitOver_iff_posetCocone (fun _ hx ↦ hx.1) X).1 (h b.ofDual hb))
  exact and_iff_right hx

/-! ### Duality -/

/-- The nerve of the order dual of `P` is the opposite of the nerve of `P`. -/
@[expose] def orderDualNerveOpIso (P : Type u) [PartialOrder P] : nerve Pᵒᵈ ≅ (nerve P).op :=
  (nerveOpOpIso Pᵒᵈ).symm ≪≫ SSet.opFunctor.mapIso (orderDualNerveIso P)

/-- On vertices the isomorphism `orderDualNerveOpIso` is the identity of `P`. -/
theorem orderDualNerveOpIso_hom_app (a : P) :
    (orderDualNerveOpIso P).hom.app (op ⦋0⦌) (nerveVertex (OrderDual.toDual a)) =
      SSet.opObjEquiv.symm (nerveVertex a) := by
  have h : (nerveOpOpIso Pᵒᵈ).hom.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (nerveVertex (op (OrderDual.toDual a)))) =
        nerveVertex (OrderDual.toDual a) :=
    ComposableArrows.ext₀ (nerveOpIso_hom_app_obj Pᵒᵈ (nerveVertex (op (OrderDual.toDual a))) 0)
  rw [← h]
  refine (congrArg ((SSet.opFunctor.map (orderDualNerveIso P).hom).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (((nerveOpOpIso Pᵒᵈ).app (op ⦋0⦌)).hom_inv_id) _)).trans ?_
  exact congrArg SSet.opObjEquiv.symm (show (orderDualNerveIso P).hom.app (op ⦋0⦌)
    (nerveVertex (op (OrderDual.toDual a))) = nerveVertex a from ComposableArrows.ext₀ rfl)

/-- The opposite of a diagram on `P`, as a diagram on the order dual of `P`. -/
@[expose] def oppositeDiagram (X : nerve P ⟶ C) : nerve Pᵒᵈ ⟶ C.op :=
  (orderDualNerveOpIso P).hom ≫ SSet.opFunctor.map X

/-- **Duality.** The value `X(a)` is the limit of `X` over `R` exactly when it is the colimit over
`R` of the opposite diagram. -/
theorem isLimitOver_iff_isColimitOver_oppositeDiagram {R : P → Prop} {a : P}
    (hR : ∀ x, R x → a ≤ x) (X : nerve P ⟶ C) : IsLimitOver R a X ↔
      IsColimitOver (fun x : Pᵒᵈ ↦ R x.ofDual) (OrderDual.toDual a) (oppositeDiagram X) := by
  have hR' : (fun x : Pᵒᵈ ↦ R x.ofDual) = fun x ↦ x ≤ OrderDual.toDual a ∧ R x.ofDual :=
    funext fun x ↦ propext ⟨fun h ↦ ⟨hR _ h, h⟩, And.right⟩
  rw [isLimitOver_iff_posetCone hR, isLimitDiagram_posetCone_iff_isColimitDiagram_op]
  refine Iff.trans ?_ (iff_of_eq (congrArg (IsColimitOver · _ _) hR'.symm))
  rw [isColimitOver_iff_of_cone (fun _ hx ↦ hx.1) (posetRightCone_inl _ _) (posetRightCone_inr _ _)]
  simp only [presheafOp, oppositeDiagram, orderDualNerveOpIso, Functor.map_comp, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Category.assoc]

/-! ### Squares -/

section Squares

variable {U V V' T : P} {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve P}

omit [C.Quasicategory] in
/-- Every commutative square in a partially ordered set gives a square in the nerve. -/
theorem exists_square_nerve (hU : U ≤ V) (hU' : U ≤ V') (hV : V ≤ T) (hV' : V' ≤ T) :
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve P,
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = nerveVertex U ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = nerveVertex V ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = nerveVertex V' ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = nerveVertex T :=
  let s : CommSq (homOfLE hU) (homOfLE hU') (homOfLE hV) (homOfLE hV') := ⟨Subsingleton.elim _ _⟩
  ⟨nerveSquare s, nerveSquare_app_zero_zero s, nerveSquare_app_one_zero s,
    nerveSquare_app_zero_one s, nerveSquare_app_one_one s⟩

/-- A square in `P` with the vertices `U ≤ V`, `V' ≤ T` gives a pushout square exactly when `X(T)`
is the colimit of `X` over the elements below `V` or below `V'`. Here `U` has to be the infimum
of `V` and `V'`. -/
theorem isPushoutSquare_iff_isColimitOver
    (h₀₀ : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = nerveVertex U)
    (h₁₀ : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = nerveVertex V)
    (h₀₁ : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = nerveVertex V')
    (h₁₁ : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = nerveVertex T)
    (hV : V ≤ T) (hV' : V' ≤ T) (hU : IsGLB {V, V'} U) (X : nerve P ⟶ C) :
    IsPushoutSquare (σ ≫ X) ↔ IsColimitOver (fun x ↦ x ≤ V ∨ x ≤ V') T X := by
  have hUV : U ≤ V := hU.1 (.inl rfl)
  have hUV' : U ≤ V' := hU.1 (.inr rfl)
  rw [isColimitOver_iff_posetCocone fun x hx ↦ hx.elim hV.trans' hV'.trans']
  refine Iff.symm ((isColimitDiagram_posetCocone_iff_isPushoutSquare
    ((orderDualNerveIso P).hom ≫ X) (σ := σ ≫ (orderDualNerveIso P).inv)
    (t := OrderDual.toDual U) (x := OrderDual.toDual V) (y := OrderDual.toDual V')
    (w := OrderDual.toDual T) ?_ ?_ ?_ ?_ hUV hUV' hV hV' (.inl le_rfl) (.inr le_rfl) (.inl hUV)
    (fun x _ hx ↦ hx) fun x _ h₁ h₂ ↦ hU.2 ?_).trans ?_)
  · exact (congrArg ((orderDualNerveIso P).inv.app (op ⦋0⦌)) h₀₀).trans (ComposableArrows.ext₀ rfl)
  · exact (congrArg ((orderDualNerveIso P).inv.app (op ⦋0⦌)) h₁₀).trans (ComposableArrows.ext₀ rfl)
  · exact (congrArg ((orderDualNerveIso P).inv.app (op ⦋0⦌)) h₀₁).trans (ComposableArrows.ext₀ rfl)
  · exact (congrArg ((orderDualNerveIso P).inv.app (op ⦋0⦌)) h₁₁).trans (ComposableArrows.ext₀ rfl)
  · rintro y (rfl | rfl)
    exacts [h₁, h₂]
  · rw [Category.assoc, Iso.inv_hom_id_assoc]

omit [C.Quasicategory] in
/-- The identification of the square with its opposite reverses both coordinates. -/
private theorem squareOpIso_inv_app (i j : Fin 2) :
    squareOpIso.{u}.inv.app (op ⦋0⦌) (squareShapeVertex i j) =
      SSet.opObjEquiv.symm (squareShapeVertex i.rev j.rev) := by
  have h (i : Fin 2) : (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv.app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm i) =
        SSet.opObjEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm i.rev) := by
    apply SSet.opObjEquiv.injective
    rw [SSet.stdSimplex.opIso_inv_app_hom_apply, Equiv.apply_symm_apply]
    apply SSet.stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    fin_cases i <;> rfl
  exact Prod.ext (h i) (h j)

/-- A square in `P` with the vertices `U ≤ V`, `V' ≤ T` gives a pullback square exactly when `X(U)`
is the limit of `X` over the elements above `V` or above `V'`. Here `T` has to be the supremum of
`V` and `V'`. -/
theorem isPullbackSquare_iff_isLimitOver
    (h₀₀ : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = nerveVertex U)
    (h₁₀ : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = nerveVertex V)
    (h₀₁ : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = nerveVertex V')
    (h₁₁ : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = nerveVertex T)
    (hV : U ≤ V) (hV' : U ≤ V') (hT : IsLUB {V, V'} T) (X : nerve P ⟶ C) :
    IsPullbackSquare (σ ≫ X) ↔ IsLimitOver (fun x ↦ V ≤ x ∨ V' ≤ x) U X := by
  have : C.op.Quasicategory := quasicategory_op
  have hσ (i j k l : Fin 2) (hk : i.rev = k) (hl : j.rev = l) (x : P)
      (hx : σ.app (op ⦋0⦌) (squareShapeVertex k l) = nerveVertex x) :
      (squareOpIso.inv ≫ SSet.opFunctor.map σ ≫ (orderDualNerveOpIso P).inv).app (op ⦋0⦌)
        (squareShapeVertex i j) = nerveVertex (OrderDual.toDual x) := by
    subst hk hl
    refine (congrArg (fun z ↦ (orderDualNerveOpIso P).inv.app (op ⦋0⦌)
      ((SSet.opFunctor.map σ).app (op ⦋0⦌) z)) (squareOpIso_inv_app i j)).trans ?_
    refine (congrArg (fun z ↦ (orderDualNerveOpIso P).inv.app (op ⦋0⦌) (SSet.opObjEquiv.symm z))
      hx).trans ?_
    rw [← orderDualNerveOpIso_hom_app]
    exact ConcreteCategory.congr_hom (((orderDualNerveOpIso P).app (op ⦋0⦌)).hom_inv_id) _
  rw [isLimitOver_iff_isColimitOver_oppositeDiagram fun x hx ↦ hx.elim hV.trans hV'.trans,
    isPullbackSquare_iff_isPushoutSquare_op]
  refine Iff.trans (iff_of_eq (congrArg _ ?_)) ((isPushoutSquare_iff_isColimitOver
    (hσ 0 0 1 1 rfl rfl _ h₁₁) (hσ 1 0 0 1 rfl rfl _ h₀₁) (hσ 0 1 1 0 rfl rfl _ h₁₀)
    (hσ 1 1 0 0 rfl rfl _ h₀₀) hV' hV ⟨?_, fun x hx ↦ hT.2 ?_⟩ (oppositeDiagram X)).trans ?_)
  · rw [oppositeDiagram, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  · rintro y (rfl | rfl)
    exacts [hT.1 (.inr rfl), hT.1 (.inl rfl)]
  · rintro y (rfl | rfl)
    exacts [hx (.inr rfl), hx (.inl rfl)]
  · exact isColimitOver_congr (fun _ ↦ or_comm) _ _

/-- The square in the values of `X` with the vertices `X(U)`, `X(V)`, `X(V')` and `X(T)` is a
pushout square. The first coordinate is horizontal. -/
@[expose] def IsPushoutAt (X : nerve P ⟶ C) (U V V' T : P) : Prop :=
  ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve P,
    σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = nerveVertex U ∧
    σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = nerveVertex V ∧
    σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = nerveVertex V' ∧
    σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = nerveVertex T ∧ IsPushoutSquare (σ ≫ X)

/-- If `U` is the infimum of `V` and `V'`, then the square of values is a pushout square exactly
when `X(T)` is the colimit of `X` over the elements below `V` or below `V'`. -/
theorem isPushoutAt_iff_isColimitOver (hV : V ≤ T) (hV' : V' ≤ T) (hU : IsGLB {V, V'} U)
    (X : nerve P ⟶ C) :
    IsPushoutAt X U V V' T ↔ IsColimitOver (fun x ↦ x ≤ V ∨ x ≤ V') T X := by
  refine ⟨fun ⟨σ, h₀₀, h₁₀, h₀₁, h₁₁, h⟩ ↦
    (isPushoutSquare_iff_isColimitOver h₀₀ h₁₀ h₀₁ h₁₁ hV hV' hU X).1 h, fun h ↦ ?_⟩
  obtain ⟨σ, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_square_nerve (hU.1 (.inl rfl)) (hU.1 (.inr rfl)) hV hV'
  exact ⟨σ, h₀₀, h₁₀, h₀₁, h₁₁,
    (isPushoutSquare_iff_isColimitOver h₀₀ h₁₀ h₀₁ h₁₁ hV hV' hU X).2 h⟩

end Squares

/-! ### Left Kan extensions -/

omit [C.Quasicategory] in
private theorem isRelativeColimitDiagram_terminal_from_iff {K : SSet.{u}}
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    PointwiseKanExtension.IsRelativeColimitDiagram (Limits.terminal.from C) q ↔
      IsColimitDiagram q := by
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
    isRelativeColimitDiagram_terminal_iff]

/-- A diagram `X` on `P` is a pointwise left Kan extension of its restriction to `Q` exactly when
every value `X(a)` is the colimit of `X` over the elements of `Q` below `a`. -/
theorem isPointwiseLeftKan_iff_isColimitOver (Q : P → Prop) (X : nerve P ⟶ C) :
    FullInclusionKanExtension.IsPointwiseLeftKan
        (fun x ↦ Q (nerveEquiv (SSet.HomotopyCategory.objEquiv x))) X ↔
      ∀ a, IsColimitOver (fun x ↦ x ≤ a ∧ Q x) a X := by
  let g := orderDualNerveIso P
  let Q' : ObjectProperty (nerve P).HomotopyCategory :=
    fun x ↦ Q (nerveEquiv (SSet.HomotopyCategory.objEquiv x))
  let : (⊤_ SSet.{u}).Quasicategory := (SSet.quasicategory_iff_of_isTerminal (𝟙 _)
    Limits.terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (Limits.terminal.from C) :=
    (SSet.quasicategory_iff_innerFibration C).1 inferInstance
  let g₀ : (fullSubcategory _ (posetObjProp fun x : Pᵒᵈ ↦ Q x.ofDual) : SSet.{u}) ⟶
      (fullSubcategory (nerve P) Q' : SSet.{u}) :=
    (fullSubcategory (nerve P) Q').fromPreimage g.hom
  have : IsIso g₀ :=
    (SSet.Subcomplex.isPullback_fromPreimage (fullSubcategory (nerve P) Q')
      g.hom).isIso_fst_of_isIso
  have key (a : P) :=
    PointwiseKanExtension.isRelativeColimitDiagram_inducedCommaCone_iff_of_categoricalEquivalences
      (P := posetObjProp fun x : Pᵒᵈ ↦ Q x.ofDual) (P' := Q') (g := g.hom) (g₀ := g₀)
      (F := g.hom ≫ X) (F' := X) (d := 𝟙 C) (e := 𝟙 _) (p := Limits.terminal.from C)
      (p' := Limits.terminal.from C)
      (SSet.Subcomplex.fromPreimage_ι (fullSubcategory (nerve P) Q') g.hom).symm
      (Category.comp_id _) (Limits.terminal.hom_ext _ _)
      (SSet.categoricalEquivalences.of_isIso _) (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.id_mem _) (SSet.categoricalEquivalences.id_mem _)
      (posetOpVertex (OrderDual.toDual a))
  refine (nerveVertex_surjective.forall).trans (forall_congr' fun a ↦ ?_)
  refine (isRelativeColimitDiagram_terminal_from_iff _).symm.trans ((key a).symm.trans
    ((isRelativeColimitDiagram_terminal_from_iff _).trans ?_))
  refine (isColimitDiagram_inducedCommaCone_iff_posetCocone _ _ _).trans ?_
  rw [isColimitOver_iff_posetCocone fun _ hx ↦ hx.1]
  exact isColimitDiagram_posetCocone_congr (fun x hx ↦ (and_iff_right hx).symm) _

end HigherAlgebra.Limits
