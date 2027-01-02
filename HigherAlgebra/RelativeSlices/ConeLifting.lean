module

public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity

/-!
# Lifting problems for families of cones

Restriction of undercategories along a map `k : K ⟶ L` of diagrams is a trivial Kan fibration if
families of cones on `K` extend to families of cones on `L`, with a prescribed restriction to the
boundary of a simplex. We write such lifting problems in terms of maps out of joins.
-/

public section

open CategoryTheory Limits SSet
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.RelativeSlices

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {K L C O T T' : SSet.{u}} {q : C ⟶ O}

/-- A family of cones on `p` with parameters in `T` which lies over the cone `e`. -/
@[expose] def IsConeFamily (q : C ⟶ O) (p : L ⟶ C) (e : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ O)
    (T : SSet.{u}) (v : simplicialJoin L T ⟶ C) : Prop :=
  simplicialJoinInl L T ≫ v = p ∧ v ≫ q = ⋆[𝟙 L, stdSimplex.isTerminalObj₀.from T] ≫ e

/-- If there is a family of cones on `p` over `e`, then `e` extends the image of `p`. -/
theorem IsConeFamily.base_eq {p : L ⟶ C} {e : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ O}
    {v : simplicialJoin L T ⟶ C} (h : IsConeFamily q p e T v) :
    simplicialJoinInl L Δ[0] ≫ e = p ≫ q := by
  rw [← h.1, Category.assoc, h.2, reassoc_of% simplicialJoinInl_naturality, Category.id_comp]

/-- A lifting problem for the restriction of undercategories can be solved on joins. -/
theorem hasLift_comparison {k : K ⟶ L} {p : L ⟶ C} (j : T ⟶ T')
    {α : T ⟶ simplicialUndercategory p} {β : T' ⟶ relativeSimplicialUndercategory k p q}
    (sq : CommSq α j (simplicialUndercategoryRelativeComparison k p q) β)
    (f : simplicialJoin L T' ⟶ C) (h₀ : simplicialJoinInl L T' ≫ f = p)
    (h₁ : ⋆[𝟙 L, j] ≫ f = (simplicialUndercategoryHomEquiv p T α).val)
    (h₂ : ⋆[k, 𝟙 T'] ≫ f = (simplicialUndercategoryHomEquiv _ T' (β ≫ pullback.fst _ _)).val)
    (h₃ : f ≫ q = (simplicialUndercategoryHomEquiv _ T' (β ≫ pullback.snd _ _)).val) :
    sq.HasLift := by
  let l := (simplicialUndercategoryHomEquiv p T').symm ⟨f, h₀⟩
  have hl : (simplicialUndercategoryHomEquiv p T' l).val = f := by rw [Equiv.apply_symm_apply]
  refine ⟨⟨l, (simplicialUndercategoryHomEquiv p T).injective (Subtype.ext ?_), ?_⟩⟩
  · rw [simplicialUndercategoryHomEquiv_naturality, hl, h₁]
  · apply pullback.hom_ext <;> apply (simplicialUndercategoryHomEquiv _ T').injective <;>
      apply Subtype.ext
    · rw [Category.assoc, simplicialUndercategoryRelativeComparison_fst,
        simplicialUndercategoryHomEquiv_change, hl, Category.comp_id, h₂]
    · rw [Category.assoc, simplicialUndercategoryRelativeComparison_snd,
        simplicialUndercategoryHomEquiv_change, hl, simplicialJoin_map_id, Category.id_comp, h₃]

/-- The families on joins which belong to a lifting problem are compatible. -/
theorem comparison_w {k : K ⟶ L} {p : L ⟶ C} (j : T ⟶ T')
    {α : T ⟶ simplicialUndercategory p} {β : T' ⟶ relativeSimplicialUndercategory k p q}
    (sq : CommSq α j (simplicialUndercategoryRelativeComparison k p q) β) :
    (simplicialUndercategoryHomEquiv p T α).val ≫ q = ⋆[𝟙 L, j] ≫
        (simplicialUndercategoryHomEquiv _ T' (β ≫ pullback.snd _ _)).val ∧
      (simplicialUndercategoryHomEquiv _ T' (β ≫ pullback.fst _ _)).val ≫ q = ⋆[k, 𝟙 T'] ≫
        (simplicialUndercategoryHomEquiv _ T' (β ≫ pullback.snd _ _)).val ∧
      ⋆[k, 𝟙 T] ≫ (simplicialUndercategoryHomEquiv p T α).val = ⋆[𝟙 K, j] ≫
        (simplicialUndercategoryHomEquiv _ T' (β ≫ pullback.fst _ _)).val := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv _ _ (z ≫ pullback.snd _ _)).val)
      sq.w
    rwa [Category.assoc, Category.assoc, simplicialUndercategoryRelativeComparison_snd,
      simplicialUndercategoryHomEquiv_change, simplicialJoin_map_id, Category.id_comp,
      simplicialUndercategoryHomEquiv_naturality] at h
  · have h := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv _ _ (β ≫ z)).val)
      (pullback.condition (f := simplicialUndercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 K) q
        (by simp)) (g := simplicialUndercategoryChange (r := k ≫ p ≫ q) (p ≫ q) k (𝟙 O) (by simp)))
    rw [← Category.assoc β, ← Category.assoc β, simplicialUndercategoryHomEquiv_change,
      simplicialJoin_map_id, Category.id_comp, simplicialUndercategoryHomEquiv_change] at h
    exact h.trans (congrArg _ (Category.comp_id _))
  · have h := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv _ _ (z ≫ pullback.fst _ _)).val)
      sq.w
    rwa [Category.assoc, Category.assoc, simplicialUndercategoryRelativeComparison_fst,
      simplicialUndercategoryHomEquiv_change, Category.comp_id,
      simplicialUndercategoryHomEquiv_naturality] at h

/-- If restriction of undercategories is a trivial Kan fibration, then families on joins extend. -/
theorem exists_extension_of_comparison {k : K ⟶ L} {p : L ⟶ C}
    (h : trivialKanFibrations (simplicialUndercategoryRelativeComparison k p q)) {n : ℕ}
    {a : simplicialJoin L (boundary.{u} n : SSet.{u}) ⟶ C}
    {b : simplicialJoin K (Δ[n] : SSet.{u}) ⟶ C} {o : simplicialJoin L (Δ[n] : SSet.{u}) ⟶ O}
    (ha : simplicialJoinInl _ _ ≫ a = p) (hb : simplicialJoinInl _ _ ≫ b = k ≫ p)
    (hab : ⋆[k, 𝟙 _] ≫ a = ⋆[𝟙 _, (boundary n).ι] ≫ b)
    (hao : a ≫ q = ⋆[𝟙 _, (boundary n).ι] ≫ o) (hbo : b ≫ q = ⋆[k, 𝟙 _] ≫ o) :
    ∃ f : simplicialJoin L (Δ[n] : SSet.{u}) ⟶ C, simplicialJoinInl _ _ ≫ f = p ∧
      ⋆[𝟙 _, (boundary n).ι] ≫ f = a ∧ ⋆[k, 𝟙 _] ≫ f = b ∧ f ≫ q = o := by
  have ho : simplicialJoinInl _ _ ≫ o = p ≫ q := by
    rw [← ha, Category.assoc, hao, reassoc_of% simplicialJoinInl_naturality, Category.id_comp]
  let b' : Δ[n] ⟶ relativeSimplicialUndercategory k p q := pullback.lift
    ((simplicialUndercategoryHomEquiv _ _).symm ⟨b, hb⟩)
    ((simplicialUndercategoryHomEquiv _ _).symm ⟨o, ho⟩) (by
      apply (simplicialUndercategoryHomEquiv _ _).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id, simplicialJoin_map_id,
        Category.id_comp, hbo])
  have sq : CommSq ((simplicialUndercategoryHomEquiv p _).symm ⟨a, ha⟩) (boundary n).ι
      (simplicialUndercategoryRelativeComparison k p q) b' := by
    constructor
    apply pullback.hom_ext <;> apply (simplicialUndercategoryHomEquiv _ _).injective <;>
      apply Subtype.ext
    · rw [Category.assoc, Category.assoc, simplicialUndercategoryRelativeComparison_fst,
        simplicialUndercategoryHomEquiv_change, pullback.lift_fst, Category.comp_id,
        simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        hab]
    · rw [Category.assoc, Category.assoc, simplicialUndercategoryRelativeComparison_snd,
        simplicialUndercategoryHomEquiv_change, pullback.lift_snd, simplicialJoin_map_id,
        Category.id_comp, simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hao]
  have := ((trivialKanFibrations_iff _).1 h n).sq_hasLift sq
  refine ⟨_, (simplicialUndercategoryHomEquiv p _ sq.lift).property, ?_, ?_, ?_⟩
  · rw [← simplicialUndercategoryHomEquiv_naturality, sq.fac_left, Equiv.apply_symm_apply]
  · have h₁ := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv _ _ (z ≫ pullback.fst _ _)).val)
      sq.fac_right
    rwa [Category.assoc, simplicialUndercategoryRelativeComparison_fst,
      simplicialUndercategoryHomEquiv_change, pullback.lift_fst, Equiv.apply_symm_apply,
      Category.comp_id] at h₁
  · have h₁ := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv _ _ (z ≫ pullback.snd _ _)).val)
      sq.fac_right
    rwa [Category.assoc, simplicialUndercategoryRelativeComparison_snd,
      simplicialUndercategoryHomEquiv_change, pullback.lift_snd, Equiv.apply_symm_apply,
      simplicialJoin_map_id, Category.id_comp] at h₁

end HigherAlgebra.RelativeSlices
