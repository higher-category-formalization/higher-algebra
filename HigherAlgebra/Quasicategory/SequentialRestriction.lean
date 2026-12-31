module

public import HigherAlgebra.Quasicategory.FunctorSubcategories
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Restriction from a sequential union

Let `K` be the colimit of a sequence `K 0 ⟶ K 1 ⟶ ⋯` of simplicial sets. Suppose that a map from the
colimit to `C` has a property exactly when its restrictions to all `K k` have given properties. If
restriction from `K (k + 1)` to `K k` is a trivial Kan fibration on the maps with these properties
for all `k`, then restriction from the colimit to `K 0` is also a trivial Kan fibration
(`trivialKanFibrations_restrictFunctors_of_isColimit`). In the proof we solve a lifting problem step
by step along the sequence.

We also give a criterion for a simplicial set to be the colimit of a sequence of simplicial subsets
(`isColimitOfMono`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι
  restrictFunctors_ι_assoc)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K : ℕ ⥤ SSet.{u}} {c : Cocone K} {B C : SSet.{u}}

/-- A cocone under a sequence of simplicial sets is a colimit cocone if its maps are monomorphisms
and every simplex of the cocone point comes from a simplicial set of the sequence. -/
noncomputable def isColimitOfMono (h : ∀ k, Mono (c.ι.app k))
    (hs : ∀ m (x : c.pt.obj m), ∃ k y, (c.ι.app k).app m y = x) : IsColimit c :=
  evaluationJointlyReflectsColimits _ fun m ↦ Types.FilteredColimit.isColimitOf' _ _
    (fun x ↦ by
      obtain ⟨k, y, hy⟩ := hs m x
      exact ⟨k, y, hy.symm⟩)
    fun k _ _ hxy ↦ ⟨k, 𝟙 k, congrArg _ ((CategoryTheory.mono_iff_injective _).1
      (inferInstanceAs (Mono ((c.ι.app k).app m))) hxy)⟩

private theorem restrict_ext (hc : IsColimit c) {g g' : B ⟶ (ihom c.pt).obj C}
    (h : ∀ k, g ≫ (pre (c.ι.app k)).app C = g' ≫ (pre (c.ι.app k)).app C) : g = g' := by
  refine uncurry_injective ((isColimitOfPreserves (tensorRight B) hc).hom_ext fun k ↦ ?_)
  have := congrArg uncurry (h k)
  rwa [uncurry_pre_app, uncurry_pre_app] at this

private theorem exists_restrict_eq (hc : IsColimit c) (g : ∀ k, B ⟶ (ihom (K.obj k)).obj C)
    (hg : ∀ k, g (k + 1) ≫ (pre (K.map (homOfLE k.le_succ))).app C = g k) :
    ∃ g' : B ⟶ (ihom c.pt).obj C, ∀ k, g' ≫ (pre (c.ι.app k)).app C = g k := by
  let s : Cocone (K ⋙ tensorRight B) :=
    { pt := C
      ι := _root_.CategoryTheory.NatTrans.ofSequence (fun k ↦ uncurry (g k)) fun k ↦ by
        refine Eq.trans ?_ (Category.comp_id _).symm
        conv_rhs => rw [← hg k]
        exact Eq.symm (uncurry_pre_app _ _ _) }
  refine ⟨curry ((isColimitOfPreserves (tensorRight B) hc).desc s), fun k ↦ ?_⟩
  rw [curry_pre_app]
  exact (congrArg curry ((isColimitOfPreserves (tensorRight B) hc).fac s k)).trans
    (curry_uncurry (g k))

/-- Let `K` be a sequence of simplicial sets with a colimit cocone `c`, and let `R` and `R' k` be
properties of the maps from the colimit and from `K k` to `C`, such that `R F` holds exactly when
all restrictions of `F` have the property `R' k`. If all restrictions from `K (k + 1)` to `K k` are
trivial Kan fibrations on the maps with these properties, then the restriction from the colimit to
`K 0` is a trivial Kan fibration. -/
theorem trivialKanFibrations_restrictFunctors_of_isColimit (hc : IsColimit c)
    {R : (c.pt ⟶ C) → Prop} {R' : ∀ k, (K.obj k ⟶ C) → Prop}
    (hR : ∀ F, R F ↔ ∀ k, R' k (c.ι.app k ≫ F))
    (hR' : ∀ k F, R' (k + 1) F → R' k (K.map (homOfLE k.le_succ) ≫ F))
    (h : ∀ k, trivialKanFibrations (restrictFunctors (K.map (homOfLE k.le_succ)) (hR' k))) :
    trivialKanFibrations (restrictFunctors (D := c.pt) (c.ι.app 0) fun F hF ↦ (hR F).1 hF 0) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B f hf
  refine ⟨fun {a v} sq ↦ ?_⟩
  let r k := restrictFunctors (K.map (homOfLE k.le_succ)) (hR' k)
  let π k := restrictFunctors (D := c.pt) (c.ι.app k) fun F hF ↦ (hR F).1 hF k
  have hπ k : π (k + 1) ≫ r k = π k := by
    rw [← cancel_mono (functorSubcategory _ C _).ι, Category.assoc, restrictFunctors_ι,
      restrictFunctors_ι_assoc, restrictFunctors_ι, ← NatTrans.comp_app, ← pre_map]
    exact congrArg (fun z : K.obj k ⟶ c.pt ↦ (functorSubcategory _ C _).ι ≫ (pre z).app C)
      (c.w _)
  have next k (g : {g : B ⟶ (functorSubcategory _ C (R' k) : SSet.{u}) // f ≫ g = a ≫ π k}) :
      ∃ g' : {g : B ⟶ (functorSubcategory _ C (R' (k + 1)) : SSet.{u}) // f ≫ g = a ≫ π (k + 1)},
        g'.1 ≫ r k = g.1 := by
    have hk := h k
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hk
    have := hk f hf
    have sq' : CommSq (a ≫ π (k + 1)) f (r k) g.1 := ⟨by rw [Category.assoc, hπ, g.2]⟩
    exact ⟨⟨sq'.lift, sq'.fac_left⟩, sq'.fac_right⟩
  let g : ∀ k, {g : B ⟶ (functorSubcategory _ C (R' k) : SSet.{u}) // f ≫ g = a ≫ π k} :=
    fun k ↦ Nat.rec ⟨v, sq.w.symm⟩ (fun k g ↦ (next k g).choose) k
  have hg k : (g (k + 1)).1 ≫ r k = (g k).1 := (next k (g k)).choose_spec
  obtain ⟨l, hl⟩ := exists_restrict_eq hc (fun k ↦ (g k).1 ≫ (functorSubcategory _ C _).ι)
    fun k ↦ by rw [Category.assoc, ← restrictFunctors_ι _ (hR' k), ← Category.assoc, hg]
  let l' := liftFunctors (R := R) l fun b ↦ (hR _).2 fun k ↦ by
    have hb := property_of_hom (g k).1 b
    rw [← hl k] at hb
    exact (functionSpaceVertexEquiv_symm_pre (K := c.pt) (c.ι.app k) _) ▸ hb
  have hk k : l' ≫ π k = (g k).1 := by
    rw [← cancel_mono (functorSubcategory _ C _).ι, Category.assoc, restrictFunctors_ι,
      liftFunctors_ι_assoc, hl]
  refine ⟨⟨⟨l', ?_, hk 0⟩⟩⟩
  rw [← cancel_mono (functorSubcategory _ C _).ι]
  refine restrict_ext hc fun k ↦ ?_
  rw [Category.assoc, Category.assoc, Category.assoc,
    ← restrictFunctors_ι (D := c.pt) (c.ι.app k) fun F hF ↦ (hR F).1 hF k, ← Category.assoc l', hk,
    ← Category.assoc, (g k).2, Category.assoc]

end HigherAlgebra.Quasicategory
