module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Maps into coproducts in a preadditive category

The comparison from the direct sum of the groups of maps out of `X` is injective.
When finite coproducts exist, it is bijective exactly when every map out of `X`
into the coproduct factors through a finite subcoproduct.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

universe u v w

namespace HigherAlgebra.Additive

variable {C : Type u} [Category.{v} C] [Preadditive C] {I : Type w} {Y : I → C}

section Comparison

variable [DecidableEq I]

/-- Postcompose each summand with its leg of the cofan. -/
def homCoproductComparison (X : C) (c : Cofan Y) :
    (⨁ i, X ⟶ Y i) →+ (X ⟶ c.pt) :=
  DirectSum.toAddMonoid fun i => Preadditive.rightComp X (c.inj i)

@[simp]
theorem homCoproductComparison_of (X : C) (c : Cofan Y) (i : I) (f : X ⟶ Y i) :
    homCoproductComparison X c (DirectSum.of _ i f) = f ≫ c.inj i :=
  DirectSum.toAddMonoid_of _ _ _

private def projection {c : Cofan Y} (hc : IsColimit c) (i : I) : c.pt ⟶ Y i :=
  Cofan.IsColimit.desc hc fun j => if h : j = i then eqToHom (congrArg Y h) else 0

private theorem inj_projection {c : Cofan Y} (hc : IsColimit c) (j i : I) :
    c.inj j ≫ projection hc i = if h : j = i then eqToHom (congrArg Y h) else 0 :=
  Cofan.IsColimit.fac hc _ j

private theorem comparison_projection {X : C} {c : Cofan Y} (hc : IsColimit c)
    (x : ⨁ i, X ⟶ Y i) (i : I) :
    homCoproductComparison X c x ≫ projection hc i = x i := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j f =>
    rw [homCoproductComparison_of, Category.assoc, inj_projection]
    by_cases h : j = i
    · subst j
      simp
    · rw [dite_eq_right h, comp_zero, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
  | add x y hx hy => rw [map_add, Preadditive.add_comp, hx, hy]; rfl

/-- The projections of the coproduct recover all coordinates of a finite sum. -/
theorem homCoproductComparison_injective (X : C) {c : Cofan Y} (hc : IsColimit c) :
    Function.Injective (homCoproductComparison X c) := by
  intro x y h
  apply DirectSum.ext
  intro i
  rw [← comparison_projection hc x i, ← comparison_projection hc y i, h]

private theorem sum_projections [Fintype I] {c : Cofan Y} (hc : IsColimit c) :
    (∑ i, projection hc i ≫ c.inj i) = 𝟙 c.pt := by
  apply Cofan.IsColimit.hom_ext hc
  intro j
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · simp [← Category.assoc, inj_projection]
  · intro i _ h
    rw [← Category.assoc, inj_projection, dite_eq_right (Ne.symm h), zero_comp]
  · simp

/-- A map belongs to the image of the comparison precisely when it factors through
a finite subcoproduct. The ambient cofan itself need not be colimiting. -/
theorem exists_homCoproductComparison_eq_iff [HasFiniteCoproducts C] {X : C} (c : Cofan Y)
    (f : X ⟶ c.pt) :
    (∃ x, homCoproductComparison X c x = f) ↔
      ∃ (s : Finset I) (d : Cofan (fun i : ↥s => Y i.val)) (hd : IsColimit d)
        (g : X ⟶ d.pt), g ≫ Cofan.IsColimit.desc hd (fun i => c.inj i.val) = f := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    let s := x.support
    let Z (i : ↥s) := Y i.val
    let d := Cofan.mk (∐ Z) (Sigma.ι Z)
    have hd : IsColimit d := coproductIsCoproduct Z
    refine ⟨s, d, hd, ∑ i : ↥s, x i.val ≫ d.inj i, ?_⟩
    rw [Preadditive.sum_comp]
    simp only [Category.assoc, Cofan.IsColimit.fac]
    conv_rhs => rw [← DirectSum.sum_support_of x, map_sum]
    simp only [homCoproductComparison_of]
    exact Finset.sum_attach s (fun i => x i ≫ c.inj i)
  · rintro ⟨s, d, hd, g, rfl⟩
    refine ⟨∑ i : ↥s, DirectSum.of _ i.val (g ≫ projection hd i), ?_⟩
    rw [map_sum]
    simp only [homCoproductComparison_of]
    have h := congrArg (fun k : d.pt ⟶ d.pt =>
      (g ≫ k) ≫ Cofan.IsColimit.desc hd (fun i => c.inj i.val)) (sum_projections hd)
    simpa only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
      Cofan.IsColimit.fac, Category.comp_id, Category.id_comp] using h

/-- The direct sum of the Hom groups computes the group of maps into the coproduct
if and only if every such map factors through a finite subcoproduct. -/
theorem homCoproductComparison_bijective_iff [HasFiniteCoproducts C] (X : C) {c : Cofan Y}
    (hc : IsColimit c) :
    Function.Bijective (homCoproductComparison X c) ↔
      ∀ f : X ⟶ c.pt, ∃ (s : Finset I) (d : Cofan (fun i : ↥s => Y i.val))
        (hd : IsColimit d) (g : X ⟶ d.pt),
          g ≫ Cofan.IsColimit.desc hd (fun i => c.inj i.val) = f :=
  ⟨fun h f => (exists_homCoproductComparison_eq_iff c f).mp (h.2 f),
    fun h => ⟨homCoproductComparison_injective X hc,
      fun f => (exists_homCoproductComparison_eq_iff c f).mpr (h f)⟩⟩

end Comparison

/-- When every map out of `X` into a coproduct factors through a finite subcoproduct,
the abelian-group-valued functor `Hom(X, -)` preserves that coproduct. -/
theorem preservesColimit_preadditiveCoyoneda_of_finite_factorization [HasFiniteCoproducts C]
    (X : C) {c : Cofan Y} (hc : IsColimit c)
    (h : ∀ f : X ⟶ c.pt, ∃ (s : Finset I) (d : Cofan (fun i : ↥s => Y i.val))
      (hd : IsColimit d) (g : X ⟶ d.pt),
        g ≫ Cofan.IsColimit.desc hd (fun i => c.inj i.val) = f) :
    PreservesColimit (Discrete.functor Y) (preadditiveCoyoneda.obj (Opposite.op X)) := by
  classical
  let e := AddEquiv.ofBijective (homCoproductComparison X c)
    ((homCoproductComparison_bijective_iff X hc).mpr h)
  let F := preadditiveCoyoneda.obj (Opposite.op X)
  let legs (s : Cocone (Discrete.functor Y ⋙ F)) (i : I) : (X ⟶ Y i) →+ s.pt :=
    (s.ι.app ⟨i⟩).hom
  let lift (s : Cocone (Discrete.functor Y ⋙ F)) : (X ⟶ c.pt) →+ s.pt :=
    (DirectSum.toAddMonoid (legs s)).comp e.symm.toAddMonoidHom
  have fac (s : Cocone (Discrete.functor Y ⋙ F)) (i : I) (f : X ⟶ Y i) :
      lift s (f ≫ c.inj i) = s.ι.app ⟨i⟩ f := by
    rw [← homCoproductComparison_of]
    change DirectSum.toAddMonoid (legs s) (e.symm (e (DirectSum.of _ i f))) = _
    rw [e.symm_apply_apply, DirectSum.toAddMonoid_of]
    rfl
  apply preservesColimit_of_preserves_colimit_cocone hc
  refine ⟨fun s => AddCommGrpCat.ofHom (lift s), ?_, ?_⟩
  · rintro s ⟨i⟩
    exact AddCommGrpCat.ext (fac s i)
  · intro s m hm
    apply AddCommGrpCat.hom_ext
    suffices m.hom.comp (homCoproductComparison X c) =
        (lift s).comp (homCoproductComparison X c) by
      apply AddMonoidHom.ext
      intro f
      obtain ⟨x, rfl⟩ := e.surjective f
      exact DFunLike.congr_fun this x
    apply DirectSum.addHom_ext
    intro i f
    change m.hom (homCoproductComparison X c (DirectSum.of _ i f)) =
      lift s (homCoproductComparison X c (DirectSum.of _ i f))
    rw [homCoproductComparison_of, fac]
    exact ConcreteCategory.congr_hom (hm ⟨i⟩) f

end HigherAlgebra.Additive
