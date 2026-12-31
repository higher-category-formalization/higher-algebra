module

public import HigherAlgebra.Excision.FunctorCategory
import all HigherAlgebra.Excision.PointwiseLimits
import HigherAlgebra.Limits.FullSubcategory
import HigherToposTheory.Chapter4.FiniteProductDiagrams

/-!
# Interchanging reduced excisive variables

Let the target admit pullbacks and a final object. We identify the two orders
of forming reduced excisive functor categories. A diagram in one variable
with reduced excisive values in the other can be tested in the ambient
functor category, since the inclusion preserves and reflects the two shapes
of limits used by the tests. The ordinary exchange of variables therefore
restricts in both directions.

For a spectrum-valued reduced excisive functor this identifies postcomposition
by evaluation at the zero-sphere with evaluation after interchange. This is
the comparison in Higher Algebra, Proposition 1.4.2.22.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.CoefficientSheafIntersection
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {A B C K : SSet.{u}} [C.Quasicategory]

/-- The inclusion of reduced excisive functors preserves and reflects limits
whose shape admits all limits in the ultimate target. -/
theorem isLimitDiagram_iff_comp_reducedExcisiveFunctors_ι
    (h : ∀ p : K ⟶ C, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c)
    (q : simplicialLeftCone K ⟶ (reducedExcisiveFunctors A C : SSet.{u})) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ (reducedExcisiveFunctors A C).ι) := by
  have : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine HigherAlgebra.Limits.isLimitDiagram_iff_of_closed_intersection _ _
    (fun c hc => range_le_excisiveFunctors_of_pointwiseLimit c
      ((isLimitDiagram_functor_iff c (fun _ => h _)).mp hc))
    (fun c hc => range_le_reducedFunctors_of_pointwiseLimit c
      ((isLimitDiagram_functor_iff c (fun _ => h _)).mp hc)) q ?_
  obtain ⟨c, hc, hlim, _⟩ := exists_pointwiseLimitDiagram
    ((simplicialLeftConeDiagram.app K ≫ q) ≫ (reducedExcisiveFunctors A C).ι) (fun _ => h _)
  exact ⟨c, hc, hlim⟩

private theorem isReduced_iff_comp_reducedExcisiveFunctors_ι
    (ht : ∃ t, IsFinal C t) (F : A ⟶ (reducedExcisiveFunctors B C : SSet.{u})) :
    IsReduced F ↔ IsReduced (F ≫ (reducedExcisiveFunctors B C).ι) := by
  obtain ⟨t, ht⟩ := ht
  let K := (⊥_ SSet.{u})
  have h (p : K ⟶ C) : ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c := by
    exact ⟨SSet.const t, initial.hom_ext _ _, (empty_limit_iff t).mpr ht⟩
  unfold IsReduced
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  have e := isLimitDiagram_iff_comp_reducedExcisiveFunctors_ι (A := B) h
    (SSet.const (F.app (op ⦋0⦌) x))
  let i := (reducedExcisiveFunctors B C).ι
  have eq := SSet.const_comp (X := simplicialLeftCone K) (F.app (op ⦋0⦌) x) i
  exact (empty_limit_iff _).symm.trans (e.trans
    ((congrArg (fun q : simplicialLeftCone K ⟶ (ihom B).obj C => IsLimitDiagram q)
      eq).to_iff.trans (empty_limit_iff _)))

private theorem isExcisive_iff_comp_reducedExcisiveFunctors_ι
    (hp : AdmitsPullbacks C) (F : A ⟶ (reducedExcisiveFunctors B C : SSet.{u})) :
    IsExcisive F ↔ IsExcisive (F ≫ (reducedExcisiveFunctors B C).ι) := by
  unfold IsExcisive IsPullbackSquare
  refine forall_congr' fun σ => forall_congr' fun _ => ?_
  rw [← Category.assoc σ, ← Category.assoc]
  exact isLimitDiagram_iff_comp_reducedExcisiveFunctors_ι hp _

variable (A B) (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C)

include ht hp in
private theorem preimage_reducedExcisiveFunctors :
    (reducedExcisiveFunctors A ((ihom B).obj C)).preimage
      ((ihom A).map (reducedExcisiveFunctors B C).ι) =
    reducedExcisiveFunctors A (reducedExcisiveFunctors B C : SSet.{u}) := by
  let i := (reducedExcisiveFunctors B C).ι
  ext n σ
  change (((ihom A).map i).app n σ ∈ (excisiveFunctors A _).obj n ∧
    ((ihom A).map i).app n σ ∈ (reducedFunctors A _).obj n) ↔
    (σ ∈ (excisiveFunctors A _).obj n ∧ σ ∈ (reducedFunctors A _).obj n)
  simp only [excisiveFunctors, reducedFunctors, mem_fullSubcategory_obj, ← forall_and]
  apply forall_congr'
  intro v
  rw [← ((ihom A).map i).naturality_apply v.op σ]
  generalize ((ihom A).obj (reducedExcisiveFunctors B C : SSet.{u})).map v.op σ = x
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective x
  rw [functionSpaceVertexEquiv_post]
  change (IsExcisive ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ (F ≫ i))) ∧
    IsReduced ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ (F ≫ i)))) ↔
    (IsExcisive ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ F)) ∧
    IsReduced ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ F)))
  simp only [Equiv.symm_apply_apply]
  exact (and_congr (isExcisive_iff_comp_reducedExcisiveFunctors_ι hp F)
    (isReduced_iff_comp_reducedExcisiveFunctors_ι ht F)).symm

private noncomputable abbrev ambient (A B C : SSet.{u}) :=
  (reducedExcisiveFunctors A (reducedExcisiveFunctors B C : SSet.{u})).ι ≫
    (ihom A).map (reducedExcisiveFunctors B C).ι

include ht hp in
private theorem exists_transpose :
    ∃ f : (reducedExcisiveFunctors A (reducedExcisiveFunctors B C : SSet.{u}) : SSet.{u}) ⟶
        (reducedExcisiveFunctors B (reducedExcisiveFunctors A C : SSet.{u}) : SSet.{u}),
      f ≫ ambient B A C = ambient A B C ≫ (functorSwapIso A B C).hom := by
  -- First exchange the outer variable with the unrestricted inner parameter.
  have hr : Subcomplex.range (ambient A B C) ≤
      reducedExcisiveFunctors A ((ihom B).obj C) := by
    unfold ambient
    rw [Subcomplex.range_comp, Subcomplex.image_le_iff, preimage_reducedExcisiveFunctors A B ht hp]
    rintro n _ ⟨x, rfl⟩
    exact x.property
  let g := Subcomplex.lift _ hr ≫ (reducedExcisiveFunctorCategoryIso A B ht hp).hom
  have hg : g ≫ (ihom B).map (reducedExcisiveFunctors A C).ι =
      ambient A B C ≫ (functorSwapIso A B C).hom := by
    unfold g
    rw [Category.assoc, reducedExcisiveFunctorCategoryIso_hom_ι, ← Category.assoc,
      Subcomplex.lift_ι]
  -- The original inner condition becomes the other outer condition.
  have hg' : Subcomplex.range g ≤
      reducedExcisiveFunctors B (reducedExcisiveFunctors A C : SSet.{u}) := by
    rw [← preimage_reducedExcisiveFunctors B A ht hp, ← Subcomplex.image_le_iff,
      ← Subcomplex.range_comp, hg]
    rintro n _ ⟨x, rfl⟩
    have hx : (ambient A B C).app n x ∈
        (Subcomplex.range ((ihom A).map (reducedExcisiveFunctors B C).ι)).obj n :=
      ⟨x.val, rfl⟩
    rw [← range_reducedExcisiveFunctors_swap B A ht hp] at hx
    obtain ⟨y, hy⟩ := hx
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ← hy]
    change (functorSwapIso A B C).hom.app n
      (((reducedExcisiveFunctors B ((ihom A).obj C)).ι ≫ (functorSwapIso A B C).inv).app n y) ∈ _
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact y.property
  refine ⟨Subcomplex.lift _ hg', ?_⟩
  unfold ambient
  rw [← Category.assoc, Subcomplex.lift_ι]
  exact hg

/-- The two orders of taking reduced excisive functors are isomorphic.
Neither source variable needs to admit colimits. -/
noncomputable def reducedExcisiveSwapIso (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C) :
    (reducedExcisiveFunctors A (reducedExcisiveFunctors B C : SSet.{u}) : SSet.{u}) ≅
      (reducedExcisiveFunctors B (reducedExcisiveFunctors A C : SSet.{u}) : SSet.{u}) := by
  have h := exists_transpose A B ht hp
  have k := exists_transpose B A ht hp
  have mono (X Y : SSet.{u}) : Mono (ambient X Y C) := by
    let : Mono ((ihom X).map (reducedExcisiveFunctors Y C).ι) := mono_ihom_map _ _
    unfold ambient
    infer_instance
  refine ⟨h.choose, k.choose, ?_, ?_⟩
  · apply (cancel_mono (ambient A B C)).mp
    rw [Category.assoc, k.choose_spec, ← Category.assoc, h.choose_spec, Category.assoc,
      ← functorSwapIso_symm A B C, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  · apply (cancel_mono (ambient B A C)).mp
    rw [Category.assoc, h.choose_spec, ← Category.assoc, k.choose_spec, Category.assoc,
      ← functorSwapIso_symm B A C, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]

/-- The comparison is the ordinary exchange of variables after both inclusions. -/
theorem reducedExcisiveSwapIso_hom_ι :
    (reducedExcisiveSwapIso A B ht hp).hom ≫
        (reducedExcisiveFunctors B (reducedExcisiveFunctors A C : SSet.{u})).ι ≫
          (ihom B).map (reducedExcisiveFunctors A C).ι =
      (reducedExcisiveFunctors A (reducedExcisiveFunctors B C : SSet.{u})).ι ≫
        (ihom A).map (reducedExcisiveFunctors B C).ι ≫ (functorSwapIso A B C).hom := by
  rw [← Category.assoc (reducedExcisiveFunctors A _).ι]
  exact (exists_transpose A B ht hp).choose_spec

/-- Evaluating the exchanged family at a vertex of the second variable
is postcomposition by evaluation of the original inner functor. -/
theorem reducedExcisiveSwapIso_hom_evalAtVertex (b : B _⦋0⦌) :
    (reducedExcisiveSwapIso A B ht hp).hom ≫
        (reducedExcisiveFunctors B (reducedExcisiveFunctors A C : SSet.{u})).ι ≫
          evalAtVertex b (reducedExcisiveFunctors A C : SSet.{u}) ≫
            (reducedExcisiveFunctors A C).ι =
      (reducedExcisiveFunctors A (reducedExcisiveFunctors B C : SSet.{u})).ι ≫
        (ihom A).map ((reducedExcisiveFunctors B C).ι ≫ evalAtVertex b C) := by
  rw [← ihom_map_comp_evalAtVertex, ← Category.assoc _ ((ihom B).map _),
    ← Category.assoc, reducedExcisiveSwapIso_hom_ι, Category.assoc, Category.assoc,
    functorSwapIso_hom_evalAtVertex, Functor.map_comp]

end HigherAlgebra.Excision
