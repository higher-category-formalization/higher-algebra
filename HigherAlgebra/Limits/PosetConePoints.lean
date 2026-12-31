module

public import HigherAlgebra.Limits.ColimitConeAt
public import HigherAlgebra.Limits.PosetDiagrams
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Partially ordered sets with a cone point

Let `a` be an element of a partially ordered set `P` such that the vertex `a` is a left cone point
of the nerve of `P`. Then the cone with cone point `a` on the inclusion of all other elements is an
isomorphism to the nerve of `P` (`isIso_leftCone`). So a diagram on `P` is a limit diagram as a
diagram on this cone exactly when its value at `a` is the limit over all other elements
(`isLimitOver_iff_isColimitConeAt_opposite`). We also give the dual statements.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

variable {P : Type u} [PartialOrder P] {R : P → Prop} {a : P} {C : SSet.{u}}

/-- The nerve of a subset `R` is the full simplicial subset on the elements of `R`. -/
theorem range_subsetInclusion (R : P → Prop) :
    SSet.Subcomplex.range (subsetInclusion R) = fullSubcategory (nerve P)
      fun x ↦ R (nerveEquiv (SSet.HomotopyCategory.objEquiv x)) := by
  refine le_antisymm (range_le_fullSubcategory_of_vertices _ _ fun x ↦ (x.obj 0).2) fun d x hx ↦ ?_
  exact ⟨(Monotone.functor (f := fun i ↦ (⟨x.obj i, hx (SimplexCategory.const ⦋0⦌ d.unop i)⟩ :
    {a // R a})) fun _ _ h ↦ leOfHom (x.map (homOfLE h)) :),
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _⟩

instance mono_subsetInclusion (R : P → Prop) : Mono (subsetInclusion R) :=
  have : (Subtype.mono_coe R).functor.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  ReedyStage.mono_nerveMap_of_obj_injective _ Subtype.val_injective

/-- The elements different from `a` form the part of the nerve without the vertex `a`. -/
private theorem exists_iso_puncture (hR : ∀ x, R x ↔ x ≠ a) :
    ∃ g : nerve {x : P // R x} ≅ (puncture (SSet.const (nerveVertex a)) : SSet.{u}),
      g.hom ≫ (puncture (SSet.const (nerveVertex a))).ι = subsetInclusion R := by
  have h : SSet.Subcomplex.range (subsetInclusion R) = puncture (SSet.const (nerveVertex a)) := by
    rw [range_subsetInclusion, puncture]
    congr 1
    funext x
    refine propext ((hR _).trans (not_congr ?_))
    rw [SSet.yonedaEquiv_const]
    exact ⟨fun h ↦ nerveEquiv.injective h, fun h ↦ congrArg nerveEquiv h⟩
  refine ⟨asIso (SSet.Subcomplex.toRange (subsetInclusion R)) ≪≫ SSet.Subcomplex.eqToIso h, ?_⟩
  rw [Iso.trans_hom, Category.assoc, SSet.Subcomplex.eqToIso_hom, SSet.Subcomplex.homOfLE_ι]
  exact SSet.Subcomplex.toRange_ι _

/-- If `a` is a left cone point, then the cone on all other elements is an isomorphism. -/
theorem isIso_leftCone
    (ha : IsLeftConePoint (SSet.const (nerveVertex a) : (Δ[0] : SSet.{u}) ⟶ nerve P))
    (hR : ∀ x, R x ↔ x ≠ a)
    {c : simplicialJoin (Δ[0] : SSet.{u}) (nerve {x : P // R x}) ⟶ nerve P}
    (hl : simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex a))
    (hr : simplicialJoinInr _ _ ≫ c = subsetInclusion R) : IsIso c := by
  obtain ⟨g, hg⟩ := exists_iso_puncture hR
  obtain ⟨e, he, -⟩ := ha.existsUnique_iso
  let i : simplicialJoin (Δ[0] : SSet.{u}) (nerve {x : P // R x}) ≅
    simplicialJoin Δ[0] (puncture (SSet.const (nerveVertex a)) : SSet.{u}) :=
      simplicialJoinBifunctor.mapIso ((Iso.refl _).prod g)
  have hi : c = (i ≪≫ e).hom := by
    apply nerve_poset_join_hom_ext
    · rw [hl, Iso.trans_hom, ← Category.assoc,
        show simplicialJoinInl _ _ ≫ i.hom = _ from simplicialJoinInl_naturality _ _]
      exact (congrArg (· ≫ e.hom) (Category.id_comp _)).trans he.2 |>.symm
    · rw [hr, Iso.trans_hom, ← Category.assoc,
        show simplicialJoinInr _ _ ≫ i.hom = _ from simplicialJoinInr_naturality _ _,
        Category.assoc, he.1]
      exact hg.symm
  rw [hi]
  infer_instance

/-- If `a` is a right cone point, then the cone on all other elements is an isomorphism. -/
theorem isIso_rightCone
    (ha : IsRightConePoint (SSet.const (nerveVertex a) : (Δ[0] : SSet.{u}) ⟶ nerve P))
    (hR : ∀ x, R x ↔ x ≠ a)
    {c : simplicialJoin (nerve {x : P // R x}) (Δ[0] : SSet.{u}) ⟶ nerve P}
    (hl : simplicialJoinInl _ _ ≫ c = subsetInclusion R)
    (hr : simplicialJoinInr _ _ ≫ c = SSet.const (nerveVertex a)) : IsIso c := by
  obtain ⟨g, hg⟩ := exists_iso_puncture hR
  obtain ⟨e, he, -⟩ := ha.existsUnique_iso
  let i : simplicialJoin (nerve {x : P // R x}) (Δ[0] : SSet.{u}) ≅
    simplicialJoin (puncture (SSet.const (nerveVertex a)) : SSet.{u}) Δ[0] :=
      simplicialJoinBifunctor.mapIso (g.prod (Iso.refl _))
  have hi : c = (i ≪≫ e).hom := by
    apply nerve_poset_join_hom_ext
    · rw [hl, Iso.trans_hom, ← Category.assoc,
        show simplicialJoinInl _ _ ≫ i.hom = _ from simplicialJoinInl_naturality _ _,
        Category.assoc, he.1]
      exact hg.symm
    · rw [hr, Iso.trans_hom, ← Category.assoc,
        show simplicialJoinInr _ _ ≫ i.hom = _ from simplicialJoinInr_naturality _ _]
      exact (congrArg (· ≫ e.hom) (Category.id_comp _)).trans he.2 |>.symm
  rw [hi]
  infer_instance

/-- If `a` is a right cone point, then `X(a)` is the colimit of `X` over all other elements exactly
when `X` is a colimit cone at `a`. -/
theorem isColimitOver_iff_isColimitConeAt
    (ha : IsRightConePoint (SSet.const (nerveVertex a) : (Δ[0] : SSet.{u}) ⟶ nerve P))
    (hR : ∀ x, R x ↔ x ≠ a) (hR' : ∀ x, R x → x ≤ a) (X : nerve P ⟶ C) :
    IsColimitOver R a X ↔ IsColimitConeAt (SSet.const (nerveVertex a)) X := by
  obtain ⟨c, ⟨hl, hr⟩, -⟩ := existsUnique_rightCone hR'
  have := isIso_rightCone ha hR hl hr
  rw [isColimitOver_iff_of_cone hR' hl hr]
  exact (isColimitConeAt_iff (e := asIso c) hr X).symm

/-- If `a` is a left cone point, then `X(a)` is the limit of `X` over all other elements exactly
when the opposite of `X` is a colimit cone at `a`. -/
theorem isLimitOver_iff_isColimitConeAt_opposite
    (ha : IsLeftConePoint (SSet.const (nerveVertex a) : (Δ[0] : SSet.{u}) ⟶ nerve P))
    (hR : ∀ x, R x ↔ x ≠ a) (hR' : ∀ x, R x → a ≤ x) (X : nerve P ⟶ C) :
    IsLimitOver R a X ↔
      IsColimitConeAt (oppositeVertex (SSet.const (nerveVertex a))) (SSet.opFunctor.map X) := by
  obtain ⟨c, ⟨hl, hr⟩, -⟩ := existsUnique_leftCone hR'
  have := isIso_leftCone ha hR hl hr
  rw [isLimitOver_iff_of_cone hR' hl hr]
  exact isLimitDiagram_iff_isColimitConeAt_opposite (e := asIso c) hl X

end HigherAlgebra.Limits
