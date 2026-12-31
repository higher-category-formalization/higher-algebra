module

public import HigherAlgebra.Limits.ProductDiagrams
public import HigherToposTheory.Chapter4.RelativeColimits
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
-- The opposite of a function space, `ihomOpIso`, is private in this file.
import all HigherAlgebra.Quasicategory.CocartesianExponentials
import HigherAlgebra.Quasicategory.FunctorRelativeLimits
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitFamilies

/-!
# Families of relative colimit cones

Let `p : X ⟶ S` be an inner fibration of simplicial sets.

* A cone `c` is a colimit relative to `p` if and only if the opposite cone is a limit relative to
  the opposite of `p` (`isRelativeColimitDiagram_iff_isRelativeLimitDiagram_opposite`).
* If the members of a family of diagrams have colimits relative to `p`, then there is a family of
  relative colimit cones (`exists_relativeColimitFamily`).
* A cone of families is a relative colimit if its members are relative colimits
  (`isRelativeColimitDiagram_ihom_of_pointwise`).
* Let `g : T ⟶ S` be a map, and let `f` be a diagram of maps from `T` to `X` over `g`. If its value
  at each vertex of `T` has a colimit relative to `p` over a constant cone, then these colimits
  form a colimit of `f` (`exists_isColimitDiagram_sectionSpace`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Limits (comp_transpose transpose transpose_bijective transpose_evalAtVertex)
open HigherToposTheory (IsColimitDiagram IsRelativeColimitDiagram evalAtVertex oppositeCoconeDiagram
  simplicialLeftCone simplicialLeftConeDiagram simplicialRightCone simplicialRightConeDiagram)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint sectionSpace
  oppositeUnderJoinSimplexIso simplicialJoinInl simplicialJoinInr)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {E K S X : SSet.{u}}

private theorem innerFibration_op (p : X ⟶ S) [InnerFibration p] :
    InnerFibration (opFunctor.map p) :=
  (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))

/-- A cone is a colimit relative to `p` if and only if the opposite cone is a limit relative to the
opposite of `p`. -/
theorem isRelativeColimitDiagram_iff_isRelativeLimitDiagram_opposite (p : X ⟶ S)
    (c : simplicialRightCone K ⟶ X) :
    IsRelativeColimitDiagram p c ↔
      IsRelativeLimitDiagram (opFunctor.map p) (oppositeCoconeDiagram c) := by
  have h : 𝟙 _ ≫ opFunctor.map (simplicialJoinInl K Δ[0]) =
      simplicialJoinInr Δ[0] K.op ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv := by
    rw [Category.id_comp, ← LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine (HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits
    p c).symm.trans ?_
  refine (HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp p c).trans ?_
  refine Iff.trans ?_ (isRelativeLimitDiagram_iff _ _).symm
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms]
  refine (LeanFormalizations.Quasicategories.rlp_monomorphisms_relativeComparison_op_iff
    _ _ _).trans (Iff.trans ?_ ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (HigherToposTheory.simplicialOvercategoryRelativeComparisonIsoShared _ _ _)).symm)
  exact (MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeComparisonIsoOfReindex
      (𝟙 _) (oppositeUnderJoinSimplexIso K ⦋0⦌).inv _ _ h (oppositeCoconeDiagram c)
        (opFunctor.map c) rfl (opFunctor.map p))

/-! ### Opposites of families -/

private instance : PreservesLimits opFunctor.{u} :=
  opEquivalence.toAdjunction.rightAdjoint_preservesLimits

private noncomputable def opFamily (F : K ⊗ E ⟶ X) : K.op ⊗ E.op ⟶ X.op :=
  inv (CartesianMonoidalCategory.prodComparison opFunctor K E) ≫ opFunctor.map F

private theorem whiskerRight_opFamily {K' : SSet.{u}} (a : K' ⟶ K) (F : K ⊗ E ⟶ X) :
    opFunctor.map a ▷ E.op ≫ opFamily F = opFamily (a ▷ E ≫ F) := by
  have h : CartesianMonoidalCategory.prodComparison opFunctor K' E ≫ opFunctor.map a ▷ E.op =
      opFunctor.map (a ▷ E) ≫ CartesianMonoidalCategory.prodComparison opFunctor K E :=
    (CartesianMonoidalCategory.prodComparison_natural_whiskerRight opFunctor a).symm
  rw [opFamily, opFamily, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem opFamily_comp (F : K ⊗ E ⟶ X) (p : X ⟶ S) :
    opFamily F ≫ opFunctor.map p = opFamily (F ≫ p) := by
  rw [opFamily, opFamily, Functor.map_comp, Category.assoc]

private theorem sliceLeft_opFamily (F : K ⊗ E ⟶ X) (e : E _⦋0⦌) :
    sliceLeft (opFamily F) (opObjEquiv.symm e) = opFunctor.map (sliceLeft F e) := by
  rw [sliceLeft, sliceLeft, opFamily, Functor.map_comp, ← Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
      ← Functor.map_comp, lift_fst]
    exact (opFunctor.map_id _).symm
  · rw [lift_snd, Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
      ← Functor.map_comp, lift_snd]
    ext d x
    exact opObjEquiv.injective (congrArg (fun f ↦ E.map f e) (Subsingleton.elim _ _))

private theorem opFamily_bijective :
    Function.Bijective (opFamily : (K ⊗ E ⟶ X) → (K.op ⊗ E.op ⟶ X.op)) := by
  let ff : opFunctor.{u}.FullyFaithful := opEquivalence.fullyFaithfulFunctor
  refine ⟨fun F G h ↦ ff.map_injective ((cancel_epi _).1 h), fun F ↦
    ⟨ff.preimage (CartesianMonoidalCategory.prodComparison opFunctor K E ≫ F), ?_⟩⟩
  rw [opFamily, ff.map_preimage, IsIso.inv_hom_id_assoc]

private noncomputable def coneOpIso (K : SSet.{u}) :
    (simplicialRightCone K).op ≅ simplicialLeftCone K.op :=
  oppositeUnderJoinSimplexIso K ⦋0⦌

private theorem diagram_coneOpIso_inv : simplicialLeftConeDiagram.app K.op ≫ (coneOpIso K).inv =
    opFunctor.map (simplicialRightConeDiagram.app K) :=
  (Iso.comp_inv_eq _).2
    (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed K ⦋0⦌).symm

private theorem isRelativeColimitDiagram_iff_op (p : X ⟶ S) (c : simplicialRightCone K ⟶ X) :
    IsRelativeColimitDiagram p c ↔
      IsRelativeLimitDiagram (opFunctor.map p) ((coneOpIso K).inv ≫ opFunctor.map c) :=
  isRelativeColimitDiagram_iff_isRelativeLimitDiagram_opposite p c

private theorem sliceLeft_whiskerRight {K' : SSet.{u}} (a : K' ⟶ K) (F : K ⊗ E ⟶ X) (e : E _⦋0⦌) :
    sliceLeft (a ▷ E ≫ F) e = a ≫ sliceLeft F e := by
  rw [sliceLeft, sliceLeft, lift_whiskerRight_assoc, comp_lift_assoc, SSet.comp_const,
    Category.id_comp, Category.comp_id]

/-! ### Families of relative colimit cones -/

/-- Let `f` be a family of diagrams in `X` and `b` a family of cones in `S` on its image. If each
diagram of the family has a colimit relative to `p` with the given image, then these colimits can be
chosen as a family. -/
theorem exists_relativeColimitFamily (p : X ⟶ S) [InnerFibration p] (f : K ⊗ E ⟶ X)
    (b : simplicialRightCone K ⊗ E ⟶ S)
    (h : f ≫ p = simplicialRightConeDiagram.app K ▷ E ≫ b)
    (h₀ : ∀ e, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = sliceLeft f e ∧ c ≫ p = sliceLeft b e ∧
        IsRelativeColimitDiagram p c) :
    ∃ g : simplicialRightCone K ⊗ E ⟶ X, simplicialRightConeDiagram.app K ▷ E ≫ g = f ∧
      g ≫ p = b ∧ ∀ e, IsRelativeColimitDiagram p (sliceLeft g e) := by
  have := innerFibration_op p
  let τ := coneOpIso K
  have hb : opFamily f ≫ opFunctor.map p =
      simplicialLeftConeDiagram.app K.op ▷ E.op ≫ τ.inv ▷ E.op ≫ opFamily b := by
    rw [opFamily_comp, h, ← comp_whiskerRight_assoc, diagram_coneOpIso_inv, whiskerRight_opFamily]
  have i₀ (T : SSet.{u}) : IsInitial (T ⊗ ((⊥ : E.op.Subcomplex) : SSet.{u})) :=
    Subcomplex.isInitialBot.isInitialObj (tensorLeft T)
  obtain ⟨g', hg₁, hg₂, hg₃, -⟩ := extendsLimitFamilies (opFunctor.map p)
    (⊥ : E.op.Subcomplex).ι (opFamily f) (τ.inv ▷ E.op ≫ opFamily b) hb (fun e ↦ by
      obtain ⟨e, rfl⟩ := opObjEquiv.symm.surjective e
      obtain ⟨c, hc₁, hc₂, hc₃⟩ := h₀ e
      refine ⟨τ.inv ≫ opFunctor.map c, ?_, ?_, (isRelativeColimitDiagram_iff_op p c).1 hc₃⟩
      · rw [← Category.assoc, diagram_coneOpIso_inv, ← Functor.map_comp, hc₁, sliceLeft_opFamily]
      · rw [Category.assoc, ← Functor.map_comp, hc₂, sliceLeft_whiskerRight, sliceLeft_opFamily])
    ((i₀ _).to _) ((i₀ _).hom_ext _ _) ((i₀ _).hom_ext _ _) fun v ↦ (by
      exact (Set.notMem_empty _ v.2).elim)
  obtain ⟨g, hg⟩ := opFamily_bijective.2 (τ.hom ▷ E.op ≫ g')
  have hg' : g' = τ.inv ▷ E.op ≫ opFamily g := by
    rw [hg, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  refine ⟨g, opFamily_bijective.1 ?_, opFamily_bijective.1 ?_, fun e ↦ ?_⟩
  · rw [← whiskerRight_opFamily, ← hg₁, hg', ← comp_whiskerRight_assoc, diagram_coneOpIso_inv]
  · rw [← opFamily_comp, hg, Category.assoc, hg₂, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  · refine (isRelativeColimitDiagram_iff_op p _).2 ?_
    have := hg₃ (opObjEquiv.symm e)
    rwa [hg', sliceLeft_whiskerRight, sliceLeft_opFamily] at this

/-- A cone of families of maps with parameter `E` is a colimit relative to composition with `p` if
its value at each vertex of `E` is a colimit relative to `p`. -/
theorem isRelativeColimitDiagram_ihom_of_pointwise (p : X ⟶ S) [InnerFibration p]
    (c : simplicialRightCone K ⟶ (ihom E).obj X)
    (h : ∀ e : E _⦋0⦌, IsRelativeColimitDiagram p (c ≫ evalAtVertex e X)) :
    IsRelativeColimitDiagram ((ihom E).map p) c := by
  have := innerFibration_op p
  have h' (e : E.op _⦋0⦌) : IsRelativeLimitDiagram (opFunctor.map p)
      (((coneOpIso K).inv ≫ opFunctor.map c ≫ (ihomOpIso E X).hom) ≫ evalAtVertex e X.op) := by
    obtain ⟨e, rfl⟩ := opObjEquiv.symm.surjective e
    rw [Category.assoc, Category.assoc, ihomOpIso_evalAtVertex, ← Functor.map_comp]
    exact (isRelativeColimitDiagram_iff_op p _).1 (h e)
  refine (isRelativeColimitDiagram_iff_op _ c).2
    (isRelativeLimitDiagram_of_isPullback (isPullback_ihomOpIso E p) ?_)
  rw [Category.assoc]
  exact isRelativeLimitDiagram_ihom_of_pointwise _ _ h'

/-! ### Colimits of maps over a base -/

private theorem exists_comp_sectionSpace_fst_iff (p : X ⟶ S) (g : E ⟶ S) (F : K ⊗ E ⟶ X) :
    (∃ f : K ⟶ sectionSpace p g, f ≫ pullback.fst _ _ = transpose F) ↔ F ≫ p = snd _ _ ≫ g := by
  refine (exists_comp_overMappingSpace_fst_iff _).trans ?_
  rw [Category.assoc, ← cancel_epi (β_ K E).hom, SymmetricCategory.symmetry_assoc, ← Category.assoc]
  exact Eq.congr_right (congrArg (· ≫ g) (CartesianMonoidalCategory.braiding_hom_fst K E))

/-- A cone of maps over `g` is a colimit if its value at each vertex is a colimit relative to
`p`. -/
theorem isColimitDiagram_sectionSpace_of_pointwise (p : X ⟶ S) [InnerFibration p] (g : E ⟶ S)
    (c : simplicialRightCone K ⟶ sectionSpace p g)
    (h : ∀ e : E _⦋0⦌, IsRelativeColimitDiagram p (c ≫ pullback.fst _ _ ≫ evalAtVertex e X)) :
    IsColimitDiagram c := by
  have : InnerFibration ((ihom E).map p) := inferInstance
  refine (HigherToposTheory.isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal
    stdSimplex.isTerminalObj₀ (pullback.snd _ _) c).1
      (HigherToposTheory.isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback _ _) c
        (isRelativeColimitDiagram_ihom_of_pointwise p _ fun e ↦ ?_))
  exact (congrArg (IsRelativeColimitDiagram p) (Category.assoc _ _ _)).mpr (h e)

/-- Let `f` be a diagram of maps over `g : E ⟶ S`. If the value of `f` at each vertex `e` has a
colimit relative to `p` that lies over the vertex `g e`, then these colimits are the values of a
colimit of `f`. -/
theorem exists_isColimitDiagram_sectionSpace (p : X ⟶ S) [InnerFibration p] (g : E ⟶ S)
    (f : K ⟶ sectionSpace p g)
    (h : ∀ e : E _⦋0⦌, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = f ≫ pullback.fst _ _ ≫ evalAtVertex e X ∧
        c ≫ p = SSet.const (g.app _ e) ∧ IsRelativeColimitDiagram p c) :
    ∃ c : simplicialRightCone K ⟶ sectionSpace p g, simplicialRightConeDiagram.app K ≫ c = f ∧
      IsColimitDiagram c ∧
        ∀ e : E _⦋0⦌, IsRelativeColimitDiagram p (c ≫ pullback.fst _ _ ≫ evalAtVertex e X) := by
  obtain ⟨F, hF⟩ := transpose_bijective.2 (f ≫ pullback.fst _ _)
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := exists_relativeColimitFamily p F (snd _ _ ≫ g) (by
      rw [(exists_comp_sectionSpace_fst_iff p g F).1 ⟨f, hF.symm⟩, whiskerRight_snd_assoc]
      rfl)
    fun e ↦ by
      obtain ⟨c, hc₁, hc₂, hc₃⟩ := h e
      refine ⟨c, hc₁.trans ?_, hc₂.trans ?_, hc₃⟩
      · rw [← transpose_evalAtVertex, hF, Category.assoc]
      · rw [sliceLeft, lift_snd_assoc, SSet.const_comp]
  obtain ⟨c, hc⟩ := (exists_comp_sectionSpace_fst_iff p g G).2 hG₂
  have hc' (e : E _⦋0⦌) : IsRelativeColimitDiagram p (c ≫ pullback.fst _ _ ≫ evalAtVertex e X) :=
    (congrArg (IsRelativeColimitDiagram p) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hc).trans (transpose_evalAtVertex G e)))).mpr (hG₃ e)
  have := mono_overMappingSpace_fst g p
  refine ⟨c, (cancel_mono (pullback.fst ((ihom E).map p) (functionSpaceDiagramPoint g))).1 ?_,
    isColimitDiagram_sectionSpace_of_pointwise p g c hc', hc'⟩
  rw [Category.assoc]
  exact (congrArg (_ ≫ ·) hc).trans ((comp_transpose _ G).trans ((congrArg transpose hG₁).trans hF))

end HigherAlgebra.Quasicategory
