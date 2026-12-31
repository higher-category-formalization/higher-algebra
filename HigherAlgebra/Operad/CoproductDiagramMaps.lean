module

public import HigherAlgebra.Operad.CoproductDiagramFibers
public import HigherToposTheory.Chapter1.MappingSpaces
import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherToposTheory.Chapter5.LocalObjectLimits
import Mathlib.CategoryTheory.Yoneda

/-!
# The simplicial set of maps to the family of coproduct diagrams

The universal property of the family of coproduct diagrams with values in `C` describes the maps
from `K` to the family over `N(Fin∗)`. We show that it extends to an isomorphism from the simplicial
set of these maps to the simplicial set of diagrams in `C` (`toDiagrams`, `isIso_toDiagrams`). We
also describe the restriction of the maps to the fibers over an object of `N(Fin∗)` in terms of
diagrams (`comp_map_fiberProjection`).
-/

public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Quasicategory (mapsOverSubcomplex nerveFiber nerveFiberι
  functionSpaceVertexEquiv_symm_mapsOverInclusion)
open HigherToposTheory (overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint sectionSpaceHomEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed.ChosenInput

variable {K S : SSet.{u}} (k : K ⟶ FinitePointed.nerve.{u}) (C : SSet.{u})

/-- Evaluation of maps over `S` is a map over `S`. -/
private theorem uncurry_fst_comp (X Y : Over S) :
    uncurry (pullback.fst ((ihom X.left).map Y.hom) (functionSpaceDiagramPoint X.hom)) ≫ Y.hom =
      fst X.left (overMappingSpace X Y) ≫ X.hom :=
  (congrArg (· ≫ Y.hom) (congrArg uncurry (Category.id_comp _).symm)).trans
    (sectionSpaceHomEquiv Y.hom X.hom (overMappingSpace X Y) (𝟙 _)).2

/-- The value of maps from `K` to the family of diagrams in `C` at the pairs of a simplex of `K`
and a compatible family of ordinary elements, as a map to the family of diagrams together with
a family of ordinary elements. -/
private noncomputable def universalInput :
    pullback k (nerveMap projection) ⊗ overMappingSpace (Over.mk k) (family C) ⟶
      pullback (family C).hom (nerveMap projection) :=
  pullback.lift
    (pullback.fst _ _ ▷ _ ≫ uncurry (pullback.fst ((ihom (Over.mk k).left).map (family C).hom)
      (functionSpaceDiagramPoint (Over.mk k).hom))) (fst _ _ ≫ pullback.snd _ _) (by
    rw [Category.assoc, uncurry_fst_comp, ← Category.assoc,
      CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Category.assoc]
    exact congrArg _ pullback.condition)

/-- The map that takes a map over `N(Fin∗)` to the family of diagrams in `C` to the diagram in `C`
that it classifies. -/
noncomputable def toDiagrams : overMappingSpace (Over.mk k) (family C) ⟶
    (ihom (pullback k (nerveMap projection))).obj C :=
  curry (universalInput k C ≫ evaluation C)

private noncomputable def tensorIso (T : SSet.{u}) :
    pullback k (nerveMap projection) ⊗ T ≅ pullback (fst K T ≫ k) (nerveMap projection) where
  hom := pullback.lift (pullback.fst _ _ ▷ T) (fst _ _ ≫ pullback.snd _ _) (by
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
      Category.assoc, pullback.condition])
  inv := lift (pullback.lift (pullback.fst _ _ ≫ fst K T) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)) (pullback.fst _ _ ≫ snd K T)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp

private noncomputable def homEquiv (T : SSet.{u}) :
    (T ⟶ overMappingSpace (Over.mk k) (family C)) ≃
      (T ⟶ (ihom (pullback k (nerveMap projection))).obj C) :=
  (sectionSpaceHomEquiv (family C).hom k T).trans
    ((⟨fun f ↦ Over.homMk f.1 f.2, fun f ↦ ⟨f.left, Over.w f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        _ ≃ (Over.mk (fst K T ≫ k) ⟶ family C)).trans
      ((classify (fst K T ≫ k) C).trans
        (((tensorIso k T).homFromEquiv.symm).trans
          ((ihom.adjunction (pullback k (nerveMap projection))).homEquiv T C))))

/-- Maps over `N(Fin∗)` to the family of diagrams in `C` correspond to diagrams in `C`, also in
families. -/
instance isIso_toDiagrams : IsIso (toDiagrams k C) := by
  refine (isIso_iff_yoneda_map_bijective _).2 fun T ↦ ?_
  convert (homEquiv k C T).bijective using 1
  funext G
  let f : Over.mk (fst K T ≫ k) ⟶ family C :=
    Over.homMk (sectionSpaceHomEquiv (family C).hom k T G).1
      (sectionSpaceHomEquiv (family C).hom k T G).2
  have h : (homEquiv k C T) G = curry ((tensorIso k T).hom ≫ classify (fst K T ≫ k) C f) := rfl
  rw [h, classify_eq_restrict, toDiagrams, ← curry_natural_left, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (fun t ↦ curry (t ≫ evaluation C)) (pullback.hom_ext ?_ ?_)
  · have hf : f.left = K ◁ G ≫ uncurry (pullback.fst ((ihom (Over.mk k).left).map (family C).hom)
        (functionSpaceDiagramPoint (Over.mk k).hom)) := uncurry_natural_left _ _
    simp only [universalInput, tensorIso, restrict, hf, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    exact whisker_exchange_assoc _ _ _
  · simp [universalInput, tensorIso, restrict]

/-- The vertex of the simplicial set of diagrams given by a map `F` over `N(Fin∗)` is the diagram
that `F` classifies. -/
theorem functionSpaceVertexEquiv_symm_toDiagrams
    (F : (overMappingSpace (Over.mk k) (family C)) _⦋0⦌) :
    (functionSpaceVertexEquiv _ C).symm ((toDiagrams k C).app (op ⦋0⦌) F) =
      classify k C (overMappingSpaceVertexEquiv (Over.mk k) (family C) F) := by
  have hF : (overMappingSpaceVertexEquiv (Over.mk k) (family C) F).left =
      lift (𝟙 K) (SSet.const F) ≫ uncurry (pullback.fst ((ihom (Over.mk k).left).map (family C).hom)
        (functionSpaceDiagramPoint (Over.mk k).hom)) :=
    (functionSpaceVertexEquiv_symm_mapsOverInclusion (a := k) (p := (family C).hom)
      (Q := fun _ ↦ True) ⟨F, (HigherToposTheory.mem_fullSubcategory_obj_zero _ F).2 trivial⟩
      ).symm.trans
      (HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app _ _)
  rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app, toDiagrams,
    uncurry_curry, classify_eq_restrict, ← Category.assoc]
  refine congrArg (· ≫ evaluation C) (pullback.hom_ext ?_ ?_)
  · simp only [universalInput, restrict, hF, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  · simp [universalInput, restrict]

/-- Let `g` be a map to the simplicial set of pairs of a simplex of `K` and a compatible family of
ordinary elements that is constant with value `i` in the second component. Restriction along `g`
of the classified diagram is the `i`-th component of the restriction to the fibers over `M`. -/
theorem comp_map_fiberProjection {L : SSet.{u}} (M : FinitePointed.{u})
    (i : ULift.{u} (Fin M.arity)) {g : L ⟶ pullback k (nerveMap projection)}
    (hg : g ≫ pullback.snd _ _ = SSet.const (chosenInputVertex M i))
    {R : overMappingSpace (Over.mk k) (family C) ⟶ (ihom L).obj (nerveFiber (family C).hom M)}
    (hR : R ≫ (ihom L).map (nerveFiberι (family C).hom M) =
      pullback.fst ((ihom (Over.mk k).left).map (family C).hom)
        (functionSpaceDiagramPoint (Over.mk k).hom) ≫
          (pre (g ≫ pullback.fst _ _)).app (family C).left) :
    R ≫ (ihom L).map (fiberProjection C M i) = toDiagrams k C ≫ (pre g).app C := by
  have h₁ := congrArg uncurry hR
  rw [uncurry_natural_right] at h₁
  replace h₁ := h₁.trans (uncurry_pre_app _ _ _)
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_pre_app, toDiagrams, uncurry_curry,
    fiberProjection_eq_evaluation, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ evaluation C) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, fiberInput_fst, h₁]
    simp only [universalInput, Category.assoc, pullback.lift_fst, comp_whiskerRight]
  · rw [Category.assoc, fiberInput_snd]
    simp [universalInput, hg]

end HigherAlgebra.Operad.CoproductDiagrams
