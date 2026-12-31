module

public import HigherAlgebra.Excision.NExcisive
public import HigherAlgebra.Excision.NExcisive.JoinCubes
import HigherAlgebra.Excision.NExcisive.CartesianReplacement
import HigherAlgebra.Localization.InvertedRetracts
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange

/-!
# One step of the excisive approximation

Let `C` have finite colimits and a final object, and let `J` be a join cube of `C`: a cube of
endofunctors that is the identity at the empty set. For a functor `F : C ⟶ D`, the cube
`T ↦ F(J_T)` has a Cartesian replacement with the same values at the nonempty subsets `T`. Its value
at the empty set is a functor `F'` with an arrow `F ⟶ F'`. We call this arrow a step of the
approximation (`IsApproximationStep`) and prove two facts.

* Let `G` be a functor that sends strongly cocartesian cubes to Cartesian cubes. Then `G` inverts
  the step (`IsApproximationStep.isEquivalenceEdge_representedEdge`). For this we apply the step to
  the cube `J`. The arrow `F(J) ⟶ F'(J)` factors through the Cartesian replacement of `F(J)`. The
  Cartesian cube `G(J)` inverts the first factor, and the second factor is an equivalence at the
  empty set.
* For every strongly cocartesian cube `X`, the arrow `F(X) ⟶ F'(X)` factors through a Cartesian cube
  (`IsApproximationStep.exists_isTriangle`). This cube is the Cartesian replacement of `F(X)`. It
  has an arrow to `F'(X)` because there are arrows `X_{T ∪ U} ⟶ J_T(X_U)` for a strongly
  cocartesian cube `X`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Localization HigherAlgebra.Quasicategories
open HigherToposTheory.FilteredDiagonalBaseChange (admitsFiniteColimits_op_ihom)
open HigherToposTheory.LocalEquivalences (representedEdge)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits
  admitsFiniteLimits_iff_exists_isLimitDiagram)
open HigherToposTheory.UniversalToposSheafMorphisms (isEquivalenceEdge_const
  IsEquivalenceEdge.comp_functor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S : Type u} {A C D D' : SSet.{u}}
  {J : nerve (Set S) ⟶ (ihom C).obj C} {F : C ⟶ D}

/-- An arrow `η` from the cube `T ↦ F(J_T)` to a Cartesian cube `Z` whose values at the nonempty
subsets are equivalences. -/
structure IsStepReplacement (J : nerve (Set S) ⟶ (ihom C).obj C) (F : C ⟶ D)
    (Z : nerve (Set S) ⟶ (ihom C).obj D)
    (η : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj ((ihom C).obj D)) : Prop where
  isCartesianCube : IsCartesianCube Z
  isArrow : IsArrow η (functionSpaceVertexEquiv _ _ (J ≫ (ihom C).map F))
    (functionSpaceVertexEquiv _ _ Z)
  isEquivalenceEdge (T : Set S) (hT : T.Nonempty) :
    IsEquivalenceEdge (η ≫ evalAtVertex (nerveVertex T) _)

/-- An arrow `θ` from `F` to `F'` is a step of the approximation if it is the value at the empty set
of an arrow from the cube `T ↦ F(J_T)` to a Cartesian cube which is an equivalence at the nonempty
subsets. So `F'` is the limit of the functors `F(J_T)` over the nonempty subsets `T`. -/
@[expose] def IsApproximationStep (J : nerve (Set S) ⟶ (ihom C).obj C) (F : C ⟶ D)
    (θ : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj D) : Prop :=
  ∃ Z η, IsStepReplacement J F Z η ∧ η ≫ evalAtVertex (nerveVertex ∅) _ = θ

variable [D.Quasicategory]

omit [D.Quasicategory] in
private theorem comp_ihom_map_app_empty (hJ : IsJoinCube J) (F : C ⟶ D) :
    (J ≫ (ihom C).map F).app (op ⦋0⦌) (nerveVertex ∅) = functionSpaceVertexEquiv C D F := by
  change ((ihom C).map F).app _ (J.app _ _) = _
  rw [hJ.empty, functionSpaceVertexEquiv_post, Category.id_comp]

/-- If `D` has finite limits, then every functor `F : C ⟶ D` is the source of a step. -/
theorem IsJoinCube.exists_isApproximationStep [Finite S] (hJ : IsJoinCube J)
    (hD : AdmitsFiniteLimits D) (F : C ⟶ D) : ∃ (F' : C ⟶ D) (θ : _),
      IsArrow θ (functionSpaceVertexEquiv C D F) (functionSpaceVertexEquiv C D F') ∧
        IsApproximationStep J F θ := by
  obtain ⟨Z, η, hZ, hη, h⟩ := exists_isCartesianCube (admitsFiniteColimits_op_ihom C D hD)
    (J ≫ (ihom C).map F)
  refine ⟨(functionSpaceVertexEquiv C D).symm (Z.app _ (nerveVertex ∅)), _, ?_,
    Z, η, ⟨hZ, hη, h⟩, rfl⟩
  have h' := hη.map (evalAtVertex (nerveVertex ∅) _)
  rwa [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv,
    comp_ihom_map_app_empty hJ, ← (functionSpaceVertexEquiv C D).apply_symm_apply
      (Z.app _ (nerveVertex ∅))] at h'

/-- Postcomposition with a functor `g` preserves steps if `g` preserves Cartesian cubes. -/
theorem IsApproximationStep.postcomp [Finite S] [D'.Quasicategory] (hD : AdmitsFiniteLimits D)
    {θ : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj D} (h : IsApproximationStep J F θ) {g : D ⟶ D'}
    (hg : ∀ Z : nerve (Set S) ⟶ D, IsCartesianCube Z → IsCartesianCube (Z ≫ g)) :
    IsApproximationStep J (F ≫ g) (θ ≫ (ihom C).map g) := by
  obtain ⟨Z, η, hη, rfl⟩ := h
  refine ⟨Z ≫ (ihom C).map g, η ≫ (ihom _).map ((ihom C).map g),
    ⟨.of_evalAtVertex fun c ↦ ?_, ?_, fun T hT ↦ ?_⟩, ?_⟩
  · rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    exact hg _ (hη.isCartesianCube.comp_evalAtVertex hD c)
  · have h := hη.isArrow.map ((ihom _).map ((ihom C).map g))
    rwa [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post, Category.assoc,
      ← Functor.map_comp] at h
  · rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    exact IsEquivalenceEdge.comp_functor (hη.isEquivalenceEdge T hT) _
  · rw [Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex]

section Factorization

variable {R : nerve (Set S) ⟶ (ihom A).obj C}
  {f : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj ((ihom (nerve (Set S))).obj
    ((ihom A).obj C))}
  {Z : nerve (Set S) ⟶ (ihom C).obj D}
  {η : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj ((ihom C).obj D)}
  {Y : nerve (Set S) ⟶ (ihom A).obj D}
  {ζ : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj ((ihom A).obj D)}

/-- The data of a step give an arrow from a Cartesian replacement of `T ↦ F(R_T)` to a cube of
cubes. -/
private theorem exists_factorization [Finite S] (hD : AdmitsFiniteLimits D)
    (hf : IsUnionArrow J R f) (hη : IsStepReplacement J F Z η)
    (hζ : IsArrow ζ (functionSpaceVertexEquiv _ _ (R ≫ (ihom A).map F))
      (functionSpaceVertexEquiv _ _ Y))
    (hζ' : ∀ T : Set S, T.Nonempty → IsEquivalenceEdge (ζ ≫ evalAtVertex (nerveVertex T) _)) :
    ∃ m μ, IsArrow m (functionSpaceVertexEquiv _ _ (unionFamily S ≫ (ihom _).map Y))
        (functionSpaceVertexEquiv _ _ (Z ≫ precompFamily R D)) ∧
      IsTriangle (ζ ≫ precompFamily (unionFamily S) _) m μ ∧
      IsTriangle (f ≫ (ihom _).map ((ihom _).map ((ihom A).map F)))
        (η ≫ (ihom _).map (precompFamily R D)) μ := by
  have ha := hζ.map (precompFamily (unionFamily S) _)
  rw [precompFamily_app, precompFamily_app] at ha
  have hb := hf.isArrow.map ((ihom _).map ((ihom _).map ((ihom A).map F)))
  rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post, Category.assoc,
    ← Functor.map_comp, Category.assoc, precompFamily_map_map] at hb
  have hc := hη.isArrow.map ((ihom _).map (precompFamily R D))
  rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post, Category.assoc] at hc
  obtain ⟨μ, hμ, hbc⟩ := exists_isTriangle hb hc
  have hZ : IsCartesianCube (Z ≫ precompFamily R D) := by
    refine .of_evalAtVertex fun T ↦ .of_evalAtVertex fun a ↦ ?_
    rw [Category.assoc, Category.assoc, precompFamily_evalAtVertex_evalAtVertex]
    exact hη.isCartesianCube.comp_evalAtVertex hD _
  have hU (U : Set S) (hU : U.Nonempty) : IsEquivalenceEdge
      ((ζ ≫ precompFamily (unionFamily S) _) ≫ evalAtVertex (nerveVertex U) _) := by
    rw [Category.assoc, precompFamily_evalAtVertex, unionFamily_app,
      isEquivalenceEdge_iff_pointwise]
    intro T
    obtain ⟨T, rfl⟩ := nerveVertex_surjective T
    rw [← comp_evalAtVertex, Category.assoc, SliceClassification.pre_evaluation]
    exact hζ' (U ∪ T) (hU.mono Set.subset_union_left)
  obtain ⟨m, hm, t⟩ := exists_isTriangle_of_isEquivalenceEdge_representedEdge ha hμ
    (hZ.isEquivalenceEdge_representedEdge hU)
  exact ⟨m, μ, hm, t, hbc⟩

private theorem precompFamily_unionFamily_evalAtVertex_empty (X : SSet.{u}) :
    precompFamily (unionFamily S) X ≫ evalAtVertex (nerveVertex ∅) _ = 𝟙 _ := by
  rw [precompFamily_evalAtVertex, unionFamily_app, nerveMap_unionMap_empty, pre_id]
  rfl

private theorem precompFamily_unionFamily_map_evalAtVertex_empty (X : SSet.{u}) :
    precompFamily (unionFamily S) X ≫ (ihom _).map (evalAtVertex (nerveVertex ∅) _) = 𝟙 _ := by
  rw [precompFamily_map_evalAtVertex, unionFamily_comp_evalAtVertex, nerveMap_unionMap_empty,
    pre_id]
  rfl

/-- The factorization at `U = ∅`: the arrow `θ`, restricted along `R`, factors through every
Cartesian replacement of `T ↦ F(R_T)`. -/
private theorem isTriangle_evalAtVertex_empty (hf : IsUnionArrow J R f)
    {m μ : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj ((ihom (nerve (Set S))).obj
      ((ihom A).obj D))}
    (h₁ : IsTriangle (ζ ≫ precompFamily (unionFamily S) _) m μ)
    (h₂ : IsTriangle (f ≫ (ihom _).map ((ihom _).map ((ihom A).map F)))
        (η ≫ (ihom _).map (precompFamily R D)) μ) :
    IsTriangle ζ (m ≫ evalAtVertex (nerveVertex ∅) _)
      ((η ≫ evalAtVertex (nerveVertex ∅) _) ≫ precompFamily R D) := by
  have h₁' := h₁.map (evalAtVertex (nerveVertex ∅) _)
  rw [Category.assoc, precompFamily_unionFamily_evalAtVertex_empty, Category.comp_id] at h₁'
  have h₂' := h₂.map (evalAtVertex (nerveVertex ∅) _)
  rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hf.empty, SSet.const_comp,
    Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc] at h₂'
  exact h₁'.of_const h₂'

omit [D.Quasicategory] in
private theorem isArrow_evalAtVertex_empty
    {m : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj ((ihom (nerve (Set S))).obj
      ((ihom A).obj D))} {F' : C ⟶ D}
    (hF' : Z.app (op ⦋0⦌) (nerveVertex ∅) = functionSpaceVertexEquiv C D F')
    (hm : IsArrow m (functionSpaceVertexEquiv _ _ (unionFamily S ≫ (ihom _).map Y))
        (functionSpaceVertexEquiv _ _ (Z ≫ precompFamily R D))) :
    IsArrow (m ≫ evalAtVertex (nerveVertex ∅) _) (functionSpaceVertexEquiv _ _ Y)
      (functionSpaceVertexEquiv _ _ (R ≫ (ihom A).map F')) := by
  have h := hm.map (evalAtVertex (nerveVertex ∅) _)
  rw [← precompFamily_app, evalAtVertex_app_functionSpaceVertexEquiv] at h
  rw [← precompFamily_app, ← hF']
  refine ⟨h.1.trans ?_, h.2⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (precompFamily_unionFamily_evalAtVertex_empty ((ihom A).obj D)) (op ⦋0⦌)) _

end Factorization

/-- For the cube `J` itself, the arrow from the Cartesian cube of a step to the cube `T ↦ F'(J_T)`
is an equivalence at the empty set. -/
private theorem isEquivalenceEdge_evalAtVertex_empty [Finite S] [C.Quasicategory]
    (hJ : IsJoinCube J) {Z : nerve (Set S) ⟶ (ihom C).obj D}
    {f : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj ((ihom (nerve (Set S))).obj
      ((ihom C).obj C))} (hf : IsUnionArrow J J f)
    {η : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj ((ihom C).obj D)}
    (hη : IsStepReplacement J F Z η)
    {m μ : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj ((ihom (nerve (Set S))).obj
      ((ihom C).obj D))}
    (hm : IsArrow m (functionSpaceVertexEquiv _ _ (unionFamily S ≫ (ihom _).map Z))
        (functionSpaceVertexEquiv _ _ (Z ≫ precompFamily J D)))
    (h₁ : IsTriangle (η ≫ precompFamily (unionFamily S) _) m μ)
    (h₂ : IsTriangle (f ≫ (ihom _).map ((ihom _).map ((ihom C).map F)))
        (η ≫ (ihom _).map (precompFamily J D)) μ) :
    IsEquivalenceEdge ((m ≫ evalAtVertex (nerveVertex ∅) _) ≫ evalAtVertex (nerveVertex ∅) _) := by
  have hJD : precompFamily J D ≫ evalAtVertex (nerveVertex ∅) _ = 𝟙 _ := by
    rw [precompFamily_evalAtVertex, hJ.empty, Equiv.symm_apply_apply, pre_id]
    rfl
  let E : (ihom (nerve (Set S))).obj ((ihom (nerve (Set S))).obj ((ihom C).obj D)) ⟶
    (ihom (nerve (Set S))).obj ((ihom C).obj D) := (ihom _).map (evalAtVertex (nerveVertex ∅) _)
  have h₁' : IsTriangle η (m ≫ E) (μ ≫ E) := by
    have h := h₁.map E
    rwa [Category.assoc, precompFamily_unionFamily_map_evalAtVertex_empty, Category.comp_id] at h
  have h₂' : IsTriangle ((f ≫ (ihom _).map (evalAtVertex (nerveVertex ∅) _)) ≫
      (ihom _).map ((ihom C).map F)) η (μ ≫ E) := by
    have h := h₂.map E
    rwa [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hJD,
      ihom_map_comp_evalAtVertex, Functor.map_comp, ← Category.assoc, CategoryTheory.Functor.map_id,
      Category.comp_id] at h
  have hm' := hm.map E
  rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post, Category.assoc,
    Category.assoc, ihom_map_comp_evalAtVertex, hJD, Category.comp_id, ← Category.assoc,
    unionFamily_comp_evalAtVertex, nerveMap_unionMap_empty, Category.id_comp] at hm'
  have key : IsEquivalenceEdge (m ≫ E) :=
    hη.isCartesianCube.isEquivalenceEdge_of_nonempty hη.isCartesianCube hm' fun T hT ↦ by
      have hT' := hη.isEquivalenceEdge T hT
      refine (h₁'.map (evalAtVertex (nerveVertex T) _)).isEquivalenceEdge_right hT'
        ((h₂'.map (evalAtVertex (nerveVertex T) _)).isEquivalenceEdge_comp ?_ hT')
      exact IsEquivalenceEdge.comp_functor
        (IsEquivalenceEdge.comp_functor (hJ.isEquivalenceEdge_unionArrow hf) _) _
  have h := IsEquivalenceEdge.comp_functor key (evalAtVertex (nerveVertex ∅) _)
  rwa [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc] at h

variable [Finite S] [C.Quasicategory]

/-- A step from `F` is inverted by every functor `G` that sends the strongly cocartesian cubes to
Cartesian cubes. -/
theorem IsApproximationStep.isEquivalenceEdge_representedEdge (hJ : IsJoinCube J)
    (hD : AdmitsFiniteLimits D) {θ : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj D}
    (h : IsApproximationStep J F θ) {G : C ⟶ D} (hG : IsCubeExcisive S G) :
    IsEquivalenceEdge (representedEdge (functionSpaceVertexEquiv C D G) θ) := by
  obtain ⟨Z, η, hη, rfl⟩ := h
  obtain ⟨f, hf⟩ := hJ.exists_isUnionArrow (R := J) hJ.isStronglyCocartesianCube
  obtain ⟨m, μ, hm, h₁, h₂⟩ := exists_factorization hD hf hη hη.isArrow hη.isEquivalenceEdge
  refine isEquivalenceEdge_representedEdge_of_retraction (i := precompFamily J D)
    (r := evalAtVertex (nerveVertex ∅) _) ?_ (isTriangle_evalAtVertex_empty hf h₁ h₂)
    (isEquivalenceEdge_evalAtVertex_empty hJ hf hη hm h₁ h₂) ?_
  · rw [precompFamily_evalAtVertex, hJ.empty, Equiv.symm_apply_apply, pre_id]
    rfl
  · rw [precompFamily_app]
    refine IsCartesianCube.isEquivalenceEdge_representedEdge (.of_evalAtVertex fun c ↦ ?_)
      hη.isEquivalenceEdge
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    exact hG _ (hJ.isStronglyCocartesianCube c)

/-- Let `θ` be a step from `F` to `F'` and let `X` be a strongly cocartesian cube. Then the arrow
from `F(X)` to `F'(X)` factors through a Cartesian cube. -/
theorem IsApproximationStep.exists_isTriangle (hJ : IsJoinCube J)
    (hD : AdmitsFiniteLimits D) {θ : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj D}
    (h : IsApproximationStep J F θ) {F' : C ⟶ D}
    (hθ : IsArrow θ (functionSpaceVertexEquiv C D F) (functionSpaceVertexEquiv C D F'))
    {X : nerve (Set S) ⟶ C} (hX : IsStronglyCocartesianCube X) :
    ∃ (Y : nerve (Set S) ⟶ D) (ζ κ : _), IsCartesianCube Y ∧
      IsArrow ζ (functionSpaceVertexEquiv _ _ (X ≫ F)) (functionSpaceVertexEquiv _ _ Y) ∧
      IsArrow κ (functionSpaceVertexEquiv _ _ Y) (functionSpaceVertexEquiv _ _ (X ≫ F')) ∧
      IsTriangle ζ κ (θ ≫ (pre X).app D) := by
  let c : C ⟶ (ihom (Δ[0] : SSet.{u})).obj C := curry (CartesianMonoidalCategory.snd _ _)
  have hc (a) : c ≫ evalAtVertex a C = 𝟙 C := by
    rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]
  let a : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let R := X ≫ c
  have hR (a) : R ≫ evalAtVertex a C = X := by rw [Category.assoc, hc, Category.comp_id]
  obtain ⟨f, hf⟩ := hJ.exists_isUnionArrow (R := R) fun a ↦ (hR a).symm ▸ hX
  obtain ⟨Z, η, hη, rfl⟩ := h
  obtain ⟨Y, ζ, hY, hζ, hζ'⟩ := exists_isCartesianCube (admitsFiniteColimits_op_ihom _ D hD)
    (R ≫ (ihom _).map F)
  obtain ⟨m, μ, hm, h₁, h₂⟩ := exists_factorization hD hf hη hζ hζ'
  have hF (F : C ⟶ D) : (R ≫ (ihom _).map F) ≫ evalAtVertex a D = X ≫ F := by
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hR]
  have hF' : Z.app (op ⦋0⦌) (nerveVertex ∅) = functionSpaceVertexEquiv C D F' := by
    rw [← hθ.2, (hη.isArrow.map (evalAtVertex (nerveVertex ∅) _)).2,
      evalAtVertex_app_functionSpaceVertexEquiv]
  have hκ := (isArrow_evalAtVertex_empty (F' := F') hF' hm).map ((ihom _).map (evalAtVertex a D))
  have hζ'' := hζ.map ((ihom _).map (evalAtVertex a D))
  have t := (isTriangle_evalAtVertex_empty hf h₁ h₂).map ((ihom _).map (evalAtVertex a D))
  rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post, hF] at hκ hζ''
  rw [Category.assoc _ (precompFamily R D), precompFamily_map_evalAtVertex, hR] at t
  exact ⟨_, _, _, hY.comp_evalAtVertex hD a, hζ'', hκ, t⟩

end HigherAlgebra.Excision
