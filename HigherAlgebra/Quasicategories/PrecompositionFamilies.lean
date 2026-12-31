module

public import HigherAlgebra.Quasicategories.Triangles
public import HigherToposTheory.Chapter3.CartesianExponentials
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Precomposition with a family of functors

Let `R : P ⟶ Fun(A, C)` be a family of functors indexed by a simplicial set `P`. Precomposition
with the members of the family sends a functor `G : C ⟶ D` to the family `T ↦ (A ⟶ C ⟶ D)` of
composites of `R(T)` and `G`. This gives a map

`precompFamily R D : Fun(C, D) ⟶ Fun(P, Fun(A, D))`.

The lemmas of this file say that this map is compatible with postcomposition in `D` and with
evaluation at the vertices of `P` and `A`. All these identities are equalities of maps of simplicial
sets.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
  HigherToposTheory
open HigherToposTheory.LocalEquivalences (functionSpaceVertexEquiv_symm_app)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {A P C D D' : SSet.{u}}

/-- Precomposition with the members of a family `R : P ⟶ Fun(A, C)`. -/
noncomputable def precompFamily (R : P ⟶ (ihom A).obj C) (D : SSet.{u}) :
    (ihom C).obj D ⟶ (ihom P).obj ((ihom A).obj D) :=
  curry (curry ((α_ _ _ _).inv ≫ uncurry R ▷ _ ≫ (ihom.ev C).app D))

private theorem uncurry_uncurry_precompFamily (R : P ⟶ (ihom A).obj C) (D : SSet.{u}) :
    uncurry (uncurry (precompFamily R D)) =
      (α_ _ _ _).inv ≫ uncurry R ▷ _ ≫ (ihom.ev C).app D := by
  simp [precompFamily]

private theorem hom_ext₂ {X : SSet.{u}} {f g : X ⟶ (ihom P).obj ((ihom A).obj D)}
    (h : uncurry (uncurry f) = uncurry (uncurry g)) : f = g :=
  uncurry_injective (uncurry_injective h)

private theorem uncurry_uncurry_comp {X Y : SSet.{u}} (f : X ⟶ Y)
    (g : Y ⟶ (ihom P).obj ((ihom A).obj D)) :
    uncurry (uncurry (f ≫ g)) = (A ◁ P ◁ f) ≫ uncurry (uncurry g) := by
  rw [uncurry_natural_left, uncurry_natural_left]

private theorem uncurry_uncurry_map {X : SSet.{u}} (f : X ⟶ (ihom P).obj D)
    (g : D ⟶ (ihom A).obj D') :
    uncurry (uncurry (f ≫ (ihom P).map g)) = (A ◁ uncurry f) ≫ uncurry g := by
  rw [uncurry_natural_right, uncurry_natural_left]

private theorem whiskerLeft_uncurry_ev (R : P ⟶ (ihom A).obj C) (D : SSet.{u}) :
    A ◁ uncurry (precompFamily R D) ≫ (ihom.ev A).app D =
      (α_ _ _ _).inv ≫ uncurry R ▷ _ ≫ (ihom.ev C).app D :=
  (uncurry_eq _).symm.trans (uncurry_uncurry_precompFamily R D)

/-- An arrow of `Fun(A, C)` goes from `F` to `G` if and only if the corresponding map
`A ⊗ Δ[1] ⟶ C` restricts to `F` at `0` and to `G` at `1`. -/
theorem isArrow_functionSpaceVertexEquiv_iff {f : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj C}
    {F G : A ⟶ C} :
    IsArrow f (functionSpaceVertexEquiv A C F) (functionSpaceVertexEquiv A C G) ↔
      SSet.ι₀ ≫ uncurry f = F ∧ SSet.ι₁ ≫ uncurry f = G := by
  have h (t) : lift (𝟙 A) (SSet.const t) ≫ uncurry f = (functionSpaceVertexEquiv A C).symm
      (f.app (op ⦋0⦌) t) := (functionSpaceVertexEquiv_symm_app f t).symm
  have h₀ : SSet.ι₀ = lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h₁ : SSet.ι₁ = lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h₀, h₁, h, h, Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  rfl

/-- Postcomposition with a map `D ⟶ D'`. -/
theorem precompFamily_map_map (R : P ⟶ (ihom A).obj C) (g : D ⟶ D') :
    precompFamily R D ≫ (ihom P).map ((ihom A).map g) = (ihom C).map g ≫ precompFamily R D' := by
  apply hom_ext₂
  rw [uncurry_uncurry_map, uncurry_uncurry_comp, uncurry_uncurry_precompFamily,
    uncurry_eq ((ihom A).map g)]
  have h : C ◁ (ihom C).map g ≫ (ihom.ev C).app D' = (ihom.ev C).app D ≫ g :=
    (ihom.ev C).naturality g
  have h' : A ◁ (ihom A).map g ≫ (ihom.ev A).app D' = (ihom.ev A).app D ≫ g :=
    (ihom.ev A).naturality g
  rw [h', ← Category.assoc, whiskerLeft_uncurry_ev]
  simp only [Category.assoc]
  rw [← h]
  rfl

/-- The value of `precompFamily R D` at `T` is precomposition with `R(T)`. -/
theorem precompFamily_evalAtVertex (R : P ⟶ (ihom A).obj C) (T : P _⦋0⦌) :
    precompFamily R D ≫ evalAtVertex T _ =
      (pre ((functionSpaceVertexEquiv A C).symm (R.app (op ⦋0⦌) T))).app D := by
  apply uncurry_injective
  rw [comp_evalAtVertex, uncurry_natural_left, uncurry_uncurry_precompFamily,
    functionSpaceVertexEquiv_symm_app]
  erw [uncurry_pre _ D]
  rfl

/-- The value of the functors of the family `precompFamily R D` at a vertex of `A`. -/
theorem precompFamily_map_evalAtVertex (R : P ⟶ (ihom A).obj C) (a : A _⦋0⦌) :
    precompFamily R D ≫ (ihom P).map (evalAtVertex a D) =
      (pre (R ≫ evalAtVertex a C)).app D := by
  apply uncurry_injective
  rw [uncurry_natural_right, comp_evalAtVertex, uncurry_uncurry_precompFamily, comp_evalAtVertex]
  erw [uncurry_pre _ D]
  rfl

/-- The vertex of a function space given by a map `g`, written with the constant family. -/
theorem yonedaEquiv_curry_fst (g : A ⟶ C) :
    SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ g)) = functionSpaceVertexEquiv A C g := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_curry]
  have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (by
    simpa only [hδ, Category.id_comp] using
      LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint g Δ[0] :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A C g)) = _).symm

private theorem precompFamily_app_id (R : P ⟶ (ihom A).obj C) :
    (precompFamily R C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (𝟙 C)) =
      functionSpaceVertexEquiv _ _ R := by
  rw [← yonedaEquiv_curry_fst, ← yonedaEquiv_curry_fst]
  refine (yonedaEquiv_comp _ _).symm.trans (congrArg _ (hom_ext₂ ?_))
  rw [uncurry_uncurry_comp, uncurry_uncurry_precompFamily, uncurry_curry, uncurry_natural_left]
  have h : C ◁ curry (fst C (Δ[0] : SSet.{u}) ≫ 𝟙 C) ≫ (ihom.ev C).app C =
      fst C (Δ[0] : SSet.{u}) ≫ 𝟙 C := by
    rw [← uncurry_eq, uncurry_curry]
  change (α_ _ _ _).inv ≫ uncurry R ▷ _ ≫
    C ◁ curry (fst C (Δ[0] : SSet.{u}) ≫ 𝟙 C) ≫ (ihom.ev C).app C = _
  rw [h]
  rfl

/-- The family which `precompFamily R D` assigns to a functor `F : C ⟶ D`. -/
theorem precompFamily_app (R : P ⟶ (ihom A).obj C) (F : C ⟶ D) :
    (precompFamily R D).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F) =
      functionSpaceVertexEquiv _ _ (R ≫ (ihom A).map F) := by
  have h : functionSpaceVertexEquiv _ _ F =
      ((ihom C).map F).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (𝟙 C)) := by
    rw [functionSpaceVertexEquiv_post, Category.id_comp]
  rw [h]
  change ((ihom C).map F ≫ precompFamily R D).app (op ⦋0⦌) _ = _
  rw [← precompFamily_map_map]
  change ((ihom P).map _).app (op ⦋0⦌) ((precompFamily R C).app (op ⦋0⦌) _) = _
  rw [precompFamily_app_id, functionSpaceVertexEquiv_post]

/-- The value of `precompFamily R D` at `T` and `a` is evaluation at the object `R(T)(a)`. -/
theorem precompFamily_evalAtVertex_evalAtVertex (R : P ⟶ (ihom A).obj C) (T : P _⦋0⦌)
    (a : A _⦋0⦌) : precompFamily R D ≫ evalAtVertex T _ ≫ evalAtVertex a D =
      evalAtVertex ((R ≫ evalAtVertex a C).app _ T) D := by
  rw [← Category.assoc, precompFamily_evalAtVertex, SliceClassification.pre_evaluation]
  congr 1
  rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  rfl

end HigherAlgebra.Quasicategories
