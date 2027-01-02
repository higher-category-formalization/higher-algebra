module

public import HigherAlgebra.Operad.AlgebraOperadFibration
public import HigherAlgebra.Operad.CommutativeAlgebraInitial
public import HigherAlgebra.Quasicategory.MappingSpaceOver
public import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.FinitePointed.SmashLaws
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.BifunctorEdges
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.InitialObjects
import HigherAlgebra.Pointed.ZeroMorphism
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.GeometricHomotopyMappingSpaces
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.ProductEdges
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter7.HypercoverFiniteRefinement
import LeanFormalizations.Quasicategories.MappingSpacesKan
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The symmetric monoidal ∞-category of commutative algebras

Let `p : C ⟶ N(Fin∗)` be a symmetric monoidal ∞-category (a coCartesian fibration of ∞-operads).
This module constructs the symmetric monoidal ∞-category `π : A ⟶ N(Fin∗)` of commutative algebras
in `C` via the universal algebra family over the smash product bifunctor on `N(Fin∗)`, identifies
its fiber `E = A_{⟨1⟩}` strictly with `algebraSubcomplex (𝟙 N(Fin∗)) p`, constructs the coherent
algebra functor `L : E ⊗ N(Fin∗) ⟶ A`, and proves that objects of `A` over `⟨0⟩` are initial in
`A` (making `A` a unital ∞-operad).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.FinitePointed
  HigherAlgebra.Quasicategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad.SmashPattern (baseMap)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory
  mem_fullSubcategory_obj_zero nerveEdge nerveProdComparison nerveVertex overMappingSpace
  overMappingSpaceVertexEquiv range_le_fullSubcategory_of_vertices)
open HigherToposTheory.HypercoverFiniteRefinement (rcurry runcurry runcurry_comp_ihom
  runcurry_comp_left runcurry_injective runcurry_rcurry)
open LeanFormalizations.Quasicategories (IsInitial functionSpaceDiagramPoint
  isIso_toKanHomotopyCategory_map_iff_of_kan
  isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map rightMappingSpace
  rightMappingSpaceMap rightMappingSpace_kanComplex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraCoproducts

/-! ### Shared simplicial and smash-product helpers -/

/-- Smashing with `⟨1⟩` on the left is strictly the identity on `N(Fin∗)`. -/
private theorem lift_const_one_baseMap_smash :
    lift (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) (𝟙 FinitePointed.nerve.{u}) ≫
      baseMap smashFunctor.{u} = 𝟙 FinitePointed.nerve.{u} := by
  have h := congrArg (fun F : FinitePointed.{u} ⥤ FinitePointed.{u} ↦ nerveMap F)
    smashFunctor_strict.{u}.2.1
  refine Eq.trans ?_ h
  ext n s
  change (nerveMap smashFunctor.{u}).app n ((nerveProdComparison _ _).app n
      ((SSet.const (nerveVertex (FinitePointed.obj.{u} 1))).app n s, s)) = _
  erw [HigherToposTheory.nerveProdComparison_app]
  rfl

/-- Smashing with `⟨1⟩` on the right is strictly the identity on `N(Fin∗)`. -/
private theorem lift_id_const_one_baseMap_smash :
    lift (𝟙 FinitePointed.nerve.{u}) (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫
      baseMap smashFunctor.{u} = 𝟙 FinitePointed.nerve.{u} := by
  have h := congrArg (fun F : FinitePointed.{u} ⥤ FinitePointed.{u} ↦ nerveMap F)
    smashFunctor_strict.{u}.2.2
  refine Eq.trans ?_ h
  ext n s
  change (nerveMap smashFunctor.{u}).app n ((nerveProdComparison _ _).app n
      (s, (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))).app n s)) = _
  erw [HigherToposTheory.nerveProdComparison_app]
  rfl

/-- The constant 1-simplex at `nerveVertex M` equals the nerve edge of `𝟙 M`. -/
theorem const_nerveVertex_eq_nerveEdge_id (M : FinitePointed.{u}) :
    (SSet.const (nerveVertex M) : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) =
      nerveEdge (𝟙 M) := by
  let v : FinitePointed.nerve.{u} _⦋0⦌ := nerveVertex M
  have h : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) =
      stdSimplex.σ 0 ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_σ_comp]
  change (FinitePointed.nerve.{u}).σ 0 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm v)) =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (𝟙 M)))
  rw [Equiv.apply_symm_apply]
  exact (nerve.σ₀_mk₀_eq M).trans (Equiv.apply_symm_apply _ _).symm

/-- Every edge of a simplicial set is coCartesian for the identity morphism. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge (𝟙 X) e :=
  (IsCocartesianFibration.left_eq_univ_of_isIso (p := 𝟙 X)).ge (Set.mem_univ _)

/-- The smash base map sends a pair of nerve edges to the nerve edge of their smash product. -/
theorem baseMap_lift_nerveEdge {A B C D : FinitePointed.{u}} (f : A ⟶ B) (g : C ⟶ D) :
    lift (nerveEdge f) (nerveEdge g) ≫ baseMap smashFunctor.{u} =
      nerveEdge (smashFunctor.map (CategoryTheory.Prod.mkHom f g)) := by
  rw [baseMap, ← Category.assoc, ← nerveEdge_comp_nerveMap]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, HigherToposTheory.nerveProdComparison_app]
  exact ComposableArrows.ext₁ rfl rfl (by
    change CategoryTheory.Prod.mkHom f g = 𝟙 _ ≫ CategoryTheory.Prod.mkHom f g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])

/-- The nerve of `smashFunctor` is a bifunctor of ∞-operads. -/
theorem isOperadBifunctor_baseMap_smash :
    IsOperadBifunctor (baseMap smashFunctor.{u}) (𝟙 FinitePointed.nerve.{u})
      (𝟙 FinitePointed.nerve.{u}) (𝟙 FinitePointed.nerve.{u}) (baseMap smashFunctor.{u}) := by
  refine ⟨by simp, fun α β hα hβ ↦ ?_⟩
  obtain ⟨⟨M, M', f, hf, hfi⟩, _⟩ := hα
  obtain ⟨⟨N, N', g, hg, hgi⟩, _⟩ := hβ
  rw [Category.comp_id] at hf hg
  subst hf hg
  refine ⟨⟨_, _, smashFunctor.map (CategoryTheory.Prod.mkHom f g), ?_, ?_⟩,
    isCocartesianEdge_id _⟩
  · rw [Category.comp_id]
    exact baseMap_lift_nerveEdge f g
  · exact isInert_map_of_smash smashFunctor (fun _ _ ↦ rfl)
      (fun f' g' i j ↦ smashFunctor_map_pair f' g' i j) f g hfi hgi

/-! ### The commutative algebra ∞-operad structure -/

/-- The data of the symmetric monoidal ∞-category of commutative algebras in `C`, together with
its universal evaluation family, the strict identification of its fiber over `⟨1⟩` with
`algebraSubcomplex (𝟙 N(Fin∗)) p`, and the coherent algebra functor `L : E ⊗ N(Fin∗) ⟶ A`. -/
structure CommutativeAlgebraOperad {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) where
  /-- The total space of `CAlg(C)^⊗`. -/
  total : SSet.{u}
  /-- The total space is a quasicategory. -/
  quasicategory : total.Quasicategory
  /-- The structure map `CAlg(C)^⊗ ⟶ N(Fin∗)`. -/
  proj : total ⟶ FinitePointed.nerve.{u}
  /-- The universal evaluation family `CAlg(C)^⊗ ⊗ N(Fin∗) ⟶ C`. -/
  eval : total ⊗ FinitePointed.nerve.{u} ⟶ C
  /-- Universal property of `eval`. -/
  universal : IsUniversalAlgebraFamily (𝟙 FinitePointed.nerve.{u}) p (baseMap smashFunctor.{u}) p
    proj eval
  /-- `proj` is an ∞-operad. -/
  isInfinityOperad : IsInfinityOperad proj
  /-- `proj` is a coCartesian fibration. -/
  isCocartesianFibration : IsCocartesianFibration proj
  /-- Strict isomorphism between the fiber over `⟨1⟩` and `algebraSubcomplex (𝟙 N(Fin∗)) p`. -/
  fiberOneIso : nerveFiber proj (FinitePointed.obj 1) ≅
    (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u})
  /-- Compatibility of `fiberOneIso` with `eval`. -/
  fiberOneIso_eval :
    (fiberOneIso.hom ≫ mapsOverInclusion (𝟙 _) p (IsOperadMap (𝟙 _) p)) =
      curry ((β_ FinitePointed.nerve.{u} _).hom ≫
        (nerveFiberι proj (FinitePointed.obj 1) ▷ FinitePointed.nerve.{u}) ≫ eval)
  /-- The coherent algebra functor `E ⊗ N(Fin∗) ⟶ CAlg(C)^⊗`. -/
  coherent : nerveFiber proj (FinitePointed.obj 1) ⊗ FinitePointed.nerve.{u} ⟶ total
  /-- `coherent` lies over the projection to `N(Fin∗)`. -/
  coherent_proj : coherent ≫ proj = snd _ _
  /-- Evaluating `coherent` gives the smashed evaluation family. -/
  coherent_eval : coherent ▷ FinitePointed.nerve.{u} ≫ eval =
    (α_ _ _ _).hom ≫ (nerveFiber proj (FinitePointed.obj 1) ◁ baseMap smashFunctor.{u}) ≫
      (nerveFiberι proj (FinitePointed.obj 1) ▷ FinitePointed.nerve.{u}) ≫ eval

attribute [instance] CommutativeAlgebraOperad.quasicategory

namespace CommutativeAlgebraOperad

variable {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}} (D : CommutativeAlgebraOperad p)

/-- The underlying ∞-category `E = CAlg(C)^⊗_{⟨1⟩}`. -/
noncomputable abbrev fiber : SSet.{u} := nerveFiber D.proj (FinitePointed.obj 1)

/-- The inclusion of the fiber `E ⟶ CAlg(C)^⊗`. -/
noncomputable abbrev fiberι : D.fiber ⟶ D.total := nerveFiberι D.proj (FinitePointed.obj 1)

/-- Every vertex of `D.fiber` maps to a vertex of `D.total` over `⟨1⟩`. -/
theorem fiberι_proj (u : D.fiber _⦋0⦌) :
    D.proj.app (op ⦋0⦌) (D.fiberι.app (op ⦋0⦌) u) = ComposableArrows.mk₀ (FinitePointed.obj 1) :=
  ConcreteCategory.congr_hom
    (congr_app (pullback.condition (f := D.proj)
      (g := (SSet.const (nerveVertex (FinitePointed.obj.{u} 1)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}))) (op ⦋0⦌)) u

/-- The fiber `E = CAlg(C)^⊗_{⟨1⟩}` is a quasicategory. -/
theorem fiber_quasicategory : D.fiber.Quasicategory := by
  have : InnerFibration D.proj :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory D.proj).2 inferInstance
  let c1 : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
  have : InnerFibration (pullback.snd D.proj c1) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback D.proj c1)
      (mem_innerFibrations D.proj))
  exact quasicategory_of_innerFibration (pullback.snd D.proj c1)

/-- Evaluation at `⟨1⟩`, giving the forgetful functor `U : CAlg(C)^⊗ ⟶ C`. -/
noncomputable def evalOne : D.total ⟶ C :=
  lift (𝟙 D.total) (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫ D.eval

/-- `evalOne` commutes with the projections to `N(Fin∗)`. -/
@[reassoc]
theorem evalOne_comp : D.evalOne ≫ p = D.proj := by
  have hlift : lift D.proj (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) =
      D.proj ≫ lift (𝟙 FinitePointed.nerve.{u})
        (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  rw [evalOne, Category.assoc, D.universal.comp_eq, lift_whiskerRight_assoc, Category.id_comp,
    hlift, Category.assoc, lift_id_const_one_baseMap_smash, Category.comp_id]

/-- Evaluating `coherent` at `⟨1⟩` gives the fiber inclusion. -/
theorem coherent_one :
    lift (𝟙 D.fiber) (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫ D.coherent =
      D.fiberι := by
  apply D.universal.hom_ext
  · rw [Category.assoc, D.coherent_proj, lift_snd]
    exact (pullback.condition.trans (SSet.comp_const _ _)).symm
  · rw [comp_whiskerRight_assoc, D.coherent_eval]
    have h : lift (𝟙 D.fiber) (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ▷
          FinitePointed.nerve.{u} ≫
          (α_ D.fiber _ _).hom ≫ (D.fiber ◁ baseMap smashFunctor.{u}) =
        𝟙 (D.fiber ⊗ FinitePointed.nerve.{u}) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd]
        have h' : lift (𝟙 D.fiber) (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ▷
              FinitePointed.nerve.{u} ≫ (α_ D.fiber _ _).hom ≫ snd _ _ =
            snd D.fiber _ ≫
              lift (SSet.const (nerveVertex (FinitePointed.obj.{u} 1)))
                (𝟙 FinitePointed.nerve.{u}) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.comp_const]
          · simp only [Category.assoc, associator_hom_snd_snd, whiskerRight_snd, lift_snd,
              Category.comp_id]
        rw [reassoc_of% h', lift_const_one_baseMap_smash, Category.comp_id, Category.id_comp]
    rw [reassoc_of% h]

/-- Evaluating `coherent` via `evalOne` recovers the universal evaluation on `E`. -/
@[reassoc]
theorem coherent_comp_evalOne :
    D.coherent ≫ D.evalOne = (D.fiberι ▷ FinitePointed.nerve.{u}) ≫ D.eval := by
  have h1 : lift D.coherent (D.coherent ≫ SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) =
      lift (𝟙 _) (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫
        (D.coherent ▷ FinitePointed.nerve.{u}) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [evalOne, ← Category.assoc, comp_lift, Category.comp_id, h1, Category.assoc, D.coherent_eval]
  have h : lift (𝟙 (D.fiber ⊗ FinitePointed.nerve.{u}))
        (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫
        (α_ D.fiber _ _).hom ≫ (D.fiber ◁ baseMap smashFunctor.{u}) =
      𝟙 (D.fiber ⊗ FinitePointed.nerve.{u}) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd]
      have h' : lift (𝟙 (D.fiber ⊗ FinitePointed.nerve.{u}))
            (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫
            (α_ D.fiber _ _).hom ≫ snd _ _ =
          snd D.fiber _ ≫
            lift (𝟙 FinitePointed.nerve.{u})
              (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, associator_hom_snd_fst, lift_fst_assoc, lift_fst,
            Category.id_comp, Category.comp_id]
        · simp [SSet.comp_const]
      rw [reassoc_of% h', lift_id_const_one_baseMap_smash, Category.comp_id, Category.id_comp]
  rw [reassoc_of% h]

/-- `D.eval` sends any edge `(α, ⟨1⟩)` to `α ≫ D.evalOne`. -/
theorem lift_const_one_eval (α : (Δ[1] : SSet.{u}) ⟶ D.total) :
    lift α (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫ D.eval = α ≫ D.evalOne := by
  rw [evalOne, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]

/-- An edge of `CAlg(C)^⊗` is `proj`-coCartesian if and only if its image under `evalOne` is
`p`-coCartesian. -/
theorem isCocartesianEdge_iff_evalOne [C.Quasicategory] (hp : IsInfinityOperad p)
    (hp' : IsCocartesianFibration p) (α : (Δ[1] : SSet.{u}) ⟶ D.total) :
    IsCocartesianEdge D.proj α ↔ IsCocartesianEdge p (α ≫ D.evalOne) := by
  rw [D.universal.isCocartesianEdge_iff isInfinityOperad_id isInfinityOperad_id isInfinityOperad_id
    hp isOperadBifunctor_baseMap_smash hp.isOperadFibration hp']
  constructor
  · intro h
    rw [← D.lift_const_one_eval]
    exact h (nerveVertex (FinitePointed.obj 1)) rfl
  · intro h x hx
    obtain rfl : x = nerveVertex (FinitePointed.obj 1) := hx
    rwa [D.lift_const_one_eval]

private theorem isInertEdge_iff_evalOne [C.Quasicategory] (hp : IsInfinityOperad p)
    (α : (Δ[1] : SSet.{u}) ⟶ D.total) :
    IsInertEdge D.proj α ↔
      IsInertEdge (𝟙 FinitePointed.nerve.{u}) (α ≫ D.proj) ∧ IsInertEdge p (α ≫ D.evalOne) := by
  have hiff := D.universal.isInertEdge_iff isInfinityOperad_id isInfinityOperad_id
    isInfinityOperad_id hp isOperadBifunctor_baseMap_smash hp.isOperadFibration α
  rw [Category.comp_id] at hiff
  rw [hiff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    rw [← D.lift_const_one_eval]
    exact h₂ (nerveVertex (FinitePointed.obj 1)) rfl
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun x hx ↦ ?_⟩
    obtain rfl : x = nerveVertex (FinitePointed.obj 1) := hx
    rwa [D.lift_const_one_eval]

/-- At each vertex `x` of `E`, the coherent functor `L(x, -)` sends inert edges of `N(Fin∗)` to
inert edges of `CAlg(C)^⊗`. -/
theorem isInertEdge_coherent [C.Quasicategory] (hp : IsInfinityOperad p) (x : D.fiber _⦋0⦌)
    (β : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    (hβ : IsInertEdge (𝟙 FinitePointed.nerve.{u}) β) :
    IsInertEdge D.proj (lift (SSet.const x) β ≫ D.coherent) := by
  rw [D.isInertEdge_iff_evalOne hp, Category.assoc, D.coherent_proj, lift_snd,
    Category.assoc, D.coherent_comp_evalOne, lift_whiskerRight_assoc, SSet.const_comp]
  exact ⟨hβ, D.universal.isInertEdge _ β hβ⟩

private theorem fiberOneIso_vertex_eq (u : D.fiber _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)
        (D.fiberOneIso.hom.app (op ⦋0⦌) u).1).left =
      lift (SSet.const (D.fiberι.app (op ⦋0⦌) u)) (𝟙 FinitePointed.nerve.{u}) ≫ D.eval := by
  let t : (mapsOverSubcomplex (𝟙 FinitePointed.nerve.{u}) p
      (IsOperadMap (𝟙 _) p) : SSet.{u}) _⦋0⦌ :=
    D.fiberOneIso.hom.app (op ⦋0⦌) u
  change (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u}))
    (Over.mk p) t.1).left = _
  rw [← functionSpaceVertexEquiv_symm_mapsOverInclusion t]
  have h := ConcreteCategory.congr_hom (congr_app D.fiberOneIso_eval (op ⦋0⦌)) u
  change (mapsOverInclusion (𝟙 _) p (IsOperadMap (𝟙 _) p)).app (op ⦋0⦌) t = _ at h
  rw [h]
  refine (HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app _ u).trans ?_
  rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.const_comp]
  · simp

/-! ### Initiality of unit objects in the fiber -/

/-- Any edge of an ∞-operad over `𝟙 ⟨0⟩` is coCartesian. -/
private theorem isCocartesianEdge_over_id_zero [C.Quasicategory] (hp : IsInfinityOperad p)
    (g : (Δ[1] : SSet.{u}) ⟶ C) (hg : g ≫ p = nerveEdge (𝟙 (FinitePointed.obj 0))) :
    IsCocartesianEdge p g := by
  let gEdge := Edge.mk' (SSet.yonedaEquiv g)
  have hg' : SSet.yonedaEquiv.symm gEdge.edge = g := SSet.yonedaEquiv.symm_apply_apply g
  have hOver : EdgeOver p gEdge (𝟙 (FinitePointed.obj 0)) :=
    (symm_edge_comp_eq_nerveEdge_iff gEdge _).1 ((congrArg (· ≫ p) hg').trans hg)
  have hcoc := (isCocartesianEdge_iff_forall_ρ (z := fun i : ULift.{u} (Fin 0) ↦ i.down.elim0)
    (c := fun i : ULift.{u} (Fin 0) ↦ i.down.elim0)
    (d := fun i : ULift.{u} (Fin 0) ↦ i.down.elim0) hp.1 hp.2.1
    (fun i : ULift.{u} (Fin 0) ↦ i.down.elim0) hOver
    (fun i : ULift.{u} (Fin 0) ↦ i.down.elim0) (fun i : ULift.{u} (Fin 0) ↦ i.down.elim0)).2
    fun i : ULift.{u} (Fin 0) ↦ i.down.elim0
  rwa [hg'] at hcoc

/-- The pullback square defining the fiber `D.fiber` over `⟨1⟩`. -/
private theorem fiber_isPullback :
    IsPullback D.fiberι (pullback.snd D.proj (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))))
      D.proj (SSet.const (nerveVertex (FinitePointed.obj.{u} 1)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :=
  IsPullback.of_hasPullback _ _

/-- Strict isomorphism identifying mapping spaces in `D.fiber` with the identity-morphism summand
of mapping spaces in `D.total`. -/
theorem exists_fiber_mappingSpace_iso (u v : D.fiber _⦋0⦌) :
    ∃ l : rightMappingSpace u v ⟶
        (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) u) (D.fiberι.app (op ⦋0⦌) v)
          (𝟙 (FinitePointed.obj 1)) : SSet.{u}),
      l ≫ (mappingSpaceOver D.proj _ _ (𝟙 (FinitePointed.obj 1))).ι =
        rightMappingSpaceMap D.fiberι u v ∧ IsIso l := by
  obtain ⟨hT⟩ := nonempty_isTerminal_rightMappingSpace_point
    ((pullback.snd D.proj (SSet.const (nerveVertex (FinitePointed.obj.{u} 1)))).app (op ⦋0⦌) u)
    ((pullback.snd D.proj (SSet.const (nerveVertex (FinitePointed.obj.{u} 1)))).app (op ⦋0⦌) v)
  refine exists_isIso_mappingSpaceOver_of_isPullback D.fiber_isPullback u v
    (𝟙 (FinitePointed.obj 1)) hT fun e ↦ ?_
  have hconst : (SSet.const (nerveVertex (FinitePointed.obj.{u} 1)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app (op ⦋1⦌) e.edge =
      FinitePointed.nerve.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (nerveVertex (FinitePointed.obj.{u} 1)) := rfl
  rw [hconst, show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by
    ext k; fin_cases k <;> decide]
  exact nerve.σ₀_mk₀_eq (FinitePointed.obj 1)

/-- The target `u` of a `proj`-coCartesian edge `z₀ ⟶ fiberι u` over `⟨0⟩ ⟶ ⟨1⟩` is initial in
`E = CAlg(C)^⊗_{⟨1⟩}`. -/
private theorem isInitial_of_isCocartesianEdge_unit [C.Quasicategory] (hp : IsInfinityOperad p)
    (hp' : IsCocartesianFibration p) {z₀ : D.total _⦋0⦌} {u : D.fiber _⦋0⦌}
    (e : Edge z₀ (D.fiberι.app (op ⦋0⦌) u))
    (heOver : EdgeOver D.proj e (allToOne (FinitePointed.obj 0)))
    (heCocart : IsCocartesianEdge D.proj (SSet.yonedaEquiv.symm e.edge)) :
    IsInitial D.fiber u := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  suffices IsInitial (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u})
      (D.fiberOneIso.hom.app (op ⦋0⦌) u) by
    exact (HigherToposTheory.SimplicialMap.isHInitial_iff_isInitial u).1
      ((HigherToposTheory.SimplicialMap.isHInitial_iff_of_iso D.fiberOneIso u).1
        ((HigherToposTheory.SimplicialMap.isHInitial_iff_isInitial _).2 this))
  rw [isInitial_algebraSubcomplex_iff_isCocartesianEdge hp' hp, D.fiberOneIso_vertex_eq]
  let βEdge := nerve.edgeMk (allToOne (FinitePointed.obj.{u} 0))
  let β : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := nerveEdge (allToOne (FinitePointed.obj 0))
  let eMap : (Δ[1] : SSet.{u}) ⟶ D.total := SSet.yonedaEquiv.symm e.edge
  have heMap_proj : eMap ≫ D.proj = β := (symm_edge_comp_eq_nerveEdge_iff e _).2 heOver
  have hbot : lift (SSet.const (D.fiberι.app (op ⦋0⦌) u)) β ≫ D.eval =
      β ≫ lift (SSet.const (D.fiberι.app (op ⦋0⦌) u)) (𝟙 _) ≫ D.eval := by
    simp [comp_lift_assoc, SSet.comp_const]
  rw [← hbot]
  have hconst_zero :
      (SSet.const (nerveVertex (FinitePointed.obj.{u} 0)) :
        (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) = nerveEdge (𝟙 (FinitePointed.obj 0)) :=
    const_nerveVertex_eq_nerveEdge_id (FinitePointed.obj 0)
  have htop : IsCocartesianEdge p (lift (SSet.const z₀) β ≫ D.eval) := by
    apply isCocartesianEdge_over_id_zero hp
    rw [Category.assoc, D.universal.comp_eq, lift_whiskerRight_assoc, SSet.const_comp,
      heOver.source]
    change lift (SSet.const (nerveVertex (FinitePointed.obj 0))) β ≫ _ = _
    rw [hconst_zero]
    exact (baseMap_lift_nerveEdge _ _).trans
      (congrArg nerveEdge (FinitePointed.zero_isZero_obj.isInitial.hom_ext _ _))
  have hleft : IsCocartesianEdge p
      (lift eMap (SSet.const (nerveVertex (FinitePointed.obj 0))) ≫ D.eval) := by
    apply isCocartesianEdge_over_id_zero hp
    rw [Category.assoc, D.universal.comp_eq, lift_whiskerRight_assoc, heMap_proj, hconst_zero]
    exact (baseMap_lift_nerveEdge _ _).trans
      (congrArg nerveEdge (FinitePointed.zero_isZero_obj.isInitial.hom_ext _ _))
  have hright : IsCocartesianEdge p
      (lift eMap (SSet.const (nerveVertex (FinitePointed.obj 1))) ≫ D.eval) := by
    rw [D.lift_const_one_eval]
    exact (D.isCocartesianEdge_iff_evalOne hp hp' eMap).1 heCocart
  have hdiag := (isCocartesianEdge_lift_const_iff D.eval e βEdge htop).1 hright
  exact (isCocartesianEdge_const_lift_iff D.eval e βEdge hleft).2 hdiag

/-- Every object of `D.total` over `⟨0⟩` is initial in `D.total`, so `D.proj` is a unital
∞-operad. -/
theorem isInitial_of_proj_zero [C.Quasicategory] (hp : IsInfinityOperad p)
    (hp' : IsCocartesianFibration p) (z : D.total _⦋0⦌)
    (hz : D.proj.app (op ⦋0⦌) z = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    IsInitial D.total z := by
  have : D.fiber.Quasicategory := D.fiber_quasicategory
  rw [isInitial_iff_isWeaklyContractible_nullary D.isInfinityOperad.1 D.isInfinityOperad.2.1 hz]
  intro y hy
  obtain ⟨w, e, he⟩ := exists_cocartesian_edge D.isCocartesianFibration
    (nerve.edgeMk (allToOne (FinitePointed.obj 0))) hz
  have he : IsCocartesianLift D.proj e (allToOne (FinitePointed.obj 0)) := he
  obtain ⟨v, rfl⟩ := exists_nerveFiber_vertex (p := D.proj) he.1.target
  obtain ⟨y', rfl⟩ := exists_nerveFiber_vertex (p := D.proj) hy
  have hv := D.isInitial_of_isCocartesianEdge_unit hp hp' e he.1 he.2
  obtain ⟨l, -, hl⟩ := D.exists_fiber_mappingSpace_iso v y'
  obtain ⟨φ, -, hφ⟩ := exists_cocartesianPrecomposition_eq he (𝟙 _) (Category.comp_id _) hy
  have := rightMappingSpace_kanComplex v y'
  refine (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map φ
    ((isIso_toKanHomotopyCategory_map_iff_of_kan φ).2 hφ)).1 ?_
  exact (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map l inferInstance).1
    (Pointed.isWeaklyContractible_rightMappingSpace_of_isInitial hv y')

end CommutativeAlgebraOperad

/-! ### Construction of `CommutativeAlgebraOperad` -/

/-- Strict isomorphism between `nerveFiber π ⟨1⟩` and `algebraSubcomplex (𝟙 N(Fin∗)) p` for any
universal algebra family `E : A ⊗ N(Fin∗) ⟶ C` over `baseMap smashFunctor`. -/
private noncomputable def buildFiberOneIso {C A : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    {π : A ⟶ FinitePointed.nerve.{u}} {E : A ⊗ FinitePointed.nerve.{u} ⟶ C}
    (hE : IsUniversalAlgebraFamily (𝟙 FinitePointed.nerve.{u}) p (baseMap smashFunctor.{u}) p
      π E) :
    Σ' e : nerveFiber π (FinitePointed.obj 1) ≅
        (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}),
      e.hom ≫ mapsOverInclusion (𝟙 _) p (IsOperadMap (𝟙 _) p) =
        curry ((β_ FinitePointed.nerve.{u} _).hom ≫
          (nerveFiberι π (FinitePointed.obj 1) ▷ FinitePointed.nerve.{u}) ≫ E) := by
  let P := FinitePointed.nerve.{u}
  let F₁ := nerveFiber π (FinitePointed.obj 1)
  let j₁ : F₁ ⟶ A := nerveFiberι π (FinitePointed.obj 1)
  have hj₁ : j₁ ≫ π = SSet.const (nerveVertex (FinitePointed.obj 1)) :=
    pullback.condition.trans (SSet.comp_const _ _)
  let ev₁ : F₁ ⊗ P ⟶ C := (j₁ ▷ P) ≫ E
  have hconst_smash (X : SSet.{u}) :
      (SSet.const (nerveVertex (FinitePointed.obj 1)) : X ⟶ P) ▷ P ≫ baseMap smashFunctor.{u} =
        snd X P := by
    have h : (SSet.const (nerveVertex (FinitePointed.obj 1)) : X ⟶ P) ▷ P =
        snd X P ≫ lift (SSet.const (nerveVertex (FinitePointed.obj 1))) (𝟙 P) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · dsimp only [P]
        simp only [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
    rw [h, Category.assoc, lift_const_one_baseMap_smash, Category.comp_id]
  have hev₁_base : ev₁ ≫ p = snd F₁ P := by
    dsimp only [ev₁]
    rw [Category.assoc, hE.comp_eq, ← comp_whiskerRight_assoc, hj₁, hconst_smash]
  let gHom : F₁ ⟶ (ihom P).obj C := curry ((β_ P F₁).hom ≫ ev₁)
  have hUncurryPt : uncurry (functionSpaceDiagramPoint (𝟙 P)) = fst P Δ[0] := by
    refine (LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint (𝟙 P)
      (Δ[0] : SSet.{u})).trans ?_
    simp
  have hgHom_base : gHom ≫ (ihom P).map p =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint (𝟙 P) := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, Category.assoc, hev₁_base]
    calc
      (β_ P F₁).hom ≫ snd F₁ P = fst P F₁ := by simp
      _ = (P ◁ stdSimplex.isTerminalObj₀.from F₁) ≫ fst P Δ[0] := by simp
      _ = (P ◁ stdSimplex.isTerminalObj₀.from F₁) ≫ uncurry (functionSpaceDiagramPoint (𝟙 P)) := by
          rw [hUncurryPt]
      _ = uncurry (stdSimplex.isTerminalObj₀.from F₁ ≫ functionSpaceDiagramPoint (𝟙 P)) :=
          (uncurry_natural_left _ _).symm
  let MAlg : SSet.{u} := (mapsOverSubcomplex (𝟙 P) p (IsOperadMap (𝟙 P) p) : SSet.{u})
  let inclAlg : MAlg ⟶ (ihom P).obj C := mapsOverInclusion (𝟙 P) p (IsOperadMap (𝟙 P) p)
  have htoAlgEx := exists_comp_mapsOverInclusion (a := 𝟙 P) (p := p)
    (Q := IsOperadMap (𝟙 P) p) gHom hgHom_base fun t ↦ by
      have ht : (functionSpaceVertexEquiv P C).symm (gHom.app (op ⦋0⦌) t) =
          lift (SSet.const (j₁.app (op ⦋0⦌) t)) (𝟙 P) ≫ E := by
        refine (HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app
          gHom t).trans ?_
        rw [uncurry_curry]
        dsimp only [ev₁]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp]
        · simp
      rw [ht]
      refine ⟨?_, fun e he ↦ ?_⟩
      · rw [Category.assoc, hE.comp_eq, lift_whiskerRight_assoc, SSet.const_comp,
          show π.app (op ⦋0⦌) (j₁.app (op ⦋0⦌) t) = nerveVertex (FinitePointed.obj 1) from
            ConcreteCategory.congr_hom (congr_app hj₁ (op ⦋0⦌)) t]
        exact lift_const_one_baseMap_smash
      · rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
        exact hE.isInertEdge _ e he
  let toAlg : F₁ ⟶ MAlg := htoAlgEx.choose
  have htoAlg : toAlg ≫ inclAlg = gHom := htoAlgEx.choose_spec
  let evAlg : MAlg ⊗ P ⟶ C := runcurry inclAlg
  have hevAlg_base : evAlg ≫ p =
      (SSet.const (nerveVertex (FinitePointed.obj 1)) : MAlg ⟶ P) ▷ P ≫
        baseMap smashFunctor.{u} := by
    rw [hconst_smash]
    dsimp only [evAlg, inclAlg, runcurry]
    rw [Category.assoc, ← uncurry_natural_right, mapsOverInclusion_comp_map]
    have h₂ : uncurry (stdSimplex.isTerminalObj₀.from MAlg ≫ functionSpaceDiagramPoint (𝟙 P)) =
        fst P MAlg := by
      rw [uncurry_natural_left, hUncurryPt]
      simp
    rw [h₂]
    exact braiding_hom_fst MAlg P
  have hfromAlgEx :=
    hE.existsUnique (SSet.const (nerveVertex (FinitePointed.obj 1))) evAlg hevAlg_base
      fun v β hβ ↦ by
        have hv : lift (SSet.const v) (𝟙 P) ≫ evAlg =
            (functionSpaceVertexEquiv P C).symm (inclAlg.app (op ⦋0⦌) v) := by
          rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app inclAlg v]
          dsimp only [evAlg, runcurry]
          rw [← Category.assoc, lift_braiding_hom]
        have hβ' : lift (SSet.const v) β ≫ evAlg = β ≫ lift (SSet.const v) (𝟙 P) ≫ evAlg := by
          rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
        rw [hβ', hv]
        exact (prop_of_mapsOverSubcomplex v).2 β hβ
  let fromAlgA := hfromAlgEx.exists.choose
  have hfromAlgA_π : fromAlgA ≫ π = SSet.const (nerveVertex (FinitePointed.obj 1)) :=
    hfromAlgEx.exists.choose_spec.1
  have hfromAlgA_eval : fromAlgA ▷ P ≫ E = evAlg :=
    hfromAlgEx.exists.choose_spec.2
  let fromAlg : MAlg ⟶ F₁ :=
    pullback.lift fromAlgA (stdSimplex.isTerminalObj₀.from _)
      (hfromAlgA_π.trans (SSet.comp_const _ _).symm)
  have hfromAlg_j₁ : fromAlg ≫ j₁ = fromAlgA := pullback.lift_fst _ _ _
  refine ⟨⟨toAlg, fromAlg, ?_, ?_⟩, htoAlg⟩
  · apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    change (toAlg ≫ fromAlg) ≫ j₁ = 𝟙 F₁ ≫ j₁
    rw [Category.assoc, hfromAlg_j₁, Category.id_comp]
    apply hE.hom_ext
    · rw [Category.assoc, hfromAlgA_π, hj₁, SSet.comp_const]
    · rw [comp_whiskerRight_assoc, hfromAlgA_eval]
      dsimp only [evAlg]
      rw [← runcurry_comp_left, htoAlg]
      dsimp only [gHom, runcurry]
      rw [uncurry_curry, SymmetricCategory.symmetry_assoc]
  · apply (cancel_mono inclAlg).1
    change (fromAlg ≫ toAlg) ≫ inclAlg = 𝟙 MAlg ≫ inclAlg
    rw [Category.assoc, htoAlg, Category.id_comp]
    apply runcurry_injective
    rw [runcurry_comp_left]
    dsimp only [gHom, runcurry]
    rw [uncurry_curry, SymmetricCategory.symmetry_assoc]
    dsimp only [ev₁]
    rw [← comp_whiskerRight_assoc, hfromAlg_j₁, hfromAlgA_eval]
    rfl

/-- Coherent algebra functor `E ⊗ N(Fin∗) ⟶ A` associated to a universal algebra family. -/
private noncomputable def buildCoherentFunctor {C A : SSet.{u}}
    {p : C ⟶ FinitePointed.nerve.{u}} {π : A ⟶ FinitePointed.nerve.{u}}
    {E : A ⊗ FinitePointed.nerve.{u} ⟶ C}
    (hE : IsUniversalAlgebraFamily (𝟙 FinitePointed.nerve.{u}) p (baseMap smashFunctor.{u}) p
      π E) :
    Σ' L : nerveFiber π (FinitePointed.obj 1) ⊗ FinitePointed.nerve.{u} ⟶ A,
      L ≫ π = snd _ _ ∧
      L ▷ FinitePointed.nerve.{u} ≫ E =
        (α_ _ _ _).hom ≫ (nerveFiber π (FinitePointed.obj 1) ◁ baseMap smashFunctor.{u}) ≫
          (nerveFiberι π (FinitePointed.obj 1) ▷ FinitePointed.nerve.{u}) ≫ E := by
  let P := FinitePointed.nerve.{u}
  let f := baseMap smashFunctor.{u}
  let F₁ := nerveFiber π (FinitePointed.obj 1)
  let j₁ : F₁ ⟶ A := nerveFiberι π (FinitePointed.obj 1)
  have hj₁ : j₁ ≫ π = SSet.const (nerveVertex (FinitePointed.obj 1)) :=
    pullback.condition.trans (SSet.comp_const _ _)
  let ev₁ : F₁ ⊗ P ⟶ C := (j₁ ▷ P) ≫ E
  have hev₁_base : ev₁ ≫ p = snd F₁ P := by
    dsimp only [ev₁]
    rw [Category.assoc, hE.comp_eq, ← comp_whiskerRight_assoc, hj₁]
    have h : (SSet.const (nerveVertex (FinitePointed.obj 1)) : F₁ ⟶ P) ▷ P =
        snd F₁ P ≫ lift (SSet.const (nerveVertex (FinitePointed.obj 1))) (𝟙 P) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
      · dsimp only [P]
        simp only [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
    rw [h, Category.assoc, lift_const_one_baseMap_smash, Category.comp_id]
  let Fcoh : (F₁ ⊗ P) ⊗ P ⟶ C := (α_ F₁ P P).hom ≫ (F₁ ◁ f) ≫ ev₁
  have hFcoh_base : Fcoh ≫ p = (snd F₁ P ▷ P) ≫ f := by
    dsimp only [Fcoh]
    rw [Category.assoc, Category.assoc, hev₁_base, whiskerLeft_snd]
    have h : (α_ F₁ P P).hom ≫ snd F₁ (P ⊗ P) = snd F₁ P ▷ P := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% h]
  have hFcoh_inert : ∀ (v : (F₁ ⊗ P) _⦋0⦌) (β : (Δ[1] : SSet.{u}) ⟶ P),
      IsInertEdge (𝟙 P) β → IsInertEdge p (lift (SSet.const v) β ≫ Fcoh) := by
    intro v β hβ
    let v₁ : F₁ _⦋0⦌ := (fst F₁ P).app (op ⦋0⦌) v
    let v₂ : P _⦋0⦌ := (snd F₁ P).app (op ⦋0⦌) v
    have hv_const : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ F₁ ⊗ P) =
        lift (SSet.const v₁) (SSet.const v₂) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [v₁, v₂, SSet.const_comp]
    have h₁ : lift (SSet.const v) β ≫ Fcoh =
        lift (SSet.const (j₁.app (op ⦋0⦌) v₁)) (lift (SSet.const v₂) β ≫ f) ≫ E := by
      dsimp only [Fcoh, ev₁]
      rw [hv_const, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc, whiskerRight_fst,
          whiskerLeft_fst_assoc, associator_hom_fst_assoc, lift_fst_assoc, lift_fst_assoc,
          lift_fst, SSet.const_comp]
      · simp
    rw [h₁]
    exact hE.isInertEdge _ _
      (isOperadBifunctor_baseMap_smash.2 (SSet.const v₂) β (isInertEdge_const (𝟙 P) v₂) hβ)
  have hLEx := hE.existsUnique (snd F₁ P) Fcoh hFcoh_base hFcoh_inert
  exact ⟨hLEx.exists.choose, hLEx.exists.choose_spec.1, hLEx.exists.choose_spec.2⟩

/-- Construct the symmetric monoidal ∞-category of commutative algebras in a symmetric monoidal
∞-category `p : C ⟶ N(Fin∗)`. -/
noncomputable def commutativeAlgebraOperad {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    (hp' : IsCocartesianFibration p) : CommutativeAlgebraOperad p := by
  let P := FinitePointed.nerve.{u}
  let f := baseMap smashFunctor.{u}
  let b := (ihom P).map p
  let c := rcurry f
  let B := pullback b c
  let a : B ⟶ (ihom P).obj C := pullback.fst b c
  let d : B ⟶ P := pullback.snd b c
  let E₀ : B ⊗ P ⟶ C := runcurry a
  have overBase : E₀ ≫ p = (d ▷ P) ≫ f := by
    rw [← runcurry_comp_ihom, show a ≫ b = d ≫ c from pullback.condition,
      runcurry_comp_left, runcurry_rcurry]
  let Q : ObjectProperty B.HomotopyCategory := fun x ↦
    ∀ (α : (Δ[1] : SSet.{u}) ⟶ P), IsInertEdge (𝟙 P) α →
      IsInertEdge p (lift (SSet.const (HomotopyCategory.objEquiv x)) α ≫ E₀)
  let A := fullSubcategory B Q
  let π : (A : SSet.{u}) ⟶ P := A.ι ≫ d
  let E : (A : SSet.{u}) ⊗ P ⟶ C := (A.ι ▷ P) ≫ E₀
  have hE : IsUniversalAlgebraFamily (𝟙 P) p f p π E := by
    refine ⟨by rw [Category.assoc, overBase, ← comp_whiskerRight_assoc], ?_, ?_⟩
    · intro v α hα
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
      exact (mem_fullSubcategory_obj_zero Q _).mp v.2 α hα
    · intro K k F hFk hFi
      let F' := rcurry F
      have hSq : F' ≫ b = k ≫ c := by
        apply runcurry_injective
        rw [runcurry_comp_ihom, runcurry_comp_left, runcurry_rcurry, runcurry_rcurry]
        exact hFk
      let l : K ⟶ B := pullback.lift F' k hSq
      have hl : (l ▷ P) ≫ E₀ = F := by
        rw [← runcurry_comp_left, show l ≫ a = F' from pullback.lift_fst _ _ _, runcurry_rcurry]
      have hr : Subcomplex.range l ≤ A := by
        apply range_le_fullSubcategory_of_vertices Q l
        intro v α hα
        change IsInertEdge p (lift (SSet.const (l.app (op ⦋0⦌) v)) α ≫ E₀)
        rw [← SSet.const_comp, ← lift_whiskerRight, Category.assoc, hl]
        exact hFi v α hα
      refine ⟨Subcomplex.lift l hr, ⟨by simp [π, l, d], by
        rw [← comp_whiskerRight_assoc, Subcomplex.lift_ι, hl]⟩, ?_⟩
      rintro h' ⟨hk', hF'⟩
      apply (cancel_mono A.ι).mp
      apply pullback.hom_ext
      · apply runcurry_injective
        rw [runcurry_comp_left, runcurry_comp_left, Subcomplex.lift_ι, hl,
          comp_whiskerRight, Category.assoc]
        exact hF'
      · rw [Subcomplex.lift_ι]
        simpa [π, l, d] using hk'
  have hOpBif := isOperadBifunctor_baseMap_smash.{u}
  have hOpFib := hp.isOperadFibration
  have hEx := hE.exists_isOperadFibration isInfinityOperad_id isInfinityOperad_id hp hOpBif hOpFib
  letI hQA : (A : SSet.{u}).Quasicategory := hEx.choose
  have hAOp : IsInfinityOperad π := by
    have h := hEx.choose_spec.1
    simpa only [Category.comp_id] using h
  have hACocart : IsCocartesianFibration π :=
    hE.isCocartesianFibration isInfinityOperad_id isInfinityOperad_id hp hOpBif hOpFib hp'
  let isoData := buildFiberOneIso hE
  let cohData := buildCoherentFunctor hE
  exact
    { total := (A : SSet.{u})
      quasicategory := hQA
      proj := π
      eval := E
      universal := hE
      isInfinityOperad := hAOp
      isCocartesianFibration := hACocart
      fiberOneIso := isoData.1
      fiberOneIso_eval := isoData.2
      coherent := cohData.1
      coherent_proj := cohData.2.1
      coherent_eval := cohData.2.2 }

end HigherAlgebra.Operad.CommutativeAlgebraCoproducts
