module

public import HigherAlgebra.Operad.AlgebraOperadFibration
public import HigherAlgebra.Operad.CommutativeAlgebraInitial
public import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter7.HypercoverFiniteRefinement
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The symmetric monoidal ∞-category of commutative algebras

Let `p : C ⟶ N(Fin∗)` be a symmetric monoidal ∞-category (a coCartesian fibration of ∞-operads).
This module constructs the symmetric monoidal ∞-category `π : A ⟶ N(Fin∗)` of commutative algebras
in `C` via the universal algebra family over the smash product bifunctor on `N(Fin∗)`, identifies
its fiber `E = A_{⟨1⟩}` strictly with `algebraSubcomplex (𝟙 N(Fin∗)) p`, constructs the coherent
algebra functor `L : E ⊗ N(Fin∗) ⟶ A`, and verifies that any unit object of `A` is initial in `E`.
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
open LeanFormalizations.Quasicategories (IsInitial functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraCoproducts

/-! ### Shared simplicial and smash-product helpers -/

/-- Action of `eqToHom` on an ordinary element of `FinitePointed`. -/
theorem eqToHom_toFun_some {M N : FinitePointed.{u}} (e : M = N)
    (x : ULift.{u} (Fin M.arity)) :
    (eqToHom e).toFun (some x) = some ⟨x.down.cast (congrArg FinitePointed.arity e)⟩ := by
  subst e
  rfl

/-- Smashing `⟨1⟩` on the left is strictly the identity on objects of `Fin∗`. -/
theorem smash_obj_one_left (M : FinitePointed.{u}) :
    smashFunctor.obj (FinitePointed.obj 1, M) = M := by
  cases M
  exact congrArg FinitePointed.obj (Nat.one_mul _)

/-- Smashing `⟨1⟩` on the right is strictly the identity on objects of `Fin∗`. -/
theorem smash_obj_one_right (M : FinitePointed.{u}) :
    smashFunctor.obj (M, FinitePointed.obj 1) = M := by
  cases M
  exact congrArg FinitePointed.obj (Nat.mul_one _)

private theorem finProdFinEquiv_zero_left {n : ℕ} (j : Fin n) :
    (finProdFinEquiv ((0 : Fin 1), j)).val = j.val := by
  simp [finProdFinEquiv]

private theorem finProdFinEquiv_zero_right {m : ℕ} (i : Fin m) :
    (finProdFinEquiv (i, (0 : Fin 1))).val = i.val := by
  simp [finProdFinEquiv]

private theorem smash_map_id_left {M M' : FinitePointed.{u}} (f : M ⟶ M') :
    eqToHom (smash_obj_one_left M).symm ≫
      smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 (FinitePointed.obj 1)) f) ≫
      eqToHom (smash_obj_one_left M') = f := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none =>
    exact (eqToHom (smash_obj_one_left M).symm ≫
      smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 (FinitePointed.obj 1)) f) ≫
      eqToHom (smash_obj_one_left M')).map_point.trans f.map_point.symm
  | some j =>
    change (eqToHom (smash_obj_one_left M')).toFun
      ((smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 (FinitePointed.obj 1)) f)).toFun
        ((eqToHom (smash_obj_one_left M).symm).toFun (some j))) = f.toFun (some j)
    have h₁ : (eqToHom (smash_obj_one_left M).symm).toFun (some j) =
        some (smashPair (m := 1) (n := M.arity) (⟨(0 : Fin 1)⟩, j)) := by
      rw [eqToHom_toFun_some]
      exact congrArg some (ULift.down_injective (Fin.ext (finProdFinEquiv_zero_left j.down).symm))
    rw [h₁]
    simp only [smashFunctor, Option.bind_some, Equiv.symm_apply_apply]
    change (eqToHom (smash_obj_one_left M')).toFun
      ((f.toFun (some j)).map fun b ↦ smashPair (⟨(0 : Fin 1)⟩, b)) = _
    cases f.toFun (some j) with
    | none => exact (eqToHom (smash_obj_one_left M')).map_point
    | some b =>
      exact (eqToHom_toFun_some (smash_obj_one_left M') (smashPair (⟨(0 : Fin 1)⟩, b))).trans
        (congrArg some (ULift.down_injective (Fin.ext (finProdFinEquiv_zero_left b.down))))

private theorem smash_map_id_right {M M' : FinitePointed.{u}} (f : M ⟶ M') :
    eqToHom (smash_obj_one_right M).symm ≫
      smashFunctor.map (CategoryTheory.Prod.mkHom f (𝟙 (FinitePointed.obj 1))) ≫
      eqToHom (smash_obj_one_right M') = f := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none =>
    exact (eqToHom (smash_obj_one_right M).symm ≫
      smashFunctor.map (CategoryTheory.Prod.mkHom f (𝟙 (FinitePointed.obj 1))) ≫
      eqToHom (smash_obj_one_right M')).map_point.trans f.map_point.symm
  | some i =>
    change (eqToHom (smash_obj_one_right M')).toFun
      ((smashFunctor.map (CategoryTheory.Prod.mkHom f (𝟙 (FinitePointed.obj 1)))).toFun
        ((eqToHom (smash_obj_one_right M).symm).toFun (some i))) = f.toFun (some i)
    have h₁ : (eqToHom (smash_obj_one_right M).symm).toFun (some i) =
        some (smashPair (m := M.arity) (n := 1) (i, ⟨(0 : Fin 1)⟩)) := by
      rw [eqToHom_toFun_some]
      exact congrArg some (ULift.down_injective (Fin.ext (finProdFinEquiv_zero_right i.down).symm))
    rw [h₁]
    simp only [smashFunctor, Option.bind_some, Equiv.symm_apply_apply]
    change (eqToHom (smash_obj_one_right M')).toFun
      ((f.toFun (some i)).bind fun a ↦ some (smashPair (a, ⟨(0 : Fin 1)⟩))) = _
    cases f.toFun (some i) with
    | none => exact (eqToHom (smash_obj_one_right M')).map_point
    | some a =>
      exact (eqToHom_toFun_some (smash_obj_one_right M') (smashPair (a, ⟨(0 : Fin 1)⟩))).trans
        (congrArg some (ULift.down_injective (Fin.ext (finProdFinEquiv_zero_right a.down))))

/-- Smashing with `⟨1⟩` on the left is strictly the identity on `N(Fin∗)`. -/
private theorem lift_const_one_baseMap_smash :
    lift (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) (𝟙 FinitePointed.nerve.{u}) ≫
      baseMap smashFunctor.{u} = 𝟙 FinitePointed.nerve.{u} := by
  ext n s
  change (nerveMap smashFunctor.{u}).app n
    ((nerveProdComparison _ _).app n
      ((SSet.const (nerveVertex (FinitePointed.obj.{u} 1))).app n s, s)) = s
  erw [HigherToposTheory.nerveProdComparison_app]
  refine CategoryTheory.Functor.ext (fun i ↦ smash_obj_one_left (s.obj i)) fun i j hij ↦ ?_
  have h := smash_map_id_left (s.map hij)
  have h' : smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 (FinitePointed.obj 1)) (s.map hij)) =
      eqToHom (smash_obj_one_left (s.obj i)) ≫ s.map hij ≫
        eqToHom (smash_obj_one_left (s.obj j)).symm := by
    have h0 := congrArg (fun k ↦ eqToHom (smash_obj_one_left (s.obj i)) ≫ k ≫
      eqToHom (smash_obj_one_left (s.obj j)).symm) h.symm
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id] using h0.symm
  have h1 : (((SSet.const (nerveVertex (FinitePointed.obj.{u} 1))).app n s).map hij) =
      𝟙 (FinitePointed.obj 1) :=
    (ComposableArrows.mk₀ (FinitePointed.obj 1)).map_id 0
  change smashFunctor.map (CategoryTheory.Prod.mkHom
      (((SSet.const (nerveVertex (FinitePointed.obj.{u} 1))).app n s).map hij) (s.map hij)) = _
  rw [h1]
  exact h'

/-- Smashing with `⟨1⟩` on the right is strictly the identity on `N(Fin∗)`. -/
private theorem lift_id_const_one_baseMap_smash :
    lift (𝟙 FinitePointed.nerve.{u}) (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫
      baseMap smashFunctor.{u} = 𝟙 FinitePointed.nerve.{u} := by
  ext n s
  change (nerveMap smashFunctor.{u}).app n
    ((nerveProdComparison _ _).app n
      (s, (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))).app n s)) = s
  erw [HigherToposTheory.nerveProdComparison_app]
  refine CategoryTheory.Functor.ext (fun i ↦ smash_obj_one_right (s.obj i)) fun i j hij ↦ ?_
  have h := smash_map_id_right (s.map hij)
  have h' : smashFunctor.map (CategoryTheory.Prod.mkHom (s.map hij) (𝟙 (FinitePointed.obj 1))) =
      eqToHom (smash_obj_one_right (s.obj i)) ≫ s.map hij ≫
        eqToHom (smash_obj_one_right (s.obj j)).symm := by
    have h0 := congrArg (fun k ↦ eqToHom (smash_obj_one_right (s.obj i)) ≫ k ≫
      eqToHom (smash_obj_one_right (s.obj j)).symm) h.symm
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id] using h0.symm
  have h1 : (((SSet.const (nerveVertex (FinitePointed.obj.{u} 1))).app n s).map hij) =
      𝟙 (FinitePointed.obj 1) :=
    (ComposableArrows.mk₀ (FinitePointed.obj 1)).map_id 0
  change smashFunctor.map (CategoryTheory.Prod.mkHom
      (s.map hij) (((SSet.const (nerveVertex (FinitePointed.obj.{u} 1))).app n s).map hij)) = _
  rw [h1]
  exact h'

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

/-- Every edge of `N(Fin∗)` is coCartesian for the identity. -/
theorem isCocartesianEdge_id_finitePointed (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) :
    IsCocartesianEdge (𝟙 FinitePointed.nerve.{u}) e :=
  (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
    fun _ _ c sq _ ↦ CommSq.HasLift.mk' ⟨c, by simpa using sq.w.symm, Category.comp_id _⟩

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

/-- Composition of a face and degeneracy map on standard simplices. -/
theorem stdSimplex_δ_comp_σ {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    stdSimplex.δ.{u} i ≫ stdSimplex.σ j =
      stdSimplex.map (SimplexCategory.δ i ≫ SimplexCategory.σ j) :=
  (stdSimplex.map_comp _ _).symm

/-- The constant map `Δ[1] ⟶ Δ[1]` at vertex `v : Fin 2` is induced by a simplex map. -/
theorem stdSimplex_const_eq_map (v : Fin 2) :
    (SSet.const (stdSimplex.obj₀Equiv.symm v) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ v) := by
  apply SSet.yonedaEquiv.injective
  ext k
  rfl

/-- Precomposing a 1-simplex `m : Δ[1] ⟶ X` with the constant map at endpoint `i : Fin 2` gives
the constant map at the corresponding face of `m`. -/
theorem const_endpoint_comp_edge {X : SSet.{u}} (m : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :
    (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ m =
      SSet.const (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ m)) := by
  have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.δ i.rev := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    fin_cases i <;> rfl
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ i.rev := by
    rw [← hδ, SSet.comp_const]
  rw [hc, Category.assoc]
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply (stdSimplex.δ i.rev ≫ m)]
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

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
    isCocartesianEdge_id_finitePointed _⟩
  · rw [Category.comp_id]
    exact baseMap_lift_nerveEdge f g
  · exact isInert_map_of_smash smashFunctor (fun _ _ ↦ rfl)
      (fun f' g' i j ↦ smashFunctor_map_pair f' g' i j) f g hfi hgi

/-- A coCartesian fibration over `N(Fin∗)` is a fibration of ∞-operads over `𝟙 N(Fin∗)`. -/
theorem isOperadFibration_of_isCocartesianFibration {C : SSet.{u}}
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p) :
    IsOperadFibration p (𝟙 FinitePointed.nerve.{u}) p :=
  ⟨⟨Category.comp_id p, fun _ he ↦ ⟨by rw [Category.comp_id]; exact he.1,
    isCocartesianEdge_id_finitePointed _⟩⟩, hp.isCategoricalFibration⟩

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
    hp isOperadBifunctor_baseMap_smash (isOperadFibration_of_isCocartesianFibration hp') hp']
  constructor
  · intro h
    rw [← D.lift_const_one_eval]
    exact h (nerveVertex (FinitePointed.obj 1)) rfl
  · intro h x hx
    obtain rfl : x = nerveVertex (FinitePointed.obj 1) := hx
    rwa [D.lift_const_one_eval]

private theorem isInertEdge_iff_evalOne [C.Quasicategory] (hp : IsInfinityOperad p)
    (hp' : IsCocartesianFibration p) (α : (Δ[1] : SSet.{u}) ⟶ D.total) :
    IsInertEdge D.proj α ↔
      IsInertEdge (𝟙 FinitePointed.nerve.{u}) (α ≫ D.proj) ∧ IsInertEdge p (α ≫ D.evalOne) := by
  have hiff := D.universal.isInertEdge_iff isInfinityOperad_id isInfinityOperad_id
    isInfinityOperad_id hp isOperadBifunctor_baseMap_smash
    (isOperadFibration_of_isCocartesianFibration hp') α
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
theorem isInertEdge_coherent [C.Quasicategory] (hp : IsInfinityOperad p)
    (hp' : IsCocartesianFibration p) (x : D.fiber _⦋0⦌)
    (β : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    (hβ : IsInertEdge (𝟙 FinitePointed.nerve.{u}) β) :
    IsInertEdge D.proj (lift (SSet.const x) β ≫ D.coherent) := by
  rw [D.isInertEdge_iff_evalOne hp hp', Category.assoc, D.coherent_proj, lift_snd,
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

/-- Two-out-of-three for `p`-coCartesian edges along a 2-simplex `σ : Δ[2] ⟶ C`. -/
private theorem isCocartesianEdge_iff_of_triangle [C.Quasicategory] [InnerFibration p]
    {σ : (Δ[2] : SSet.{u}) ⟶ C} {a b c : (Δ[1] : SSet.{u}) ⟶ C}
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = a) (h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = b)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = c) (ha : IsCocartesianEdge p a) :
    IsCocartesianEdge p b ↔ IsCocartesianEdge p c := by
  let t := SSet.yonedaEquiv σ
  let ea : Edge (C.δ 1 (C.δ 2 t)) (C.δ 0 (C.δ 2 t)) := Edge.mk (C.δ 2 t) rfl rfl
  let eb : Edge (C.δ 0 (C.δ 2 t)) (C.δ 0 (C.δ 0 t)) := Edge.mk (C.δ 0 t)
    (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm rfl
  let ec : Edge (C.δ 1 (C.δ 2 t)) (C.δ 0 (C.δ 0 t)) := Edge.mk (C.δ 1 t)
    (SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm
    (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t)
  have hEa : SSet.yonedaEquiv.symm ea.edge = a := by
    change SSet.yonedaEquiv.symm (C.δ 2 (SSet.yonedaEquiv σ)) = a
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.symm_apply_apply]
  have hEb : SSet.yonedaEquiv.symm eb.edge = b := by
    change SSet.yonedaEquiv.symm (C.δ 0 (SSet.yonedaEquiv σ)) = b
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.symm_apply_apply]
  have hEc : SSet.yonedaEquiv.symm ec.edge = c := by
    change SSet.yonedaEquiv.symm (C.δ 1 (SSet.yonedaEquiv σ)) = c
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.symm_apply_apply]
  have hcomp := isCocartesianEdge_iff_of_compStruct (p := p)
    (Edge.CompStruct.mk (e₀₁ := ea) (e₁₂ := eb) (e₀₂ := ec) t rfl rfl rfl) (hEa.symm ▸ ha)
  rwa [hEb, hEc] at hcomp

/-- If three sides (top, left, right) of a square `Δ[1] ⊗ Δ[1] ⟶ C` are `p`-coCartesian, then the
bottom edge is `p`-coCartesian. -/
private theorem isCocartesianEdge_bottom_of_square [C.Quasicategory] [InnerFibration p]
    {sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    {top left right bot : (Δ[1] : SSet.{u}) ⟶ C}
    (htop_eq : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ sq = top)
    (hright_eq : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq = right)
    (hleft_eq : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq = left)
    (hbot_eq : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ sq = bot)
    (htop : IsCocartesianEdge p top) (hleft : IsCocartesianEdge p left)
    (hright : IsCocartesianEdge p right) : IsCocartesianEdge p bot := by
  let f₀ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ 0) (stdSimplex.σ 1)
  let f₁ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ 1) (stdSimplex.σ 0)
  have face_eq (f : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) (k : Fin 3)
      {a b : (Δ[1] : SSet.{u}) ⟶ Δ[1]}
      (h₁ : stdSimplex.δ k ≫ f ≫ fst _ _ = a) (h₂ : stdSimplex.δ k ≫ f ≫ snd _ _ = b) :
      stdSimplex.δ k ≫ f = lift a b := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc, h₁, h₂]
  have hf₀_d₂ : stdSimplex.δ (2 : Fin 3) ≫ f₀ ≫ sq = top := by
    rw [← Category.assoc, ← htop_eq]
    refine congrArg (· ≫ sq) (face_eq f₀ 2 ?_ ?_)
    · simp only [f₀, lift_fst, stdSimplex_δ_comp_σ, stdSimplex_const_eq_map]
      exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
    · simp only [f₀, lift_snd, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
      exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
  have hf₀_d₀ : stdSimplex.δ (0 : Fin 3) ≫ f₀ ≫ sq = right := by
    rw [← Category.assoc, ← hright_eq]
    refine congrArg (· ≫ sq) (face_eq f₀ 0 ?_ ?_)
    · simp only [f₀, lift_fst, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
      exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
    · simp only [f₀, lift_snd, stdSimplex_δ_comp_σ, stdSimplex_const_eq_map]
      exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
  have hf₁_d₂ : stdSimplex.δ (2 : Fin 3) ≫ f₁ ≫ sq = left := by
    rw [← Category.assoc, ← hleft_eq]
    refine congrArg (· ≫ sq) (face_eq f₁ 2 ?_ ?_)
    · simp only [f₁, lift_fst, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
      exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
    · simp only [f₁, lift_snd, stdSimplex_δ_comp_σ, stdSimplex_const_eq_map]
      exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
  have hf₁_d₀ : stdSimplex.δ (0 : Fin 3) ≫ f₁ ≫ sq = bot := by
    rw [← Category.assoc, ← hbot_eq]
    refine congrArg (· ≫ sq) (face_eq f₁ 0 ?_ ?_)
    · simp only [f₁, lift_fst, stdSimplex_δ_comp_σ, stdSimplex_const_eq_map]
      exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
    · simp only [f₁, lift_snd, stdSimplex_δ_comp_σ, ← stdSimplex.map_id]
      exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
  have hf_d₁ : stdSimplex.δ (1 : Fin 3) ≫ f₀ ≫ sq = stdSimplex.δ (1 : Fin 3) ≫ f₁ ≫ sq := by
    have h : stdSimplex.δ (1 : Fin 3) ≫ f₀ = stdSimplex.δ (1 : Fin 3) ≫ f₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [f₀, f₁, Category.assoc, lift_fst, stdSimplex_δ_comp_σ]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
      · simp only [f₀, f₁, Category.assoc, lift_snd, stdSimplex_δ_comp_σ]
        exact congrArg SSet.stdSimplex.map (by ext k; fin_cases k <;> decide)
    rw [← Category.assoc, ← Category.assoc, h]
  have hdiag := (isCocartesianEdge_iff_of_triangle hf₀_d₂ hf₀_d₀ rfl htop).1 hright
  exact (isCocartesianEdge_iff_of_triangle hf₁_d₂ hf₁_d₀ hf_d₁.symm hleft).2 hdiag

/-- The target `u` of a `proj`-coCartesian edge `z₀ ⟶ fiberι u` over `⟨0⟩ ⟶ ⟨1⟩` is initial in
`E = CAlg(C)^⊗_{⟨1⟩}`. -/
theorem isInitial_of_isCocartesianEdge_unit [C.Quasicategory] (hp : IsInfinityOperad p)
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
  let β : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := nerveEdge (allToOne (FinitePointed.obj 0))
  let eMap : (Δ[1] : SSet.{u}) ⟶ D.total := SSet.yonedaEquiv.symm e.edge
  have heMap_proj : eMap ≫ D.proj = β := (symm_edge_comp_eq_nerveEdge_iff e _).2 heOver
  have he₁ : stdSimplex.δ (1 : Fin 2) ≫ eMap = SSet.const z₀ := by
    rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have he₀ : stdSimplex.δ (0 : Fin 2) ≫ eMap = SSet.const (D.fiberι.app (op ⦋0⦌) u) := by
    rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hβ₁ : stdSimplex.δ (1 : Fin 2) ≫ β = SSet.const (nerveVertex (FinitePointed.obj 0)) :=
    δ_one_nerveEdge _
  have hβ₀ : stdSimplex.δ (0 : Fin 2) ≫ β = SSet.const (nerveVertex (FinitePointed.obj 1)) :=
    δ_zero_nerveEdge _
  let top : (Δ[1] : SSet.{u}) ⟶ C := lift (SSet.const z₀) β ≫ D.eval
  let left : (Δ[1] : SSet.{u}) ⟶ C :=
    lift eMap (SSet.const (nerveVertex (FinitePointed.obj 0))) ≫ D.eval
  let right : (Δ[1] : SSet.{u}) ⟶ C :=
    lift eMap (SSet.const (nerveVertex (FinitePointed.obj 1))) ≫ D.eval
  let bot : (Δ[1] : SSet.{u}) ⟶ C :=
    lift (SSet.const (D.fiberι.app (op ⦋0⦌) u)) β ≫ D.eval
  have hbot : bot = β ≫ lift (SSet.const (D.fiberι.app (op ⦋0⦌) u)) (𝟙 _) ≫ D.eval := by
    simp [bot, comp_lift_assoc, SSet.comp_const]
  rw [← hbot]
  have hconst_zero :
      (SSet.const (nerveVertex (FinitePointed.obj.{u} 0)) :
        (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) = nerveEdge (𝟙 (FinitePointed.obj 0)) :=
    const_nerveVertex_eq_nerveEdge_id (FinitePointed.obj 0)
  have htop : IsCocartesianEdge p top := by
    apply isCocartesianEdge_over_id_zero hp
    dsimp only [top]
    rw [Category.assoc, D.universal.comp_eq, lift_whiskerRight_assoc, SSet.const_comp,
      heOver.source]
    change lift (SSet.const (nerveVertex (FinitePointed.obj 0))) β ≫ _ = _
    rw [hconst_zero]
    exact (baseMap_lift_nerveEdge _ _).trans
      (congrArg nerveEdge (FinitePointed.zero_isZero_obj.isInitial.hom_ext _ _))
  have hleft : IsCocartesianEdge p left := by
    apply isCocartesianEdge_over_id_zero hp
    dsimp only [left]
    rw [Category.assoc, D.universal.comp_eq, lift_whiskerRight_assoc, heMap_proj, hconst_zero]
    exact (baseMap_lift_nerveEdge _ _).trans
      (congrArg nerveEdge (FinitePointed.zero_isZero_obj.isInitial.hom_ext _ _))
  have hright : IsCocartesianEdge p right := by
    dsimp only [right]
    rw [D.lift_const_one_eval]
    exact (D.isCocartesianEdge_iff_evalOne hp hp' eMap).1 heCocart
  refine isCocartesianEdge_bottom_of_square (sq := (eMap ⊗ₘ β) ≫ D.eval) ?_ ?_ ?_ ?_
    htop hleft hright
  · rw [← Category.assoc, lift_map, Category.id_comp, const_endpoint_comp_edge eMap 0]
    simp [top, he₁, SSet.yonedaEquiv_const]
  · rw [← Category.assoc, lift_map, Category.id_comp, const_endpoint_comp_edge β 1]
    simp [right, hβ₀, SSet.yonedaEquiv_const]
  · rw [← Category.assoc, lift_map, Category.id_comp, const_endpoint_comp_edge β 0]
    simp [left, hβ₁, SSet.yonedaEquiv_const]
  · rw [← Category.assoc, lift_map, Category.id_comp, const_endpoint_comp_edge eMap 1]
    simp [bot, he₀, SSet.yonedaEquiv_const]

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
    refine hE.isInertEdge _ _ (isOperadBifunctor_baseMap_smash.2 (SSet.const v₂) β ?_ hβ)
    obtain ⟨M, hM⟩ := nerveEquiv.symm.surjective v₂
    refine ⟨⟨M, M, 𝟙 M, ?_, FinitePointed.isInert_of_isIso _⟩,
      isCocartesianEdge_id_finitePointed _⟩
    have hv₂ : (SSet.const v₂ : (Δ[1] : SSet.{u}) ⟶ P) = SSet.const (nerveVertex M) :=
      congrArg SSet.const hM.symm
    rw [Category.comp_id, hv₂]
    exact const_nerveVertex_eq_nerveEdge_id M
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
  have hOpFib := isOperadFibration_of_isCocartesianFibration hp'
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
