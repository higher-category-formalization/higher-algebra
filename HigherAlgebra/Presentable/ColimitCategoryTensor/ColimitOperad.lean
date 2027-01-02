module

public import HigherAlgebra.ColoredOperad.Simplicial.CocartesianFibration
public import HigherAlgebra.Presentable.ColimitCategoryTensor.MulSpaceComparison
public import HigherAlgebra.Presentable.ColimitCategoryTensor.MultifunctorPrecomp

import HigherAlgebra.SimplicialSet.FunctionSpaceSimplices
import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift

/-!
# The tensor product of ∞-categories with colimits

Let `𝒦` be the collection of simplicial sets of a small family `K`. We prove that the operadic nerve
of the simplicial colored operad `colimitOperad 𝒦` is a coCartesian fibration over `N(Fin_*)`
(`isCocartesianFibration_colimitOperadProj`), so the ∞-category of small ∞-categories with
`𝒦`-indexed colimits is symmetric monoidal.

An operation of `colimitOperad 𝒦` corresponds to a multifunctor `smallFunctor` of small
∞-categories, and composition with operations corresponds to composition with these multifunctors
(`precomp_colimitOperad_comp_iso`). So a universal multifunctor gives a coCartesian edge. Universal
multifunctors exist because small ∞-categories have small free cocompletions.
-/

public section

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.CoherentNerve (constSimplex)
open HigherToposTheory.CocompletionInclusionAdjoint (ColimitQuasicategory)
open HigherToposTheory.FiniteLimitColimit (restrictFunctors restrictFunctors_ι)
open LeanFormalizations.Quasicategories
  (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Presentable.ColimitCategoryTensor

noncomputable section

variable {𝒦 : ObjectProperty SSet.{u}} {n m : SimplexCategoryᵒᵖ} {I₀ : Type u} {I : Type (u + 1)}
  (e : I₀ ≃ I) {X : I → ColimitQuasicategory.{u} 𝒦} {Y : ColimitQuasicategory.{u} 𝒦}

private theorem simplicialULiftExpComparison_app {A B : SSet.{u}} (φ : ((ihom A).obj B).obj n)
    (f : n ⟶ m) (x : A.obj m) :
    ((simplicialULiftExpComparison.{u, v} A B).app n (ULift.up φ)).app m f (ULift.up x) =
      ULift.up (φ.app m f x) := by
  refine (congrArg ((SSet.uliftFunctor.{v, u}.map ((ihom.ev A).app B)).app m)
    (uliftFunctor_μ_app m (ULift.up x) (ULift.up (((ihom A).obj B).map f φ)))).trans (ULift.ext ?_)
  change φ.app m (f ≫ 𝟙 m) x = _
  rw [Category.comp_id]

/-- The multifunctor of small quasicategories given by a simplex of operations. -/
@[expose] def smallMul (φ : (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}).obj n) :
    ((ihom (∏ᶜ fun i ↦ (X (e i)).1.1)).obj Y.1.1).obj n :=
  ((colimitMulIsoULiftEquivalenceCore 𝒦 e X Y).hom.app n φ).down.1.1

/-- The map `smallMul` is compatible with the simplicial operators. -/
theorem smallMul_map (φ : (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}).obj n) (s : n ⟶ m) :
    smallMul e ((colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}).map s φ) =
      ((ihom (∏ᶜ fun i ↦ (X (e i)).1.1)).obj Y.1.1).map s (smallMul e φ) :=
  congrArg (fun z ↦ z.down.1.1)
    (NatTrans.naturality_apply (colimitMulIsoULiftEquivalenceCore 𝒦 e X Y).hom s φ)

/-- An element of the small product as an element of the product in the next universe. -/
def liftElement (y : (∏ᶜ fun i ↦ (X (e i)).1.1 : SSet.{u}).obj m) :
    (prodMarked I fun i ↦ (X i).1).obj.obj m :=
  (prodMarkedIsoSmall e fun i ↦ (X i).1).inv.hom.app m (ULift.up y)

/-- The values of an operation are the values of the corresponding multifunctor. -/
theorem mulValue_liftElement (φ : (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}).obj n)
    (f : n ⟶ m) (y : (∏ᶜ fun i ↦ (X (e i)).1.1 : SSet.{u}).obj m) :
    mulValue φ.1 f (liftElement e y) = ULift.up ((smallMul e φ).app m f y) := by
  have h := app_congr (colimitMulIsoULiftEquivalenceCore_hom_comp 𝒦 e X Y) φ
  exact (pre_app_app (prodMarkedIsoSmall e fun i ↦ (X i).1).inv.hom φ.1.1.1 f
    (ULift.up y)).symm.trans
    ((congrArg (fun ψ ↦ ψ.app m f (ULift.up y)) h).symm.trans
      (simplicialULiftExpComparison_app (smallMul e φ) f y))

/-- The components of `liftElement e y`. -/
theorem prodMarkedProj_liftElement (y : (∏ᶜ fun i ↦ (X (e i)).1.1 : SSet.{u}).obj m) (i : I₀) :
    (prodMarkedProj I (fun i ↦ (X i).1) (e i)).hom.app m (liftElement e y) =
      ULift.up ((Limits.Pi.π (fun i ↦ (X (e i)).1.1) i).app m y) := by
  have h (j : I₀) (hj : j = i) : Limits.Pi.π (fun i ↦ (X (e i)).1.1) j ≫
      eqToHom (by rw [hj]) = Limits.Pi.π (fun i ↦ (X (e i)).1.1) i := by
    subst hj
    exact Category.comp_id _
  have h' := prodMarkedIsoSmall_inv_comp_proj e (fun i ↦ (X i).1) (e i)
  rw [h _ (e.symm_apply_apply i)] at h'
  exact app_congr h' (ULift.up.{u + 1} y)

/-- The multifunctor of small quasicategories given by an operation. -/
def smallFunctor (v : (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}) _⦋0⦌) :
    (∏ᶜ fun i : I₀ ↦ (X (e i)).1.1) ⟶ Y.1.1 :=
  (functionSpaceVertexEquiv _ _).symm (smallMul e v)

/-- The values of an operation are the values of `smallFunctor`. -/
theorem mulValue_constSimplex_liftElement
    (v : (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}) _⦋0⦌) (f : n ⟶ m)
    (y : (∏ᶜ fun i ↦ (X (e i)).1.1 : SSet.{u}).obj m) :
    mulValue (constSimplex v n).1 f (liftElement e y) =
      ULift.up ((smallFunctor e v).app m y) := by
  refine (mulValue_liftElement e (constSimplex v n) f y).trans (ULift.ext ?_)
  exact congrArg (fun φ ↦ φ.app m f y) (smallMul_map e v (n.unop.const ⦋0⦌ 0).op)

/-- Composition with operations corresponds to composition with multifunctors. -/
theorem precomp_colimitOperad_comp_iso {J : Type (u + 1)} [Finite I] [Finite J]
    {F : J → Type (u + 1)} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {J₀ : Type u} (eJ : J₀ ≃ J)
    {F₀ : J₀ → Type u} (eF : ∀ j, F₀ j ≃ F (eJ j)) (X : I → ColimitQuasicategory.{u} 𝒦)
    {Y : J → ColimitQuasicategory.{u} 𝒦} (Z : ColimitQuasicategory.{u} 𝒦)
    (a : ∀ j, (colimitMulSubcomplex 𝒦 (F j) (fun i ↦ X (e ⟨j, i⟩)) (Y j) : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ f : _ ⟶ Z.1.1, PreservesColimitsSeparatelyFamily 𝒦 f →
      PreservesColimitsSeparatelyFamily 𝒦
        (sigmaProdMap _ _ (fun j ↦ smallFunctor (eF j) (a (eJ j))) ≫ f)) :
    (colimitOperad 𝒦).precomp e X Z a ≫
        (colimitMulIsoULiftEquivalenceCore 𝒦 ((Equiv.sigmaCongr eJ eF).trans e) X Z).hom =
      (colimitMulIsoULiftEquivalenceCore 𝒦 eJ Y Z).hom ≫ SSet.uliftFunctor.{u + 1, u}.map
        (equivalenceCoreMap (restrictFunctors _ h)) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_)
  refine ULift.ext (Subtype.ext (Subtype.ext (Functor.HomObj.ext (funext₂ fun m f ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ ?_))))
  let eI := (Equiv.sigmaCongr eJ eF).trans e
  let W₀ (j : J₀) (i : F₀ j) : SSet.{u} := (X (eI ⟨j, i⟩)).1.1
  let g (j : J₀) : ∏ᶜ W₀ j ⟶ (Y (eJ j)).1.1 := smallFunctor (eF j) (a (eJ j))
  let y : (∏ᶜ fun p : Σ j, F₀ j ↦ W₀ p.1 p.2).obj m := y
  let σ := ((colimitMulIsoULiftEquivalenceCore 𝒦 eJ Y Z).hom.app n φ).down.1
  have h₁ : ((restrictFunctors (sigmaProdMap W₀ _ g) h).app n σ).1.app m f y =
      (smallMul eJ φ).app m f ((sigmaProdMap W₀ _ g).app m y) :=
    (congrArg (fun ψ ↦ ψ.app m f y) (app_congr (restrictFunctors_ι _ h) σ)).trans
      (pre_app_app (sigmaProdMap W₀ _ g) (smallMul eJ φ) f y)
  refine Eq.trans ?_ h₁.symm
  refine congrArg ULift.down ((mulValue_liftElement eI _ f y).symm.trans
    (Eq.trans ?_ (mulValue_liftElement eJ φ f _)))
  refine (mulValue_colimitOperad_comp _ _ _ _ f _).trans (congrArg (mulValue φ.1 f) ?_)
  refine prodElement_ext fun j ↦ ?_
  obtain ⟨j, rfl⟩ := eJ.surjective j
  rw [prodMarkedProj_prodElement]
  refine Eq.trans ?_ (prodMarkedProj_liftElement eJ ((sigmaProdMap W₀ _ g).app m y) j).symm
  have h₂ := app_congr (sigmaProdMap_comp_π W₀ (fun j ↦ (Y (eJ j)).1.1) g j) y
  refine Eq.trans ?_ (congrArg ULift.up.{u + 1} h₂.symm)
  let π (i : F₀ j) := Limits.Pi.π (fun p : Σ j, F₀ j ↦ W₀ p.1 p.2) ⟨j, i⟩
  let q := Limits.Pi.lift π
  refine Eq.trans (congrArg _ ?_)
    (mulValue_constSimplex_liftElement (eF j) (a (eJ j)) f (q.app m y))
  refine prodElement_ext fun i ↦ ?_
  obtain ⟨i, rfl⟩ := (eF j).surjective i
  rw [prodMarkedProj_prodElement, castValue_rfl]
  refine (prodMarkedProj_liftElement eI y ⟨j, i⟩).trans (Eq.trans (congrArg ULift.up.{u + 1} ?_)
    (prodMarkedProj_liftElement (X := fun i ↦ X (e ⟨eJ j, i⟩)) (eF j) (q.app m y) i).symm)
  exact (app_congr (Limits.Pi.lift_comp_π π i) y).symm

/-- Every functor that preserves colimits separately in each variable is given by an operation. -/
theorem exists_smallFunctor_eq (f : (∏ᶜ fun i : I₀ ↦ (X (e i)).1.1) ⟶ Y.1.1)
    (hf : PreservesColimitsSeparatelyFamily 𝒦 f) :
    ∃ v : (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}) _⦋0⦌, smallFunctor e v = f := by
  have : Y.1.1.Quasicategory := Y.1.2
  have := quasicategory_multifunctorsPreservingColimits 𝒦 (fun i : I₀ ↦ (X (e i)).1.1) Y.1.1
  let w : (equivalenceCore (multifunctorsPreservingColimits 𝒦 (fun i : I₀ ↦ (X (e i)).1.1)
      Y.1.1 : SSet.{u}) : SSet.{u}) _⦋0⦌ :=
    equivalenceCoreVertex ⟨functionSpaceVertexEquiv _ _ f,
      (functionSpaceVertexEquiv_mem_multifunctorsPreservingColimits f).2 hf⟩
  let φ := colimitMulIsoULiftEquivalenceCore 𝒦 e X Y
  have h := app_congr φ.inv_hom_id (ULift.up.{u + 1} w)
  have h' : smallMul e (φ.inv.app _ (ULift.up w)) = functionSpaceVertexEquiv _ _ f :=
    congrArg (fun z : ULift.{u + 1} ((equivalenceCore (multifunctorsPreservingColimits 𝒦
      (fun i : I₀ ↦ (X (e i)).1.1) Y.1.1 : SSet.{u}) : SSet.{u}) _⦋0⦌) ↦ z.down.1.1) h
  exact ⟨φ.inv.app _ (ULift.up w), (Equiv.symm_apply_eq _).2 h'⟩

/-- Composition with operations that correspond to universal multimorphisms is a weak
equivalence. -/
theorem weakEquivalence_precomp_colimitOperad {J : Type (u + 1)} [Finite I] [Finite J]
    {F : J → Type (u + 1)} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I)
    (X : I → ColimitQuasicategory.{u} 𝒦) {Y : J → ColimitQuasicategory.{u} 𝒦}
    (Z : ColimitQuasicategory.{u} 𝒦)
    (a : ∀ j, (colimitMulSubcomplex 𝒦 (F j) (fun i ↦ X (e ⟨j, i⟩)) (Y j) : SSet.{u + 1}) _⦋0⦌)
    (ha : ∀ j, ∃ (F₀ : Type u) (eF : F₀ ≃ F j), IsUniversalMultimorphism 𝒦
      (fun i ↦ (X (e ⟨j, eF i⟩)).1.1) (Y j).1.1 (smallFunctor eF (a j))) :
    simplicialGeometricWeakEquivalences ((colimitOperad 𝒦).precomp e X Z a) := by
  let eJ : ULift.{u} (Fin (Nat.card J)) ≃ J := Equiv.ulift.trans (Finite.equivFin J).symm
  choose F₀ eF hφ using fun j ↦ ha (eJ j)
  have : Z.1.1.Quasicategory := Z.1.2
  have := quasicategory_multifunctorsPreservingColimits 𝒦 (fun j ↦ (Y (eJ j)).1.1) Z.1.1
  have := quasicategory_multifunctorsPreservingColimits 𝒦
    (fun p : Σ j, F₀ j ↦ (X (e ⟨eJ p.1, eF p.1 p.2⟩)).1.1) Z.1.1
  obtain ⟨h, h'⟩ := restrictsEquivalently_sigmaProdMap hφ Z.2
  have h'' := (simplicialGeometricWeakEquivalences_ulift_iff _).2
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences h'))
  refine (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
    (colimitMulIsoULiftEquivalenceCore 𝒦 ((Equiv.sigmaCongr eJ eF).trans e) X Z).hom).1 ?_
  rw [precomp_colimitOperad_comp_iso e eJ eF X Z a h]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) h''

/-- Each small family of colors is the source of an operation that corresponds to a universal
multimorphism. -/
theorem exists_isUniversalMultimorphism_smallFunctor {ι : Type u} (K : ι → SSet.{u})
    [Finite I] (X : I → ColimitQuasicategory.{u} fun S ↦ ∃ i, S = K i) :
    ∃ (Y : ColimitQuasicategory.{u} fun S ↦ ∃ i, S = K i)
      (v : (colimitMulSubcomplex (fun S ↦ ∃ i, S = K i) I X Y : SSet.{u + 1}) _⦋0⦌)
      (I₀ : Type u) (e : I₀ ≃ I), IsUniversalMultimorphism (fun S ↦ ∃ i, S = K i)
        (fun i ↦ (X (e i)).1.1) Y.1.1 (smallFunctor e v) := by
  let e : ULift.{u} (Fin (Nat.card I)) ≃ I := Equiv.ulift.trans (Finite.equivFin I).symm
  obtain ⟨Y, φ, hφ⟩ := exists_universalMultimorphism K fun i ↦ (X (e i)).1
  obtain ⟨v, rfl⟩ := exists_smallFunctor_eq e φ hφ.preserves
  exact ⟨Y, v, _, e, hφ⟩

/-- The operadic nerve of the colored operad of ∞-categories with colimits is a coCartesian
fibration over `N(Fin_*)`. -/
theorem isCocartesianFibration_colimitOperadProj {ι : Type u} (K : ι → SSet.{u}) :
    IsCocartesianFibration (colimitOperad fun S ↦ ∃ i, S = K i).operadicNerveProjection := by
  refine SimplicialColoredOperad.isCocartesianFibration_operadicNerveProjection
    (isFibrant_colimitOperad _) fun A N α ↦ ?_
  choose Y v I₀ e h using fun k ↦ exists_isUniversalMultimorphism_smallFunctor K
    fun i : FinitePointed.Fiber α k ↦ A.2 i.1
  exact ⟨Y, v, fun T g Z k ↦ weakEquivalence_precomp_colimitOperad _ _ Z _
    fun j ↦ ⟨I₀ j.1, e j.1, h j.1⟩⟩

end

end HigherAlgebra.Presentable.ColimitCategoryTensor
