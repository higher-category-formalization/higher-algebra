module

public import HigherAlgebra.ColoredOperad.Simplicial.InfinityOperad
public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint

import HigherAlgebra.MarkedSimplicialSet.AbsoluteEquivalences
import HigherAlgebra.SimplicialSet.ProductSimplices
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import HigherToposTheory.Chapter6.FunctorFamilies

/-!
# The simplicial colored operad `Cat_∞(𝒦)^⊗`

For a collection `𝒦 : ObjectProperty SSet.{u}` of indexing shapes, this module constructs the
simplicial colored operad `colimitOperad 𝒦` whose colors are small quasicategories admitting
`𝒦`-indexed colimits and whose `I`-ary multimorphisms are functors out of the product preserving
`𝒦`-indexed colimits separately in each variable.

We prove that every multimorphism simplicial set is a Kan complex (`isFibrant_colimitOperad`),
so the operadic nerve `(colimitOperad 𝒦).operadicNerve` is a quasicategory and its projection to
`FinitePointed.nerve` is an ∞-operad (`isInfinityOperad_colimitOperadProj`).
-/

public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.CocompletionInclusionAdjoint (ColimitQuasicategory)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherAlgebra.Presentable.ColimitCategoryTensor

noncomputable section

/-! ### Marked products and separately colimit-preserving multimorphisms -/

/-- Lifted collection of diagram shapes in `SSet.{u + 1}` corresponding to a collection `𝒦` of
`u`-small simplicial sets. -/
@[expose] def liftedShapes (𝒦 : ObjectProperty SSet.{u}) : ObjectProperty SSet.{u + 1} :=
  fun L ↦ ∃ K : SSet.{u}, 𝒦 K ∧ L = (SSet.uliftFunctor.{u + 1, u}).obj K

/-- Categorical product in `MarkedSSet.{u + 1}` of a family of naturally marked small
quasicategories. An edge is marked iff every projection is marked. -/
@[expose] def prodMarked (I : Type (u + 1)) (X : I → SmallQuasicategory.{u}) :
    MarkedSSet.{u + 1} where
  obj := ∏ᶜ fun i : I ↦ (smallQuasicategoryMarkedValue (X i)).obj
  marked := Set.ofPred fun e ↦ ∀ i : I,
    e ≫ Limits.Pi.π (fun j ↦ (smallQuasicategoryMarkedValue (X j)).obj) i ∈
      (smallQuasicategoryMarkedValue (X i)).marked
  const_mem x i := by
    change SSet.const x ≫ Limits.Pi.π _ i ∈ _
    rw [SSet.const_comp]
    exact (smallQuasicategoryMarkedValue (X i)).const_mem _

/-- Projection out of `prodMarked I X` in `MarkedSSet.{u + 1}`. -/
@[expose] def prodMarkedProj (I : Type (u + 1)) (X : I → SmallQuasicategory.{u}) (i : I) :
    prodMarked I X ⟶ smallQuasicategoryMarkedValue (X i) where
  hom := Limits.Pi.π (fun j ↦ (smallQuasicategoryMarkedValue (X j)).obj) i
  map_mem he := he i

/-- Universal lift into `prodMarked I X` in `MarkedSSet.{u + 1}`. -/
@[expose] def prodMarkedLift {A : MarkedSSet.{u + 1}} {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} (f : ∀ i : I, A ⟶ smallQuasicategoryMarkedValue (X i)) :
    A ⟶ prodMarked I X where
  hom := Limits.Pi.lift fun i ↦ (f i).hom
  map_mem {e} he i := by
    have hpi : (e ≫ Limits.Pi.lift fun j ↦ (f j).hom) ≫
        Limits.Pi.π (fun j ↦ (smallQuasicategoryMarkedValue (X j)).obj) i = e ≫ (f i).hom := by
      rw [Category.assoc, Limits.Pi.lift_comp_π]
    change (e ≫ Limits.Pi.lift fun j ↦ (f j).hom) ≫
      Limits.Pi.π (fun j ↦ (smallQuasicategoryMarkedValue (X j)).obj) i ∈ _
    rw [hpi]
    exact (f i).map_mem he

/-- The components of `prodMarkedLift f` are the maps `f i`. -/
theorem prodMarkedLift_comp_proj {A : MarkedSSet.{u + 1}} {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} (f : ∀ i : I, A ⟶ smallQuasicategoryMarkedValue (X i))
    (i : I) :
    prodMarkedLift f ≫ prodMarkedProj I X i = f i := by
  apply MarkedSSet.hom_ext
  exact Limits.Pi.lift_comp_π (fun j ↦ (f j).hom) i

/-- Underlying marked map of an `n`-simplex of `MarkedSSet.sharpMap (prodMarked I X) Y`. -/
@[expose] def sharpSimplexToMarked {n : SimplexCategoryᵒᵖ} {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (φ : (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) :
      SSet.{u + 1}).obj n) :
    MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Y :=
  MarkedSSet.sharpMapEquiv (stdSimplex.obj n.unop : SSet.{u + 1}) (prodMarked I X)
    (smallQuasicategoryMarkedValue Y) (SSet.yonedaEquiv.symm φ)

/-- Inverse equivalence from marked maps `Δ[n]♯ ⊗ prodMarked I X ⟶ Y` to `n`-simplices of
`MarkedSSet.sharpMap`. -/
@[expose] def markedToSharpSimplex {n : SimplexCategoryᵒᵖ} {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (φ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Y) :
    (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) :
      SSet.{u + 1}).obj n :=
  SSet.yonedaEquiv ((MarkedSSet.sharpMapEquiv (stdSimplex.obj n.unop : SSet.{u + 1})
    (prodMarked I X) (smallQuasicategoryMarkedValue Y)).symm φ)

private theorem sharpSimplexToMarked_markedToSharpSimplex {n : SimplexCategoryᵒᵖ}
    {I : Type (u + 1)} {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (φ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Y) :
    sharpSimplexToMarked (markedToSharpSimplex φ) = φ := by
  dsimp only [sharpSimplexToMarked, markedToSharpSimplex]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Canonical marked map `A ⟶ Δ[0]♯ ⊗ A`. -/
@[expose] def toZeroProdMarked (A : MarkedSSet.{u + 1}) :
    A ⟶ MarkedSSet.sharp.obj (stdSimplex.obj ⦋0⦌ : SSet.{u + 1}) ⊗ A :=
  lift ⟨stdSimplex.isTerminalObj₀.from A.obj, fun _ ↦ trivial⟩ (𝟙 A)

/-- Evaluate a vertex of `MarkedSSet.sharpMap (prodMarked I X) Y` as a functor
`(prodMarked I X).obj ⟶ Y.obj`. -/
@[expose] def sharpVertexFunctor {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (v : (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) :
      SSet.{u + 1}) _⦋0⦌) :
    (prodMarked I X).obj ⟶ (smallQuasicategoryMarkedValue Y).obj :=
  (toZeroProdMarked (prodMarked I X) ≫ sharpSimplexToMarked v).hom

/-- Marked slice inclusion into `prodMarked I X` varying coordinate `i₀` and fixing all other
coordinates at `x i`. -/
@[expose] def coordSliceMarked (I : Type (u + 1)) (X : I → SmallQuasicategory.{u}) (i₀ : I)
    (x : ∀ i : I, (smallQuasicategoryMarkedValue (X i)).obj _⦋0⦌) :
    smallQuasicategoryMarkedValue (X i₀) ⟶ prodMarked I X :=
  letI := Classical.decEq I
  prodMarkedLift fun i ↦
    if h : i = i₀ then
      eqToHom (by rw [h])
    else
      ⟨SSet.const (x i), fun _ ↦ by
        rw [SSet.comp_const]
        exact (smallQuasicategoryMarkedValue (X i)).const_mem _⟩

/-- Slice inclusion on underlying simplicial sets. -/
@[expose] def coordSlice (I : Type (u + 1)) (X : I → SmallQuasicategory.{u}) (i₀ : I)
    (x : ∀ i : I, (smallQuasicategoryMarkedValue (X i)).obj _⦋0⦌) :
    (smallQuasicategoryMarkedValue (X i₀)).obj ⟶ (prodMarked I X).obj :=
  (coordSliceMarked I X i₀ x).hom

/-- The `I`-ary multimorphism simplicial set for `colimitOperad 𝒦`: the full subcomplex of
`MarkedSSet.sharpMap (prodMarked I X) Y` spanned by functors preserving `𝒦`-indexed colimits
separately in each variable. -/
@[expose] def colimitMulSubcomplex (𝒦 : ObjectProperty SSet.{u})
    (I : Type (u + 1)) (X : I → ColimitQuasicategory.{u} 𝒦) (Y : ColimitQuasicategory.{u} 𝒦) :
    (MarkedSSet.sharpMap (prodMarked I (fun i ↦ (X i).1))
      (smallQuasicategoryMarkedValue Y.1) : SSet.{u + 1}).Subcomplex :=
  fullSubcategory _ fun f ↦
    ∀ (i₀ : I) (x : ∀ i : I, (smallQuasicategoryMarkedValue (X i).1).obj _⦋0⦌),
      PreservesColimitsIndexedBy (liftedShapes 𝒦)
        (coordSlice I (fun i ↦ (X i).1) i₀ x ≫
          sharpVertexFunctor (HomotopyCategory.objEquiv f))

/-- The vertices of `colimitMulSubcomplex` are the functors that preserve the colimits separately in
each variable. -/
theorem mem_colimitMulSubcomplex_zero {𝒦 : ObjectProperty SSet.{u}}
    {I : Type (u + 1)} {X : I → ColimitQuasicategory.{u} 𝒦} {Y : ColimitQuasicategory.{u} 𝒦}
    {v : (MarkedSSet.sharpMap (prodMarked I (fun i ↦ (X i).1))
      (smallQuasicategoryMarkedValue Y.1) : SSet.{u + 1}) _⦋0⦌} :
    v ∈ (colimitMulSubcomplex 𝒦 I X Y).obj (op ⦋0⦌) ↔
      ∀ (i₀ : I) (x : ∀ i : I, (smallQuasicategoryMarkedValue (X i).1).obj _⦋0⦌),
        PreservesColimitsIndexedBy (liftedShapes 𝒦)
          (coordSlice I (fun i ↦ (X i).1) i₀ x ≫ sharpVertexFunctor v) :=
  mem_fullSubcategory_obj_zero _ v

/-! ### Values of multimorphisms -/

section Values

variable {n m k : SimplexCategoryᵒᵖ} {I J : Type (u + 1)} {X : I → SmallQuasicategory.{u}}
  {Y : SmallQuasicategory.{u}}

/-- The value of a simplex of the space of multimorphisms on a simplex `f` of `Δ[n]` and a simplex
of the product. -/
@[expose] def mulValue (φ : (MarkedSSet.sharpMap (prodMarked I X)
      (smallQuasicategoryMarkedValue Y) : SSet.{u + 1}).obj n) (f : n ⟶ m)
    (x : (prodMarked I X).obj.obj m) : (smallQuasicategoryMarkedValue Y).obj.obj m :=
  φ.1.1.app m f x

/-- A simplex of the space of multimorphisms is determined by its values. -/
theorem mulValue_ext {φ ψ : (MarkedSSet.sharpMap (prodMarked I X)
      (smallQuasicategoryMarkedValue Y) : SSet.{u + 1}).obj n}
    (h : ∀ m (f : n ⟶ m) x, mulValue φ f x = mulValue ψ f x) : φ = ψ :=
  Subtype.ext (Subtype.ext (Functor.HomObj.ext (funext fun m ↦ funext fun f ↦
    ConcreteCategory.hom_ext _ _ (h m f))))

/-- The values after a simplicial operator `s`. -/
theorem mulValue_map (φ : (MarkedSSet.sharpMap (prodMarked I X)
      (smallQuasicategoryMarkedValue Y) : SSet.{u + 1}).obj n) (s : n ⟶ k) (f : k ⟶ m)
    (x : (prodMarked I X).obj.obj m) :
    mulValue ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map s φ) f x = mulValue φ (s ≫ f) x :=
  rfl

/-- The values are compatible with the simplicial operators of `Y`. -/
theorem map_mulValue (φ : (MarkedSSet.sharpMap (prodMarked I X)
      (smallQuasicategoryMarkedValue Y) : SSet.{u + 1}).obj n) (f : n ⟶ m) (g : m ⟶ k)
    (x : (prodMarked I X).obj.obj m) :
    (smallQuasicategoryMarkedValue Y).obj.map g (mulValue φ f x) =
      mulValue φ (f ≫ g) ((prodMarked I X).obj.map g x) :=
  (ConcreteCategory.congr_hom (φ.1.1.naturality g f) x).symm

/-- The values of the marked map that corresponds to a simplex. -/
theorem sharpSimplexToMarked_app (φ : (MarkedSSet.sharpMap (prodMarked I X)
      (smallQuasicategoryMarkedValue Y) : SSet.{u + 1}).obj n) (f : n ⟶ m)
    (x : (prodMarked I X).obj.obj m) :
    (sharpSimplexToMarked φ).hom.app m (stdSimplex.objEquiv.{u + 1}.symm f.unop, x) =
      mulValue φ f x := by
  change φ.1.1.app m ((stdSimplex.objEquiv.{u + 1} (stdSimplex.objEquiv.symm f.unop)).op ≫
    𝟙 m) x = _
  rw [Equiv.apply_symm_apply, Category.comp_id]
  rfl

/-- The values of the simplex that corresponds to a marked map. -/
theorem mulValue_markedToSharpSimplex
    (φ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Y) (f : n ⟶ m) (x : (prodMarked I X).obj.obj m) :
    mulValue (markedToSharpSimplex φ) f x =
      φ.hom.app m (stdSimplex.objEquiv.{u + 1}.symm f.unop, x) := by
  rw [← sharpSimplexToMarked_app, sharpSimplexToMarked_markedToSharpSimplex]

/-- The values of the functor that corresponds to a vertex. -/
theorem sharpVertexFunctor_app (v : (MarkedSSet.sharpMap (prodMarked I X)
      (smallQuasicategoryMarkedValue Y) : SSet.{u + 1}) _⦋0⦌) (x : (prodMarked I X).obj.obj m) :
    (sharpVertexFunctor v).app m x = mulValue v (m.unop.const ⦋0⦌ 0).op x := by
  rw [← sharpSimplexToMarked_app]
  refine congrArg ((sharpSimplexToMarked v).hom.app m) (Prod.ext ?_ rfl)
  exact stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-! ### Elements of the product -/

variable {Z : SmallQuasicategory.{u}} {W : I → SmallQuasicategory.{u}}

/-- The element of the product with given components. -/
def prodElement (x : ∀ i, (smallQuasicategoryMarkedValue (X i)).obj.obj m) :
    (prodMarked I X).obj.obj m :=
  piMk x

/-- The components of `prodElement`. -/
theorem prodMarkedProj_prodElement (x : ∀ i, (smallQuasicategoryMarkedValue (X i)).obj.obj m)
    (i : I) : (prodMarkedProj I X i).hom.app m (prodElement x) = x i :=
  π_app_piMk x i

/-- Elements of the product are equal if their components are equal. -/
theorem prodElement_ext {x y : (prodMarked I X).obj.obj m}
    (h : ∀ i, (prodMarkedProj I X i).hom.app m x = (prodMarkedProj I X i).hom.app m y) :
    x = y :=
  piMk_ext h

/-- An element of the product is given by its components. -/
theorem prodElement_proj (x : (prodMarked I X).obj.obj m) :
    prodElement (fun i ↦ (prodMarkedProj I X i).hom.app m x) = x :=
  piMk_π_app x

/-- The simplicial operators act on each component. -/
theorem map_prodElement (g : m ⟶ k)
    (x : ∀ i, (smallQuasicategoryMarkedValue (X i)).obj.obj m) :
    (prodMarked I X).obj.map g (prodElement x) =
      prodElement fun i ↦ (smallQuasicategoryMarkedValue (X i)).obj.map g (x i) :=
  map_piMk g x

/-- The components of the values of a map into the product. -/
theorem prodMarkedLift_app {A : MarkedSSet.{u + 1}}
    (f : ∀ i, A ⟶ smallQuasicategoryMarkedValue (X i)) (a : A.obj.obj m) :
    (prodMarkedLift f).hom.app m a = prodElement fun i ↦ (f i).hom.app m a :=
  piLift_app (fun i ↦ (f i).hom) a

/-- Change the color of an element of a small quasicategory along an equality. -/
abbrev castValue {A B : SmallQuasicategory.{u}} (h : A = B)
    (x : (smallQuasicategoryMarkedValue A).obj.obj m) :
    (smallQuasicategoryMarkedValue B).obj.obj m :=
  (eqToHom (congrArg smallQuasicategoryMarkedValue h)).hom.app m x

/-- Nothing changes along the reflexive equality. -/
theorem castValue_rfl {A : SmallQuasicategory.{u}}
    (x : (smallQuasicategoryMarkedValue A).obj.obj m) : castValue rfl x = x :=
  rfl

/-- A family of elements is compatible with equalities of indices. -/
theorem castValue_apply (x : ∀ i, (smallQuasicategoryMarkedValue (X i)).obj.obj m) {i i' : I}
    (h : i = i') : castValue (congrArg X h) (x i) = x i' := by
  subst h
  rfl

/-- The values of a slice inclusion. -/
theorem coordSlice_app [DecidableEq I] (i₀ : I)
    (x : ∀ i, (smallQuasicategoryMarkedValue (X i)).obj _⦋0⦌)
    (z : (smallQuasicategoryMarkedValue (X i₀)).obj.obj m) :
    (coordSlice I X i₀ x).app m z = prodElement (Function.update (fun i ↦
      (smallQuasicategoryMarkedValue (X i)).obj.map (m.unop.const ⦋0⦌ 0).op (x i)) i₀ z) := by
  refine (prodMarkedLift_app _ z).trans (congrArg prodElement (funext fun i ↦ ?_))
  by_cases h : i = i₀
  · subst h
    simp
  · simp [h]

/-! ### Operad units, composition, and laws -/

/-- The composition of multimorphisms, as a map of marked simplicial sets. -/
private def markedComp {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {W : ∀ j, F j → SmallQuasicategory.{u}} {Y : J → SmallQuasicategory.{u}}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗
      prodMarked (F j) (W j) ⟶ smallQuasicategoryMarkedValue (Y j))
    (ψ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked J Y ⟶
      smallQuasicategoryMarkedValue Z) :
    MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Z :=
  lift (fst _ _) (prodMarkedLift fun j ↦ lift (fst _ _) (prodMarkedLift fun a ↦
    snd _ _ ≫ prodMarkedProj I X (e ⟨j, a⟩) ≫ eqToHom (by rw [h j a])) ≫ φ j) ≫ ψ

private def sharpOne (X : SmallQuasicategory.{u}) : (MarkedSSet.sharpMap
    (prodMarked PUnit fun _ ↦ X) (smallQuasicategoryMarkedValue X) : SSet.{u + 1}) _⦋0⦌ :=
  markedToSharpSimplex (snd _ _ ≫ prodMarkedProj PUnit (fun _ ↦ X) PUnit.unit)

private def sharpComp {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {W : ∀ j, F j → SmallQuasicategory.{u}} {Y : J → SmallQuasicategory.{u}}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, (MarkedSSet.sharpMap (prodMarked (F j) (W j)) (smallQuasicategoryMarkedValue (Y j)) :
      SSet.{u + 1}).obj n)
    (ψ : (MarkedSSet.sharpMap (prodMarked J Y) (smallQuasicategoryMarkedValue Z) :
      SSet.{u + 1}).obj n) :
    (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Z) :
      SSet.{u + 1}).obj n :=
  markedToSharpSimplex (markedComp e h (fun j ↦ sharpSimplexToMarked (φ j))
    (sharpSimplexToMarked ψ))

private theorem mulValue_sharpOne (f : op ⦋0⦌ ⟶ m) (x : (prodMarked PUnit fun _ ↦ Y).obj.obj m) :
    mulValue (sharpOne Y) f x = (prodMarkedProj PUnit (fun _ ↦ Y) PUnit.unit).hom.app m x :=
  mulValue_markedToSharpSimplex _ f x

private theorem mulValue_sharpComp {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {W : ∀ j, F j → SmallQuasicategory.{u}} {Y : J → SmallQuasicategory.{u}}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, (MarkedSSet.sharpMap (prodMarked (F j) (W j)) (smallQuasicategoryMarkedValue (Y j)) :
      SSet.{u + 1}).obj n)
    (ψ : (MarkedSSet.sharpMap (prodMarked J Y) (smallQuasicategoryMarkedValue Z) :
      SSet.{u + 1}).obj n) (f : n ⟶ m) (x : (prodMarked I X).obj.obj m) :
    mulValue (sharpComp e h φ ψ) f x = mulValue ψ f (prodElement fun j ↦ mulValue (φ j) f
      (prodElement fun a ↦ castValue (h j a).symm
        ((prodMarkedProj I X (e ⟨j, a⟩)).hom.app m x))) := by
  rw [sharpComp, mulValue_markedToSharpSimplex, ← sharpSimplexToMarked_app]
  refine congrArg ((sharpSimplexToMarked ψ).hom.app m) (Prod.ext rfl ?_)
  refine (prodMarkedLift_app _ _).trans (congrArg prodElement (funext fun j ↦ ?_))
  rw [← sharpSimplexToMarked_app]
  exact congrArg ((sharpSimplexToMarked (φ j)).hom.app m) (Prod.ext rfl (prodMarkedLift_app _ _))

-- Only the lemmas above are used from here on.
attribute [local irreducible] mulValue sharpOne sharpComp prodElement

/-- Along each variable, a composite is a composite of multimorphisms along one variable. -/
private theorem coordSlice_sharpComp {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {Y : J → SmallQuasicategory.{u}}
    (φ : ∀ j, (MarkedSSet.sharpMap (prodMarked (F j) fun a ↦ X (e ⟨j, a⟩))
      (smallQuasicategoryMarkedValue (Y j)) : SSet.{u + 1}) _⦋0⦌)
    (ψ : (MarkedSSet.sharpMap (prodMarked J Y) (smallQuasicategoryMarkedValue Z) :
      SSet.{u + 1}) _⦋0⦌) (j₀ : J) (a₀ : F j₀)
    (x : ∀ i, (smallQuasicategoryMarkedValue (X i)).obj _⦋0⦌) :
    coordSlice I X (e ⟨j₀, a₀⟩) x ≫ sharpVertexFunctor (sharpComp e (fun _ _ ↦ rfl) φ ψ) =
      (coordSlice (F j₀) _ a₀ (fun a ↦ x (e ⟨j₀, a⟩)) ≫ sharpVertexFunctor (φ j₀)) ≫
        coordSlice J Y j₀ (fun j ↦ mulValue (φ j) (𝟙 _) (prodElement fun a ↦ x (e ⟨j, a⟩))) ≫
          sharpVertexFunctor ψ := by
  classical
  ext m z
  change (sharpVertexFunctor _).app m ((coordSlice I X _ x).app m z) =
    (sharpVertexFunctor ψ).app m ((coordSlice J Y j₀ _).app m
      ((sharpVertexFunctor (φ j₀)).app m ((coordSlice (F j₀) _ a₀ _).app m z)))
  rw [sharpVertexFunctor_app, mulValue_sharpComp, sharpVertexFunctor_app, coordSlice_app,
    coordSlice_app]
  refine congrArg (mulValue ψ _ ∘ prodElement) (funext fun j ↦ ?_)
  by_cases hj : j = j₀
  · subst hj
    rw [Function.update_self, sharpVertexFunctor_app, coordSlice_app]
    refine congrArg (mulValue (φ j) _ ∘ prodElement) (funext fun a ↦ ?_)
    refine (prodMarkedProj_prodElement _ _).trans ?_
    by_cases ha : a = a₀
    · subst ha
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne ha, Function.update_of_ne fun h ↦
        ha (eq_of_heq (Sigma.mk.inj (e.injective h)).2)]
  · rw [Function.update_of_ne hj, map_mulValue, map_prodElement, Category.id_comp]
    refine congrArg (mulValue (φ j) _ ∘ prodElement) (funext fun a ↦ ?_)
    refine (prodMarkedProj_prodElement _ _).trans ?_
    rw [Function.update_of_ne fun h ↦ hj (congrArg Sigma.fst (e.injective h))]

private theorem coordSlice_sharpOne (i : PUnit)
    (x : ∀ _ : PUnit, (smallQuasicategoryMarkedValue Y).obj _⦋0⦌) :
    coordSlice PUnit (fun _ ↦ Y) i x ≫ sharpVertexFunctor (sharpOne Y) = 𝟙 _ := by
  classical
  ext m z
  change (sharpVertexFunctor _).app m ((coordSlice PUnit _ i x).app m z) = z
  rw [sharpVertexFunctor_app, mulValue_sharpOne, coordSlice_app, prodMarkedProj_prodElement]
  exact Function.update_self (β := fun _ ↦ (smallQuasicategoryMarkedValue Y).obj.obj m) i z _

private theorem map_sharpComp {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {W : ∀ j, F j → SmallQuasicategory.{u}} {Y : J → SmallQuasicategory.{u}}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, (MarkedSSet.sharpMap (prodMarked (F j) (W j)) (smallQuasicategoryMarkedValue (Y j)) :
      SSet.{u + 1}).obj n)
    (ψ : (MarkedSSet.sharpMap (prodMarked J Y) (smallQuasicategoryMarkedValue Z) :
      SSet.{u + 1}).obj n) (s : n ⟶ m) :
    (MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map s (sharpComp e h φ ψ) =
      sharpComp e h (fun j ↦ (MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map s (φ j))
        ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map s ψ) :=
  mulValue_ext fun _ f x ↦ by simp only [mulValue_map, mulValue_sharpComp]

end Values

variable {𝒦 : ObjectProperty SSet.{u}}

private theorem sharpOne_mem (X : ColimitQuasicategory.{u} 𝒦) :
    sharpOne X.1 ∈ (colimitMulSubcomplex 𝒦 PUnit (fun _ ↦ X) X).obj (op ⦋0⦌) := by
  refine mem_colimitMulSubcomplex_zero.2 fun i x ↦ ?_
  rw [coordSlice_sharpOne]
  exact fun _ _ q hq ↦ (Category.comp_id q).symm ▸ hq

private theorem sharpComp_mem {n : SimplexCategoryᵒᵖ} {I J : Type (u + 1)} {F : J → Type (u + 1)}
    (e : (Σ j, F j) ≃ I) {X : I → ColimitQuasicategory.{u} 𝒦}
    {W : ∀ j, F j → ColimitQuasicategory.{u} 𝒦} {Y : J → ColimitQuasicategory.{u} 𝒦}
    {Z : ColimitQuasicategory.{u} 𝒦} (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, (colimitMulSubcomplex 𝒦 (F j) (W j) (Y j) : SSet.{u + 1}).obj n)
    (ψ : (colimitMulSubcomplex 𝒦 J Y Z : SSet.{u + 1}).obj n) :
    sharpComp e (fun j a ↦ congrArg Subtype.val (h j a)) (fun j ↦ (φ j).1) ψ.1 ∈
      (colimitMulSubcomplex 𝒦 I X Z).obj n := by
  obtain rfl : W = fun j a ↦ X (e ⟨j, a⟩) := funext₂ h
  refine (mem_fullSubcategory_obj _ _).2 fun v ↦ ?_
  refine (mem_fullSubcategory_obj_zero _ _).1 (mem_colimitMulSubcomplex_zero.2 fun i x ↦ ?_)
  obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective i
  rw [map_sharpComp, coordSlice_sharpComp]
  exact (mem_colimitMulSubcomplex_zero.1 ((colimitMulSubcomplex 𝒦 _ _ _).map v.op (φ j).2)
    a _).comp (mem_colimitMulSubcomplex_zero.1 ((colimitMulSubcomplex 𝒦 J Y Z).map v.op ψ.2) j _)

/-- The simplicial colored operad of small quasicategories with `𝒦`-indexed colimits and
separately `𝒦`-colimit-preserving multifunctors. -/
def colimitOperad (𝒦 : ObjectProperty SSet.{u}) :
    SimplicialColoredOperad (ColimitQuasicategory.{u} 𝒦)
      (fun I _ X Y ↦ (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1})) where
  one X := ⟨sharpOne X.1, sharpOne_mem X⟩
  comp e _ _ _ _ h φ ψ := ⟨_, sharpComp_mem e h φ ψ⟩
  map_comp s _ _ _ _ _ _ e _ _ _ _ h φ ψ := Subtype.ext (map_sharpComp e _ _ _ s)
  comp_one n I _ X Y φ := Subtype.ext (mulValue_ext fun m f x ↦ by
    refine (mulValue_sharpComp _ _ _ _ f x).trans ((mulValue_map _ _ _ _).trans
      ((mulValue_sharpOne _ _).trans ((prodMarkedProj_prodElement _ _).trans ?_)))
    exact congrArg (mulValue φ.1 f) (prodElement_proj x))
  one_comp n I _ X Y φ := Subtype.ext (mulValue_ext fun m f x ↦ by
    refine (mulValue_sharpComp _ _ _ _ f x).trans (congrArg (mulValue φ.1 f) ?_)
    refine (congrArg prodElement (funext fun i ↦ ?_)).trans (prodElement_proj x)
    exact (mulValue_sharpOne _ _).trans (prodMarkedProj_prodElement _ _))
  assoc n I J K _ _ _ G F H _ _ _ g f h r hr W X Y Z φ ψ χ :=
    Subtype.ext (mulValue_ext fun m s x ↦ by
      refine (mulValue_sharpComp _ _ _ _ s x).trans (Eq.trans ?_
        (mulValue_sharpComp _ _ _ _ s x).symm)
      refine Eq.trans ?_ (mulValue_sharpComp _ _ _ _ s _).symm
      refine congrArg (mulValue χ.1 s ∘ prodElement) (funext fun k ↦ ?_)
      refine (mulValue_sharpComp _ _ _ _ s _).trans ?_
      refine congrArg (mulValue (ψ k).1 s ∘ prodElement) (funext fun a ↦ ?_)
      rw [castValue_rfl, prodMarkedProj_prodElement]
      refine congrArg (mulValue (φ (f ⟨k, a⟩)).1 s ∘ prodElement) (funext fun b ↦ ?_)
      rw [prodMarkedProj_prodElement]
      exact castValue_apply (fun i ↦ (prodMarkedProj I (fun i ↦ (W i).1) i).hom.app m x)
        (hr k a b).symm)

/-- The unit as a map of marked simplicial sets. -/
theorem colimitOperad_one_val (X : ColimitQuasicategory.{u} 𝒦) :
    ((colimitOperad 𝒦).one X).1 =
      markedToSharpSimplex (snd _ _ ≫ prodMarkedProj PUnit (fun _ ↦ X.1) PUnit.unit) := by
  delta colimitOperad sharpOne
  rfl

/-- The composition as a map of marked simplicial sets. -/
theorem colimitOperad_comp_val {n : SimplexCategoryᵒᵖ} {I J : Type (u + 1)} [Finite I]
    [Finite J] {F : J → Type (u + 1)} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I)
    {X : I → ColimitQuasicategory.{u} 𝒦} {W : ∀ j, F j → ColimitQuasicategory.{u} 𝒦}
    {Y : J → ColimitQuasicategory.{u} 𝒦} {Z : ColimitQuasicategory.{u} 𝒦}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, (colimitMulSubcomplex 𝒦 (F j) (W j) (Y j) : SSet.{u + 1}).obj n)
    (ψ : (colimitMulSubcomplex 𝒦 J Y Z : SSet.{u + 1}).obj n) :
    ((colimitOperad 𝒦).comp e h φ ψ).1 = markedToSharpSimplex (lift (fst _ _)
      (prodMarkedLift fun j ↦ lift (fst _ _) (prodMarkedLift fun a ↦
        snd _ _ ≫ prodMarkedProj I (fun i ↦ (X i).1) (e ⟨j, a⟩) ≫ eqToHom (by rw [h j a])) ≫
          sharpSimplexToMarked (φ j).1) ≫ sharpSimplexToMarked ψ.1) := by
  delta colimitOperad sharpComp markedComp
  rfl

/-- The values of a unit. -/
theorem mulValue_colimitOperad_one (X : ColimitQuasicategory.{u} 𝒦) {m : SimplexCategoryᵒᵖ}
    (f : op ⦋0⦌ ⟶ m) (x : (prodMarked PUnit fun _ ↦ X.1).obj.obj m) :
    mulValue ((colimitOperad 𝒦).one X).1 f x =
      (prodMarkedProj PUnit (fun _ ↦ X.1) PUnit.unit).hom.app m x :=
  mulValue_sharpOne f x

/-- The values of a composite operation. -/
theorem mulValue_colimitOperad_comp {n m : SimplexCategoryᵒᵖ} {I J : Type (u + 1)} [Finite I]
    [Finite J] {F : J → Type (u + 1)} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I)
    {X : I → ColimitQuasicategory.{u} 𝒦} {W : ∀ j, F j → ColimitQuasicategory.{u} 𝒦}
    {Y : J → ColimitQuasicategory.{u} 𝒦} {Z : ColimitQuasicategory.{u} 𝒦}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, (colimitMulSubcomplex 𝒦 (F j) (W j) (Y j) : SSet.{u + 1}).obj n)
    (ψ : (colimitMulSubcomplex 𝒦 J Y Z : SSet.{u + 1}).obj n) (f : n ⟶ m)
    (x : (prodMarked I fun i ↦ (X i).1).obj.obj m) :
    mulValue ((colimitOperad 𝒦).comp e h φ ψ).1 f x =
      mulValue ψ.1 f (prodElement fun j ↦ mulValue (φ j).1 f (prodElement fun a ↦
        castValue (congrArg Subtype.val (h j a).symm)
          ((prodMarkedProj I (fun i ↦ (X i).1) (e ⟨j, a⟩)).hom.app m x))) :=
  mulValue_sharpComp _ _ _ _ f x

/-! ### Fibrancy and ∞-operad structure -/

/-- A full subcomplex of a Kan complex is a Kan complex. -/
private theorem kanComplex_fullSubcategory {K : SSet.{v}} [K.KanComplex]
    (P : ObjectProperty K.HomotopyCategory) : (fullSubcategory K P : SSet.{v}).KanComplex := by
  refine (kanComplex_iff_quasicategory_and_homotopyGroupoid _).2 ⟨inferInstance, ⟨fun {x y} f ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨e, rfl⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  have := ((kanComplex_iff_quasicategory_and_homotopyGroupoid K).1 inferInstance).2
  exact SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨P, rfl⟩ e inferInstance

/-- The simplicial sets of operations of `colimitOperad 𝒦` are Kan complexes. -/
theorem isFibrant_colimitOperad (𝒦 : ObjectProperty SSet.{u}) :
    (colimitOperad 𝒦).IsFibrant := by
  intro I _ X Y
  let : (catInfinity.lift Y.1).Quasicategory := inferInstance
  let : (MarkedSSet.sharpMap (prodMarked I (fun i ↦ (X i).1))
      (smallQuasicategoryMarkedValue Y.1) : SSet.{u + 1}).KanComplex :=
    have : (smallQuasicategoryMarkedValue Y.1).obj.Quasicategory := this
    eq_equivalenceMarking (smallQuasicategoryMarkedValue Y.1)
      (MarkedSSet.mem_naturalQuasicategory_marked_iff (X := catInfinity.lift Y.1)) ▸
        kanComplex_sharpMap_equivalenceMarking _ (catInfinity.lift Y.1)
  exact kanComplex_fullSubcategory _

/-- The operadic nerve of `colimitOperad 𝒦` is a quasicategory. -/
theorem quasicategory_colimitOperadNerve (𝒦 : ObjectProperty SSet.{u}) :
    (colimitOperad 𝒦).operadicNerve.Quasicategory :=
  (isFibrant_colimitOperad 𝒦).quasicategory_operadicNerve

/-- The operadic nerve projection of `colimitOperad 𝒦` is an ∞-operad. -/
theorem isInfinityOperad_colimitOperadProj (𝒦 : ObjectProperty SSet.{u}) :
    letI : (colimitOperad 𝒦).operadicNerve.Quasicategory := quasicategory_colimitOperadNerve 𝒦
    Operad.IsInfinityOperad (colimitOperad 𝒦).operadicNerveProjection := by
  let : (colimitOperad 𝒦).operadicNerve.Quasicategory := quasicategory_colimitOperadNerve 𝒦
  exact (isFibrant_colimitOperad 𝒦).isInfinityOperad_operadicNerveProjection

end

end HigherAlgebra.Presentable.ColimitCategoryTensor
