module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter5.PresentableFibrations
public import HigherToposTheory.Chapter6.SlicePresentability
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Data.Fintype.EquivFin

/-!
# Higher Algebra, Lemma 4.8.4.2

Let `𝒦` be a small collection of simplicial sets. Then the ∞-category `Cat_∞(𝒦)` is presentable,
and the tensor product `⊗ : Cat_∞(𝒦) × Cat_∞(𝒦) → Cat_∞(𝒦)` preserves small colimits separately
in each variable.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.CocompletionInclusionAdjoint (ColimitQuasicategory catInfinityColimit)
open HigherToposTheory.ColimitPreservingBifunctors (PreservesSmallColimitsSeparately)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace Ch04S08S04I002Helpers

/-- Underlying small quasicategory of an object of `ColimitQuasicategory 𝒦`. -/
def cqVal {𝒦 : ObjectProperty SSet.{u}} (X : ColimitQuasicategory.{u} 𝒦) :
    SmallQuasicategory.{u} :=
  X.1

/-- Lifted collection of diagram shapes in `SSet.{u + 1}` corresponding to a collection `𝒦` of
`u`-small simplicial sets. -/
def liftedShapes (𝒦 : ObjectProperty SSet.{u}) : ObjectProperty SSet.{u + 1} :=
  fun L ↦ ∃ K : SSet.{u}, 𝒦 K ∧ L = (SSet.uliftFunctor.{u + 1, u}).obj K

/-- Categorical product in `MarkedSSet.{u + 1}` of a finite family of naturally marked small
quasicategories. An edge is marked iff every projection is marked. -/
noncomputable def prodMarked (I : Type (u + 1)) (X : I → SmallQuasicategory.{u}) :
    MarkedSSet.{u + 1} where
  obj := ∏ᶜ fun i : I ↦ (smallQuasicategoryMarkedValue (X i)).obj
  marked := { e | ∀ i : I,
    e ≫ Limits.Pi.π (fun j ↦ (smallQuasicategoryMarkedValue (X j)).obj) i ∈
      (smallQuasicategoryMarkedValue (X i)).marked }
  const_mem x i := by
    rw [SSet.const_comp]
    exact (smallQuasicategoryMarkedValue (X i)).const_mem _

/-- Projection out of `prodMarked I X` in `MarkedSSet.{u + 1}`. -/
noncomputable def prodMarkedProj (I : Type (u + 1)) (X : I → SmallQuasicategory.{u}) (i : I) :
    prodMarked I X ⟶ smallQuasicategoryMarkedValue (X i) where
  hom := Limits.Pi.π (fun j ↦ (smallQuasicategoryMarkedValue (X j)).obj) i
  map_mem he := he i

/-- Universal lift into `prodMarked I X` in `MarkedSSet.{u + 1}`. -/
noncomputable def prodMarkedLift {A : MarkedSSet.{u + 1}} {I : Type (u + 1)}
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

private theorem prodMarkedLift_comp_proj {A : MarkedSSet.{u + 1}} {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} (f : ∀ i : I, A ⟶ smallQuasicategoryMarkedValue (X i))
    (i : I) :
    prodMarkedLift f ≫ prodMarkedProj I X i = f i := by
  apply MarkedSSet.hom_ext
  exact Limits.Pi.lift_comp_π (fun j ↦ (f j).hom) i

private theorem prodMarked_hom_ext {A : MarkedSSet.{u + 1}} {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {f g : A ⟶ prodMarked I X}
    (h : ∀ i : I, f ≫ prodMarkedProj I X i = g ≫ prodMarkedProj I X i) : f = g := by
  apply MarkedSSet.hom_ext
  apply Limits.Pi.hom_ext
  intro i
  exact congrArg MarkedSSet.Hom.hom (h i)

/-- Underlying marked map of an `n`-simplex of `MarkedSSet.sharpMap (prodMarked I X) Y`. -/
noncomputable def sharpSimplexToMarked {n : SimplexCategoryᵒᵖ} {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (φ : (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) :
      SSet.{u + 1}).obj n) :
    MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Y :=
  MarkedSSet.sharpMapEquiv (stdSimplex.obj n.unop : SSet.{u + 1}) (prodMarked I X)
    (smallQuasicategoryMarkedValue Y) (SSet.yonedaEquiv.symm φ)

/-- Inverse equivalence from marked maps `Δ[n]♯ ⊗ prodMarked I X ⟶ Y` to `n`-simplices of
`MarkedSSet.sharpMap`. -/
noncomputable def markedToSharpSimplex {n : SimplexCategoryᵒᵖ} {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (φ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Y) :
    (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) :
      SSet.{u + 1}).obj n :=
  SSet.yonedaEquiv ((MarkedSSet.sharpMapEquiv (stdSimplex.obj n.unop : SSet.{u + 1}) (prodMarked I X)
    (smallQuasicategoryMarkedValue Y)).symm φ)

private theorem sharpSimplexToMarked_markedToSharpSimplex {n : SimplexCategoryᵒᵖ}
    {I : Type (u + 1)} {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (φ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Y) :
    sharpSimplexToMarked (markedToSharpSimplex φ) = φ := by
  dsimp only [sharpSimplexToMarked, markedToSharpSimplex]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem markedToSharpSimplex_sharpSimplexToMarked {n : SimplexCategoryᵒᵖ}
    {I : Type (u + 1)} {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (φ : (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) :
      SSet.{u + 1}).obj n) :
    markedToSharpSimplex (sharpSimplexToMarked φ) = φ := by
  dsimp only [sharpSimplexToMarked, markedToSharpSimplex]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem markedToSharpSimplex_eq_iff {n : SimplexCategoryᵒᵖ}
    {I : Type (u + 1)} {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    {φ ψ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Y} :
    markedToSharpSimplex φ = markedToSharpSimplex ψ ↔ φ = ψ :=
  ⟨fun h ↦ by
    have := congrArg sharpSimplexToMarked h
    rwa [sharpSimplexToMarked_markedToSharpSimplex,
      sharpSimplexToMarked_markedToSharpSimplex] at this,
   congrArg markedToSharpSimplex⟩

/-- Canonical marked map `A ⟶ Δ[0]♯ ⊗ A`. -/
noncomputable def toZeroProdMarked (A : MarkedSSet.{u + 1}) :
    A ⟶ MarkedSSet.sharp.obj (stdSimplex.obj ⦋0⦌ : SSet.{u + 1}) ⊗ A :=
  lift ⟨stdSimplex.isTerminalObj₀.from A.obj, fun _ ↦ trivial⟩ (𝟙 A)

private theorem toZeroProdMarked_comp_snd (A : MarkedSSet.{u + 1}) :
    toZeroProdMarked A ≫ snd (MarkedSSet.sharp.obj (stdSimplex.obj ⦋0⦌ : SSet.{u + 1})) A =
      𝟙 A :=
  CartesianMonoidalCategory.lift_snd _ _

private theorem sharp_terminal_hom_ext {A : MarkedSSet.{u + 1}}
    (f g : A ⟶ MarkedSSet.sharp.obj (stdSimplex.obj ⦋0⦌ : SSet.{u + 1})) : f = g := by
  apply MarkedSSet.hom_ext
  exact stdSimplex.isTerminalObj₀.hom_ext f.hom g.hom

/-- Evaluate a vertex of `MarkedSSet.sharpMap (prodMarked I X) Y` as a functor
`(prodMarked I X).obj ⟶ Y.obj`. -/
noncomputable def sharpVertexFunctor {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (v : (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) :
      SSet.{u + 1}) _⦋0⦌) :
    (prodMarked I X).obj ⟶ (smallQuasicategoryMarkedValue Y).obj :=
  (toZeroProdMarked (prodMarked I X) ≫ sharpSimplexToMarked v).hom

/-- Marked slice inclusion into `prodMarked I X` varying coordinate `i₀` and fixing all other
coordinates at `x i`. -/
noncomputable def coordSliceMarked (I : Type (u + 1))
    (X : I → SmallQuasicategory.{u}) (i₀ : I)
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

private theorem coordSliceMarked_comp_proj_eq {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {i₀ i : I}
    (x : ∀ j : I, (smallQuasicategoryMarkedValue (X j)).obj _⦋0⦌) (h : i = i₀) :
    coordSliceMarked I X i₀ x ≫ prodMarkedProj I X i = eqToHom (by rw [h]) := by
  let := Classical.decEq I
  dsimp only [coordSliceMarked]
  rw [prodMarkedLift_comp_proj]
  exact dite_eq_left h

private theorem coordSliceMarked_comp_proj_ne {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {i₀ i : I}
    (x : ∀ j : I, (smallQuasicategoryMarkedValue (X j)).obj _⦋0⦌) (h : i ≠ i₀) :
    (coordSliceMarked I X i₀ x ≫ prodMarkedProj I X i).hom = SSet.const (x i) := by
  let := Classical.decEq I
  have h1 : coordSliceMarked I X i₀ x ≫ prodMarkedProj I X i =
      ⟨SSet.const (x i), fun _ ↦ by
        rw [SSet.comp_const]
        exact (smallQuasicategoryMarkedValue (X i)).const_mem _⟩ := by
    dsimp only [coordSliceMarked]
    rw [prodMarkedLift_comp_proj]
    exact dite_eq_right_iff.2 fun h' ↦ (h h').elim
  exact congrArg MarkedSSet.Hom.hom h1

/-- Slice inclusion on underlying simplicial sets. -/
noncomputable def coordSlice (I : Type (u + 1))
    (X : I → SmallQuasicategory.{u}) (i₀ : I)
    (x : ∀ i : I, (smallQuasicategoryMarkedValue (X i)).obj _⦋0⦌) :
    (smallQuasicategoryMarkedValue (X i₀)).obj ⟶ (prodMarked I X).obj :=
  (coordSliceMarked I X i₀ x).hom

/-- The `Cat_∞(𝒦)`-multimorphism simplicial set: the full subcomplex of
`MarkedSSet.sharpMap (prodMarked I X) Y` spanned by functors preserving `𝒦`-indexed colimits
separately in each variable (HA Notation 4.8.1.2). -/
noncomputable def colimitMulSubcomplex (𝒦 : ObjectProperty SSet.{u})
    (I : Type (u + 1)) (X : I → ColimitQuasicategory.{u} 𝒦) (Y : ColimitQuasicategory.{u} 𝒦) :
    (MarkedSSet.sharpMap (prodMarked I (fun i ↦ cqVal (X i)))
      (smallQuasicategoryMarkedValue (cqVal Y)) : SSet.{u + 1}).Subcomplex :=
  fullSubcategory _ fun f ↦
    ∀ (i₀ : I) (x : ∀ i : I, (smallQuasicategoryMarkedValue (cqVal (X i))).obj _⦋0⦌),
      PreservesColimitsIndexedBy (liftedShapes 𝒦)
        (coordSlice I (fun i ↦ cqVal (X i)) i₀ x ≫
          sharpVertexFunctor (HomotopyCategory.objEquiv f))

private theorem mem_colimitMulSubcomplex_zero {𝒦 : ObjectProperty SSet.{u}}
    {I : Type (u + 1)} {X : I → ColimitQuasicategory.{u} 𝒦} {Y : ColimitQuasicategory.{u} 𝒦}
    {v : (MarkedSSet.sharpMap (prodMarked I (fun i ↦ cqVal (X i)))
      (smallQuasicategoryMarkedValue (cqVal Y)) : SSet.{u + 1}) _⦋0⦌} :
    v ∈ (colimitMulSubcomplex 𝒦 I X Y).obj (op ⦋0⦌) ↔
      ∀ (i₀ : I) (x : ∀ i : I, (smallQuasicategoryMarkedValue (cqVal (X i))).obj _⦋0⦌),
        PreservesColimitsIndexedBy (liftedShapes 𝒦)
          (coordSlice I (fun i ↦ cqVal (X i)) i₀ x ≫ sharpVertexFunctor v) :=
  mem_fullSubcategory_obj_zero _ v

/-- Marked map for the unit operation on `X`. -/
noncomputable def markedOne (X : SmallQuasicategory.{u}) :
    MarkedSSet.sharp.obj (stdSimplex.obj ⦋0⦌ : SSet.{u + 1}) ⊗ prodMarked PUnit (fun _ ↦ X) ⟶
      smallQuasicategoryMarkedValue X :=
  snd (MarkedSSet.sharp.obj (stdSimplex.obj ⦋0⦌ : SSet.{u + 1})) (prodMarked PUnit (fun _ ↦ X)) ≫
    prodMarkedProj PUnit (fun _ ↦ X) PUnit.unit

private theorem markedOne_eq (X : SmallQuasicategory.{u}) :
    markedOne X =
      snd (MarkedSSet.sharp.obj (stdSimplex.obj ⦋0⦌ : SSet.{u + 1}))
        (prodMarked PUnit (fun _ ↦ X)) ≫
      prodMarkedProj PUnit (fun _ ↦ X) PUnit.unit :=
  rfl

/-- Inner marked map for operadic composition of `n`-simplices. -/
noncomputable def markedCompInner {n : SimplexCategoryᵒᵖ} {I J : Type (u + 1)}
    {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {X : I → SmallQuasicategory.{u}} {W : ∀ j, F j → SmallQuasicategory.{u}}
    {Y : J → SmallQuasicategory.{u}}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked (F j) (W j) ⟶
      smallQuasicategoryMarkedValue (Y j)) :
    MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked J Y :=
  lift (fst (MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1})) (prodMarked I X))
    (prodMarkedLift fun j ↦
      lift (fst (MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1})) (prodMarked I X))
        (prodMarkedLift fun a ↦
          snd (MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1})) (prodMarked I X) ≫
            prodMarkedProj I X (e ⟨j, a⟩) ≫ eqToHom (by rw [h j a])) ≫ φ j)

private theorem markedCompInner_fst {n : SimplexCategoryᵒᵖ} {I J : Type (u + 1)}
    {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {X : I → SmallQuasicategory.{u}} {W : ∀ j, F j → SmallQuasicategory.{u}}
    {Y : J → SmallQuasicategory.{u}} (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked (F j) (W j) ⟶
      smallQuasicategoryMarkedValue (Y j)) :
    markedCompInner e h φ ≫ fst _ _ = fst _ _ :=
  CartesianMonoidalCategory.lift_fst _ _

private theorem markedCompInner_snd_proj {n : SimplexCategoryᵒᵖ} {I J : Type (u + 1)}
    {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {X : I → SmallQuasicategory.{u}} {W : ∀ j, F j → SmallQuasicategory.{u}}
    {Y : J → SmallQuasicategory.{u}} (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked (F j) (W j) ⟶
      smallQuasicategoryMarkedValue (Y j)) (j : J) :
    markedCompInner e h φ ≫ snd _ _ ≫ prodMarkedProj J Y j =
      lift (fst _ _) (prodMarkedLift fun a ↦
        snd _ _ ≫ prodMarkedProj I X (e ⟨j, a⟩) ≫ eqToHom (by rw [h j a])) ≫ φ j := by
  rw [← Category.assoc]
  exact (congrArg (· ≫ prodMarkedProj J Y j)
    (CartesianMonoidalCategory.lift_snd _ _)).trans (prodMarkedLift_comp_proj _ j)

/-- Marked map for operadic composition of `n`-simplices. -/
noncomputable def markedComp {n : SimplexCategoryᵒᵖ} {I J : Type (u + 1)}
    {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {X : I → SmallQuasicategory.{u}} {W : ∀ j, F j → SmallQuasicategory.{u}}
    {Y : J → SmallQuasicategory.{u}} {Z : SmallQuasicategory.{u}}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked (F j) (W j) ⟶
      smallQuasicategoryMarkedValue (Y j))
    (ψ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked J Y ⟶
      smallQuasicategoryMarkedValue Z) :
    MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Z :=
  markedCompInner e h φ ≫ ψ

private theorem markedComp_eq {n : SimplexCategoryᵒᵖ} {I J : Type (u + 1)}
    {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {X : I → SmallQuasicategory.{u}} {W : ∀ j, F j → SmallQuasicategory.{u}}
    {Y : J → SmallQuasicategory.{u}} {Z : SmallQuasicategory.{u}}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked (F j) (W j) ⟶
      smallQuasicategoryMarkedValue (Y j))
    (ψ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked J Y ⟶
      smallQuasicategoryMarkedValue Z) :
    markedComp e h φ ψ = markedCompInner e h φ ≫ ψ :=
  rfl

private theorem sharpMapEquiv_naturality {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n)
    {A B : MarkedSSet.{u + 1}} (f : (MarkedSSet.sharpMap A B : SSet.{u + 1}).obj m) :
    MarkedSSet.sharpMapEquiv (stdSimplex.obj n.unop : SSet.{u + 1}) A B
        (SSet.yonedaEquiv.symm ((MarkedSSet.sharpMap A B : SSet.{u + 1}).map s f)) =
      (MarkedSSet.sharp.map (stdSimplex.map s.unop) ▷ A) ≫
        MarkedSSet.sharpMapEquiv (stdSimplex.obj m.unop : SSet.{u + 1}) A B
          (SSet.yonedaEquiv.symm f) := by
  have hy : SSet.yonedaEquiv.symm ((MarkedSSet.sharpMap A B : SSet.{u + 1}).map s f) =
      stdSimplex.map s.unop ≫ SSet.yonedaEquiv.symm f := by
    ext ⟨k⟩ g
    exact (ConcreteCategory.congr_hom
      ((MarkedSSet.sharpMap A B : SSet.{u + 1}).map_comp s g.down.op) f).symm
  rw [hy]
  apply MarkedSSet.hom_ext
  have hbraid : (β_ (stdSimplex.obj n.unop : SSet.{u + 1}) A.obj).hom ≫
      (A.obj ◁ stdSimplex.map s.unop) =
      (stdSimplex.map s.unop ▷ A.obj) ≫ (β_ (stdSimplex.obj m.unop : SSet.{u + 1}) A.obj).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  change (β_ (stdSimplex.obj n.unop : SSet.{u + 1}) A.obj).hom ≫ MonoidalClosed.uncurry
      ((stdSimplex.map s.unop ≫ SSet.yonedaEquiv.symm f) ≫ (MarkedSSet.markedCore _).ι ≫
        (MarkedSSet.ihomSubcomplex A B).ι) =
    (stdSimplex.map s.unop ▷ A.obj) ≫ (β_ (stdSimplex.obj m.unop : SSet.{u + 1}) A.obj).hom ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f ≫ (MarkedSSet.markedCore _).ι ≫
        (MarkedSSet.ihomSubcomplex A B).ι)
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left, ← Category.assoc, hbraid, Category.assoc]

private theorem sharpSimplexToMarked_map {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n)
    {I : Type (u + 1)} {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (f : (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) :
      SSet.{u + 1}).obj m) :
    sharpSimplexToMarked ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map s f) =
      (MarkedSSet.sharp.map (stdSimplex.map s.unop) ▷ prodMarked I X) ≫ sharpSimplexToMarked f :=
  sharpMapEquiv_naturality s f

private theorem markedComp_whiskerRight {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n)
    {I J : Type (u + 1)} {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {X : I → SmallQuasicategory.{u}} {W : ∀ j, F j → SmallQuasicategory.{u}}
    {Y : J → SmallQuasicategory.{u}} {Z : SmallQuasicategory.{u}}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, MarkedSSet.sharp.obj (stdSimplex.obj m.unop : SSet.{u + 1}) ⊗ prodMarked (F j) (W j) ⟶
      smallQuasicategoryMarkedValue (Y j))
    (ψ : MarkedSSet.sharp.obj (stdSimplex.obj m.unop : SSet.{u + 1}) ⊗ prodMarked J Y ⟶
      smallQuasicategoryMarkedValue Z) :
    (MarkedSSet.sharp.map (stdSimplex.map s.unop) ▷ prodMarked I X) ≫ markedComp e h φ ψ =
      markedComp e h
        (fun j ↦ (MarkedSSet.sharp.map (stdSimplex.map s.unop) ▷ prodMarked (F j) (W j)) ≫ φ j)
        ((MarkedSSet.sharp.map (stdSimplex.map s.unop) ▷ prodMarked J Y) ≫ ψ) := by
  rw [markedComp_eq, markedComp_eq, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, markedCompInner_fst, CartesianMonoidalCategory.whiskerRight_fst,
      Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      ← Category.assoc (markedCompInner _ _ _), markedCompInner_fst]
  · apply prodMarked_hom_ext
    intro j
    rw [Category.assoc, Category.assoc, markedCompInner_snd_proj, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.whiskerRight_snd_assoc, markedCompInner_snd_proj,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc (lift _ _),
        CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_snd]
      apply prodMarked_hom_ext
      intro a
      rw [Category.assoc, prodMarkedLift_comp_proj, prodMarkedLift_comp_proj,
        CartesianMonoidalCategory.whiskerRight_snd_assoc]

private theorem markedComp_comp_one {n : SimplexCategoryᵒᵖ} {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (h : ∀ (j : PUnit) (a : I), X a = X ((Equiv.uniqueSigma fun _ : PUnit ↦ I) ⟨j, a⟩))
    (φ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Y) :
    markedComp (W := fun (_ : PUnit) a ↦ X a) (Equiv.uniqueSigma fun _ : PUnit ↦ I) h (fun _ ↦ φ)
      ((MarkedSSet.sharp.map (stdSimplex.map (n.unop.const ⦋0⦌ 0)) ▷
        prodMarked PUnit (fun _ ↦ Y)) ≫ markedOne Y) = φ := by
  rw [markedComp_eq, markedOne_eq, ← Category.assoc, Category.assoc (markedCompInner _ _ _),
    CartesianMonoidalCategory.whiskerRight_snd_assoc, markedCompInner_snd_proj]
  have hlhs : lift (fst (MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}))
        (prodMarked I X))
      (prodMarkedLift fun a : I ↦
        snd _ _ ≫ prodMarkedProj I X ((Equiv.uniqueSigma fun _ : PUnit ↦ I) ⟨PUnit.unit, a⟩) ≫
          eqToHom (by rw [h PUnit.unit a])) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (CartesianMonoidalCategory.lift_fst _ _).trans (Category.id_comp _).symm
    · rw [CartesianMonoidalCategory.lift_snd, Category.id_comp]
      apply prodMarked_hom_ext
      intro a
      rw [prodMarkedLift_comp_proj]
      change snd _ _ ≫ prodMarkedProj I X a ≫ eqToHom rfl = _
      rw [eqToHom_refl, Category.comp_id]
  rw [hlhs, Category.id_comp]

private theorem markedComp_one_comp {n : SimplexCategoryᵒᵖ} {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (h : ∀ (j : I) (a : PUnit), X j = X ((Equiv.sigmaPUnit I) ⟨j, a⟩))
    (φ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked I X ⟶
      smallQuasicategoryMarkedValue Y) :
    markedComp (W := fun j (_ : PUnit) ↦ X j) (Equiv.sigmaPUnit I) h
      (fun i ↦ (MarkedSSet.sharp.map (stdSimplex.map (n.unop.const ⦋0⦌ 0)) ▷
        prodMarked PUnit (fun _ ↦ X i)) ≫ markedOne (X i)) φ = φ := by
  rw [markedComp_eq]
  have hinner : markedCompInner (W := fun j (_ : PUnit) ↦ X j) (Equiv.sigmaPUnit I) h
      (fun i ↦ (MarkedSSet.sharp.map (stdSimplex.map (n.unop.const ⦋0⦌ 0)) ▷
        prodMarked PUnit (fun _ ↦ X i)) ≫ markedOne (X i)) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (markedCompInner_fst _ _ _).trans (Category.id_comp _).symm
    · rw [Category.id_comp]
      apply prodMarked_hom_ext
      intro j
      rw [Category.assoc, markedCompInner_snd_proj, markedOne_eq,
        CartesianMonoidalCategory.whiskerRight_snd_assoc,
        CartesianMonoidalCategory.lift_snd_assoc, prodMarkedLift_comp_proj]
      change snd _ _ ≫ prodMarkedProj I X j ≫ eqToHom rfl = _
      rw [eqToHom_refl, Category.comp_id]
  rw [hinner, Category.id_comp]

private theorem markedComp_assoc {n : SimplexCategoryᵒᵖ} {I J K : Type (u + 1)}
    {G : J → Type (u + 1)} {F H : K → Type (u + 1)}
    (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
    (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
    (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
    {W : I → SmallQuasicategory.{u}} {X : J → SmallQuasicategory.{u}}
    {Y : K → SmallQuasicategory.{u}} {Z : SmallQuasicategory.{u}}
    (φ : ∀ j, MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗
      prodMarked (G j) (fun x ↦ W (g ⟨j, x⟩)) ⟶ smallQuasicategoryMarkedValue (X j))
    (ψ : ∀ k, MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗
      prodMarked (F k) (fun a ↦ X (f ⟨k, a⟩)) ⟶ smallQuasicategoryMarkedValue (Y k))
    (χ : MarkedSSet.sharp.obj (stdSimplex.obj n.unop : SSet.{u + 1}) ⊗ prodMarked K Y ⟶
      smallQuasicategoryMarkedValue Z) :
    markedComp h (fun _ _ ↦ rfl)
      (fun k ↦ markedComp (r k) (fun a x ↦ congrArg W (hr k a x))
        (fun a ↦ φ (f ⟨k, a⟩)) (ψ k)) χ =
      markedComp g (fun _ _ ↦ rfl) φ (markedComp f (fun _ _ ↦ rfl) ψ χ) := by
  rw [markedComp_eq, markedComp_eq, markedComp_eq, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [markedCompInner_fst, Category.assoc, markedCompInner_fst, markedCompInner_fst]
  · apply prodMarked_hom_ext
    intro k
    rw [Category.assoc, markedCompInner_snd_proj, markedComp_eq, Category.assoc, Category.assoc,
      markedCompInner_snd_proj, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, markedCompInner_fst, CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.lift_fst, markedCompInner_fst]
    · apply prodMarked_hom_ext
      intro a
      rw [Category.assoc, Category.assoc, markedCompInner_snd_proj,
        Category.assoc (markedCompInner g _ _), CartesianMonoidalCategory.lift_snd,
        Category.assoc, prodMarkedLift_comp_proj, eqToHom_refl, Category.comp_id,
        markedCompInner_snd_proj, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
        apply prodMarked_hom_ext
        intro x
        rw [Category.assoc, prodMarkedLift_comp_proj, prodMarkedLift_comp_proj, ← Category.assoc,
          CartesianMonoidalCategory.lift_snd, ← Category.assoc, prodMarkedLift_comp_proj,
          eqToHom_refl, Category.comp_id, eqToHom_refl, Category.comp_id]
        have hgoal : ∀ (i' : I) (hii : g ⟨f ⟨k, a⟩, x⟩ = i'),
            prodMarkedProj I W i' ≫
              eqToHom (congrArg (fun i ↦ smallQuasicategoryMarkedValue (W i)) hii.symm) =
            prodMarkedProj I W (g ⟨f ⟨k, a⟩, x⟩) := by
          rintro _ rfl
          exact Category.comp_id _
        exact congrArg (snd _ _ ≫ ·) (hgoal _ (hr k a x))

private theorem isColimitDiagram_comp_eqToHom {K A B : SSet.{u + 1}} (h : A = B)
    {q : simplicialRightCone K ⟶ A} (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ eqToHom h) := by
  subst h
  exact (Category.comp_id q).symm ▸ hq

private theorem markedEqToHom_hom {A B : MarkedSSet.{u + 1}} (h : A = B) :
    (eqToHom h).hom = eqToHom (congrArg MarkedSSet.obj h) := by
  subst h
  rfl

private theorem markedComp_coordSlice {n : SimplexCategoryᵒᵖ} (v : ⦋0⦌ ⟶ n.unop)
    {I J : Type (u + 1)} {F : J → Type (u + 1)} (e : (Σ j, F j) ≃ I)
    {X : I → SmallQuasicategory.{u}} {W : ∀ j, F j → SmallQuasicategory.{u}}
    {Y : J → SmallQuasicategory.{u}} {Z : SmallQuasicategory.{u}}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, (MarkedSSet.sharpMap (prodMarked (F j) (W j))
      (smallQuasicategoryMarkedValue (Y j)) : SSet.{u + 1}).obj n)
    (ψ : (MarkedSSet.sharpMap (prodMarked J Y)
      (smallQuasicategoryMarkedValue Z) : SSet.{u + 1}).obj n)
    (j₀ : J) (a₀ : F j₀)
    (x : ∀ i : I, (smallQuasicategoryMarkedValue (X i)).obj _⦋0⦌) :
    let y : ∀ j : J, (smallQuasicategoryMarkedValue (Y j)).obj _⦋0⦌ := fun j ↦
      (sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op (φ j))).app
        (op ⦋0⦌)
        ((Limits.Pi.lift fun a ↦ SSet.const (x (e ⟨j, a⟩)) ≫
          eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue C).obj)
            (h j a).symm)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)))
    let x₀ : ∀ a : F j₀, (smallQuasicategoryMarkedValue (W j₀ a)).obj _⦋0⦌ := fun a ↦
      (eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue C).obj)
        (h j₀ a).symm)).app (op ⦋0⦌) (x (e ⟨j₀, a⟩))
    coordSlice I X (e ⟨j₀, a₀⟩) x ≫
      sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op
        (markedToSharpSimplex (markedComp e h
          (fun j ↦ sharpSimplexToMarked (φ j)) (sharpSimplexToMarked ψ)))) =
    eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue C).obj) (h j₀ a₀).symm) ≫
      (coordSlice (F j₀) (W j₀) a₀ x₀ ≫
        sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op (φ j₀))) ≫
      (coordSlice J Y j₀ y ≫
        sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op ψ)) := by
  intro y x₀
  let constPt (j : J) : smallQuasicategoryMarkedValue (X (e ⟨j₀, a₀⟩)) ⟶ prodMarked (F j) (W j) :=
    prodMarkedLift fun a ↦
      ⟨SSet.const (x (e ⟨j, a⟩)), fun _ ↦ by
        rw [SSet.comp_const]
        exact (smallQuasicategoryMarkedValue (X (e ⟨j, a⟩))).const_mem _⟩ ≫
        eqToHom (by rw [h j a])
  have hfactorM :
      coordSliceMarked I X (e ⟨j₀, a₀⟩) x ≫ toZeroProdMarked _ ≫
        (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked I X) ≫
        markedComp e h (fun j ↦ sharpSimplexToMarked (φ j)) (sharpSimplexToMarked ψ) =
      eqToHom (by rw [h j₀ a₀]) ≫
        (coordSliceMarked (F j₀) (W j₀) a₀ x₀ ≫ toZeroProdMarked _ ≫
          (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked (F j₀) (W j₀)) ≫
          sharpSimplexToMarked (φ j₀)) ≫
        (coordSliceMarked J Y j₀ y ≫ toZeroProdMarked _ ≫
          (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked J Y) ≫
          sharpSimplexToMarked ψ) := by
    rw [markedComp_eq]
    have hlhs_assoc :
        coordSliceMarked I X (e ⟨j₀, a₀⟩) x ≫ toZeroProdMarked _ ≫
          (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked I X) ≫
          markedCompInner e h (fun j ↦ sharpSimplexToMarked (φ j)) ≫ sharpSimplexToMarked ψ =
        (coordSliceMarked I X (e ⟨j₀, a₀⟩) x ≫ toZeroProdMarked _ ≫
          (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked I X) ≫
          markedCompInner e h (fun j ↦ sharpSimplexToMarked (φ j))) ≫ sharpSimplexToMarked ψ := by
      simp only [Category.assoc]
    have hrhs_assoc :
        eqToHom (by rw [h j₀ a₀]) ≫
          (coordSliceMarked (F j₀) (W j₀) a₀ x₀ ≫ toZeroProdMarked _ ≫
            (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked (F j₀) (W j₀)) ≫
            sharpSimplexToMarked (φ j₀)) ≫
          (coordSliceMarked J Y j₀ y ≫ toZeroProdMarked _ ≫
            (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked J Y) ≫
            sharpSimplexToMarked ψ) =
        (eqToHom (by rw [h j₀ a₀]) ≫
          coordSliceMarked (F j₀) (W j₀) a₀ x₀ ≫ toZeroProdMarked _ ≫
          (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked (F j₀) (W j₀)) ≫
          sharpSimplexToMarked (φ j₀) ≫ coordSliceMarked J Y j₀ y ≫ toZeroProdMarked _ ≫
          (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked J Y)) ≫
          sharpSimplexToMarked ψ := by
      simp only [Category.assoc]
    rw [hlhs_assoc, hrhs_assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, markedCompInner_fst,
        CartesianMonoidalCategory.whiskerRight_fst]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ MarkedSSet.sharp.map (stdSimplex.map v)) (sharp_terminal_hom_ext _ _)
    · apply prodMarked_hom_ext
      intro j
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, markedCompInner_snd_proj]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_snd_assoc,
        ← Category.assoc (toZeroProdMarked (prodMarked J Y)), toZeroProdMarked_comp_snd,
        Category.id_comp]
      by_cases hj : j = j₀
      · cases hj
        rw [coordSliceMarked_comp_proj_eq y rfl, eqToHom_refl, Category.comp_id]
        have hl1 :
            coordSliceMarked I X (e ⟨j₀, a₀⟩) x ≫ toZeroProdMarked _ ≫
              (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked I X) ≫
              lift (fst _ _) (prodMarkedLift fun a ↦
                snd _ _ ≫ prodMarkedProj I X (e ⟨j₀, a⟩) ≫ eqToHom (by rw [h j₀ a])) ≫
              sharpSimplexToMarked (φ j₀) =
            (coordSliceMarked I X (e ⟨j₀, a₀⟩) x ≫ toZeroProdMarked _ ≫
              (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked I X) ≫
              lift (fst _ _) (prodMarkedLift fun a ↦
                snd _ _ ≫ prodMarkedProj I X (e ⟨j₀, a⟩) ≫ eqToHom (by rw [h j₀ a]))) ≫
              sharpSimplexToMarked (φ j₀) := by simp only [Category.assoc]
        have hr1 :
            eqToHom (by rw [h j₀ a₀]) ≫ coordSliceMarked (F j₀) (W j₀) a₀ x₀ ≫
              toZeroProdMarked _ ≫
              (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked (F j₀) (W j₀)) ≫
              sharpSimplexToMarked (φ j₀) =
            (eqToHom (by rw [h j₀ a₀]) ≫ coordSliceMarked (F j₀) (W j₀) a₀ x₀ ≫
              toZeroProdMarked _ ≫
              (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked (F j₀) (W j₀))) ≫
              sharpSimplexToMarked (φ j₀) := by simp only [Category.assoc]
        rw [hl1, hr1]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Category.assoc,
            Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
            ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ MarkedSSet.sharp.map (stdSimplex.map v)) (sharp_terminal_hom_ext _ _)
        · rw [Category.assoc, Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
            Category.assoc, Category.assoc, Category.assoc,
            CartesianMonoidalCategory.whiskerRight_snd, ← Category.assoc (toZeroProdMarked _),
            toZeroProdMarked_comp_snd, Category.comp_id]
          apply prodMarked_hom_ext
          intro a
          rw [Category.assoc, Category.assoc, Category.assoc, prodMarkedLift_comp_proj,
            CartesianMonoidalCategory.whiskerRight_snd_assoc, ← Category.assoc (toZeroProdMarked _),
            toZeroProdMarked_comp_snd, Category.id_comp]
          by_cases ha : a = a₀
          · subst ha
            rw [Category.assoc, coordSliceMarked_comp_proj_eq x₀ rfl, eqToHom_refl,
              Category.comp_id, ← Category.assoc, coordSliceMarked_comp_proj_eq x rfl,
              eqToHom_refl, Category.id_comp]
          · have hne : e ⟨j₀, a⟩ ≠ e ⟨j₀, a₀⟩ := fun heq ↦
              ha (eq_of_heq (Sigma.mk.inj_iff.1 (e.injective heq)).2)
            apply MarkedSSet.hom_ext
            rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom, ← Category.assoc,
              ← MarkedSSet.comp_hom, coordSliceMarked_comp_proj_ne x hne, MarkedSSet.comp_hom,
              Category.assoc, ← MarkedSSet.comp_hom (coordSliceMarked (F j₀) (W j₀) a₀ x₀),
              coordSliceMarked_comp_proj_ne x₀ ha, markedEqToHom_hom, SSet.const_comp,
              SSet.comp_const]
      · have hconst :
            coordSliceMarked I X (e ⟨j₀, a₀⟩) x ≫ toZeroProdMarked _ ≫
              (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked I X) ≫
              lift (fst _ _) (prodMarkedLift fun a ↦
                snd _ _ ≫ prodMarkedProj I X (e ⟨j, a⟩) ≫ eqToHom (by rw [h j a])) =
            constPt j ≫ toZeroProdMarked _ ≫
              (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked (F j) (W j)) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
              CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Category.assoc,
              CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc, ← Category.assoc,
              ← Category.assoc, ← Category.assoc]
            exact congrArg (· ≫ MarkedSSet.sharp.map (stdSimplex.map v))
              (sharp_terminal_hom_ext _ _)
          · rw [Category.assoc, Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
              Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              ← Category.assoc (toZeroProdMarked _), toZeroProdMarked_comp_snd, Category.comp_id]
            apply prodMarked_hom_ext
            intro a
            rw [Category.assoc, Category.assoc, Category.assoc, prodMarkedLift_comp_proj,
              CartesianMonoidalCategory.whiskerRight_snd_assoc,
              ← Category.assoc (toZeroProdMarked _), toZeroProdMarked_comp_snd, Category.id_comp]
            have hne : e ⟨j, a⟩ ≠ e ⟨j₀, a₀⟩ := fun heq ↦
              hj (congrArg Sigma.fst (e.injective heq))
            apply MarkedSSet.hom_ext
            rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, ← Category.assoc, ← MarkedSSet.comp_hom,
              coordSliceMarked_comp_proj_ne x hne]
            dsimp only [constPt]
            rw [prodMarkedLift_comp_proj, MarkedSSet.comp_hom]
        have hl2 :
            coordSliceMarked I X (e ⟨j₀, a₀⟩) x ≫ toZeroProdMarked _ ≫
              (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked I X) ≫
              lift (fst _ _) (prodMarkedLift fun a ↦
                snd _ _ ≫ prodMarkedProj I X (e ⟨j, a⟩) ≫ eqToHom (by rw [h j a])) ≫
              sharpSimplexToMarked (φ j) =
            constPt j ≫ toZeroProdMarked _ ≫
              (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked (F j) (W j)) ≫
              sharpSimplexToMarked (φ j) := by
          simp only [← Category.assoc]
          exact congrArg (· ≫ sharpSimplexToMarked (φ j))
            (by simpa only [Category.assoc] using hconst)
        rw [hl2]
        apply MarkedSSet.hom_ext
        have hmap : sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op (φ j)) =
            (toZeroProdMarked _ ≫
              (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked (F j) (W j)) ≫
              sharpSimplexToMarked (φ j)).hom := by
          dsimp only [sharpVertexFunctor]
          rw [sharpSimplexToMarked_map]
          rfl
        let pt : (prodMarked (F j) (W j)).obj _⦋0⦌ :=
          (Limits.Pi.lift fun a ↦ SSet.const (x (e ⟨j, a⟩)) ≫
            eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue C).obj)
              (h j a).symm)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _))
        have hconstPt : (constPt j).hom = SSet.const pt := by
          apply Limits.Pi.hom_ext
          intro a
          have hproj : (constPt j ≫ prodMarkedProj _ _ a).hom =
              SSet.const (x (e ⟨j, a⟩)) ≫
                eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue C).obj)
                  (h j a).symm) := by
            dsimp only [constPt]
            rw [prodMarkedLift_comp_proj, MarkedSSet.comp_hom, markedEqToHom_hom]
          change (constPt j ≫ prodMarkedProj _ _ a).hom =
            SSet.const pt ≫ (prodMarkedProj (F j) (W j) a).hom
          rw [hproj, SSet.const_comp, SSet.const_comp]
          congr 1
          have hpi := congrArg
            (fun f : (Δ[0] : SSet.{u + 1}) ⟶ (smallQuasicategoryMarkedValue (W j a)).obj ↦
              f.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)))
            (Limits.Pi.lift_comp_π (fun b ↦ SSet.const (X := (Δ[0] : SSet.{u + 1}))
              (x (e ⟨j, b⟩)) ≫ eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue C).obj)
                (h j b).symm)) a)
          simp only [NatTrans.comp_app, types_comp_apply, SSet.const_app] at hpi
          rw [show (⦋0⦌.const ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id,
            CategoryTheory.Functor.map_id] at hpi
          exact hpi.symm
        have hrhs_ne :
            (eqToHom (by rw [h j₀ a₀]) ≫
              coordSliceMarked (F j₀) (W j₀) a₀ x₀ ≫
              toZeroProdMarked (prodMarked (F j₀) (W j₀)) ≫
              (MarkedSSet.sharp.map (stdSimplex.map v) ▷ prodMarked (F j₀) (W j₀)) ≫
              sharpSimplexToMarked (φ j₀) ≫
              coordSliceMarked J Y j₀ y ≫ prodMarkedProj J Y j).hom =
            SSet.const (y j) := by
          rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom,
            MarkedSSet.comp_hom, coordSliceMarked_comp_proj_ne y hj, SSet.comp_const,
            SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
        rw [MarkedSSet.comp_hom, hconstPt, ← hmap, SSet.const_comp, hrhs_ne]
  have hfg := congrArg MarkedSSet.Hom.hom hfactorM
  dsimp only [sharpVertexFunctor, coordSlice]
  rw [sharpSimplexToMarked_map, sharpSimplexToMarked_markedToSharpSimplex,
    sharpSimplexToMarked_map, sharpSimplexToMarked_map]
  have heq : eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue C).obj) (h j₀ a₀).symm) =
      (eqToHom (show smallQuasicategoryMarkedValue (X (e ⟨j₀, a₀⟩)) =
        smallQuasicategoryMarkedValue (W j₀ a₀) by rw [h j₀ a₀])).hom := by
    rw [markedEqToHom_hom]
  rw [heq]
  exact hfg

noncomputable def catInfinityColimitOperadOne (𝒦 : ObjectProperty SSet.{u})
    (X : ColimitQuasicategory.{u} 𝒦) :
    (colimitMulSubcomplex 𝒦 PUnit (fun _ ↦ X) X : SSet.{u + 1}) _⦋0⦌ :=
  ⟨markedToSharpSimplex (markedOne (cqVal X)), by
    rw [mem_colimitMulSubcomplex_zero]
    intro i₀ x K hK q hq
    have hi : i₀ = PUnit.unit := Subsingleton.elim _ _
    subst hi
    have hcompM : coordSliceMarked PUnit (fun _ ↦ cqVal X) PUnit.unit x ≫
        toZeroProdMarked (prodMarked PUnit (fun _ ↦ cqVal X)) ≫
        sharpSimplexToMarked (markedToSharpSimplex (markedOne (cqVal X))) = 𝟙 _ := by
      rw [sharpSimplexToMarked_markedToSharpSimplex, markedOne_eq,
        ← Category.assoc (toZeroProdMarked _), toZeroProdMarked_comp_snd, Category.id_comp,
        coordSliceMarked_comp_proj_eq x rfl, eqToHom_refl]
    have hcomp : coordSlice PUnit (fun _ ↦ cqVal X) PUnit.unit x ≫
        sharpVertexFunctor (markedToSharpSimplex (markedOne (cqVal X))) = 𝟙 _ :=
      congrArg MarkedSSet.Hom.hom hcompM
    have hqeq : q ≫ coordSlice PUnit (fun _ ↦ cqVal X) PUnit.unit x ≫
        sharpVertexFunctor (markedToSharpSimplex (markedOne (cqVal X))) = q := by
      rw [hcomp, Category.comp_id]
    exact hqeq.symm ▸ hq⟩

noncomputable def catInfinityColimitOperadComp (𝒦 : ObjectProperty SSet.{u})
    {n : SimplexCategoryᵒᵖ} {I J : Type (u + 1)} [Finite I] [Finite J] {F : J → Type (u + 1)}
    [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I)
    {X : I → ColimitQuasicategory.{u} 𝒦} {W : ∀ j, F j → ColimitQuasicategory.{u} 𝒦}
    {Y : J → ColimitQuasicategory.{u} 𝒦} {Z : ColimitQuasicategory.{u} 𝒦}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, (colimitMulSubcomplex 𝒦 (F j) (W j) (Y j) : SSet.{u + 1}).obj n)
    (ψ : (colimitMulSubcomplex 𝒦 J Y Z : SSet.{u + 1}).obj n) :
    (colimitMulSubcomplex 𝒦 I X Z : SSet.{u + 1}).obj n :=
  ⟨markedToSharpSimplex (markedComp e (fun j a ↦ congrArg cqVal (h j a))
    (fun j ↦ sharpSimplexToMarked (φ j).1) (sharpSimplexToMarked ψ.1)), by
    rw [colimitMulSubcomplex, mem_fullSubcategory_obj]
    intro v
    have hφv' : ∀ j (a₀ : F j)
        (xa : ∀ a : F j, (smallQuasicategoryMarkedValue (cqVal (W j a))).obj _⦋0⦌),
        PreservesColimitsIndexedBy (liftedShapes 𝒦)
          (coordSlice (F j) (fun a ↦ cqVal (W j a)) a₀ xa ≫
            sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op (φ j).1)) :=
      fun j ↦ mem_colimitMulSubcomplex_zero.1
        ((colimitMulSubcomplex 𝒦 (F j) (W j) (Y j)).map v.op (φ j).2)
    have hψv' : ∀ (j₀ : J)
        (yj : ∀ j : J, (smallQuasicategoryMarkedValue (cqVal (Y j))).obj _⦋0⦌),
        PreservesColimitsIndexedBy (liftedShapes 𝒦)
          (coordSlice J (fun j ↦ cqVal (Y j)) j₀ yj ≫
            sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op ψ.1)) :=
      mem_colimitMulSubcomplex_zero.1 ((colimitMulSubcomplex 𝒦 J Y Z).map v.op ψ.2)
    intro i₀ x
    obtain ⟨⟨j₀, a₀⟩, hi₀⟩ : ∃ p : Σ j, F j, e p = i₀ := ⟨e.symm i₀, e.apply_symm_apply i₀⟩
    subst hi₀
    have hfactor := markedComp_coordSlice v e (fun j a ↦ congrArg cqVal (h j a))
      (fun j ↦ (φ j).1) ψ.1 j₀ a₀ x
    dsimp only at hfactor
    change PreservesColimitsIndexedBy (liftedShapes 𝒦)
      (coordSlice I (fun i ↦ cqVal (X i)) (e ⟨j₀, a₀⟩) x ≫
        sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op
          (markedToSharpSimplex (markedComp e (fun j a ↦ congrArg cqVal (h j a))
            (fun j ↦ sharpSimplexToMarked (φ j).1) (sharpSimplexToMarked ψ.1)))))
    rw [hfactor]
    intro K hK q hq
    have h1 := isColimitDiagram_comp_eqToHom
      (congrArg (fun C ↦ (smallQuasicategoryMarkedValue (cqVal C)).obj) (h j₀ a₀).symm) hq
    have h2 := hφv' j₀ a₀ (fun a ↦ (eqToHom (congrArg (fun C ↦
      (smallQuasicategoryMarkedValue (cqVal C)).obj) (h j₀ a).symm)).app (op ⦋0⦌)
        (x (e ⟨j₀, a⟩))) hK _ h1
    have h3 := hψv' j₀ (fun j ↦
      (sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op (φ j).1)).app
        (op ⦋0⦌) ((Limits.Pi.lift fun a ↦ SSet.const (x (e ⟨j, a⟩)) ≫
          eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue (cqVal C)).obj)
            (h j a).symm)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)))) hK _ h2
    have h4 :
        ((q ≫ eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue (cqVal C)).obj)
            (h j₀ a₀).symm)) ≫
          coordSlice (F j₀) (fun a ↦ cqVal (W j₀ a)) a₀ (fun a ↦ (eqToHom (congrArg (fun C ↦
            (smallQuasicategoryMarkedValue (cqVal C)).obj) (h j₀ a).symm)).app (op ⦋0⦌)
              (x (e ⟨j₀, a⟩))) ≫
          sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op (φ j₀).1)) ≫
        coordSlice J (fun j ↦ cqVal (Y j)) j₀ (fun j ↦
          (sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op (φ j).1)).app
            (op ⦋0⦌) ((Limits.Pi.lift fun a ↦ SSet.const (x (e ⟨j, a⟩)) ≫
              eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue (cqVal C)).obj)
                (h j a).symm)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)))) ≫
        sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op ψ.1) =
        q ≫ eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue (cqVal C)).obj)
            (h j₀ a₀).symm) ≫
          (coordSlice (F j₀) (fun a ↦ cqVal (W j₀ a)) a₀ (fun a ↦ (eqToHom (congrArg (fun C ↦
            (smallQuasicategoryMarkedValue (cqVal C)).obj) (h j₀ a).symm)).app (op ⦋0⦌)
              (x (e ⟨j₀, a⟩))) ≫
            sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op (φ j₀).1)) ≫
          coordSlice J (fun j ↦ cqVal (Y j)) j₀ (fun j ↦
            (sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op (φ j).1)).app
              (op ⦋0⦌) ((Limits.Pi.lift fun a ↦ SSet.const (x (e ⟨j, a⟩)) ≫
                eqToHom (congrArg (fun C ↦ (smallQuasicategoryMarkedValue (cqVal C)).obj)
                  (h j a).symm)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)))) ≫
          sharpVertexFunctor ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map v.op ψ.1) := by
      rw [Category.assoc, Category.assoc]
    exact h4 ▸ h3⟩

theorem catInfinityColimitOperad_map_comp (𝒦 : ObjectProperty SSet.{u})
    {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n) {I J : Type (u + 1)} [Finite I] [Finite J]
    {F : J → Type (u + 1)} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I)
    {X : I → ColimitQuasicategory.{u} 𝒦} {W : ∀ j, F j → ColimitQuasicategory.{u} 𝒦}
    {Y : J → ColimitQuasicategory.{u} 𝒦} {Z : ColimitQuasicategory.{u} 𝒦}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, (colimitMulSubcomplex 𝒦 (F j) (W j) (Y j) : SSet.{u + 1}).obj m)
    (ψ : (colimitMulSubcomplex 𝒦 J Y Z : SSet.{u + 1}).obj m) :
    (colimitMulSubcomplex 𝒦 I X Z : SSet.{u + 1}).map s
        (catInfinityColimitOperadComp 𝒦 e h φ ψ) =
      catInfinityColimitOperadComp 𝒦 e h
        (fun j ↦ (colimitMulSubcomplex 𝒦 (F j) (W j) (Y j) : SSet.{u + 1}).map s (φ j))
        ((colimitMulSubcomplex 𝒦 J Y Z : SSet.{u + 1}).map s ψ) := by
  apply Subtype.ext
  change (MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map s
    (markedToSharpSimplex (markedComp e (fun j a ↦ congrArg cqVal (h j a))
      (fun j ↦ sharpSimplexToMarked (φ j).1) (sharpSimplexToMarked ψ.1))) =
    markedToSharpSimplex (markedComp e (fun j a ↦ congrArg cqVal (h j a))
      (fun j ↦ sharpSimplexToMarked ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map s (φ j).1))
      (sharpSimplexToMarked ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map s ψ.1)))
  rw [← markedToSharpSimplex_sharpSimplexToMarked
    ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map s _), markedToSharpSimplex_eq_iff,
    sharpSimplexToMarked_map, sharpSimplexToMarked_markedToSharpSimplex, markedComp_whiskerRight]
  simp only [sharpSimplexToMarked_map]

theorem catInfinityColimitOperad_comp_one (𝒦 : ObjectProperty SSet.{u})
    (n : SimplexCategoryᵒᵖ) {I : Type (u + 1)} [Finite I]
    {X : I → ColimitQuasicategory.{u} 𝒦} {Y : ColimitQuasicategory.{u} 𝒦}
    (φ : (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}).obj n) :
    catInfinityColimitOperadComp 𝒦 (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl)
      (fun _ ↦ φ) ((colimitMulSubcomplex 𝒦 PUnit (fun _ ↦ Y) Y : SSet.{u + 1}).map
        (n.unop.const ⦋0⦌ 0).op (catInfinityColimitOperadOne 𝒦 Y)) = φ := by
  apply Subtype.ext
  change markedToSharpSimplex (markedComp (W := fun (_ : PUnit) a ↦ cqVal (X a))
      (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ sharpSimplexToMarked φ.1)
      (sharpSimplexToMarked ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map
        (n.unop.const ⦋0⦌ 0).op (markedToSharpSimplex (markedOne (cqVal Y)))))) = φ.1
  rw [← markedToSharpSimplex_sharpSimplexToMarked φ.1, markedToSharpSimplex_eq_iff,
    sharpSimplexToMarked_map, sharpSimplexToMarked_markedToSharpSimplex]
  exact markedComp_comp_one (fun _ _ ↦ rfl) (sharpSimplexToMarked φ.1)

theorem catInfinityColimitOperad_one_comp (𝒦 : ObjectProperty SSet.{u})
    (n : SimplexCategoryᵒᵖ) {I : Type (u + 1)} [Finite I]
    {X : I → ColimitQuasicategory.{u} 𝒦} {Y : ColimitQuasicategory.{u} 𝒦}
    (φ : (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}).obj n) :
    catInfinityColimitOperadComp 𝒦 (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl)
      (fun i ↦ (colimitMulSubcomplex 𝒦 PUnit (fun _ ↦ X i) (X i) : SSet.{u + 1}).map
        (n.unop.const ⦋0⦌ 0).op (catInfinityColimitOperadOne 𝒦 (X i))) φ = φ := by
  apply Subtype.ext
  change markedToSharpSimplex (markedComp (W := fun j (_ : PUnit) ↦ cqVal (X j))
      (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl)
      (fun i ↦ sharpSimplexToMarked ((MarkedSSet.sharpMap _ _ : SSet.{u + 1}).map
        (n.unop.const ⦋0⦌ 0).op (markedToSharpSimplex (markedOne (cqVal (X i))))))
      (sharpSimplexToMarked φ.1)) = φ.1
  rw [← markedToSharpSimplex_sharpSimplexToMarked φ.1, markedToSharpSimplex_eq_iff]
  simp only [sharpSimplexToMarked_map, sharpSimplexToMarked_markedToSharpSimplex]
  exact markedComp_one_comp (fun _ _ ↦ rfl) (sharpSimplexToMarked φ.1)

theorem catInfinityColimitOperad_assoc (𝒦 : ObjectProperty SSet.{u})
    (n : SimplexCategoryᵒᵖ) {I J K : Type (u + 1)} [Finite I] [Finite J] [Finite K]
    {G : J → Type (u + 1)} {F H : K → Type (u + 1)}
    [∀ j, Finite (G j)] [∀ k, Finite (F k)] [∀ k, Finite (H k)]
    (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
    (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
    (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
    {W : I → ColimitQuasicategory.{u} 𝒦} {X : J → ColimitQuasicategory.{u} 𝒦}
    {Y : K → ColimitQuasicategory.{u} 𝒦} {Z : ColimitQuasicategory.{u} 𝒦}
    (φ : ∀ j, (colimitMulSubcomplex 𝒦 (G j) (fun x ↦ W (g ⟨j, x⟩)) (X j) : SSet.{u + 1}).obj n)
    (ψ : ∀ k, (colimitMulSubcomplex 𝒦 (F k) (fun a ↦ X (f ⟨k, a⟩)) (Y k) : SSet.{u + 1}).obj n)
    (χ : (colimitMulSubcomplex 𝒦 K Y Z : SSet.{u + 1}).obj n) :
    catInfinityColimitOperadComp 𝒦 h (fun _ _ ↦ rfl)
        (fun k ↦ catInfinityColimitOperadComp 𝒦 (r k) (fun a x ↦ congrArg W (hr k a x))
          (fun a ↦ φ (f ⟨k, a⟩)) (ψ k)) χ =
      catInfinityColimitOperadComp 𝒦 g (fun _ _ ↦ rfl) φ
        (catInfinityColimitOperadComp 𝒦 f (fun _ _ ↦ rfl) ψ χ) := by
  apply Subtype.ext
  dsimp only [catInfinityColimitOperadComp]
  rw [markedToSharpSimplex_eq_iff]
  simp only [sharpSimplexToMarked_markedToSharpSimplex]
  exact markedComp_assoc (W := fun i ↦ cqVal (W i)) (X := fun j ↦ cqVal (X j))
    (Y := fun k ↦ cqVal (Y k)) (Z := cqVal Z) g f h r hr
    (fun j ↦ sharpSimplexToMarked (φ j).1)
    (fun k ↦ sharpSimplexToMarked (ψ k).1) (sharpSimplexToMarked χ.1)

/-- Simplicial colored operad structure (HA Definition 2.1.1.3) in universe `v` with colors in
universe `v`. -/
structure SimplicialOperadData.{v} (O : Type v)
    (Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}) where
  one : ∀ X : O, (Mul PUnit (fun _ ↦ X) X) _⦋0⦌
  comp : ∀ {n : SimplexCategoryᵒᵖ} {I J : Type v} [Finite I] [Finite J] {F : J → Type v}
    [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
    (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, (Mul (F j) (W j) (Y j)).obj n) →
      (Mul J Y Z).obj n → (Mul I X Z).obj n
  map_comp : ∀ {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n) {I J : Type v} [Finite I] [Finite J]
    {F : J → Type v} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O}
    {Y : J → O} {Z : O} (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, (Mul (F j) (W j) (Y j)).obj m) (ψ : (Mul J Y Z).obj m),
    (Mul I X Z).map s (comp e h φ ψ) =
      comp e h (fun j ↦ (Mul (F j) (W j) (Y j)).map s (φ j)) ((Mul J Y Z).map s ψ)
  comp_one : ∀ (n : SimplexCategoryᵒᵖ) {I : Type v} [Finite I] {X : I → O} {Y : O}
    (φ : (Mul I X Y).obj n),
    comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ)
      ((Mul PUnit (fun _ ↦ Y) Y).map (n.unop.const ⦋0⦌ 0).op (one Y)) = φ
  one_comp : ∀ (n : SimplexCategoryᵒᵖ) {I : Type v} [Finite I] {X : I → O} {Y : O}
    (φ : (Mul I X Y).obj n),
    comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl)
      (fun i ↦ (Mul PUnit (fun _ ↦ X i) (X i)).map (n.unop.const ⦋0⦌ 0).op (one (X i))) φ = φ
  assoc : ∀ (n : SimplexCategoryᵒᵖ) {I J K : Type v} [Finite I] [Finite J] [Finite K]
    {G : J → Type v} {F H : K → Type v} [∀ j, Finite (G j)] [∀ k, Finite (F k)]
    [∀ k, Finite (H k)] (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
    (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
    (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
    {W : I → O} {X : J → O} {Y : K → O} {Z : O}
    (φ : ∀ j, (Mul (G j) (fun x ↦ W (g ⟨j, x⟩)) (X j)).obj n)
    (ψ : ∀ k, (Mul (F k) (fun a ↦ X (f ⟨k, a⟩)) (Y k)).obj n) (χ : (Mul K Y Z).obj n),
    comp h (fun _ _ ↦ rfl) (fun k ↦
      comp (r k) (fun a x ↦ congrArg W (hr k a x)) (fun a ↦ φ (f ⟨k, a⟩)) (ψ k)) χ =
    comp g (fun _ _ ↦ rfl) φ (comp f (fun _ _ ↦ rfl) ψ χ)

/-- Fiber of a morphism in `FinitePointed` over an ordinary element. -/
abbrev finFiber.{v} {S T : FinitePointed.{v}} (α : S ⟶ T) (j : ULift.{v} (Fin T.arity)) : Type v :=
  { i : ULift.{v} (Fin S.arity) // α.toFun (some i) = some j }

instance instFiniteFinFiber.{v} {S T : FinitePointed.{v}} (α : S ⟶ T)
    (j : ULift.{v} (Fin T.arity)) : Finite (finFiber α j) :=
  Subtype.finite

/-- Equivalence decomposing the fiber of a composite `α ≫ β` in `FinitePointed`. -/
noncomputable def finFiberSplit.{v} {S T U : FinitePointed.{v}} (α : S ⟶ T) (β : T ⟶ U)
    (k : ULift.{v} (Fin U.arity)) :
    (Σ j : finFiber β k, finFiber α j.1) ≃ finFiber (α ≫ β) k :=
  Equiv.ofBijective (fun p ↦ ⟨p.2.1, (congrArg β.toFun p.2.2).trans p.1.2⟩)
    ⟨by
      rintro ⟨⟨j, hj⟩, i, hi⟩ ⟨⟨j', hj'⟩, i', hi'⟩ h
      obtain rfl : i = i' := congrArg Subtype.val h
      obtain rfl : j = j' := Option.some.inj (hi.symm.trans hi')
      rfl,
     by
      rintro ⟨i, hi⟩
      change β.toFun (α.toFun (some i)) = some k at hi
      cases hj : α.toFun (some i) with
      | none => rw [hj, β.map_point] at hi; cases hi
      | some j => exact ⟨⟨⟨j, hj ▸ hi⟩, i, hj⟩, rfl⟩⟩

/-- Fiber of `𝟙 S` over `j` is equivalent to `PUnit`. -/
def finFiberIdEquiv.{v} {S : FinitePointed.{v}} (j : ULift.{v} (Fin S.arity)) :
    (Σ _ : PUnit.{v + 1}, PUnit.{v + 1}) ≃ finFiber (𝟙 S) j where
  toFun _ := ⟨j, rfl⟩
  invFun _ := ⟨⟨⟩, ⟨⟩⟩
  left_inv _ := rfl
  right_inv i := Subtype.ext (Option.some.inj i.2).symm

/-- Objects of the simplicial category of operators of a simplicial colored operad. -/
structure OperadObj.{v} {O : Type v} {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
    (S : SimplicialOperadData O Mul) : Type v where
  base : FinitePointed.{v}
  color : ULift.{v} (Fin base.arity) → O

/-- Mapping simplicial set in the simplicial category of operators (HA Construction 2.1.1.22). -/
abbrev operadMapSSet.{v} {O : Type v} {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
    (S : SimplicialOperadData O Mul) (A B : OperadObj S) : SSet.{v} where
  obj n := Σ α : A.base ⟶ B.base, ∀ j, (Mul (finFiber α j) (fun i ↦ A.color i.1) (B.color j)).obj n
  map s := ↾fun p ↦ ⟨p.1, fun j ↦ (Mul _ _ _).map s (p.2 j)⟩
  map_id _ := by
    ext p
    exacts [rfl, heq_of_eq (funext fun _ ↦ Functor.map_id_apply _ _ _)]
  map_comp _ _ := by
    ext p
    exacts [rfl, heq_of_eq (funext fun _ ↦ Functor.map_comp_apply _ _ _ _)]

/-- Identity operation in degree `n` for `operadMapSSet`. -/
abbrev operadMapIdSimplex.{v} {O : Type v}
    {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
    (S : SimplicialOperadData O Mul) (A : OperadObj S) (n : SimplexCategoryᵒᵖ) :
    (operadMapSSet S A A).obj n :=
  ⟨𝟙 A.base, fun j ↦ S.comp (finFiberIdEquiv j) (fun _ _ ↦ rfl)
    (fun _ : PUnit ↦ (Mul PUnit (fun _ ↦ A.color j) (A.color j)).map (n.unop.const ⦋0⦌ 0).op
      (S.one (A.color j)))
    ((Mul PUnit (fun _ ↦ A.color j) (A.color j)).map (n.unop.const ⦋0⦌ 0).op (S.one (A.color j)))⟩

/-- Identity morphism in the simplicial category of operators. -/
def operadMapId.{v} {O : Type v} {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
    (S : SimplicialOperadData O Mul) (A : OperadObj S) :
    𝟙_ SSet.{v} ⟶ operadMapSSet S A A where
  app n := ↾fun _ ↦ operadMapIdSimplex S A n
  naturality m n s := ConcreteCategory.hom_ext _ _ fun _ ↦ by
    cases m with | op m =>
    cases n with | op n =>
    refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    have hconst : ∀ (f : (Mul PUnit (fun _ ↦ A.color j) (A.color j)) _⦋0⦌),
        (Mul PUnit (fun _ ↦ A.color j) (A.color j)).map s
          ((Mul PUnit (fun _ ↦ A.color j) (A.color j)).map (m.const ⦋0⦌ 0).op f) =
        (Mul PUnit (fun _ ↦ A.color j) (A.color j)).map (n.const ⦋0⦌ 0).op f := fun f ↦ by
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
        show (m.const ⦋0⦌ 0).op ≫ s = (n.const ⦋0⦌ 0).op from
          Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
    have hmc := S.map_comp s (finFiberIdEquiv j)
      (X := fun i ↦ A.color i.1) (W := fun _ _ ↦ A.color j)
      (Y := fun _ ↦ A.color j) (Z := A.color j) (fun _ _ ↦ rfl)
      (fun _ : PUnit ↦ (Mul PUnit (fun _ ↦ A.color j) (A.color j)).map (m.const ⦋0⦌ 0).op
        (S.one (A.color j)))
      ((Mul PUnit (fun _ ↦ A.color j) (A.color j)).map (m.const ⦋0⦌ 0).op (S.one (A.color j)))
    exact (by simp only [hconst] at hmc; exact hmc.symm)

/-- Composition morphism in the simplicial category of operators. -/
noncomputable def operadMapComp.{v} {O : Type v}
    {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
    (S : SimplicialOperadData O Mul) (A B D : OperadObj S) :
    operadMapSSet S A B ⊗ operadMapSSet S B D ⟶ operadMapSSet S A D where
  app n := ↾fun p ↦ ⟨p.1.1 ≫ p.2.1, fun k ↦
    S.comp (finFiberSplit p.1.1 p.2.1 k) (fun _ _ ↦ rfl) (fun j ↦ p.1.2 j.1) (p.2.2 k)⟩
  naturality _ _ s := ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ ?_))
    exact (S.map_comp s _ _ _ _).symm

/-- Simplicial category of operators of `S` (HA Construction 2.1.1.22). -/
noncomputable instance operadEnrichedCategory.{v} {O : Type v}
    {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
    (S : SimplicialOperadData O Mul) : EnrichedCategory SSet.{v} (OperadObj S) where
  Hom := operadMapSSet S
  id := operadMapId S
  comp := operadMapComp S
  id_comp A B := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    have hα : 𝟙 A.base ≫ p.1 = p.1 := Category.id_comp _
    change (⟨𝟙 A.base ≫ p.1, fun j ↦ S.comp (finFiberSplit (𝟙 A.base) p.1 j) (fun _ _ ↦ rfl)
      (fun k ↦ (operadMapIdSimplex S A n).2 k.1) (p.2 j)⟩ : (operadMapSSet S A B).obj n) = p
    refine Sigma.ext hα (heq_of_eq (funext fun j ↦ ?_))
    have h1 := S.assoc n (g := Equiv.sigmaPUnit (finFiber p.1 j))
      (f := Equiv.sigmaPUnit (finFiber p.1 j))
      (h := finFiberSplit (𝟙 A.base) p.1 j)
      (r := fun k ↦ finFiberIdEquiv k.1)
      (hr := fun _ _ _ ↦ Subtype.ext rfl)
      (W := fun i ↦ A.color i.1) (X := fun i ↦ A.color i.1) (Y := fun i ↦ A.color i.1)
      (Z := B.color j)
      (φ := fun i ↦ (Mul PUnit (fun _ ↦ A.color i.1) (A.color i.1)).map (n.unop.const ⦋0⦌ 0).op
        (S.one (A.color i.1)))
      (ψ := fun i ↦ (Mul PUnit (fun _ ↦ A.color i.1) (A.color i.1)).map (n.unop.const ⦋0⦌ 0).op
        (S.one (A.color i.1)))
      (χ := p.2 j)
    have h2 : S.comp (Equiv.sigmaPUnit (finFiber p.1 j)) (fun _ _ ↦ rfl)
        (fun i ↦ (Mul PUnit (fun _ ↦ A.color i.1) (A.color i.1)).map (n.unop.const ⦋0⦌ 0).op
          (S.one (A.color i.1))) (p.2 j) = p.2 j :=
      S.one_comp n (p.2 j)
    exact h1.trans (by rw [h2, h2])
  comp_id A B := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    have hα : p.1 ≫ 𝟙 B.base = p.1 := Category.comp_id _
    change (⟨p.1 ≫ 𝟙 B.base, fun j ↦ S.comp (finFiberSplit p.1 (𝟙 B.base) j) (fun _ _ ↦ rfl)
      (fun k ↦ p.2 k.1) ((operadMapIdSimplex S B n).2 j)⟩ : (operadMapSSet S A B).obj n) = p
    refine Sigma.ext hα (heq_of_eq (funext fun j ↦ ?_))
    let u := (Mul PUnit (fun _ ↦ B.color j) (B.color j)).map (n.unop.const ⦋0⦌ 0).op
      (S.one (B.color j))
    have h1 := S.assoc n
      (g := finFiberSplit p.1 (𝟙 B.base) j)
      (f := finFiberIdEquiv j)
      (h := Equiv.uniqueSigma fun _ : PUnit ↦ finFiber p.1 j)
      (r := fun _ ↦ Equiv.uniqueSigma fun _ : PUnit ↦ finFiber p.1 j)
      (hr := fun _ _ _ ↦ Subtype.ext rfl)
      (W := fun i ↦ A.color i.1) (X := fun k ↦ B.color k.1) (Y := fun _ ↦ B.color j)
      (Z := B.color j)
      (φ := fun k ↦ p.2 k.1)
      (ψ := fun _ ↦ u)
      (χ := u)
    have hc : S.comp (Equiv.uniqueSigma fun _ : PUnit ↦ finFiber p.1 j) (fun _ _ ↦ rfl)
        (fun _ ↦ p.2 j) u = p.2 j :=
      S.comp_one n (p.2 j)
    exact h1.symm.trans (by
      change S.comp (Equiv.uniqueSigma fun _ : PUnit ↦ finFiber p.1 j) (fun _ _ ↦ rfl)
        (fun _ ↦ S.comp (Equiv.uniqueSigma fun _ : PUnit ↦ finFiber p.1 j) (fun _ _ ↦ rfl)
          (fun _ ↦ p.2 j) u) u = p.2 j
      rw [hc, hc])
  assoc A B D E := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    have hα : (p.1.1 ≫ p.2.1.1) ≫ p.2.2.1 = p.1.1 ≫ p.2.1.1 ≫ p.2.2.1 := Category.assoc _ _ _
    refine Sigma.ext hα (heq_of_eq (funext fun l ↦ ?_))
    exact S.assoc n
      (g := finFiberSplit p.1.1 (p.2.1.1 ≫ p.2.2.1) l)
      (f := finFiberSplit p.2.1.1 p.2.2.1 l)
      (h := finFiberSplit (p.1.1 ≫ p.2.1.1) p.2.2.1 l)
      (r := fun k ↦ finFiberSplit p.1.1 p.2.1.1 k.1)
      (hr := fun _ _ _ ↦ Subtype.ext rfl)
      (W := fun i ↦ A.color i.1) (X := fun i ↦ B.color i.1) (Y := fun i ↦ D.color i.1)
      (Z := E.color l)
      (φ := fun j ↦ p.1.2 j.1) (ψ := fun k ↦ p.2.1.2 k.1) (χ := p.2.2.2 l)

/-- Small simplicial category of operators of `S`. -/
noncomputable abbrev operadSmallSimplicialCat.{v} {O : Type v}
    {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
    (S : SimplicialOperadData O Mul) : SmallSimplicialCategory.{v} :=
  EnrichedCat.of SSet.{v} (OperadObj S)

/-- Forgetful simplicial functor from the category of operators to discrete `FinitePointed`. -/
noncomputable def operadForget.{v} {O : Type v}
    {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
    (S : SimplicialOperadData O Mul) :
    operadSmallSimplicialCat S ⟶ discreteSimplicialCategory (Cat.of FinitePointed.{v}) where
  obj A := A.base
  map A B :=
    { app _ := ↾Sigma.fst
      naturality _ _ s := ConcreteCategory.hom_ext _ _ fun p ↦
        (discreteSimplicialHom_restrict (C := Cat.of FinitePointed.{v})
          (x := A.base) (y := B.base) s p.1).symm }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Operadic nerve of `S` (HA Definition 2.1.1.23). -/
noncomputable def operadicNerve.{v} {O : Type v}
    {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
    (S : SimplicialOperadData O Mul) : SSet.{v} :=
  simplicialNerveFunctor.obj (operadSmallSimplicialCat S)

/-- Structure projection `N^⊗(S) ⟶ N(Fin_*)` (HA Remark 2.1.1.24). -/
noncomputable def operadicNerveProj.{v} {O : Type v}
    {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
    (S : SimplicialOperadData O Mul) : operadicNerve S ⟶ FinitePointed.nerve.{v} :=
  simplicialNerveFunctor.map (operadForget S) ≫
    (discreteSimplicialNerveIso FinitePointed.{v}).inv

/-- The simplicial colored operad `Cat_∞(𝒦)^⊗` (HA Notation 4.8.1.2 & Corollary 4.8.1.4). -/
noncomputable def catInfinityColimitOperad (𝒦 : ObjectProperty SSet.{u}) :
    SimplicialOperadData (ColimitQuasicategory.{u} 𝒦)
      (fun I _ X Y ↦ (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1})) where
  one := catInfinityColimitOperadOne 𝒦
  comp := catInfinityColimitOperadComp 𝒦
  map_comp := catInfinityColimitOperad_map_comp 𝒦
  comp_one := catInfinityColimitOperad_comp_one 𝒦
  one_comp := catInfinityColimitOperad_one_comp 𝒦
  assoc := catInfinityColimitOperad_assoc 𝒦

/-- Inert projection `ρ^i : ⟨n⟩ ⟶ ⟨1⟩` in `FinitePointed`. -/
def ρFin.{v} (N : FinitePointed.{v}) (i : ULift.{v} (Fin N.arity)) :
    N ⟶ FinitePointed.obj 1 :=
  ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩

/-- Active collapse map `⟨n⟩ ⟶ ⟨1⟩` sending every ordinary element to `⟨0⟩`. -/
def toOneFin.{v} (N : FinitePointed.{v}) : N ⟶ FinitePointed.obj 1 :=
  ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩

/-- `F : X_T ⟶ X_U` is induced by coCartesian transport along an edge `g : T ⟶ U` (HA 2.1.2.12). -/
def IsEdgeTransport.{v} {X O : SSet.{v}} (p : X ⟶ O) {T U : O _⦋0⦌} (g : Edge T U)
    (F : strictFiber p T ⟶ strictFiber p U) : Prop :=
  ∃ H : strictFiber p T ⊗ Δ[1] ⟶ X,
    SSet.ι₀ ≫ H = pullback.fst _ _ ∧
    SSet.ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
    H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
    ∀ c : (strictFiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)

/-- `G : ∏_j X_{T'_j} ⟶ X_U` is a tensor functor for `f : T ⟶ U` relative to inert projections
`g_j : T ⟶ T'_j` (HA Remark 2.1.2.16). -/
def IsTensorFunctor.{v} {X O : SSet.{v}} (p : X ⟶ O) {J : Type v} {T U : O _⦋0⦌}
    {T' : J → O _⦋0⦌} (g : ∀ j, Edge T (T' j)) (f : Edge T U)
    (G : (∏ᶜ fun j ↦ strictFiber p (T' j)) ⟶ strictFiber p U) : Prop :=
  ∃ (F : ∀ j, strictFiber p T ⟶ strictFiber p (T' j)) (L : strictFiber p T ⟶ strictFiber p U),
    (∀ j, IsEdgeTransport p (g j) (F j)) ∧ IsEdgeTransport p f L ∧
      AreHomotopic (Limits.Pi.lift F ≫ G) L

/-- Canonical binary-to-Pi isomorphism `A ⊗ A ⟶ ∏ᶜ (fun _ : ULift (Fin 2) ↦ A)`. -/
noncomputable def pairToPi (A : SSet.{u + 1}) :
    A ⊗ A ⟶ ∏ᶜ fun _ : ULift.{u + 1} (Fin 2) ↦ A :=
  Limits.Pi.lift fun i ↦ match i.down with
    | ⟨0, _⟩ => fst A A
    | ⟨1, _⟩ => snd A A

end Ch04S08S04I002Helpers

namespace HASpec

open Ch04S08S04I002Helpers

/-- Higher Algebra, Lemma 4.8.4.2 (September 18, 2017, p. 731). Let `𝒦` be a small collection of
simplicial sets. Then the ∞-category `Cat_∞(𝒦)` is presentable, and the tensor product
`⊗ : Cat_∞(𝒦) × Cat_∞(𝒦) → Cat_∞(𝒦)` preserves small colimits separately in each variable.

A `u`-small collection of `u`-small simplicial sets is indexed by `(I : Type u)` and
`K : I → SSet.{u}`, with `𝒦 := fun X ↦ ∃ i, X = K i`. The ∞-category `Cat_∞(𝒦)` is
`HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimit.{u} 𝒦 : SSet.{u + 1}`, and its
symmetric monoidal structure `Cat_∞(𝒦)^⊗ → N(Fin_*)` (HA Notation 4.8.1.2 and Corollary 4.8.1.4) is
the operadic nerve `operadicNerve (catInfinityColimitOperad 𝒦)` of the simplicial colored operad
whose `n`-ary operations are maps out of the product preserving `𝒦`-indexed colimits separately in
each variable. A binary tensor product functor `G` is characterized via `IsTensorFunctor` (HA
Remark 2.1.2.16) along the inert projections `ρ ⟨2⟩ i` and the active collapse `⟨2⟩ → ⟨1⟩`. -/
def catInfinityColimitPresentableTensor : Prop :=
  ∀ (I : Type u) (K : I → SSet.{u}),
    let 𝒦 : ObjectProperty SSet.{u} := fun X ↦ ∃ i, X = K i
    let p := operadicNerveProj (catInfinityColimitOperad 𝒦)
    let F := strictFiber p (ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1))
    let ρEdges : ∀ _ : ULift.{u + 1} (Fin 2),
        Edge (X := FinitePointed.nerve.{u + 1})
          (ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 2))
          (ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1)) :=
      fun i ↦ nerve.edgeMk (ρFin (FinitePointed.obj.{u + 1} 2) i)
    let mulEdge :
        Edge (X := FinitePointed.nerve.{u + 1})
          (ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 2))
          (ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1)) :=
      nerve.edgeMk (toOneFin (FinitePointed.obj.{u + 1} 2))
    IsPresentableQuasicategory.{u, u + 1} (catInfinityColimit.{u} 𝒦) ∧
      (∃ G : (∏ᶜ fun _ : ULift.{u + 1} (Fin 2) ↦ F) ⟶ F,
        IsTensorFunctor p ρEdges mulEdge G) ∧
      (∀ G : (∏ᶜ fun _ : ULift.{u + 1} (Fin 2) ↦ F) ⟶ F,
        IsTensorFunctor p ρEdges mulEdge G →
          PreservesSmallColimitsSeparately.{u, u + 1} (pairToPi F ≫ G))

end HASpec
