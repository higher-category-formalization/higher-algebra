module

public import HigherAlgebra.Operad.SmashPushoutProduct
public import HigherToposTheory.Chapter1.MonoidalModelCategories
import HigherAlgebra.MarkedSimplicialSet.Cofibrations
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.Operad.PreoperadModel
import HigherAlgebra.SimplicialCategory.Recognition
import HigherToposTheory.Appendix.TerminalExtension
import HigherToposTheory.Chapter1.CombinatorialModelCategory
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

/-!
# The monoidal model structure on ∞-preoperads

We prove Higher Algebra, Proposition 2.2.5.7 (p. 221): the marked smash product endows the
∞-operadic model category `POp = MarkedOver inertEdges` with the structure of a monoidal model
category.

Following Remark B.2.5:
* We establish 2-out-of-3, stability under pushouts along cofibrations, and homotopy invariance
  for `ProductEquivalence` on `ProdOp = MarkedOver productEdges`.
* Using the small object factorization for the operadic generators `G ⊔ ⨆ N, operadicConeFamily N`
  and `productEquivalence_boxMap_left_of_weakSaturation` (HA B.1.9), every trivial cofibration
  `i : A ⟶ A'` in `POp` reduces to a weak equivalence between fibrant objects, which factors as
  a trivial cofibration followed by a trivial fibration, each admitting a `Δ[1]`-homotopy inverse.
  Hence `boxMap i (𝟙 B)` is a `ProductEquivalence` for every `B : POp`.
* By the pushout square of Remark B.2.5 and 2-out-of-3, `boxPushoutProduct i j` is a
  `ProductEquivalence` whenever `i` and `j` are cofibrations and `i` is a weak equivalence;
  the symmetric case follows by `swapFunctor`.
* Applying `SmashPattern.push_equivalence` (HA B.2.9) yields the pushout-product axiom for
  `preoperadMonoidalCategory`. Combined with cofibrancy of `preoperadUnit` and the right
  adjoints from `preoperad_tensor_isLeftAdjoint`, this proves `IsMonoidalModelCategory POp`.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
open MorphismProperty Opposite SSet
open HigherAlgebra.MarkedOver HigherAlgebra.Operad.SmashPattern HigherAlgebra.SimplicialCategory
open HigherToposTheory (IsMonoidalModelCategory MarkedSSet MarkedSSetOver
  PushoutProductModelAxiom nerveProdComparison simplicialGeometricWeakEquivalences weakSaturation)
open HigherToposTheory.MarkedSSet (sharp sharpMapOverPrecomp sharpSliceEnrichment_whiskerRight)
open HigherToposTheory.TerminalExtension (hasLiftingProperty_iff_of_isTerminal)
open LeanFormalizations.Quasicategories (leftAnodyneExtensions_initialVertex toKanHomotopyCategory)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Operad

noncomputable section

/-! ### Properties of `ProductEquivalence` -/

private theorem productEquivalence_iff_isIso {X Y : ProdOp.{u}} (f : X ⟶ Y) :
    ProductEquivalence f ↔
      ∀ W, TestObject W → IsIso (toKanHomotopyCategory.map (precomp f W)) :=
  forall₂_congr fun _ _ ↦
    HigherToposTheory.simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _

private theorem productEquivalence_id (X : ProdOp.{u}) : ProductEquivalence (𝟙 X) := by
  rw [productEquivalence_iff_isIso]
  intro W _
  rw [precomp_id]
  infer_instance

private theorem productEquivalence_comp {X Y Z : ProdOp.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ProductEquivalence f) (hg : ProductEquivalence g) :
    ProductEquivalence (f ≫ g) := by
  rw [productEquivalence_iff_isIso] at *
  intro W hW
  have := hf W hW
  have := hg W hW
  rw [precomp_comp, Functor.map_comp]
  infer_instance

private theorem productEquivalence_of_precomp {X Y Z : ProdOp.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ProductEquivalence f) (hfg : ProductEquivalence (f ≫ g)) :
    ProductEquivalence g := by
  rw [productEquivalence_iff_isIso] at *
  intro W hW
  have := hf W hW
  have h := hfg W hW
  rw [precomp_comp, Functor.map_comp] at h
  exact (isIso_comp_right_iff _ _).1 h

private theorem productEquivalence_of_postcomp {X Y Z : ProdOp.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : ProductEquivalence g) (hfg : ProductEquivalence (f ≫ g)) :
    ProductEquivalence f := by
  rw [productEquivalence_iff_isIso] at *
  intro W hW
  have := hg W hW
  have h := hfg W hW
  rw [precomp_comp, Functor.map_comp] at h
  exact (isIso_comp_left_iff _ _).1 h

private theorem productEquivalence_of_isIso {X Y : ProdOp.{u}} (f : X ⟶ Y) [IsIso f] :
    ProductEquivalence f := by
  rw [productEquivalence_iff_isIso]
  intro W _
  have : IsIso (precomp f W) := ⟨precomp (inv f) W, by
    rw [← precomp_comp, IsIso.inv_hom_id, precomp_id],
    by rw [← precomp_comp, IsIso.hom_inv_id, precomp_id]⟩
  infer_instance

private theorem productEquivalence_arrow_mk_iso_iff {X Y X' Y' : ProdOp.{u}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (e : Arrow.mk f ≅ Arrow.mk g) :
    ProductEquivalence f ↔ ProductEquivalence g := by
  have hw : f ≫ e.hom.right = e.hom.left ≫ g := e.hom.w.symm
  have : IsIso e.hom.left := (Arrow.leftFunc.mapIso e).isIso_hom
  have : IsIso e.hom.right := (Arrow.rightFunc.mapIso e).isIso_hom
  constructor
  · intro hf
    exact productEquivalence_of_precomp e.hom.left g (productEquivalence_of_isIso _)
      (hw ▸ productEquivalence_comp f e.hom.right hf (productEquivalence_of_isIso _))
  · intro hg
    exact productEquivalence_of_postcomp f e.hom.right (productEquivalence_of_isIso _)
      (hw.symm ▸ productEquivalence_comp e.hom.left g (productEquivalence_of_isIso _) hg)

private theorem productEquivalence_of_isPushout [HasFiniteColimits ProdOp.{u}]
    [HasFiniteLimits ProdOp.{u}] {A B A' B' : ProdOp.{u}} {f : A ⟶ B} {g : A ⟶ A'}
    {h : B ⟶ B'} {k : A' ⟶ B'} (sq : IsPushout f g h k)
    (hf : MarkedOver.cofibrations productEdges f) (hg : ProductEquivalence g) :
    ProductEquivalence h := by
  let := HigherToposTheory.KanModelStructure.originalKanModel.{u}
  have : HasTerminal ProdOp.{u} := (isTerminalBase productEdges_const).hasTerminal
  intro W hW
  have hloc : IsLocal (leftMarkedAnodyneOver productEdges) W :=
    (isLocal_leftMarkedAnodyneOver_iff productEdges_const _).2 hW.1
  have hfib : Fibration (precomp f W) := fibration_precomp productEdges_const hloc f hf
  have hpb := isPullback_precomp (tensorCotensor productEdges_const) sq W
  exact (weakEquivalence_iff _).1
    ((HigherToposTheory.isRightProper_iff SSet.{u}).1
      HigherToposTheory.KanModelStructure.rightProper hpb.flip hfib
      ((weakEquivalence_iff _).2 (hg W hW)))

/-! ### Homotopy invariance of `precomp _ W` in `ProdOp` -/

/-- Two `Δ[1]`-homotopic morphisms in `ProdOp` induce the same map in `toKanHomotopyCategory`
on mapping spaces into every test object. -/
private theorem toKanHomotopyCategory_precomp_eq_of_homotopy
    [HasFiniteColimits ProdOp.{u}] [HasFiniteLimits ProdOp.{u}]
    {X Y : ProdOp.{u}} {f g : X ⟶ Y}
    (H : ((tensor productEdges).obj X).obj Δ[1] ⟶ Y)
    (h0 : ((tensor productEdges).obj X).map (stdSimplex.δ (1 : Fin 2)) ≫ H =
      tensorFst X Δ[0] ≫ f)
    (h1 : ((tensor productEdges).obj X).map (stdSimplex.δ (0 : Fin 2)) ≫ H =
      tensorFst X Δ[0] ≫ g)
    {W : ProdOp.{u}} (hW : TestObject W) :
    toKanHomotopyCategory.map (precomp f W) = toKanHomotopyCategory.map (precomp g W) := by
  have : HasTerminal ProdOp.{u} := (isTerminalBase productEdges_const).hasTerminal
  let i₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let i₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  let t : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]
  have hi₀_eq : i₀ = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j
    rfl
  have hi₀_anod : leftMarkedAnodyneOver productEdges (((tensor productEdges).obj X).map i₀) := by
    have (K : SSet.{u}) : ((tensor productEdges).flip.obj K).IsLeftAdjoint :=
      ((tensorCotensor productEdges_const).tensorCotensor.adj K).isLeftAdjoint
    let P := Functor.PushoutObjObj.ofIsInitialLeft (tensor productEdges) (initial.to X) i₀
      initialIsInitial
    exact leftMarkedAnodyneOver_pushoutObjObj' productEdges_const
      (cofibrations_initial productEdges_const X)
      (hi₀_eq ▸ leftAnodyneExtensions_initialVertex 1) P
  have hπ₀_we : simplicialGeometricWeakEquivalences
      (precomp (((tensor productEdges).obj X).map i₀) W) := by
    refine HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations ?_
    rintro _ _ _ ⟨n⟩
    rw [← pushoutTensor_hasLift_iff_precomp (tensorCotensor productEdges_const)]
    exact (hasLiftingProperty_iff_of_isTerminal _ _ _ terminalIsTerminal
      (isTerminalBase productEdges_const)).2
        (hW.1 _ (leftMarkedAnodyneOver_pushoutObjObj productEdges_const hi₀_anod _))
  have hπ₀_iso : IsIso (toKanHomotopyCategory.map
      (precomp (((tensor productEdges).obj X).map i₀) W)) :=
    (HigherToposTheory.simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      hπ₀_we
  have ht0 : i₀ ≫ t = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
  have ht1 : i₁ ≫ t = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hcomp0 : toKanHomotopyCategory.map (precomp (((tensor productEdges).obj X).map t) W) ≫
      toKanHomotopyCategory.map (precomp (((tensor productEdges).obj X).map i₀) W) = 𝟙 _ := by
    rw [← Functor.map_comp, ← precomp_comp, ← Functor.map_comp, ht0,
      CategoryTheory.Functor.map_id, precomp_id, CategoryTheory.Functor.map_id]
  have hcomp1 : toKanHomotopyCategory.map (precomp (((tensor productEdges).obj X).map t) W) ≫
      toKanHomotopyCategory.map (precomp (((tensor productEdges).obj X).map i₁) W) = 𝟙 _ := by
    rw [← Functor.map_comp, ← precomp_comp, ← Functor.map_comp, ht1,
      CategoryTheory.Functor.map_id, precomp_id, CategoryTheory.Functor.map_id]
  have ht_iso : IsIso (toKanHomotopyCategory.map
      (precomp (((tensor productEdges).obj X).map t) W)) := by
    have : IsIso (toKanHomotopyCategory.map (precomp (((tensor productEdges).obj X).map t) W) ≫
        toKanHomotopyCategory.map (precomp (((tensor productEdges).obj X).map i₀) W)) := by
      rw [hcomp0]; infer_instance
    exact (isIso_comp_right_iff _ _).1 this
  have hπeq : toKanHomotopyCategory.map (precomp (((tensor productEdges).obj X).map i₀) W) =
      toKanHomotopyCategory.map (precomp (((tensor productEdges).obj X).map i₁) W) :=
    (cancel_epi (toKanHomotopyCategory.map
      (precomp (((tensor productEdges).obj X).map t) W))).1 (hcomp0.trans hcomp1.symm)
  have hH := congrArg (toKanHomotopyCategory.map (precomp H W) ≫ ·) hπeq
  rw [← Functor.map_comp, ← Functor.map_comp, ← precomp_comp, ← precomp_comp, h0, h1,
    precomp_comp, precomp_comp, Functor.map_comp, Functor.map_comp] at hH
  have : IsIso (precomp (tensorFst X Δ[0]) W) :=
    ⟨precomp (inv (tensorFst X Δ[0])) W, by
      rw [← precomp_comp, IsIso.inv_hom_id, precomp_id],
      by rw [← precomp_comp, IsIso.hom_inv_id, precomp_id]⟩
  exact (cancel_mono (toKanHomotopyCategory.map (precomp (tensorFst X Δ[0]) W))).1 hH

/-- Moving a simplicial tensor factor from outside `box A B` into the first argument `A`. -/
private def boxTensorLeftIso (A B : POp.{u}) (K : SSet.{u}) :
    ((tensor productEdges).obj (box A B)).obj K ≅
      box (((tensor inertEdges).obj A).obj K) B :=
  let e : (A.obj.left ⊗ B.obj.left) ⊗ sharp.obj K ≅ (A.obj.left ⊗ sharp.obj K) ⊗ B.obj.left :=
    (α_ A.obj.left B.obj.left (sharp.obj K)) ≪≫
      (Iso.refl A.obj.left ⊗ᵢ β_ B.obj.left (sharp.obj K)) ≪≫
      (α_ A.obj.left (sharp.obj K) B.obj.left).symm
  ObjectProperty.isoMk _ (Over.isoMk e (MarkedSSet.hom_ext (by
    change ((α_ A.obj.left.obj B.obj.left.obj K).hom ≫
        (𝟙 _ ⊗ₘ (β_ B.obj.left.obj K).hom) ≫ (α_ A.obj.left.obj K B.obj.left.obj).inv) ≫
      ((fst A.obj.left.obj K ≫ A.obj.hom.hom) ⊗ₘ B.obj.hom.hom) =
      fst (A.obj.left.obj ⊗ B.obj.left.obj) K ≫ (A.obj.hom.hom ⊗ₘ B.obj.hom.hom)
    apply CartesianMonoidalCategory.hom_ext <;> simp)))

private theorem boxMap_id_right_comp {X Y Z : POp.{u}} (u : X ⟶ Y) (v : Y ⟶ Z) (B : POp.{u}) :
    boxMap u (𝟙 B) ≫ boxMap v (𝟙 B) = boxMap (u ≫ v) (𝟙 B) :=
  MarkedOver.hom_ext (by
    change (u.hom.left.hom ⊗ₘ 𝟙 B.obj.left.obj) ≫ (v.hom.left.hom ⊗ₘ 𝟙 B.obj.left.obj) =
      (u.hom.left.hom ≫ v.hom.left.hom) ⊗ₘ 𝟙 B.obj.left.obj
    rw [tensorHom_comp_tensorHom, Category.id_comp])

private theorem boxMap_id_id (X B : POp.{u}) : boxMap (𝟙 X) (𝟙 B) = 𝟙 (box X B) :=
  MarkedOver.hom_ext (by
    change 𝟙 X.obj.left.obj ⊗ₘ 𝟙 B.obj.left.obj = 𝟙 (X.obj.left.obj ⊗ B.obj.left.obj)
    exact id_tensorHom_id _ _)

/-- Transporting a `Δ[1]`-homotopy in `POp` along `box (-, B)` gives equality on mapping spaces
in `toKanHomotopyCategory`. -/
private theorem toKanHomotopyCategory_precomp_boxMap_eq_of_homotopy
    [HasFiniteColimits ProdOp.{u}] [HasFiniteLimits ProdOp.{u}]
    {A A' : POp.{u}} {f g : A ⟶ A'} (B : POp.{u})
    (H : ((tensor inertEdges).obj A).obj Δ[1] ⟶ A')
    (h0 : ((tensor inertEdges).obj A).map (stdSimplex.δ (1 : Fin 2)) ≫ H =
      tensorFst A Δ[0] ≫ f)
    (h1 : ((tensor inertEdges).obj A).map (stdSimplex.δ (0 : Fin 2)) ≫ H =
      tensorFst A Δ[0] ≫ g)
    {W : ProdOp.{u}} (hW : TestObject W) :
    toKanHomotopyCategory.map (precomp (boxMap f (𝟙 B)) W) =
      toKanHomotopyCategory.map (precomp (boxMap g (𝟙 B)) W) := by
  let H' : ((tensor productEdges).obj (box A B)).obj Δ[1] ⟶ box A' B :=
    (boxTensorLeftIso A B Δ[1]).hom ≫ boxMap H (𝟙 B)
  have hnat (k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
      ((tensor productEdges).obj (box A B)).map k ≫ (boxTensorLeftIso A B Δ[1]).hom =
        (boxTensorLeftIso A B Δ[0]).hom ≫
          boxMap (((tensor inertEdges).obj A).map k) (𝟙 B) :=
    MarkedOver.hom_ext (by
      change ((A.obj.left.obj ⊗ B.obj.left.obj) ◁ k) ≫
          ((α_ A.obj.left.obj B.obj.left.obj Δ[1]).hom ≫
            (𝟙 A.obj.left.obj ⊗ₘ (β_ B.obj.left.obj Δ[1]).hom) ≫
            (α_ A.obj.left.obj Δ[1] B.obj.left.obj).inv) =
        ((α_ A.obj.left.obj B.obj.left.obj Δ[0]).hom ≫
          (𝟙 A.obj.left.obj ⊗ₘ (β_ B.obj.left.obj Δ[0]).hom) ≫
          (α_ A.obj.left.obj Δ[0] B.obj.left.obj).inv) ≫
          ((A.obj.left.obj ◁ k) ⊗ₘ 𝟙 B.obj.left.obj)
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp)
  have hfst : (boxTensorLeftIso A B Δ[0]).hom ≫ boxMap (tensorFst A Δ[0]) (𝟙 B) =
      tensorFst (box A B) Δ[0] :=
    MarkedOver.hom_ext (by
      change ((α_ A.obj.left.obj B.obj.left.obj Δ[0]).hom ≫
          (𝟙 A.obj.left.obj ⊗ₘ (β_ B.obj.left.obj Δ[0]).hom) ≫
          (α_ A.obj.left.obj Δ[0] B.obj.left.obj).inv) ≫
          (fst A.obj.left.obj Δ[0] ⊗ₘ 𝟙 B.obj.left.obj) =
        fst (A.obj.left.obj ⊗ B.obj.left.obj) Δ[0]
      apply CartesianMonoidalCategory.hom_ext <;> simp)
  refine toKanHomotopyCategory_precomp_eq_of_homotopy H' ?_ ?_ hW
  · dsimp only [H']
    rw [← Category.assoc, hnat, Category.assoc, boxMap_id_right_comp, h0, ← boxMap_id_right_comp,
      ← Category.assoc, hfst]
  · dsimp only [H']
    rw [← Category.assoc, hnat, Category.assoc, boxMap_id_right_comp, h1, ← boxMap_id_right_comp,
      ← Category.assoc, hfst]

/-! ### Weak equivalences between fibrant objects in `POp` -/

/-- The inclusion of the two endpoints `Δ[0] ⨿ Δ[0] ⟶ Δ[1]` is a monomorphism. -/
private theorem mono_endpoints :
    Mono (coprod.desc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (0 : Fin 2)) :
      (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ Δ[1]) := by
  let e : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ Δ[1] :=
    coprod.desc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (0 : Fin 2))
  have : ∀ n : SimplexCategoryᵒᵖ, Mono (e.app n) := fun n ↦ by
    rw [mono_iff_injective]
    intro x y hxy
    let c := Limits.isColimitOfPreserves ((evaluation _ _).obj n) (coprodIsCoprod (Δ[0] : SSet.{u}) Δ[0])
    have hx := Types.jointly_surjective_of_isColimit c x
    have hy := Types.jointly_surjective_of_isColimit c y
    obtain ⟨⟨j₁⟩, a₁, rfl⟩ := hx
    obtain ⟨⟨j₂⟩, a₂, rfl⟩ := hy
    let inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0] := coprod.inl
    let inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0] := coprod.inr
    have hconst (i : Fin 2) (a : (Δ[0] : SSet.{u}).obj n) :
        (stdSimplex.objEquiv ((stdSimplex.δ i).app n a)) 0 = i.succAbove 0 :=
      congrArg i.succAbove (Fin.eq_zero _)
    cases j₁ <;> cases j₂
    · congr 1
      apply SSet.stdSimplex.ext
      intro k
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    · exfalso
      have h1 : e.app n (inl.app n a₁) = (stdSimplex.δ (1 : Fin 2)).app n a₁ := by
        change (coprod.inl ≫ e).app n a₁ = _
        rw [coprod.inl_desc]
      have h2 : e.app n (inr.app n a₂) = (stdSimplex.δ (0 : Fin 2)).app n a₂ := by
        change (coprod.inr ≫ e).app n a₂ = _
        rw [coprod.inr_desc]
      change e.app n (inl.app n a₁) = e.app n (inr.app n a₂) at hxy
      rw [h1, h2] at hxy
      have hval := congrArg (fun s : (Δ[1] : SSet.{u}).obj n ↦ stdSimplex.objEquiv s 0) hxy
      simp [hconst] at hval
    · exfalso
      have h1 : e.app n (inr.app n a₁) = (stdSimplex.δ (0 : Fin 2)).app n a₁ := by
        change (coprod.inr ≫ e).app n a₁ = _
        rw [coprod.inr_desc]
      have h2 : e.app n (inl.app n a₂) = (stdSimplex.δ (1 : Fin 2)).app n a₂ := by
        change (coprod.inl ≫ e).app n a₂ = _
        rw [coprod.inl_desc]
      change e.app n (inr.app n a₁) = e.app n (inl.app n a₂) at hxy
      rw [h1, h2] at hxy
      have hval := congrArg (fun s : (Δ[1] : SSet.{u}).obj n ↦ stdSimplex.objEquiv s 0) hxy
      simp [hconst] at hval
    · congr 1
      apply SSet.stdSimplex.ext
      intro k
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  exact NatTrans.mono_of_mono_app e

/-- In the operadic model structure on `POp`, every weak equivalence between fibrant objects
becomes a `ProductEquivalence` after applying `box (-, B)`. -/
private theorem productEquivalence_boxMap_of_fibrant [ModelCategory POp.{u}]
    (hC : cofibrations POp.{u} = MarkedOver.cofibrations inertEdges.{u})
    (hW : ∀ ⦃X Y : POp.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
      ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))
    {A₀ A'' : POp.{u}} (q : A₀ ⟶ A'') [IsFibrant A₀] [IsFibrant A'']
    [WeakEquivalence q] (B : POp.{u}) :
    ProductEquivalence (boxMap q (𝟙 B)) := by
  have := isLocallyPresentable const_mem_inertEdges.{u}
  have := isLocallyPresentable productEdges_const.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := POp.{u})
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := ProdOp.{u})
  have : HasFiniteLimits POp.{u} := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteLimits ProdOp.{u} := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits POp.{u} := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  have : HasFiniteColimits ProdOp.{u} := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  -- Factor `q = i ≫ p` with `i` a trivial cofibration and `p` a fibration (hence trivial fibration).
  let d := MorphismProperty.factorizationData (trivialCofibrations POp.{u}) (fibrations POp.{u}) q
  have hi_tc : trivialCofibrations POp.{u} d.i := d.hi
  have hp_f : Fibration d.p := (fibration_iff d.p).2 d.hp
  have hi_c : Cofibration d.i := (cofibration_iff d.i).2 hi_tc.1
  have hi_w : WeakEquivalence d.i := (weakEquivalence_iff d.i).2 hi_tc.2
  have hp_w : WeakEquivalence d.p :=
    (weakEquivalence_iff d.p).2 ((weakEquivalences POp.{u}).of_precomp d.i d.p hi_tc.2
      (by rw [d.fac]; exact (weakEquivalence_iff q).1 ‹WeakEquivalence q›))
  have hX_fib : IsFibrant d.Z := isFibrant_of_fibration d.p
  have hX_cof : IsCofibrant d.Z := (isCofibrant_iff d.Z).2 ((cofibration_iff _).2 (by
    rw [hC]; exact cofibrations_initial const_mem_inertEdges d.Z))
  have hA''_cof : IsCofibrant A'' := (isCofibrant_iff A'').2 ((cofibration_iff _).2 (by
    rw [hC]; exact cofibrations_initial const_mem_inertEdges A''))
  let endpoints : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ Δ[1] :=
    coprod.desc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (0 : Fin 2))
  have : Mono endpoints := mono_endpoints.{u}
  have h_inl : coprod.inl ≫ endpoints = stdSimplex.δ (1 : Fin 2) := coprod.inl_desc _ _
  have h_inr : coprod.inr ≫ endpoints = stdSimplex.δ (0 : Fin 2) := coprod.inr_desc _ _
  have hL (X : POp.{u}) : ((tensor inertEdges).obj X).IsLeftAdjoint :=
    ((tensorHomAdjunction inertEdges).adj X).isLeftAdjoint
  have hL_flip (K : SSet.{u}) : ((tensor inertEdges).flip.obj K).IsLeftAdjoint :=
    ((tensorCotensor const_mem_inertEdges).tensorCotensor.adj K).isLeftAdjoint
  -- Helper: colimit cocone for `X ⊗ (Δ[0] ⨿ Δ[0])` and glueing two maps `X ⊗ Δ[0] ⟶ Y`.
  let tensorCoprod (X : POp.{u}) :
      IsColimit (BinaryCofan.mk (((tensor inertEdges).obj X).map
        (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]))
        (((tensor inertEdges).obj X).map
          (coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]))) :=
    (isColimitMapCoconeBinaryCofanEquiv ((tensor inertEdges).obj X)
      (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) coprod.inr).1
      (Limits.isColimitOfPreserves ((tensor inertEdges).obj X)
        (coprodIsCoprod (Δ[0] : SSet.{u}) Δ[0]))
  let pairMap (X Y : POp.{u}) (u₀ u₁ : X ⟶ Y) :
      ((tensor inertEdges).obj X).obj ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ Y :=
    (tensorCoprod X).desc (BinaryCofan.mk (tensorFst X Δ[0] ≫ u₀) (tensorFst X Δ[0] ≫ u₁))
  have hpair₀ (X Y : POp.{u}) (u₀ u₁ : X ⟶ Y) :
      ((tensor inertEdges).obj X).map coprod.inl ≫ pairMap X Y u₀ u₁ = tensorFst X Δ[0] ≫ u₀ :=
    (tensorCoprod X).fac _ ⟨WalkingPair.left⟩
  have hpair₁ (X Y : POp.{u}) (u₀ u₁ : X ⟶ Y) :
      ((tensor inertEdges).obj X).map coprod.inr ≫ pairMap X Y u₀ u₁ = tensorFst X Δ[0] ≫ u₁ :=
    (tensorCoprod X).fac _ ⟨WalkingPair.right⟩
  -- Part 1: `boxMap d.i (𝟙 B)` is a `ProductEquivalence`.
  have hi_pe : ProductEquivalence (boxMap d.i (𝟙 B)) := by
    have sq_r : CommSq (𝟙 A₀) d.i (terminal.from A₀) (terminal.from d.Z) := ⟨terminal.hom_ext _ _⟩
    let r : d.Z ⟶ A₀ := sq_r.lift
    have hir : d.i ≫ r = 𝟙 A₀ := sq_r.fac_left
    -- Pushout tensor of `d.i` with `endpoints` is a trivial cofibration in `POp`.
    let P := Functor.PushoutObjObj.ofHasPushout (tensor inertEdges) d.i endpoints
    have hP_c : Cofibration P.ι := (cofibration_iff P.ι).2 (by
      rw [hC]
      exact cofibrations_pushoutObjObj const_mem_inertEdges (hC ▸ hi_tc.1) P)
    have ht_cof (K : SSet.{u}) : Cofibration (((tensor inertEdges).map d.i).app K) :=
      (cofibration_iff _).2 (by
        rw [hC]
        let Q := Functor.PushoutObjObj.ofIsInitialRight (tensor inertEdges) d.i
          (⊥ : K.Subcomplex).ι Subcomplex.isInitialBot
        have : Mono (⊥ : K.Subcomplex).ι := inferInstance
        exact cofibrations_pushoutObjObj const_mem_inertEdges (hC ▸ hi_tc.1) Q)
    -- `d.i ⊗ Δ[0]` is isomorphic to `d.i`, hence a trivial cofibration.
    have ht0_tc : trivialCofibrations POp.{u} (((tensor inertEdges).map d.i).app Δ[0]) := by
      refine ⟨(cofibration_iff _).1 (ht_cof Δ[0]), ?_⟩
      have := isIso_tensorFst_point A₀
      have := isIso_tensorFst_point d.Z
      let e : Arrow.mk (((tensor inertEdges).map d.i).app Δ[0]) ≅ Arrow.mk d.i :=
        Arrow.isoMk (asIso (tensorFst A₀ Δ[0])) (asIso (tensorFst d.Z Δ[0]))
          (tensor_map_app_comp_tensorFst d.i Δ[0]).symm
      exact ((weakEquivalences POp.{u}).arrow_mk_iso_iff e).2 hi_tc.2
    -- `d.i ⊗ (Δ[0] ⨿ Δ[0])` is a coproduct of two copies of `d.i ⊗ Δ[0]`, hence a trivial cofibration.
    have ht_pair_tc : trivialCofibrations POp.{u}
        (((tensor inertEdges).map d.i).app ((Δ[0] : SSet.{u}) ⨿ Δ[0])) := by
      refine ⟨(cofibration_iff _).1 (ht_cof _), ?_⟩
      let cA := tensorCoprod A₀
      let cZ := tensorCoprod d.Z
      let M := ((tensor inertEdges).obj d.Z).obj Δ[0] ⨿ ((tensor inertEdges).obj A₀).obj Δ[0]
      let f₁ : ((tensor inertEdges).obj A₀).obj ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ M :=
        cA.desc (BinaryCofan.mk (((tensor inertEdges).map d.i).app Δ[0] ≫ coprod.inl) coprod.inr)
      let f₂ : M ⟶ ((tensor inertEdges).obj d.Z).obj ((Δ[0] : SSet.{u}) ⨿ Δ[0]) :=
        coprod.desc (((tensor inertEdges).obj d.Z).map coprod.inl)
          (((tensor inertEdges).map d.i).app Δ[0] ≫ ((tensor inertEdges).obj d.Z).map coprod.inr)
      have hf₁_inl : ((tensor inertEdges).obj A₀).map coprod.inl ≫ f₁ =
          ((tensor inertEdges).map d.i).app Δ[0] ≫ coprod.inl := cA.fac _ ⟨WalkingPair.left⟩
      have hf₁_inr : ((tensor inertEdges).obj A₀).map coprod.inr ≫ f₁ = coprod.inr :=
        cA.fac _ ⟨WalkingPair.right⟩
      have hf₂_inl : coprod.inl ≫ f₂ = ((tensor inertEdges).obj d.Z).map coprod.inl :=
        coprod.inl_desc _ _
      have hf₂_inr : coprod.inr ≫ f₂ =
          ((tensor inertEdges).map d.i).app Δ[0] ≫ ((tensor inertEdges).obj d.Z).map coprod.inr :=
        coprod.inr_desc _ _
      have hfac : f₁ ≫ f₂ = ((tensor inertEdges).map d.i).app ((Δ[0] : SSet.{u}) ⨿ Δ[0]) := by
        apply cA.hom_ext
        rintro ⟨_ | _⟩
        · change (((tensor inertEdges).obj A₀).map coprod.inl ≫ f₁) ≫ f₂ =
            ((tensor inertEdges).obj A₀).map coprod.inl ≫
              ((tensor inertEdges).map d.i).app ((Δ[0] : SSet.{u}) ⨿ Δ[0])
          rw [hf₁_inl, Category.assoc, hf₂_inl]
          exact (((tensor inertEdges).map d.i).naturality coprod.inl).symm
        · change (((tensor inertEdges).obj A₀).map coprod.inr ≫ f₁) ≫ f₂ =
            ((tensor inertEdges).obj A₀).map coprod.inr ≫
              ((tensor inertEdges).map d.i).app ((Δ[0] : SSet.{u}) ⨿ Δ[0])
          rw [hf₁_inr, hf₂_inr]
          exact (((tensor inertEdges).map d.i).naturality coprod.inr).symm
      have hpo1 : IsPushout (((tensor inertEdges).obj A₀).map coprod.inl)
          (((tensor inertEdges).map d.i).app Δ[0]) f₁ coprod.inl := by
        refine (IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hf₁_inl.symm
          (fun s ↦ coprod.desc s.inl (((tensor inertEdges).obj A₀).map coprod.inr ≫ s.inr))
          (fun s ↦ coprod.inl_desc _ _)
          (fun s ↦ by
            apply cA.hom_ext
            rintro ⟨_ | _⟩
            · change (((tensor inertEdges).obj A₀).map coprod.inl ≫ f₁) ≫ _ =
                ((tensor inertEdges).obj A₀).map coprod.inl ≫ s.inr
              rw [hf₁_inl, Category.assoc, coprod.inl_desc, s.condition]
            · change (((tensor inertEdges).obj A₀).map coprod.inr ≫ f₁) ≫ _ =
                ((tensor inertEdges).obj A₀).map coprod.inr ≫ s.inr
              rw [hf₁_inr, coprod.inr_desc])
          (fun s m hm₁ hm₂ ↦ by
            apply coprod.hom_ext
            · rw [coprod.inl_desc]; exact hm₁
            · rw [coprod.inr_desc, ← hm₂]
              change coprod.inr ≫ m = (((tensor inertEdges).obj A₀).map coprod.inr ≫ f₁) ≫ m
              rw [hf₁_inr]))).flip
      have hpo2 : IsPushout (coprod.inr : ((tensor inertEdges).obj A₀).obj Δ[0] ⟶ M)
          (((tensor inertEdges).map d.i).app Δ[0]) f₂
          (((tensor inertEdges).obj d.Z).map coprod.inr) := by
        refine (IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hf₂_inr.symm
          (fun s ↦ cZ.desc (BinaryCofan.mk (coprod.inl ≫ s.inr) s.inl))
          (fun s ↦ cZ.fac _ ⟨WalkingPair.right⟩)
          (fun s ↦ by
            let g := cZ.desc (BinaryCofan.mk (coprod.inl ≫ s.inr) s.inl)
            have hg_inl : ((tensor inertEdges).obj d.Z).map coprod.inl ≫ g = coprod.inl ≫ s.inr :=
              cZ.fac _ ⟨WalkingPair.left⟩
            have hg_inr : ((tensor inertEdges).obj d.Z).map coprod.inr ≫ g = s.inl :=
              cZ.fac _ ⟨WalkingPair.right⟩
            apply coprod.hom_ext
            · change (coprod.inl ≫ f₂) ≫ g = coprod.inl ≫ s.inr
              rw [hf₂_inl, hg_inl]
            · change (coprod.inr ≫ f₂) ≫ g = coprod.inr ≫ s.inr
              rw [hf₂_inr, Category.assoc, hg_inr, s.condition])
          (fun s m hm₁ hm₂ ↦ by
            let g := cZ.desc (BinaryCofan.mk (coprod.inl ≫ s.inr) s.inl)
            have hg_inl : ((tensor inertEdges).obj d.Z).map coprod.inl ≫ g = coprod.inl ≫ s.inr :=
              cZ.fac _ ⟨WalkingPair.left⟩
            have hg_inr : ((tensor inertEdges).obj d.Z).map coprod.inr ≫ g = s.inl :=
              cZ.fac _ ⟨WalkingPair.right⟩
            apply cZ.hom_ext
            rintro ⟨_ | _⟩
            · change ((tensor inertEdges).obj d.Z).map coprod.inl ≫ m =
                ((tensor inertEdges).obj d.Z).map coprod.inl ≫ g
              rw [hg_inl, ← hm₂]
              change ((tensor inertEdges).obj d.Z).map coprod.inl ≫ m = (coprod.inl ≫ f₂) ≫ m
              rw [hf₂_inl]
            · change ((tensor inertEdges).obj d.Z).map coprod.inr ≫ m =
                ((tensor inertEdges).obj d.Z).map coprod.inr ≫ g
              rw [hg_inr]
              exact hm₁))).flip
      rw [← hfac]
      exact ((trivialCofibrations POp.{u}).comp_mem f₁ f₂
        ((trivialCofibrations POp.{u}).of_isPushout hpo1 ht0_tc)
        ((trivialCofibrations POp.{u}).of_isPushout hpo2 ht0_tc)).2
    -- `tensorFst X Δ[1]` is a weak equivalence, so `d.i ⊗ Δ[1]` is a weak equivalence by 2-out-of-3.
    have hfst1_we (X : POp.{u}) : weakEquivalences POp.{u} (tensorFst X Δ[1]) := by
      let i₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
      have hi₀_eq : i₀ = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      have hi₀_anod : leftMarkedAnodyneOver inertEdges (((tensor inertEdges).obj X).map i₀) := by
        let Q := Functor.PushoutObjObj.ofIsInitialLeft (tensor inertEdges) (initial.to X) i₀
          initialIsInitial
        exact leftMarkedAnodyneOver_pushoutObjObj' const_mem_inertEdges
          (cofibrations_initial const_mem_inertEdges X)
          (hi₀_eq ▸ leftAnodyneExtensions_initialVertex 1) Q
      have hi₀_we : weakEquivalences POp.{u} (((tensor inertEdges).obj X).map i₀) :=
        (weakEquivalence_iff _).1 ((hW _).2 fun Z hZ ↦ by
          have hZloc : IsLocal (leftMarkedAnodyneOver inertEdges) Z :=
            isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.2
              ⟨(HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 hZ.choose,
                hZ.choose_spec.2, hZ.choose_spec.1.1⟩
          refine HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations ?_
          rintro _ _ _ ⟨n⟩
          rw [← pushoutTensor_hasLift_iff_precomp (tensorCotensor const_mem_inertEdges)]
          exact hZloc _ (leftMarkedAnodyneOver_pushoutObjObj const_mem_inertEdges hi₀_anod _))
      have hcomp : ((tensor inertEdges).obj X).map i₀ ≫ tensorFst X Δ[1] = tensorFst X Δ[0] :=
        MarkedOver.hom_ext (by
          change (X.obj.left.obj ◁ i₀) ≫ fst X.obj.left.obj Δ[1] = fst X.obj.left.obj Δ[0]
          rw [whiskerLeft_fst])
      have := isIso_tensorFst_point X
      have h0_we : weakEquivalences POp.{u} (tensorFst X Δ[0]) :=
        (weakEquivalences POp.{u}).of_isIso _
      exact (weakEquivalences POp.{u}).of_precomp _ _ hi₀_we (hcomp.symm ▸ h0_we)
    have ht1_we : weakEquivalences POp.{u} (((tensor inertEdges).map d.i).app Δ[1]) :=
      (weakEquivalences POp.{u}).of_postcomp _ (tensorFst d.Z Δ[1]) (hfst1_we d.Z) (by
        rw [tensor_map_app_comp_tensorFst]
        exact (weakEquivalences POp.{u}).comp_mem _ _ (hfst1_we A₀) hi_tc.2)
    have hP_inr : trivialCofibrations POp.{u} P.inr :=
      (trivialCofibrations POp.{u}).of_isPushout P.isPushout.flip ht_pair_tc
    have hP_w : WeakEquivalence P.ι :=
      (weakEquivalence_iff P.ι).2 ((weakEquivalences POp.{u}).of_precomp P.inr P.ι hP_inr.2
        (by rw [P.inr_ι]; exact ht1_we))
    have : Cofibration P.ι := hP_c
    have : WeakEquivalence P.ι := hP_w
    -- Glue `pairMap d.Z d.Z (r ≫ d.i) (𝟙 d.Z)` and `tensorFst A₀ Δ[1] ≫ d.i` on `P.pt`.
    have hcompat : ((tensor inertEdges).map d.i).app _ ≫ pairMap d.Z d.Z (r ≫ d.i) (𝟙 d.Z) =
        ((tensor inertEdges).obj A₀).map endpoints ≫ tensorFst A₀ Δ[1] ≫ d.i := by
      let cA := tensorCoprod A₀
      apply cA.hom_ext
      rintro ⟨_ | _⟩
      · change ((tensor inertEdges).obj A₀).map coprod.inl ≫ _ =
          ((tensor inertEdges).obj A₀).map coprod.inl ≫ _
        rw [← Category.assoc, ((tensor inertEdges).map d.i).naturality coprod.inl, Category.assoc,
          hpair₀, ← Category.assoc, tensor_map_app_comp_tensorFst, Category.assoc,
          ← Category.assoc d.i, hir, Category.id_comp, ← Category.assoc, ← Functor.map_comp, h_inl]
        exact MarkedOver.hom_ext (by
          change (A₀.obj.left.obj ◁ stdSimplex.δ (1 : Fin 2)) ≫
            fst A₀.obj.left.obj Δ[1] ≫ d.i.hom.left.hom =
            fst A₀.obj.left.obj Δ[0] ≫ d.i.hom.left.hom
          rw [whiskerLeft_fst_assoc])
      · change ((tensor inertEdges).obj A₀).map coprod.inr ≫ _ =
          ((tensor inertEdges).obj A₀).map coprod.inr ≫ _
        rw [← Category.assoc, ((tensor inertEdges).map d.i).naturality coprod.inr, Category.assoc,
          hpair₁, Category.comp_id, tensor_map_app_comp_tensorFst, ← Category.assoc,
          ← Functor.map_comp, h_inr]
        exact MarkedOver.hom_ext (by
          change (A₀.obj.left.obj ◁ stdSimplex.δ (0 : Fin 2)) ≫
            fst A₀.obj.left.obj Δ[1] ≫ d.i.hom.left.hom =
            fst A₀.obj.left.obj Δ[0] ≫ d.i.hom.left.hom
          rw [whiskerLeft_fst_assoc])
    let a : P.pt ⟶ d.Z := P.isPushout.desc (pairMap d.Z d.Z (r ≫ d.i) (𝟙 d.Z))
      (tensorFst A₀ Δ[1] ≫ d.i) hcompat
    have sq_H : CommSq a P.ι (terminal.from d.Z) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    let H : ((tensor inertEdges).obj d.Z).obj Δ[1] ⟶ d.Z := sq_H.lift
    have hH0 : ((tensor inertEdges).obj d.Z).map (stdSimplex.δ (1 : Fin 2)) ≫ H =
        tensorFst d.Z Δ[0] ≫ r ≫ d.i := by
      have h1 : ((tensor inertEdges).obj d.Z).map endpoints ≫ H =
          pairMap d.Z d.Z (r ≫ d.i) (𝟙 d.Z) := by
        rw [← P.inl_ι, Category.assoc, sq_H.fac_left]
        exact P.isPushout.inl_desc _ _ _
      rw [← h_inl, Functor.map_comp, Category.assoc, h1, hpair₀]
    have hH1 : ((tensor inertEdges).obj d.Z).map (stdSimplex.δ (0 : Fin 2)) ≫ H =
        tensorFst d.Z Δ[0] ≫ 𝟙 d.Z := by
      have h1 : ((tensor inertEdges).obj d.Z).map endpoints ≫ H =
          pairMap d.Z d.Z (r ≫ d.i) (𝟙 d.Z) := by
        rw [← P.inl_ι, Category.assoc, sq_H.fac_left]
        exact P.isPushout.inl_desc _ _ _
      rw [← h_inr, Functor.map_comp, Category.assoc, h1, hpair₁]
    rw [productEquivalence_iff_isIso]
    intro W hW
    have hinv1 : toKanHomotopyCategory.map (precomp (boxMap r (𝟙 B)) W) ≫
        toKanHomotopyCategory.map (precomp (boxMap d.i (𝟙 B)) W) = 𝟙 _ := by
      rw [← Functor.map_comp, ← precomp_comp, boxMap_id_right_comp, hir, boxMap_id_id, precomp_id,
        CategoryTheory.Functor.map_id]
    have hinv2 : toKanHomotopyCategory.map (precomp (boxMap d.i (𝟙 B)) W) ≫
        toKanHomotopyCategory.map (precomp (boxMap r (𝟙 B)) W) = 𝟙 _ := by
      rw [← Functor.map_comp, ← precomp_comp, boxMap_id_right_comp,
        toKanHomotopyCategory_precomp_boxMap_eq_of_homotopy B H hH0 hH1 hW, boxMap_id_id,
        precomp_id, CategoryTheory.Functor.map_id]
    exact ⟨toKanHomotopyCategory.map (precomp (boxMap r (𝟙 B)) W), hinv2, hinv1⟩
  -- Part 2: `boxMap d.p (𝟙 B)` is a `ProductEquivalence`.
  have hp_pe : ProductEquivalence (boxMap d.p (𝟙 B)) := by
    have sq_s : CommSq (initial.to d.Z) (initial.to A'') d.p (𝟙 A'') :=
      ⟨initialIsInitial.hom_ext _ _⟩
    let s : A'' ⟶ d.Z := sq_s.lift
    have hsp : s ≫ d.p = 𝟙 A'' := sq_s.fac_right
    have he_c : Cofibration (((tensor inertEdges).obj d.Z).map endpoints) :=
      (cofibration_iff _).2 (by
        rw [hC]
        let Q := Functor.PushoutObjObj.ofIsInitialLeft (tensor inertEdges) (initial.to d.Z)
          endpoints initialIsInitial
        exact cofibrations_pushoutObjObj const_mem_inertEdges
          (cofibrations_initial const_mem_inertEdges d.Z) Q)
    have hsq_K : CommSq (pairMap d.Z d.Z (d.p ≫ s) (𝟙 d.Z))
        (((tensor inertEdges).obj d.Z).map endpoints) d.p (tensorFst d.Z Δ[1] ≫ d.p) := by
      constructor
      let cZ := tensorCoprod d.Z
      apply cZ.hom_ext
      rintro ⟨_ | _⟩
      · change ((tensor inertEdges).obj d.Z).map coprod.inl ≫ _ =
          ((tensor inertEdges).obj d.Z).map coprod.inl ≫ _
        rw [← Category.assoc, hpair₀, Category.assoc, Category.assoc, hsp, Category.comp_id,
          ← Category.assoc, ← Functor.map_comp, h_inl]
        exact MarkedOver.hom_ext (by
          change fst d.Z.obj.left.obj Δ[0] ≫ d.p.hom.left.hom =
            (d.Z.obj.left.obj ◁ stdSimplex.δ (1 : Fin 2)) ≫
              fst d.Z.obj.left.obj Δ[1] ≫ d.p.hom.left.hom
          rw [whiskerLeft_fst_assoc])
      · change ((tensor inertEdges).obj d.Z).map coprod.inr ≫ _ =
          ((tensor inertEdges).obj d.Z).map coprod.inr ≫ _
        rw [← Category.assoc, hpair₁, Category.comp_id, ← Category.assoc, ← Functor.map_comp, h_inr]
        exact MarkedOver.hom_ext (by
          change fst d.Z.obj.left.obj Δ[0] ≫ d.p.hom.left.hom =
            (d.Z.obj.left.obj ◁ stdSimplex.δ (0 : Fin 2)) ≫
              fst d.Z.obj.left.obj Δ[1] ≫ d.p.hom.left.hom
          rw [whiskerLeft_fst_assoc])
    let K : ((tensor inertEdges).obj d.Z).obj Δ[1] ⟶ d.Z := hsq_K.lift
    have hK0 : ((tensor inertEdges).obj d.Z).map (stdSimplex.δ (1 : Fin 2)) ≫ K =
        tensorFst d.Z Δ[0] ≫ d.p ≫ s := by
      rw [← h_inl, Functor.map_comp, Category.assoc, hsq_K.fac_left, hpair₀]
    have hK1 : ((tensor inertEdges).obj d.Z).map (stdSimplex.δ (0 : Fin 2)) ≫ K =
        tensorFst d.Z Δ[0] ≫ 𝟙 d.Z := by
      rw [← h_inr, Functor.map_comp, Category.assoc, hsq_K.fac_left, hpair₁]
    rw [productEquivalence_iff_isIso]
    intro W hW
    have hinv1 : toKanHomotopyCategory.map (precomp (boxMap d.p (𝟙 B)) W) ≫
        toKanHomotopyCategory.map (precomp (boxMap s (𝟙 B)) W) = 𝟙 _ := by
      rw [← Functor.map_comp, ← precomp_comp, boxMap_id_right_comp, hsp, boxMap_id_id, precomp_id,
        CategoryTheory.Functor.map_id]
    have hinv2 : toKanHomotopyCategory.map (precomp (boxMap s (𝟙 B)) W) ≫
        toKanHomotopyCategory.map (precomp (boxMap d.p (𝟙 B)) W) = 𝟙 _ := by
      rw [← Functor.map_comp, ← precomp_comp, boxMap_id_right_comp,
        toKanHomotopyCategory_precomp_boxMap_eq_of_homotopy B K hK0 hK1 hW, boxMap_id_id,
        precomp_id, CategoryTheory.Functor.map_id]
    exact ⟨toKanHomotopyCategory.map (precomp (boxMap s (𝟙 B)) W), hinv1, hinv2⟩
  -- Combine `d.i` and `d.p`.
  rw [← d.fac, ← boxMap_id_right_comp]
  exact productEquivalence_comp _ _ hi_pe hp_pe

/-! ### Remark B.2.5: `boxMap i (𝟙 B)` for arbitrary weak equivalences `i` -/

/-- For every weak equivalence `i : A ⟶ A'` in `POp` and every object `B : POp`,
`boxMap i (𝟙 B) : box A B ⟶ box A' B` is a `ProductEquivalence`. -/
private theorem productEquivalence_boxMap_left [ModelCategory POp.{u}]
    (hC : cofibrations POp.{u} = MarkedOver.cofibrations inertEdges.{u})
    (hW : ∀ ⦃X Y : POp.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
      ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))
    (hF : ∀ Z : POp.{u}, IsFibrant Z ↔ IsMarkedOperad Z)
    {A A' : POp.{u}} (i : A ⟶ A') [WeakEquivalence i] (B : POp.{u}) :
    ProductEquivalence (boxMap i (𝟙 B)) := by
  have := isLocallyPresentable const_mem_inertEdges.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := POp.{u})
  have : HasTerminal POp.{u} := (isTerminalBase const_mem_inertEdges).hasTerminal
  obtain ⟨G, _, hG', hG⟩ := exists_generators_leftMarkedAnodyneOver inertEdges.{u}
  have := small_self.{u} FinitePointed.{u}
  let J : MorphismProperty POp.{u} := G ⊔ ⨆ N, operadicConeFamily N
  have : IsSmall.{u} J := isSmall_sup _ _
  let := HigherToposTheory.hasFunctorialFactorization_smallObject J
  -- Every map in `weakSaturation J` is a weak equivalence in `POp`.
  have hwe_ws : ∀ {X Y : POp.{u}} (u : X ⟶ Y), weakSaturation.{u} J u → WeakEquivalence u := by
    intro X Y u hu
    have hpe := productEquivalence_boxMap_left_of_weakSaturation hG' u hu preoperadUnit
    have hpush := push_equivalence smashAction (boxMap u (𝟙 preoperadUnit)) hpe
    have hpush_we : WeakEquivalence (pushMap smashAction (boxMap u (𝟙 preoperadUnit))) :=
      (hW _).2 fun Z hZ ↦ by
        have h := hpush Z hZ
        rw [← sharpSliceEnrichment_whiskerRight] at h
        exact h
    let := preoperadMonoidalCategory.{u}
    let e : Arrow.mk (pushMap smashAction (boxMap u (𝟙 preoperadUnit))) ≅ Arrow.mk u :=
      Arrow.isoMk (ρ_ X) (ρ_ Y) (by
        change (u ▷ preoperadUnit) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ u
        exact rightUnitor_naturality u)
    exact (weakEquivalence_iff u).2
      (((weakEquivalences POp.{u}).arrow_mk_iso_iff e).1 ((weakEquivalence_iff _).1 hpush_we))
  -- Factor `terminal.from A'` as `A' --(u')--> A'' --(p')--> ⊤`.
  let d' := MorphismProperty.factorizationData (weakSaturation.{u} J) J.rlp (terminal.from A')
  have hA''_loc : IsLocal J d'.Z := by
    rw [IsLocal, terminal.hom_ext (terminal.from d'.Z) d'.p]
    exact d'.hp
  have : IsFibrant d'.Z := (hF d'.Z).2 ((isLocal_operadicGenerators_iff hG).1 hA''_loc)
  have : WeakEquivalence d'.i := hwe_ws d'.i d'.hi
  -- Factor `i ≫ d'.i` as `A --(u)--> A₀ --(q)--> A''`.
  let d := MorphismProperty.factorizationData (weakSaturation.{u} J) J.rlp (i ≫ d'.i)
  have hA₀_loc : IsLocal J d.Z := by
    rw [IsLocal, terminal.hom_ext (terminal.from d.Z) (d.p ≫ d'.p)]
    exact J.rlp.comp_mem _ _ d.hp d'.hp
  have : IsFibrant d.Z := (hF d.Z).2 ((isLocal_operadicGenerators_iff hG).1 hA₀_loc)
  have : WeakEquivalence d.i := hwe_ws d.i d.hi
  have : WeakEquivalence d.p :=
    (weakEquivalence_iff d.p).2 ((weakEquivalences POp.{u}).of_precomp d.i d.p
      ((weakEquivalence_iff d.i).1 ‹WeakEquivalence d.i›)
      (by
        rw [d.fac]
        exact (weakEquivalences POp.{u}).comp_mem i d'.i
          ((weakEquivalence_iff i).1 ‹WeakEquivalence i›)
          ((weakEquivalence_iff d'.i).1 ‹WeakEquivalence d'.i›)))
  -- Compare `boxMap i (𝟙 B)` with `boxMap d.p (𝟙 B)` using 2-out-of-3.
  have hu' : ProductEquivalence (boxMap d'.i (𝟙 B)) :=
    productEquivalence_boxMap_left_of_weakSaturation hG' d'.i d'.hi B
  have hu : ProductEquivalence (boxMap d.i (𝟙 B)) :=
    productEquivalence_boxMap_left_of_weakSaturation hG' d.i d.hi B
  have hq : ProductEquivalence (boxMap d.p (𝟙 B)) :=
    productEquivalence_boxMap_of_fibrant hC hW d.p B
  have heq : boxMap i (𝟙 B) ≫ boxMap d'.i (𝟙 B) = boxMap d.i (𝟙 B) ≫ boxMap d.p (𝟙 B) := by
    rw [boxMap_id_right_comp, boxMap_id_right_comp, d.fac]
  exact productEquivalence_of_postcomp _ _ hu' (heq ▸ productEquivalence_comp _ _ hu hq)

/-! ### The pushout-product axiom and monoidal model category structure -/

/-- The pushout-product axiom for `preoperadMonoidalCategory` on `POp`. -/
theorem pushoutProductModelAxiom_preoperad [ModelCategory POp.{u}]
    (hC : cofibrations POp.{u} = MarkedOver.cofibrations inertEdges.{u})
    (hW : ∀ ⦃X Y : POp.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
      ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))
    (hF : ∀ Z : POp.{u}, IsFibrant Z ↔ IsMarkedOperad Z) :
    letI := preoperadMonoidalCategory.{u}
    PushoutProductModelAxiom (curriedTensor POp.{u}) := by
  let := preoperadMonoidalCategory.{u}
  have := isLocallyPresentable const_mem_inertEdges.{u}
  have := isLocallyPresentable productEdges_const.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := POp.{u})
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := ProdOp.{u})
  have : HasFiniteLimits ProdOp.{u} := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits ProdOp.{u} := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  have : swapFunctor.{u}.IsEquivalence := swapEquiv.{u}.isEquivalence_functor
  have hpush : pushFunctor.{u}.IsLeftAdjoint := pushPullAdjunction.isLeftAdjoint
  -- Helper: pushout-product in `ProdOp` when the left factor is a weak equivalence.
  have hbox_left : ∀ ⦃A A' B B' : POp.{u}⦄ (i : A ⟶ A') (j : B ⟶ B'),
      Cofibration i → Cofibration j → WeakEquivalence i →
      ∀ (Q : boxFunctor.{u}.PushoutObjObj i j), ProductEquivalence Q.ι := by
    intro A A' B B' i j hi hj hiw Q
    have hj_cof : MarkedOver.cofibrations productEdges (boxMap (𝟙 A) j) := by
      have hj' : Mono j.hom.left.hom := by
        have h := (cofibration_iff j).1 hj
        rwa [hC] at h
      change Mono (𝟙 A.obj.left.obj ⊗ₘ j.hom.left.hom)
      rw [id_tensorHom]
      exact ⟨fun {Z} g₁ g₂ hg ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · simpa only [Category.assoc, whiskerLeft_fst] using congrArg (· ≫ fst _ _) hg
        · apply (cancel_mono j.hom.left.hom).1
          simpa only [Category.assoc, whiskerLeft_snd] using congrArg (· ≫ snd _ _) hg⟩
    have hiB : ProductEquivalence (boxMap i (𝟙 B)) :=
      productEquivalence_boxMap_left hC hW hF i B
    have hiB' : ProductEquivalence (boxMap i (𝟙 B')) :=
      productEquivalence_boxMap_left hC hW hF i B'
    have hQinr : ProductEquivalence Q.inr :=
      productEquivalence_of_isPushout Q.isPushout.flip hj_cof hiB
    exact productEquivalence_of_precomp Q.inr Q.ι hQinr (by rw [Q.inr_ι]; exact hiB')
  intro A A' B B' i j P hi hj
  -- Step 1: `P.ι` is a cofibration.
  have hPcof : Cofibration P.ι := by
    rw [cofibration_iff, hC]
    have := underlying_isLeftAdjoint const_mem_inertEdges.{u}
    have : Mono i.hom.left.hom := by
      have h := (cofibration_iff i).1 hi
      rwa [hC] at h
    have : Mono j.hom.left.hom := by
      have h := (cofibration_iff j).1 hj
      rwa [hC] at h
    let R : (curriedTensor SSet.{u}).PushoutObjObj i.hom.left.hom j.hom.left.hom :=
      { pt := (underlying inertEdges).obj P.pt
        inl := (underlying inertEdges).map P.inl
        inr := (underlying inertEdges).map P.inr
        isPushout := P.isPushout.map (underlying inertEdges)
        ι := (underlying inertEdges).map P.ι
        inl_ι := ((underlying inertEdges).map_comp _ _).symm.trans
          (congrArg (underlying inertEdges).map P.inl_ι)
        inr_ι := ((underlying inertEdges).map_comp _ _).symm.trans
          (congrArg (underlying inertEdges).map P.inr_ι) }
    exact SSet.mono_pushoutProduct R
  refine ⟨hPcof, fun hw ↦ ⟨(cofibration_iff _).1 hPcof, ?_⟩⟩
  -- Step 2: Compare `P.ι` with `pushFunctor.map Q.ι` for `Q := PushoutObjObj boxFunctor i j`.
  let Q := Functor.PushoutObjObj.ofHasPushout boxFunctor.{u} i j
  have hQpe : ProductEquivalence Q.ι := by
    rcases hw with hiw | hjw
    · exact hbox_left i j hi hj hiw Q
    · -- Symmetric case via `swapFunctor`.
      let Q' := Functor.PushoutObjObj.ofHasPushout boxFunctor.{u} j i
      have hQ'pe : ProductEquivalence Q'.ι := hbox_left j i hj hi hjw Q'
      let sIso (U V : POp.{u}) : swapFunctor.obj ((boxFunctor.obj U).obj V) ≅
          (boxFunctor.obj V).obj U := swapBoxIso U V
      have hnatL {U V : POp.{u}} (w : U ⟶ V) (T : POp.{u}) :
          swapFunctor.map ((boxFunctor.map w).app T) ≫ (sIso V T).hom =
            (sIso U T).hom ≫ (boxFunctor.obj T).map w :=
        swapBoxIso_naturality w (𝟙 T)
      have hnatR (U : POp.{u}) {T T' : POp.{u}} (w : T ⟶ T') :
          swapFunctor.map ((boxFunctor.obj U).map w) ≫ (sIso U T').hom =
            (sIso U T).hom ≫ (boxFunctor.map w).app U :=
        swapBoxIso_naturality (𝟙 U) w
      have hsw := Q.isPushout.map swapFunctor
      have hpo : IsPushout ((boxFunctor.map j).app A) ((boxFunctor.obj B).map i)
          ((sIso A B').inv ≫ swapFunctor.map Q.inr)
          ((sIso A' B).inv ≫ swapFunctor.map Q.inl) := by
        refine IsPushout.of_iso hsw.flip (sIso A B) (sIso A B')
          (sIso A' B) (Iso.refl _) ?_ ?_ ?_ ?_
        · exact (hnatR A j).symm
        · exact (hnatL i B).symm
        · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
        · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
      let ept : swapFunctor.obj Q.pt ≅ Q'.pt := hpo.isoIsPushout _ _ Q'.isPushout
      have he : Arrow.mk (swapFunctor.map Q.ι) ≅ Arrow.mk Q'.ι :=
        Arrow.isoMk ept (sIso A' B') (by
          change ept.hom ≫ Q'.ι = swapFunctor.map Q.ι ≫ (sIso A' B').hom
          apply hpo.hom_ext
          · rw [← Category.assoc, hpo.inl_isoIsPushout_hom, Q'.inl_ι, Category.assoc,
              ← swapFunctor.map_comp_assoc, Q.inr_ι, hnatL i B', Iso.inv_hom_id_assoc]
          · rw [← Category.assoc, hpo.inr_isoIsPushout_hom, Q'.inr_ι, Category.assoc,
              ← swapFunctor.map_comp_assoc, Q.inl_ι, hnatR A' j, Iso.inv_hom_id_assoc])
      exact productEquivalence_of_swap Q.ι ((productEquivalence_arrow_mk_iso_iff he).2 hQ'pe)
  -- Push forward `Q.ι` along `pushFunctor` and identify with `P.ι`.
  have hpush_we : WeakEquivalence (pushFunctor.map Q.ι) :=
    (hW _).2 fun Z hZ ↦ by
      have h := push_equivalence smashAction Q.ι hQpe Z hZ
      rw [← sharpSliceEnrichment_whiskerRight] at h
      exact h
  have hP_iso : Arrow.mk (pushFunctor.map Q.ι) ≅ Arrow.mk P.ι := by
    let inl' : A' ⊗ B ⟶ pushFunctor.obj Q.pt := pushFunctor.map Q.inl
    let inr' : A ⊗ B' ⟶ pushFunctor.obj Q.pt := pushFunctor.map Q.inr
    let ι' : pushFunctor.obj Q.pt ⟶ A' ⊗ B' := pushFunctor.map Q.ι
    have hpo_eq : IsPushout (i ▷ B) (A ◁ j) inl' inr' := Q.isPushout.map pushFunctor.{u}
    have hinl : inl' ≫ ι' = A' ◁ j := by
      change pushFunctor.map Q.inl ≫ pushFunctor.map Q.ι = _
      rw [← pushFunctor.map_comp, Q.inl_ι]
      rfl
    have hinr : inr' ≫ ι' = i ▷ B' := by
      change pushFunctor.map Q.inr ≫ pushFunctor.map Q.ι = _
      rw [← pushFunctor.map_comp, Q.inr_ι]
      rfl
    let ept : pushFunctor.obj Q.pt ≅ P.pt := hpo_eq.isoIsPushout _ _ P.isPushout
    exact Arrow.isoMk ept (Iso.refl _) (by
      change ept.hom ≫ P.ι = ι' ≫ 𝟙 (A' ⊗ B')
      rw [Category.comp_id]
      apply hpo_eq.hom_ext
      · rw [← Category.assoc, hpo_eq.inl_isoIsPushout_hom, P.inl_ι, hinl]
        rfl
      · rw [← Category.assoc, hpo_eq.inr_isoIsPushout_hom, P.inr_ι, hinr]
        rfl)
  exact ((weakEquivalences POp.{u}).arrow_mk_iso_iff hP_iso).1 ((weakEquivalence_iff _).1 hpush_we)

/-- The ∞-operadic model structure on `POp` together with `preoperadMonoidalCategory` forms a
monoidal model category (Higher Algebra, Proposition 2.2.5.7). -/
theorem isMonoidalModelCategory_preoperad [ModelCategory POp.{u}]
    (hC : cofibrations POp.{u} = MarkedOver.cofibrations inertEdges.{u})
    (hW : ∀ ⦃X Y : POp.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
      ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))
    (hF : ∀ Z : POp.{u}, IsFibrant Z ↔ IsMarkedOperad Z) :
    letI := preoperadMonoidalCategory.{u}
    IsMonoidalModelCategory POp.{u} := by
  let := preoperadMonoidalCategory.{u}
  rw [HigherToposTheory.isMonoidalModelCategory_iff,
    HigherToposTheory.monoidalClosed_iff_tensorLeft_isLeftAdjoint,
    HigherToposTheory.monoidalClosed_mop_iff_tensorRight_isLeftAdjoint]
  refine ⟨pushoutProductModelAxiom_preoperad hC hW hF, ?_,
    fun A ↦ (preoperad_tensor_isLeftAdjoint A).1,
    fun A ↦ (preoperad_tensor_isLeftAdjoint A).2⟩
  exact (isCofibrant_iff _).2 ((cofibration_iff _).2 (by
    rw [hC]; exact cofibrations_initial const_mem_inertEdges _))

/-- Higher Algebra, Proposition 2.2.5.7 (p. 221): for any bifunctor satisfying the lexicographic
smash formula and any model structure on `POp` with monomorphisms as cofibrations and
operadic mapping-space equivalences as weak equivalences, the marked product over smash makes
`POp` a monoidal model category whose forgetful functor to `MarkedSSet` is strictly monoidal. -/
theorem exists_preoperad_monoidalModelCategory
    (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity))
    (action : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
      (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)),
      let pair {m n : ℕ} (x : ULift.{u} (Fin m)) (y : ULift.{u} (Fin n)) :
          ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (x.down, y.down)⟩
      let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
      k.toFun (some (pair i j)) =
        ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map (pair a)))
    (M : ModelCategory POp.{u})
    (hC : letI := M; ∀ ⦃A B : POp.{u}⦄ (f : A ⟶ B), Cofibration f ↔ Mono f.hom.left.hom)
    (hW : letI := M; ∀ ⦃A B : POp.{u}⦄ (f : A ⟶ B), WeakEquivalence f ↔
      ∀ Z : POp.{u}, IsMarkedOperad Z →
        simplicialGeometricWeakEquivalences (sharpMapOverPrecomp f.hom Z.obj)) :
    letI := M
    ∃ T : MonoidalCategory POp.{u}, letI := T
      IsMonoidalModelCategory POp.{u} ∧ ∃ c : (forgetBase inertEdges.{u}).CoreMonoidal,
        c.εIso.hom.hom ≫ (𝟙_ POp.{u}).obj.hom.hom =
          SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) ∧
        (∀ A B : POp.{u}, (c.μIso A B).hom.hom ≫ (A ⊗ B).obj.hom.hom =
          (A.obj.hom.hom ⊗ₘ B.obj.hom.hom) ≫ nerveProdComparison _ _ ≫ nerveMap F) ∧
        ∀ ⦃A A' B B' : POp.{u}⦄ (i : A ⟶ A') (j : B ⟶ B'),
          (i.hom.left ⊗ₘ j.hom.left) ≫ (c.μIso A' B').hom =
            (c.μIso A B).hom ≫ (i ⊗ₘ j).hom.left := by
  obtain rfl : F = FinitePointed.smashFunctor.{u} := FinitePointed.smashFunctor_eq F h action
  obtain ⟨M₀, hC₀, hW₀, -, -, -, hF₀, -⟩ := exists_modelCategory.{u}
  have hM_eq : M = M₀ := by
    apply modelCategory_eq_of_cofibrations_weakEquivalences
    · rw [hC₀]
      ext A B f
      exact (let := M; (cofibration_iff f).symm.trans (hC f))
    · ext A B f
      have h1 : @weakEquivalences _ _ M.categoryWithWeakEquivalences _ _ f ↔
          ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z) := by
        let := M
        refine (weakEquivalence_iff f).symm.trans ((hW f).trans (forall₂_congr fun Z _ ↦ ?_))
        have hEq : precomp f Z = sharpMapOverPrecomp f.hom Z.obj :=
          sharpSliceEnrichment_whiskerRight f.hom Z.obj
        rw [hEq]
      exact h1.trans (let := M₀; (hW₀ f).symm.trans (weakEquivalence_iff f))
  subst hM_eq
  let := M
  let := preoperadMonoidalCategory.{u}
  refine ⟨preoperadMonoidalCategory.{u}, isMonoidalModelCategory_preoperad hC₀ hW₀ hF₀,
    forgetBaseCoreMonoidal.{u}, ?_, ?_, ?_⟩
  · exact Category.id_comp _
  · intro A B
    exact Category.id_comp _
  · intro A A' B B' i j
    change (i.hom.left ⊗ₘ j.hom.left) ≫ 𝟙 _ = 𝟙 _ ≫ (i.hom.left ⊗ₘ j.hom.left)
    rw [Category.comp_id, Category.id_comp]

end

end HigherAlgebra.Operad
