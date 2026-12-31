module

public import HigherAlgebra.MarkedSimplicialSet.EnrichedRightAdjoint
public import HigherAlgebra.MarkedSimplicialSet.LiftAdjunction
public import HigherAlgebra.Operad.PreoperadSmash
public import HigherAlgebra.Operad.SmashBaseChange
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherAlgebra.MarkedSimplicialSet.FlatObject
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.Operad.SmashConeMarkings
import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import all HigherAlgebra.Fibrations.RelativeInitialVertices
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter6.SphereFamilyEvaluation

/-!
# Preservation of weak equivalences by the marked smash product

Let `F : Fin∗ × Fin∗ ⥤ Fin∗` be a bifunctor satisfying the lexicographic smash action
(`SmashPattern.Action F h`). For any ∞-preoperad `C`, the functors `X ↦ X ⊗ C` and
`X ↦ C ⊗ X` on `MarkedOver inertEdges` admit simplicially enriched right adjoints whose
values on every marked ∞-operad are again marked ∞-operads.

Consequently, tensoring on either side with any ∞-preoperad preserves weak equivalences
and cofibrations of ∞-preoperads, and yields a Quillen adjunction for any model structure
on `MarkedOver inertEdges` with the cofibrations and weak equivalences of HA 2.1.4.6.
-/

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory HigherAlgebra.SimplicialSet.JoinPrism
open HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsQuillenAdjunction JoinLiftingProblem MarkedSSet
  MarkedSSetOver enrichedUnderlying nerveProdComparison simplicialGeometricWeakEquivalences
  simplicialJoin simplicialJoinAssocIso simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
  simplicialJoinInl_naturality simplicialJoinInr_naturality simplicialLeftCone
  simplicialLeftConeDiagram simplicialLeftConePoint trivialKanFibrations)
open HigherToposTheory.MarkedSSet (cofibrationGenerators flat flatToSharp sharp)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (boundaryLastVertex simplicialJoinStdIso
  simplicialJoinUnderRight simplicialJoinUnderRightAdjunction simplicialJoin_map_mono)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Operad

open SmashPattern (Action POp ProdOp ProductCone TestObject baseMap box boxMap productEdges
  productEdges_const productEdges_map pull pull_test push pushMap shape specifiedCone_inertCone)

noncomputable section

/-! ### Symmetry of `ProdOp` and `TestObject` -/

private abbrev swapBase :
    FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} :=
  (β_ FinitePointed.nerve.{u} FinitePointed.nerve.{u}).hom

private theorem mem_productEdges_swap {e : (Δ[1] : SSet.{u}) ⟶
    FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}} (he : e ∈ productEdges.{u}) :
    e ≫ swapBase ∈ productEdges.{u} := by
  refine ⟨?_, ?_⟩
  · erw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst]
    exact he.2
  · erw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd]
    exact he.1

/-- Swap the two factors of the base `N(Fin∗) × N(Fin∗)`. -/
private def swapProdOp (W : ProdOp.{u}) : ProdOp.{u} :=
  ⟨MarkedSSetOver.mk W.obj.left (W.obj.hom.hom ≫ swapBase),
    fun e he ↦ by
      change e ≫ W.obj.hom.hom ≫ swapBase ∈ productEdges
      rw [← Category.assoc]
      exact mem_productEdges_swap (W.property e he)⟩

private theorem productCone_swap {J : Type u}
    {d : shape J ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}}
    (hd : ProductCone d) : ProductCone (d ≫ swapBase) := by
  obtain ⟨c, s, hc, rfl | rfl⟩ := hd
  · exact ⟨c, s, hc, Or.inr (CartesianMonoidalCategory.lift_braiding_hom _ _)⟩
  · exact ⟨c, s, hc, Or.inl (CartesianMonoidalCategory.lift_braiding_hom _ _)⟩

private theorem testObject_swap {W : ProdOp.{u}} (hW : TestObject W) :
    TestObject (swapProdOp W) := by
  have hswap : swapBase.{u} ≫ swapBase = 𝟙 _ :=
    (β_ FinitePointed.nerve.{u} FinitePointed.nerve.{u}).hom_inv_id
  have hinner : InnerFibration W.obj.hom.hom :=
    ((leftMarkedAnodyneOver_rlp_base_iff productEdges_const _).1 hW.1).1
  refine ⟨?_, fun {J} d hd ↦ ?_⟩
  · rw [leftMarkedAnodyneOver_rlp_iff]
    let e : (base productEdges_const.{u}).obj.left ≅ (base productEdges_const.{u}).obj.left :=
      { hom := ⟨swapBase, fun he ↦ mem_productEdges_swap he⟩
        inv := ⟨swapBase, fun he ↦ mem_productEdges_swap he⟩
        hom_inv_id := MarkedSSet.hom_ext hswap
        inv_hom_id := MarkedSSet.hom_ext hswap }
    have hcomp : ((isTerminalBase productEdges_const).from (swapProdOp W)).hom.left =
        ((isTerminalBase productEdges_const).from W).hom.left ≫ e.hom :=
      MarkedSSet.hom_ext (by
        change W.obj.hom.hom ≫ swapBase = W.obj.hom.hom ≫ swapBase
        rfl)
    rw [hcomp]
    exact (leftMarkedAnodyne.rlp.arrow_mk_iso_iff
      (Arrow.isoMk (f := Arrow.mk ((isTerminalBase productEdges_const).from W).hom.left)
        (g := Arrow.mk (((isTerminalBase productEdges_const).from W).hom.left ≫ e.hom))
        (Iso.refl _) e (Category.id_comp _))).1
      ((leftMarkedAnodyneOver_rlp_iff _).1 hW.1)
  · have hd' : ProductCone (d ≫ swapBase) := productCone_swap hd
    obtain ⟨hlim, hlift⟩ := hW.2 (d ≫ swapBase) hd'
    unfold HasMarkedLimits LiftsMarkedCones at *
    rw [hom_base] at hlim hlift ⊢
    constructor
    · intro c hc
      let c₀ : shape J ⟶ W.obj.left.obj := c
      have hc' : c₀ ≫ W.obj.hom.hom = d ≫ swapBase := by
        have h1 := congrArg (· ≫ swapBase) hc.1
        change (c₀ ≫ W.obj.hom.hom ≫ swapBase) ≫ swapBase = d ≫ swapBase at h1
        rw [Category.assoc, Category.assoc, hswap, Category.comp_id] at h1
        exact h1
      have hrel : IsRelativeLimitDiagram W.obj.hom.hom c₀ := hlim c₀ ⟨hc', hc.2⟩
      have hpb : IsPullback (𝟙 W.obj.left.obj) (W.obj.hom.hom ≫ swapBase) W.obj.hom.hom swapBase :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, hswap, Category.comp_id]⟩
      exact isRelativeLimitDiagram_of_isPullback hpb (by
        change IsRelativeLimitDiagram W.obj.hom.hom (c₀ ≫ 𝟙 W.obj.left.obj)
        rw [Category.comp_id]
        exact hrel)
    · intro z c' hc' hz
      have hcd : c' = d := (Category.comp_id _).symm.trans hc'.1
      subst c'
      let z₀ : nerve (Discrete J) ⟶ W.obj.left.obj := z
      let wHom : W.obj.left.obj ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} := W.obj.hom.hom
      have hm' : IsMarkedCone (d ≫ swapBase) (base productEdges_const) (d ≫ swapBase) :=
        ⟨Category.comp_id _, fun i ↦ by
          change (discreteConeLeg i ≫ d ≫ swapBase) ∈ productEdges
          rw [← Category.assoc]
          exact mem_productEdges_swap (hc'.2 i)⟩
      obtain ⟨c, hc, hcz, hcb⟩ := hlift z₀ (d ≫ swapBase) hm' (by
        have h1 : (z₀ ≫ wHom ≫ swapBase) ≫ swapBase =
            (simplicialLeftConeDiagram.app _ ≫ d) ≫ swapBase := congrArg (· ≫ swapBase) hz
        rw [Category.assoc, Category.assoc, hswap, Category.comp_id, Category.assoc] at h1
        exact h1)
      have hc1 : c ≫ wHom = d ≫ swapBase := hc.1
      refine ⟨c, ⟨?_, hc.2⟩, hcz, ?_⟩
      · change c ≫ wHom ≫ swapBase = d
        rw [← Category.assoc, hc1, Category.assoc, hswap, Category.comp_id]
      · change c ≫ wHom ≫ swapBase = d
        rw [← Category.assoc, hc1, Category.assoc, hswap, Category.comp_id]

/-- Maps `box C A ⟶ W` correspond to maps `box A C ⟶ swapProdOp W`. -/
private def boxSwapEquiv (A C : POp.{u}) (W : ProdOp.{u}) :
    (box C A ⟶ W) ≃ (box A C ⟶ swapProdOp W) where
  toFun f := ObjectProperty.homMk (Over.homMk ((β_ A.obj.left C.obj.left).hom ≫ f.hom.left)
    (MarkedSSet.hom_ext (by
      let f₀ : C.obj.left.obj ⊗ A.obj.left.obj ⟶ W.obj.left.obj := f.hom.left.hom
      have hf : f₀ ≫ W.obj.hom.hom = C.obj.hom.hom ⊗ₘ A.obj.hom.hom := hom_comp f
      change ((β_ A.obj.left.obj C.obj.left.obj).hom ≫ f₀) ≫
          W.obj.hom.hom ≫ swapBase = A.obj.hom.hom ⊗ₘ C.obj.hom.hom
      rw [Category.assoc, ← Category.assoc f₀, hf]
      change (β_ _ _).hom ≫ (C.obj.hom.hom ⊗ₘ A.obj.hom.hom) ≫ (β_ _ _).hom = _
      rw [BraidedCategory.braiding_naturality, ← Category.assoc,
        SymmetricCategory.symmetry, Category.id_comp])))
  invFun g := ObjectProperty.homMk (Over.homMk ((β_ C.obj.left A.obj.left).hom ≫ g.hom.left)
    (MarkedSSet.hom_ext (by
      let g₀ : A.obj.left.obj ⊗ C.obj.left.obj ⟶ W.obj.left.obj := g.hom.left.hom
      have hg : g₀ ≫ W.obj.hom.hom ≫ swapBase = A.obj.hom.hom ⊗ₘ C.obj.hom.hom := hom_comp g
      have hswap : swapBase.{u} ≫ swapBase = 𝟙 _ :=
        (β_ FinitePointed.nerve.{u} FinitePointed.nerve.{u}).hom_inv_id
      have hg' : g₀ ≫ W.obj.hom.hom = (A.obj.hom.hom ⊗ₘ C.obj.hom.hom) ≫ swapBase := by
        have h1 := congrArg (· ≫ swapBase) hg
        rw [Category.assoc, Category.assoc, hswap, Category.comp_id] at h1
        exact h1
      change ((β_ C.obj.left.obj A.obj.left.obj).hom ≫ g₀) ≫ W.obj.hom.hom =
        C.obj.hom.hom ⊗ₘ A.obj.hom.hom
      rw [Category.assoc, hg']
      change (β_ _ _).hom ≫ (A.obj.hom.hom ⊗ₘ C.obj.hom.hom) ≫ (β_ _ _).hom = _
      rw [BraidedCategory.braiding_naturality, ← Category.assoc,
        SymmetricCategory.symmetry, Category.id_comp])))
  left_inv f := MarkedOver.hom_ext (by
    change ((β_ C.obj.left.obj A.obj.left.obj).hom ≫
      (β_ A.obj.left.obj C.obj.left.obj).hom) ≫ f.hom.left.hom = f.hom.left.hom
    rw [SymmetricCategory.symmetry]
    exact Category.id_comp _)
  right_inv g := MarkedOver.hom_ext (by
    change ((β_ A.obj.left.obj C.obj.left.obj).hom ≫
      (β_ C.obj.left.obj A.obj.left.obj).hom) ≫ g.hom.left.hom = g.hom.left.hom
    rw [SymmetricCategory.symmetry]
    exact Category.id_comp _)

private theorem boxSwapEquiv_natural {A B C : POp.{u}} (i : A ⟶ B) (W : ProdOp.{u})
    (f : box C B ⟶ W) :
    boxMap i (𝟙 C) ≫ boxSwapEquiv B C W f = boxSwapEquiv A C W (boxMap (𝟙 C) i ≫ f) := by
  apply MarkedOver.hom_ext
  let f₀ : C.obj.left.obj ⊗ B.obj.left.obj ⟶ W.obj.left.obj := f.hom.left.hom
  change (i.hom.left.hom ⊗ₘ 𝟙 C.obj.left.obj) ≫
      (β_ B.obj.left.obj C.obj.left.obj).hom ≫ f₀ =
    (β_ A.obj.left.obj C.obj.left.obj).hom ≫
      (𝟙 C.obj.left.obj ⊗ₘ i.hom.left.hom) ≫ f₀
  rw [← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality]

/-! ### Reducing extension along `boxMap i (𝟙 C)` to cofibration generators -/

/-- Fixing the left factor of `box` as a functor `POp ⥤ ProdOp`. -/
private def boxLeftFunctor (A : POp.{u}) : POp.{u} ⥤ ProdOp.{u} where
  obj X := box A X
  map f := boxMap (𝟙 A) f
  map_id X := MarkedOver.hom_ext (id_tensorHom_id A.obj.left.obj X.obj.left.obj)
  map_comp f g := MarkedOver.hom_ext (by
    change 𝟙 A.obj.left.obj ⊗ₘ (f.hom.left.hom ≫ g.hom.left.hom) =
      (𝟙 A.obj.left.obj ⊗ₘ f.hom.left.hom) ≫ (𝟙 A.obj.left.obj ⊗ₘ g.hom.left.hom)
    rw [tensorHom_comp_tensorHom, Category.id_comp])

private theorem isLeftAdjoint_boxLeftFunctor (A : POp.{u}) :
    (boxLeftFunctor A).IsLeftAdjoint :=
  MarkedOver.isLeftAdjoint_of_forgetBase_iso const_mem_inertEdges productEdges_const
    (boxLeftFunctor A) (tensorLeft A.obj.left)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

section BoxMate

variable {A B : POp.{u}} (i : A ⟶ B) (W : ProdOp.{u})
  {RA RB : ProdOp.{u} ⥤ POp.{u}}
  (adjA : boxLeftFunctor A ⊣ RA) (adjB : boxLeftFunctor B ⊣ RB)

/-- The mate of `boxMap i (𝟙 _)` at `W` under the right adjoints of `boxLeftFunctor`. -/
private def boxMate : RB.obj W ⟶ RA.obj W :=
  adjA.homEquiv (RB.obj W) W (boxMap i (𝟙 (RB.obj W)) ≫ adjB.counit.app W)

private theorem boxMate_symm_comp {Z : POp.{u}} (u : Z ⟶ RB.obj W) :
    (adjA.homEquiv Z W).symm (u ≫ boxMate i W adjA adjB) =
      boxMap i (𝟙 Z) ≫ (adjB.homEquiv Z W).symm u := by
  rw [adjA.homEquiv_naturality_left_symm]
  dsimp only [boxMate]
  erw [Equiv.symm_apply_apply]
  have hnat : (boxLeftFunctor A).map u ≫ boxMap i (𝟙 (RB.obj W)) =
      boxMap i (𝟙 Z) ≫ (boxLeftFunctor B).map u := by
    apply MarkedOver.hom_ext
    change (𝟙 A.obj.left.obj ⊗ₘ u.hom.left.hom) ≫ (i.hom.left.hom ⊗ₘ 𝟙 _) =
      (i.hom.left.hom ⊗ₘ 𝟙 Z.obj.left.obj) ≫ (𝟙 B.obj.left.obj ⊗ₘ u.hom.left.hom)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.comp_id]
  erw [← Category.assoc, hnat, Category.assoc]

private theorem hasLiftingProperty_boxMate_of {X Y : POp.{u}} (j : X ⟶ Y)
    (H : ∀ (f : box B X ⟶ W) (g : box A Y ⟶ W),
      boxMap i (𝟙 X) ≫ f = boxMap (𝟙 A) j ≫ g →
        ∃ l : box B Y ⟶ W, boxMap (𝟙 B) j ≫ l = f ∧ boxMap i (𝟙 Y) ≫ l = g) :
    HasLiftingProperty j (boxMate i W adjA adjB) := by
  refine ⟨fun {u v} sq ↦ ?_⟩
  let f : box B X ⟶ W := (adjB.homEquiv X W).symm u
  let g : box A Y ⟶ W := (adjA.homEquiv Y W).symm v
  have hfg : boxMap i (𝟙 X) ≫ f = boxMap (𝟙 A) j ≫ g := by
    have hw := congrArg (adjA.homEquiv X W).symm sq.w
    rw [boxMate_symm_comp, adjA.homEquiv_naturality_left_symm] at hw
    exact hw
  obtain ⟨l, hl₁, hl₂⟩ := H f g hfg
  refine ⟨⟨⟨adjB.homEquiv Y W l, ?_, ?_⟩⟩⟩
  · apply (adjB.homEquiv X W).symm.injective
    rw [adjB.homEquiv_naturality_left_symm]
    erw [Equiv.symm_apply_apply]
    exact hl₁
  · apply (adjA.homEquiv Y W).symm.injective
    rw [boxMate_symm_comp]
    erw [Equiv.symm_apply_apply]
    exact hl₂

end BoxMate

/-- Unpack a generating cofibration in `POp` into its two canonical forms. -/
private theorem cases_cofibrationGenerators {X Y : POp.{u}} (j : X ⟶ Y)
    (hj : MorphismProperty.inverseImage cofibrationGenerators (forgetBase inertEdges) j) :
    (∃ (m : ℕ) (hX : X.obj.left = flat.obj (∂Δ[m] : SSet.{u}))
      (hY : Y.obj.left = flat.obj (Δ[m] : SSet.{u})),
      j.hom.left = eqToHom hX ≫ flat.map (boundary m).ι ≫ eqToHom hY.symm) ∨
    (∃ (hX : X.obj.left = flat.obj (Δ[1] : SSet.{u}))
      (hY : Y.obj.left = sharp.obj (Δ[1] : SSet.{u})),
      j.hom.left = eqToHom hX ≫ flatToSharp.app Δ[1] ≫ eqToHom hY.symm) := by
  have key : ∀ {A B : MarkedSSet.{u}} (k : A ⟶ B), cofibrationGenerators k →
      (∃ (m : ℕ) (hA : A = flat.obj (∂Δ[m] : SSet.{u}))
        (hB : B = flat.obj (Δ[m] : SSet.{u})),
        k = eqToHom hA ≫ flat.map (boundary m).ι ≫ eqToHom hB.symm) ∨
      (∃ (hA : A = flat.obj (Δ[1] : SSet.{u}))
        (hB : B = sharp.obj (Δ[1] : SSet.{u})),
        k = eqToHom hA ≫ flatToSharp.app Δ[1] ≫ eqToHom hB.symm) := by
    intro A B k hk
    rcases hk with hk | hk
    · cases hk with
      | mk m => exact Or.inl ⟨m, rfl, rfl, by simp⟩
    · cases hk with
      | mk => exact Or.inr ⟨rfl, rfl, by simp⟩
  exact key j.hom.left hj

/-- If the pushout-product lifting problem for `i` and every generating cofibration of `POp`
admits a solution against `W`, then `boxMap i (𝟙 C)` extends into `W` for every `C : POp`. -/
private theorem exists_extension_boxMap_of_generators {A B : POp.{u}} (i : A ⟶ B) (W : ProdOp.{u})
    (H : ∀ {X Y : POp.{u}} (j : X ⟶ Y),
      MorphismProperty.inverseImage cofibrationGenerators (forgetBase inertEdges) j →
        ∀ (f : box B X ⟶ W) (g : box A Y ⟶ W),
          boxMap i (𝟙 X) ≫ f = boxMap (𝟙 A) j ≫ g →
            ∃ l : box B Y ⟶ W, boxMap (𝟙 B) j ≫ l = f ∧ boxMap i (𝟙 Y) ≫ l = g)
    (C : POp.{u}) (g : box A C ⟶ W) :
    ∃ l : box B C ⟶ W, boxMap i (𝟙 C) ≫ l = g := by
  have := isLocallyPresentable const_mem_inertEdges.{u}
  have : HasFiniteColimits POp.{u} := hasFiniteColimits_of_hasColimitsOfSize.{u, u} POp.{u}
  let := isLeftAdjoint_boxLeftFunctor A
  let := isLeftAdjoint_boxLeftFunctor B
  let adjA := Adjunction.ofIsLeftAdjoint (boxLeftFunctor A)
  let adjB := Adjunction.ofIsLeftAdjoint (boxLeftFunctor B)
  have hgen : (MorphismProperty.inverseImage cofibrationGenerators (forgetBase inertEdges)).rlp
      (boxMate i W adjA adjB) :=
    fun _ _ j hj ↦ hasLiftingProperty_boxMate_of i W adjA adjB j (H j hj)
  have hcof : (MarkedOver.cofibrations inertEdges).rlp (boxMate i W adjA adjB) := by
    have hleft : MarkedSSet.cofibrations.rlp (boxMate i W adjA adjB).hom.left := by
      rw [← HigherToposTheory.MarkedSSet.weakSaturation_cofibrationGenerators,
        HigherToposTheory.rlp_weakSaturation]
      exact (rlp_inverseImage_forgetBase_iff cofibrationGenerators (boxMate i W adjA adjB)).1 hgen
    intro U V k hk
    exact (rlp_inverseImage_forgetBase_iff MarkedSSet.cofibrations (boxMate i W adjA adjB)).2
      hleft k ((HigherToposTheory.MarkedSSet.cofibrations_iff _).2 hk)
  have := hcof (initial.to C) (cofibrations_initial const_mem_inertEdges C)
  have hsq : CommSq (initial.to _) (initial.to C) (boxMate i W adjA adjB)
      (adjA.homEquiv C W g) :=
    ⟨initial.hom_ext _ _⟩
  refine ⟨(adjB.homEquiv C W).symm hsq.lift, ?_⟩
  have hfac := congrArg (adjA.homEquiv C W).symm hsq.fac_right
  rw [boxMate_symm_comp] at hfac
  erw [Equiv.symm_apply_apply] at hfac
  exact hfac

/-! ### Extending marked cones and joined boundaries against `TestObject W` -/

private abbrev coneObj (N : FinitePointed.{u}) : POp.{u} :=
  ⟨MarkedSSetOver.mk
    (MarkedSSet.ofEdges (shape (ULift.{u} (Fin N.arity))) (Set.range discreteConeLeg))
    (inertCone N), by
    rintro _ (⟨i, rfl⟩ | ⟨x, rfl⟩)
    · exact leg_inertCone_mem N i
    · rw [SSet.const_comp]; exact const_mem_inertEdges _⟩

private abbrev discreteObj (N : FinitePointed.{u}) : POp.{u} :=
  MarkedOver.flat const_mem_inertEdges (simplicialLeftConeDiagram.app _ ≫ inertCone N)

private def coneIncl (N : FinitePointed.{u}) : discreteObj N ⟶ coneObj N :=
  ObjectProperty.homMk (Over.homMk
    { hom := simplicialLeftConeDiagram.app _
      map_mem := by
        rintro _ ⟨x, rfl⟩
        exact Or.inr ⟨_, (SSet.const_comp _ _).symm⟩ }
    (MarkedSSet.hom_ext rfl))

private def isInitial_tensor_right (X : SSet.{u}) {Y : SSet.{u}} (hY : IsInitial Y) :
    IsInitial (X ⊗ Y) :=
  IsInitial.ofUniqueHom
    (fun Z ↦ ((ihom.adjunction X).homEquiv Y Z).symm (hY.to _))
    (fun Z _ ↦ ((ihom.adjunction X).homEquiv Y Z).injective (hY.hom_ext _ _))

private theorem exists_extension_boxMap_coneIncl_flat_zero {W : ProdOp.{u}} (hW : TestObject W)
    (N : FinitePointed.{u}) {X Y : POp.{u}} (j : X ⟶ Y)
    (hX : X.obj.left = flat.obj (∂Δ[0] : SSet.{u}))
    (hY : Y.obj.left = flat.obj (Δ[0] : SSet.{u}))
    (hjEq : j.hom.left = eqToHom hX ≫ flat.map (boundary 0).ι ≫ eqToHom hY.symm)
    (f : box (coneObj N) X ⟶ W) (g : box (discreteObj N) Y ⟶ W) :
    ∃ l : box (coneObj N) Y ⟶ W,
      boxMap (𝟙 (coneObj N)) j ≫ l = f ∧ boxMap (coneIncl N) (𝟙 Y) ≫ l = g := by
  let wHom : W.obj.left.obj ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} := W.obj.hom.hom
  obtain ⟨⟨Xl, ⟨⟨⟩⟩, xh⟩, hXp⟩ := X
  obtain ⟨⟨Yl, ⟨⟨⟩⟩, yh⟩, hYp⟩ := Y
  have hX' : Xl = flat.obj (∂Δ[0] : SSet.{u}) := hX
  have hY' : Yl = flat.obj (Δ[0] : SSet.{u}) := hY
  clear hX hY hjEq
  rcases hX' with rfl
  rcases hY' with rfl
  let D := nerve (Discrete (ULift.{u} (Fin N.arity)))
  let cone : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ FinitePointed.nerve.{u} := inertCone N
  let yHom : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := yh.hom
  let g₀ : D ⊗ (Δ[0] : SSet.{u}) ⟶ W.obj.left.obj := g.hom.left.hom
  have hg₀ : g₀ ≫ wHom = (simplicialJoinInr (Δ[0] : SSet.{u}) D ≫ cone) ⊗ₘ yHom := hom_comp g
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let s : FinitePointed.nerve.{u} _⦋0⦌ := SSet.yonedaEquiv yHom
  have hYs : yHom = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const s).symm
  let d : simplicialJoin (Δ[0] : SSet.{u}) D ⟶
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} :=
    lift cone (SSet.const s)
  have hd : ProductCone d := ⟨inertCone N, s, specifiedCone_inertCone N, Or.inl rfl⟩
  have hbase : cone ⊗ₘ yHom = fst _ _ ≫ d := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [d]
    · simp only [d, Category.assoc, lift_snd, tensorHom_snd, hYs, SSet.comp_const]
  let z : D ⟶ W.obj.left.obj := lift (𝟙 D) (SSet.const v₀) ≫ g₀
  have hz : z ≫ wHom = simplicialJoinInr (Δ[0] : SSet.{u}) D ≫ d := by
    dsimp only [z]
    rw [Category.assoc, hg₀]
    apply CartesianMonoidalCategory.hom_ext
    · simp [d]
    · simp [d, hYs, SSet.comp_const]
  have hlift := (hW.2 d hd).2
  unfold LiftsMarkedCones at hlift
  rw [hom_base] at hlift
  obtain ⟨c, hc, hcz, hcb⟩ := hlift z d ⟨Category.comp_id _, fun i ↦ by
    let leg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := discreteConeLeg i
    change leg ≫ d ∈ productEdges
    refine ⟨?_, ?_⟩
    · simp only [d, Category.assoc, lift_fst]; exact leg_inertCone_mem N i
    · simp only [d, Category.assoc, lift_snd, SSet.comp_const]; exact const_mem_inertEdges s⟩
    hz
  let c' : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ W.obj.left.obj := c
  have hcb' : c' ≫ wHom = d := hcb
  let l₀ : simplicialJoin (Δ[0] : SSet.{u}) D ⊗ Δ[0] ⟶ W.obj.left.obj := fst _ _ ≫ c'
  have hl₀w : l₀ ≫ wHom = cone ⊗ₘ yHom := by
    dsimp only [l₀]
    rw [Category.assoc, hcb', hbase]
  have hl₀m : ∀ {e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D ⊗ Δ[0]},
      e ∈ ((coneObj N).obj.left ⊗ flat.obj (Δ[0] : SSet.{u})).marked →
        e ≫ l₀ ∈ W.obj.left.marked := by
    intro e he
    obtain ⟨he₁, _⟩ := (MarkedSSet.mem_tensorObj_marked_iff
      (coneObj N).obj.left (flat.obj (Δ[0] : SSet.{u})) e).1 he
    rcases he₁ with ⟨i, hi⟩ | ⟨x, hx⟩
    · let leg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := discreteConeLeg i
      have hi' : leg = e ≫ fst (simplicialJoin (Δ[0] : SSet.{u}) D) (Δ[0] : SSet.{u}) := hi
      change (e ≫ fst (simplicialJoin (Δ[0] : SSet.{u}) D) (Δ[0] : SSet.{u})) ≫ c' ∈
        W.obj.left.marked
      rw [← hi']; exact hc.2 i
    · have hx' : SSet.const x =
          e ≫ fst (simplicialJoin (Δ[0] : SSet.{u}) D) (Δ[0] : SSet.{u}) := hx
      change (e ≫ fst (simplicialJoin (Δ[0] : SSet.{u}) D) (Δ[0] : SSet.{u})) ≫ c' ∈
        W.obj.left.marked
      rw [← hx']
      erw [SSet.const_comp]
      exact W.obj.left.const_mem _
  let l : box (coneObj N) ⟨⟨flat.obj (Δ[0] : SSet.{u}), ⟨⟨⟩⟩, yh⟩, hYp⟩ ⟶ W :=
    ObjectProperty.homMk (Over.homMk ⟨l₀, hl₀m⟩ (MarkedSSet.hom_ext hl₀w))
  refine ⟨l, MarkedOver.hom_ext ?_, MarkedOver.hom_ext ?_⟩
  · have h₀ : IsInitial (∂Δ[0] : SSet.{u}) := by rw [boundary_zero]; exact Subcomplex.isInitialBot
    exact (isInitial_tensor_right (simplicialJoin (Δ[0] : SSet.{u}) D) h₀).hom_ext _ _
  · have hpt' : fst D (Δ[0] : SSet.{u}) ≫ lift (𝟙 D) (SSet.const v₀) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let incl : D ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := simplicialJoinInr (Δ[0] : SSet.{u}) D
    have hcz' : incl ≫ c' = z := hcz
    change (incl ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (fst (simplicialJoin (Δ[0] : SSet.{u}) D) (Δ[0] : SSet.{u}) ≫ c') = g₀
    rw [← Category.assoc, tensorHom_fst, Category.assoc, hcz']
    dsimp only [z]
    rw [← Category.assoc, hpt', Category.id_comp]

private theorem exists_extension_boxMap_coneIncl_flat_pos {W : ProdOp.{u}} (hW : TestObject W)
    (N : FinitePointed.{u}) {X Y : POp.{u}} (j : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hX : X.obj.left = flat.obj (∂Δ[m] : SSet.{u}))
    (hY : Y.obj.left = flat.obj (Δ[m] : SSet.{u}))
    (hjEq : j.hom.left = eqToHom hX ≫ flat.map (boundary m).ι ≫ eqToHom hY.symm)
    (f : box (coneObj N) X ⟶ W) (g : box (discreteObj N) Y ⟶ W)
    (hfg : boxMap (coneIncl N) (𝟙 X) ≫ f = boxMap (𝟙 (discreteObj N)) j ≫ g) :
    ∃ l : box (coneObj N) Y ⟶ W,
      boxMap (𝟙 (coneObj N)) j ≫ l = f ∧ boxMap (coneIncl N) (𝟙 Y) ≫ l = g := by
  have hinner : InnerFibration W.obj.hom.hom :=
    ((leftMarkedAnodyneOver_rlp_base_iff productEdges_const _).1 hW.1).1
  let wHom : W.obj.left.obj ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} := W.obj.hom.hom
  obtain ⟨⟨Xl, ⟨⟨⟩⟩, xh⟩, hXp⟩ := X
  obtain ⟨⟨Yl, ⟨⟨⟩⟩, yh⟩, hYp⟩ := Y
  have hX' : Xl = flat.obj (∂Δ[m] : SSet.{u}) := hX
  have hY' : Yl = flat.obj (Δ[m] : SSet.{u}) := hY
  have hjEq' : j.hom.left = eqToHom hX' ≫
      { hom := (boundary m).ι
        map_mem := by rintro _ ⟨x, rfl⟩; exact ⟨_, (SSet.const_comp _ _).symm⟩ } ≫
      eqToHom hY'.symm := hjEq
  clear hX hY hjEq
  rcases hX' with rfl
  rcases hY' with rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hjEq'
  have hjhom : j.hom.left.hom = (boundary m).ι := congrArg MarkedSSet.Hom.hom hjEq'
  let D := nerve (Discrete (ULift.{u} (Fin N.arity)))
  let cone : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ FinitePointed.nerve.{u} := inertCone N
  let xHom : (∂Δ[m] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := xh.hom
  let yHom : (Δ[m] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := yh.hom
  let f₀ : simplicialJoin (Δ[0] : SSet.{u}) D ⊗ (∂Δ[m] : SSet.{u}) ⟶ W.obj.left.obj :=
    f.hom.left.hom
  let g₀ : D ⊗ (Δ[m] : SSet.{u}) ⟶ W.obj.left.obj := g.hom.left.hom
  have hf₀ : f₀ ≫ wHom = cone ⊗ₘ xHom := hom_comp f
  have hg₀ : g₀ ≫ wHom = (simplicialJoinInr (Δ[0] : SSet.{u}) D ≫ cone) ⊗ₘ yHom := hom_comp g
  have hxy : (boundary m).ι ≫ yHom = xHom := by
    have hw : j.hom.left.hom ≫ yh.hom = xh.hom := hom_comp j
    rw [hjhom] at hw
    exact hw
  let c : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ W.obj.left.obj :=
    lift (𝟙 (simplicialJoin (Δ[0] : SSet.{u}) D)) (SSet.const (boundaryLast hm)) ≫ f₀
  let s : FinitePointed.nerve.{u} _⦋0⦌ :=
    xHom.app (op ⦋0⦌) (boundaryLast hm)
  let d : simplicialJoin (Δ[0] : SSet.{u}) D ⟶
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} :=
    lift cone (SSet.const s)
  have hd : ProductCone d := ⟨inertCone N, s, specifiedCone_inertCone N, Or.inl rfl⟩
  have hcw : c ≫ wHom = d := by
    dsimp only [c]
    rw [Category.assoc, hf₀]
    apply CartesianMonoidalCategory.hom_ext
    · simp [d]
    · dsimp only [d]
      rw [lift_snd, Category.assoc, tensorHom_snd]
      erw [lift_snd_assoc]
      rw [SSet.const_comp]
  have hcm : ∀ i, discreteConeLeg i ≫ c ∈ W.obj.left.marked := by
    intro i
    let leg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := discreteConeLeg i
    have hmem : lift leg (SSet.const (boundaryLast hm)) ∈
        ((coneObj N).obj.left ⊗ flat.obj (∂Δ[m] : SSet.{u})).marked :=
      (MarkedSSet.mem_tensorObj_marked_iff (coneObj N).obj.left (flat.obj (∂Δ[m] : SSet.{u})) _).2
        ⟨by erw [lift_fst]; exact Or.inl ⟨i, rfl⟩,
         by erw [lift_snd]; exact ⟨boundaryLast hm, rfl⟩⟩
    have hleg : leg ≫ c = lift leg (SSet.const (boundaryLast hm)) ≫ f₀ := by
      dsimp only [c]
      rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    change leg ≫ c ∈ W.obj.left.marked
    rw [hleg]
    exact f.hom.left.map_mem hmem
  have hl : IsRelativeLimitDiagram wHom c := by
    have hlim := (hW.2 d hd).1
    unfold HasMarkedLimits at hlim
    rw [hom_base] at hlim
    exact hlim c ⟨hcw, hcm⟩
  have hfx : f₀ ≫ wHom =
      (simplicialJoin (Δ[0] : SSet.{u}) D ◁ (boundary m).ι) ≫ (cone ⊗ₘ yHom) := by
    rw [hf₀, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hxy]
  have hgx : g₀ ≫ wHom =
      (simplicialJoinInr Δ[0] D ▷ Δ[m]) ≫ (cone ⊗ₘ yHom) := by
    rw [hg₀, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hcomm : (simplicialJoinInr Δ[0] D ▷ (∂Δ[m] : SSet.{u})) ≫ f₀ =
      (D ◁ (boundary m).ι) ≫ g₀ := by
    have h1 : (simplicialJoinInr Δ[0] D ⊗ₘ 𝟙 (∂Δ[m] : SSet.{u})) ≫ f₀ =
        (𝟙 D ⊗ₘ j.hom.left.hom) ≫ g₀ := congrArg (·.hom.left.hom) hfg
    rw [hjhom] at h1
    exact h1
  obtain ⟨l₀, hlp, hlf, hlg⟩ :=
    fill_cone D m hm wHom (cone ⊗ₘ yHom) f₀ g₀ hfx hgx hcomm hl
  have hl₀m : ∀ {e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D ⊗ Δ[m]},
      e ∈ ((coneObj N).obj.left ⊗ flat.obj (Δ[m] : SSet.{u})).marked →
        e ≫ l₀ ∈ W.obj.left.marked := by
    intro e he
    obtain ⟨he₁, v, hv⟩ := (MarkedSSet.mem_tensorObj_marked_iff
      (coneObj N).obj.left (flat.obj (Δ[m] : SSet.{u})) e).1 he
    let v' : (∂Δ[m] : SSet.{u}) _⦋0⦌ := ⟨v, by rw [boundary_obj_eq_univ 0 m hm]; trivial⟩
    have hv' : (SSet.const v' : (Δ[1] : SSet.{u}) ⟶ _) ≫ (boundary m).ι = SSet.const v := rfl
    have heq : e = lift (e ≫ fst _ _) (SSet.const v') ≫
        (simplicialJoin (Δ[0] : SSet.{u}) D ◁ (boundary m).ι) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, hv']; exact hv.symm
    rw [heq, Category.assoc, hlf]
    exact f.hom.left.map_mem ((MarkedSSet.mem_tensorObj_marked_iff
      (coneObj N).obj.left (flat.obj (∂Δ[m] : SSet.{u})) _).2
      ⟨by erw [lift_fst]; exact he₁, by erw [lift_snd]; exact ⟨v', rfl⟩⟩)
  refine ⟨ObjectProperty.homMk (Over.homMk ⟨l₀, hl₀m⟩ (MarkedSSet.hom_ext hlp)),
    MarkedOver.hom_ext ?_, MarkedOver.hom_ext hlg⟩
  change (𝟙 _ ⊗ₘ j.hom.left.hom) ≫ l₀ = f₀
  rw [hjhom]
  exact hlf

private theorem exists_extension_boxMap_coneIncl_edge {W : ProdOp.{u}} (hW : TestObject W)
    (N : FinitePointed.{u}) {X Y : POp.{u}} (j : X ⟶ Y)
    (hX : X.obj.left = flat.obj (Δ[1] : SSet.{u}))
    (hY : Y.obj.left = sharp.obj (Δ[1] : SSet.{u}))
    (hjEq : j.hom.left = eqToHom hX ≫ flatToSharp.app (Δ[1] : SSet.{u}) ≫ eqToHom hY.symm)
    (f : box (coneObj N) X ⟶ W) (g : box (discreteObj N) Y ⟶ W)
    (hfg : boxMap (coneIncl N) (𝟙 X) ≫ f = boxMap (𝟙 (discreteObj N)) j ≫ g) :
    ∃ l : box (coneObj N) Y ⟶ W,
      boxMap (𝟙 (coneObj N)) j ≫ l = f ∧ boxMap (coneIncl N) (𝟙 Y) ≫ l = g := by
  let wHom : W.obj.left.obj ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} := W.obj.hom.hom
  obtain ⟨⟨Xl, ⟨⟨⟩⟩, xh⟩, hXp⟩ := X
  obtain ⟨⟨Yl, ⟨⟨⟩⟩, yh⟩, hYp⟩ := Y
  have hX' : Xl = flat.obj (Δ[1] : SSet.{u}) := hX
  have hY' : Yl = sharp.obj (Δ[1] : SSet.{u}) := hY
  have hjEq' : j.hom.left = eqToHom hX' ≫ flatToSharp.app (Δ[1] : SSet.{u}) ≫
      eqToHom hY'.symm := hjEq
  clear hX hY hjEq
  rcases hX' with rfl
  rcases hY' with rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hjEq'
  have hjhom : j.hom.left.hom = 𝟙 (Δ[1] : SSet.{u}) := congrArg MarkedSSet.Hom.hom hjEq'
  let D := nerve (Discrete (ULift.{u} (Fin N.arity)))
  let Y₀ : POp.{u} := ⟨⟨sharp.obj (Δ[1] : SSet.{u}), ⟨⟨⟩⟩, yh⟩, hYp⟩
  let xHom : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := xh.hom
  let yHom : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := yh.hom
  let f₀ : shape (ULift.{u} (Fin N.arity)) ⊗ (Δ[1] : SSet.{u}) ⟶ W.obj.left.obj := f.hom.left.hom
  let g₀ : D ⊗ (Δ[1] : SSet.{u}) ⟶ W.obj.left.obj := g.hom.left.hom
  have hXw : xHom = yHom := by
    have hw : j.hom.left.hom ≫ yh.hom = xh.hom := hom_comp j
    rw [hjhom, Category.id_comp] at hw
    exact hw.symm
  have hfX : f₀ ≫ wHom = inertCone N ⊗ₘ xHom := hom_comp f
  have hfY : f₀ ≫ wHom = inertCone N ⊗ₘ yHom := hfX.trans (by rw [hXw])
  have hfg' : (simplicialLeftConeDiagram.app D ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ f₀ = g₀ := by
    have h1 : (simplicialLeftConeDiagram.app D ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ f₀ =
        (𝟙 D ⊗ₘ j.hom.left.hom) ≫ g₀ := congrArg (·.hom.left.hom) hfg
    rw [hjhom, id_tensorHom_id, Category.id_comp] at h1
    exact h1
  have hmarked : ∀ {e : (Δ[1] : SSet.{u}) ⟶ shape (ULift.{u} (Fin N.arity)) ⊗ Δ[1]},
      e ∈ ((coneObj N).obj.left ⊗ sharp.obj (Δ[1] : SSet.{u})).marked →
        e ≫ f₀ ∈ W.obj.left.marked := by
    intro e he
    obtain ⟨he₁, he₂⟩ := (MarkedSSet.mem_tensorObj_marked_iff
      (coneObj N).obj.left (sharp.obj (Δ[1] : SSet.{u})) e).1 he
    rw [← lift_comp_fst_snd e]
    refine SmashPattern.marked_cone_left (X := Y₀) hW (specifiedCone_inertCone N) f₀ hfY
      (fun x i ↦ ?_) (fun u hu i ↦ ?_) (e ≫ snd _ _) he₂ (e ≫ fst _ _) he₁
    · exact f.hom.left.map_mem ((MarkedSSet.mem_tensorObj_marked_iff
        (coneObj N).obj.left (flat.obj (Δ[1] : SSet.{u})) _).2
        ⟨by erw [lift_fst]; exact Or.inl ⟨i, rfl⟩,
         by erw [lift_snd]; exact ⟨x, rfl⟩⟩)
    · let incl : D ⟶ shape (ULift.{u} (Fin N.arity)) := simplicialLeftConeDiagram.app D
      have hleaf : lift (SSet.const (SSet.yonedaEquiv (discreteVertex i ≫ incl))) u =
          lift (SSet.const (SSet.yonedaEquiv (discreteVertex i))) u ≫
            (incl ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, Category.assoc, tensorHom_fst, lift_fst_assoc, SSet.const_comp]
          congr 1
        · rw [lift_snd, Category.assoc, tensorHom_snd, lift_snd_assoc, Category.comp_id]
      change lift (SSet.const (SSet.yonedaEquiv (discreteVertex i ≫ incl))) u ≫ f₀ ∈
        W.obj.left.marked
      rw [hleaf, Category.assoc, hfg']
      exact g.hom.left.map_mem ((MarkedSSet.mem_tensorObj_marked_iff
        (discreteObj N).obj.left (sharp.obj (Δ[1] : SSet.{u})) _).2
        ⟨by erw [lift_fst]; exact ⟨_, rfl⟩, by erw [lift_snd]; exact hu⟩)
  let l : box (coneObj N) Y₀ ⟶ W :=
    ObjectProperty.homMk (Over.homMk ⟨f₀, hmarked⟩ (MarkedSSet.hom_ext hfY))
  refine ⟨l, MarkedOver.hom_ext ?_, MarkedOver.hom_ext hfg'⟩
  change (𝟙 _ ⊗ₘ j.hom.left.hom) ≫ f₀ = f₀
  rw [hjhom, id_tensorHom_id, Category.id_comp]

private theorem exists_extension_boxMap_coneIncl {W : ProdOp.{u}} (hW : TestObject W)
    (N : FinitePointed.{u}) (C : POp.{u}) (g : box (discreteObj N) C ⟶ W) :
    ∃ l : box (coneObj N) C ⟶ W, boxMap (coneIncl N) (𝟙 C) ≫ l = g := by
  refine exists_extension_boxMap_of_generators (coneIncl N) W (fun {X Y} j hj f g hfg ↦ ?_) C g
  rcases cases_cofibrationGenerators j hj with
    ⟨m, hX, hY, hjEq⟩ | ⟨hX, hY, hjEq⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact exists_extension_boxMap_coneIncl_flat_zero hW N j hX hY hjEq f g
    · exact exists_extension_boxMap_coneIncl_flat_pos hW N j m hm hX hY hjEq f g hfg
  · exact exists_extension_boxMap_coneIncl_edge hW N j hX hY hjEq f g hfg

/-! ### Joined boundary lifting for `HasMarkedLimits` -/

private abbrev boundaryTipMap (n : ℕ) (D : SSet.{u}) :
    simplicialJoin (Δ[0] : SSet.{u}) D ⟶ simplicialJoin (∂Δ[n + 1] : SSet.{u}) D :=
  simplicialJoinBifunctor.map
    ((SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 D)

private theorem boundaryTipMap_comp_ι (n : ℕ) (D : SSet.{u}) :
    boundaryTipMap n D ≫ simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) =
      atTip (n + 1) D := by
  rw [← Functor.map_comp, prod_comp, Category.id_comp]
  rfl

private abbrev joinBoundaryObj (N : FinitePointed.{u}) (n : ℕ)
    (σ : simplicialJoin (Δ[n + 1] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
      FinitePointed.nerve.{u})
    (hσ : atTip (n + 1) _ ≫ σ = inertCone N) : POp.{u} :=
  let D := nerve (Discrete (ULift.{u} (Fin N.arity)))
  ⟨MarkedSSetOver.mk
    (MarkedSSet.ofEdges (simplicialJoin (∂Δ[n + 1] : SSet.{u}) D)
      (Set.range fun i ↦ discreteConeLeg i ≫ boundaryTipMap n D))
    (simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ σ), by
    rintro _ (⟨i, rfl⟩ | ⟨x, rfl⟩)
    · let leg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := discreteConeLeg i
      have h1 : (leg ≫ boundaryTipMap n D) ≫
          simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ σ =
          discreteConeLeg i ≫ inertCone N := by
        rw [Category.assoc, ← Category.assoc (boundaryTipMap n D), boundaryTipMap_comp_ι, hσ]
        rfl
      change ((leg ≫ boundaryTipMap n D) ≫
        simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ σ) ∈ inertEdges
      rw [h1]
      exact leg_inertCone_mem N i
    · change (SSet.const x ≫ _) ∈ inertEdges
      rw [SSet.const_comp]; exact const_mem_inertEdges _⟩

private abbrev joinFullObj (N : FinitePointed.{u}) (n : ℕ)
    (σ : simplicialJoin (Δ[n + 1] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
      FinitePointed.nerve.{u})
    (hσ : atTip (n + 1) _ ≫ σ = inertCone N) : POp.{u} :=
  let D := nerve (Discrete (ULift.{u} (Fin N.arity)))
  ⟨MarkedSSetOver.mk
    (MarkedSSet.ofEdges (simplicialJoin (Δ[n + 1] : SSet.{u}) D)
      (Set.range fun i ↦ discreteConeLeg i ≫ atTip (n + 1) D))
    σ, by
    rintro _ (⟨i, rfl⟩ | ⟨x, rfl⟩)
    · let leg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := discreteConeLeg i
      have h1 : (leg ≫ atTip (n + 1) D) ≫ σ = discreteConeLeg i ≫ inertCone N := by
        rw [Category.assoc, hσ]
        rfl
      change ((leg ≫ atTip (n + 1) D) ≫ σ) ∈ inertEdges
      rw [h1]
      exact leg_inertCone_mem N i
    · change (SSet.const x ≫ _) ∈ inertEdges
      rw [SSet.const_comp]; exact const_mem_inertEdges _⟩

private def joinBoundaryIncl (N : FinitePointed.{u}) (n : ℕ)
    (σ : simplicialJoin (Δ[n + 1] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
      FinitePointed.nerve.{u})
    (hσ : atTip (n + 1) _ ≫ σ = inertCone N) :
    joinBoundaryObj N n σ hσ ⟶ joinFullObj N n σ hσ :=
  ObjectProperty.homMk (Over.homMk
    { hom := simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 _)
      map_mem := by
        rintro _ (⟨i, rfl⟩ | ⟨x, rfl⟩)
        · refine Or.inl ⟨i, ?_⟩
          let D := nerve (Discrete (ULift.{u} (Fin N.arity)))
          let leg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := discreteConeLeg i
          have h1 : (leg ≫ boundaryTipMap n D) ≫
              simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) =
              leg ≫ atTip (n + 1) D := by
            rw [Category.assoc, boundaryTipMap_comp_ι]
          exact h1.symm
        · exact Or.inr ⟨_, (SSet.const_comp _ _).symm⟩ }
    (MarkedSSet.hom_ext rfl))

private theorem joinBoundary_surjective_zero (n : ℕ) (D : SSet.{u}) :
    Function.Surjective
      ((simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D)).app (op ⦋0⦌)) := by
  intro y
  rcases HigherToposTheory.simplicialJoin_vertex_mem_range (Δ[n + 1] : SSet.{u}) D y with
    ⟨x, rfl⟩ | ⟨d, rfl⟩
  · let x' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨x, by rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩
    refine ⟨(simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) D).app (op ⦋0⦌) x', ?_⟩
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialJoinInl_naturality (boundary (n + 1)).ι (𝟙 D)) (op ⦋0⦌)) x')
  · refine ⟨(simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) D).app (op ⦋0⦌) d, ?_⟩
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialJoinInr_naturality (boundary (n + 1)).ι (𝟙 D)) (op ⦋0⦌)) d)

private theorem boundary_last_vertex (n : ℕ) {k : ℕ} (σ : (Δ[k + 1] : SSet.{u}) ⟶ Δ[n + 1])
    (hσ : SSet.yonedaEquiv σ ∉ Set.range ((boundary (n + 1)).ι.app _)) :
    (boundary (n + 1)).ι.app (op ⦋0⦌) (boundaryLastVertex n) =
      σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))) := by
  let a := SSet.yonedaEquiv σ
  have epi : Function.Surjective (stdSimplex.asOrderHom a) := by
    by_contra h
    exact hσ ⟨⟨a, h⟩, rfl⟩
  have eq : a (Fin.last (k + 1)) = Fin.last (n + 1) := by
    have h := (stdSimplex.asOrderHom a).monotone.map_isGreatest
      (show IsGreatest Set.univ (Fin.last (k + 1)) from ⟨Set.mem_univ _, fun i _ ↦ Fin.le_last i⟩)
    rw [Set.image_univ, Set.range_eq_univ.mpr epi] at h
    exact h.unique ⟨Set.mem_univ _, fun i _ ↦ Fin.le_last i⟩
  have hσ' : σ = SSet.yonedaEquiv.symm a := (SSet.yonedaEquiv.symm_apply_apply σ).symm
  rw [hσ', show stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) =
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))) from rfl,
    SSet.yonedaEquiv_symm_app_objEquiv_symm]
  apply SSet.stdSimplex.ext
  intro j
  fin_cases j
  exact eq.symm

private theorem exists_joinBoundary_flat_zero_lift {W : ProdOp.{u}} (hW : TestObject W)
    (N : FinitePointed.{u}) (n : ℕ)
    (σ : simplicialJoin (Δ[n + 1] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
      FinitePointed.nerve.{u})
    (hσ : atTip (n + 1) _ ≫ σ = inertCone N)
    {yh : MarkedSSet.flat.obj (Δ[0] : SSet.{u}) ⟶
      (Functor.fromPUnit.{0} (MarkedSSet.sharp.obj FinitePointed.nerve.{u})).obj ⟨⟨⟩⟩}
    {hYp : markedEdgesIn inertEdges ⟨MarkedSSet.flat.obj (Δ[0] : SSet.{u}), ⟨⟨⟩⟩, yh⟩}
    (g : box (joinBoundaryObj N n σ hσ) ⟨⟨flat.obj (Δ[0] : SSet.{u}), ⟨⟨⟩⟩, yh⟩, hYp⟩ ⟶ W) :
    let D := nerve (Discrete (ULift.{u} (Fin N.arity)))
    let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let s : FinitePointed.nerve.{u} _⦋0⦌ := SSet.yonedaEquiv yh.hom
    ∃ l₁ : simplicialJoin (Δ[n + 1] : SSet.{u}) D ⟶ W.obj.left.obj,
      simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ l₁ =
        lift (𝟙 (simplicialJoin (∂Δ[n + 1] : SSet.{u}) D)) (SSet.const v₀) ≫ g.hom.left.hom ∧
      l₁ ≫ W.obj.hom.hom = lift σ (SSet.const s) := by
  intro D v₀ s
  have hinner : InnerFibration W.obj.hom.hom :=
    ((leftMarkedAnodyneOver_rlp_base_iff productEdges_const _).1 hW.1).1
  let wHom : W.obj.left.obj ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} := W.obj.hom.hom
  let cone : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ FinitePointed.nerve.{u} := inertCone N
  let yHom : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := yh.hom
  let g₀ : simplicialJoin (∂Δ[n + 1] : SSet.{u}) D ⊗ (Δ[0] : SSet.{u}) ⟶ W.obj.left.obj :=
    g.hom.left.hom
  have hg₀ : g₀ ≫ wHom = (simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ σ) ⊗ₘ yHom :=
    hom_comp g
  have hYs : yHom = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const s).symm
  let a : simplicialJoin (∂Δ[n + 1] : SSet.{u}) D ⟶ W.obj.left.obj :=
    lift (𝟙 _) (SSet.const v₀) ≫ g₀
  let b : simplicialJoin (Δ[n + 1] : SSet.{u}) D ⟶
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} :=
    lift σ (SSet.const s)
  have hab : a ≫ wHom =
      simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ b := by
    dsimp only [a, b]
    rw [Category.assoc, hg₀]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [hYs, SSet.comp_const]
  let d : simplicialJoin (Δ[0] : SSet.{u}) D ⟶
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} :=
    lift cone (SSet.const s)
  have hd : ProductCone d := ⟨inertCone N, s, specifiedCone_inertCone N, Or.inl rfl⟩
  have hcone : IsRelativeLimitDiagram wHom (boundaryTipMap n D ≫ a) := by
    have hlim := (hW.2 d hd).1
    unfold HasMarkedLimits at hlim
    rw [hom_base] at hlim
    refine hlim (boundaryTipMap n D ≫ a) ⟨?_, fun i ↦ ?_⟩
    · change (boundaryTipMap n D ≫ a) ≫ wHom = d
      rw [Category.assoc, hab, ← Category.assoc, boundaryTipMap_comp_ι]
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [b, d]; rw [Category.assoc, lift_fst, lift_fst]; exact hσ
      · dsimp only [b, d]; rw [Category.assoc, lift_snd, lift_snd, SSet.comp_const]
    · let leg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := discreteConeLeg i
      have hmem : lift (leg ≫ boundaryTipMap n D) (SSet.const v₀) ∈
          ((joinBoundaryObj N n σ hσ).obj.left ⊗ flat.obj (Δ[0] : SSet.{u})).marked :=
        (MarkedSSet.mem_tensorObj_marked_iff
          (joinBoundaryObj N n σ hσ).obj.left (flat.obj (Δ[0] : SSet.{u})) _).2
          ⟨by erw [lift_fst]; exact Or.inl ⟨i, rfl⟩, by erw [lift_snd]; exact ⟨v₀, rfl⟩⟩
      have heq : leg ≫ boundaryTipMap n D ≫ a =
          lift (leg ≫ boundaryTipMap n D) (SSet.const v₀) ≫ g₀ := by
        dsimp only [a]
        rw [← Category.assoc, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
      change leg ≫ boundaryTipMap n D ≫ a ∈ W.obj.left.marked
      rw [heq]
      exact g.hom.left.map_mem hmem
  have onto : Function.Surjective ((boundary (n + 1)).ι.app (op ⦋0⦌)) := fun x ↦
    ⟨⟨x, by rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩, rfl⟩
  obtain ⟨l₁, hl₁, hl₂⟩ := exists_extension_join_of_relativeLimit_at_lastVertex
    (boundary (n + 1)).ι wHom b a hab onto
    (boundaryLastVertex n) (fun k τ hτ ↦ boundary_last_vertex n τ hτ) hcone
  exact ⟨l₁, hl₁, hl₂⟩

private theorem exists_extension_boxMap_joinBoundaryIncl_flat_zero {W : ProdOp.{u}}
    (hW : TestObject W) (N : FinitePointed.{u}) (n : ℕ)
    (σ : simplicialJoin (Δ[n + 1] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
      FinitePointed.nerve.{u})
    (hσ : atTip (n + 1) _ ≫ σ = inertCone N)
    {X Y : POp.{u}} (j : X ⟶ Y)
    (hX : X.obj.left = flat.obj (∂Δ[0] : SSet.{u}))
    (hY : Y.obj.left = flat.obj (Δ[0] : SSet.{u}))
    (hjEq : j.hom.left = eqToHom hX ≫ flat.map (boundary 0).ι ≫ eqToHom hY.symm)
    (f : box (joinFullObj N n σ hσ) X ⟶ W) (g : box (joinBoundaryObj N n σ hσ) Y ⟶ W) :
    ∃ l : box (joinFullObj N n σ hσ) Y ⟶ W,
      boxMap (𝟙 (joinFullObj N n σ hσ)) j ≫ l = f ∧
        boxMap (joinBoundaryIncl N n σ hσ) (𝟙 Y) ≫ l = g := by
  let wHom : W.obj.left.obj ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} := W.obj.hom.hom
  let D := nerve (Discrete (ULift.{u} (Fin N.arity)))
  obtain ⟨⟨Xl, ⟨⟨⟩⟩, xh⟩, hXp⟩ := X
  obtain ⟨⟨Yl, ⟨⟨⟩⟩, yh⟩, hYp⟩ := Y
  have hX' : Xl = flat.obj (∂Δ[0] : SSet.{u}) := hX
  have hY' : Yl = flat.obj (Δ[0] : SSet.{u}) := hY
  clear hX hY hjEq
  rcases hX' with rfl
  rcases hY' with rfl
  let yHom : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := yh.hom
  let g₀ : simplicialJoin (∂Δ[n + 1] : SSet.{u}) D ⊗ (Δ[0] : SSet.{u}) ⟶ W.obj.left.obj :=
    g.hom.left.hom
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let s : FinitePointed.nerve.{u} _⦋0⦌ := SSet.yonedaEquiv yHom
  have hYs : yHom = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const s).symm
  let a : simplicialJoin (∂Δ[n + 1] : SSet.{u}) D ⟶ W.obj.left.obj :=
    lift (𝟙 _) (SSet.const v₀) ≫ g₀
  let b : simplicialJoin (Δ[n + 1] : SSet.{u}) D ⟶
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} :=
    lift σ (SSet.const s)
  obtain ⟨l₁', hl₁', hl₂'⟩ := exists_joinBoundary_flat_zero_lift hW N n σ hσ g
  let l₀ : simplicialJoin (Δ[n + 1] : SSet.{u}) D ⊗ Δ[0] ⟶ W.obj.left.obj := fst _ _ ≫ l₁'
  have hl₀w : l₀ ≫ wHom = σ ⊗ₘ yHom := by
    dsimp only [l₀]
    rw [Category.assoc, hl₂']
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, tensorHom_fst]; rfl
    · simp only [Category.assoc, lift_snd, tensorHom_snd, hYs, SSet.comp_const]; rfl
  have hl₀m : ∀ {e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[n + 1] : SSet.{u}) D ⊗ Δ[0]},
      e ∈ ((joinFullObj N n σ hσ).obj.left ⊗ flat.obj (Δ[0] : SSet.{u})).marked →
        e ≫ l₀ ∈ W.obj.left.marked := by
    intro e he
    obtain ⟨he₁, _⟩ := (MarkedSSet.mem_tensorObj_marked_iff
      (joinFullObj N n σ hσ).obj.left (flat.obj (Δ[0] : SSet.{u})) e).1 he
    rcases he₁ with ⟨i, hi⟩ | ⟨x, hx⟩
    · let leg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := discreteConeLeg i
      change (e ≫ fst (simplicialJoin (Δ[n + 1] : SSet.{u}) D) (Δ[0] : SSet.{u})) ≫ l₁' ∈
        W.obj.left.marked
      have hi' : leg ≫ atTip (n + 1) D =
          e ≫ fst (simplicialJoin (Δ[n + 1] : SSet.{u}) D) (Δ[0] : SSet.{u}) := hi
      rw [← hi', ← boundaryTipMap_comp_ι, Category.assoc, Category.assoc, hl₁']
      have hmem : lift (leg ≫ boundaryTipMap n D) (SSet.const v₀) ∈
          ((joinBoundaryObj N n σ hσ).obj.left ⊗ flat.obj (Δ[0] : SSet.{u})).marked :=
        (MarkedSSet.mem_tensorObj_marked_iff
          (joinBoundaryObj N n σ hσ).obj.left (flat.obj (Δ[0] : SSet.{u})) _).2
          ⟨by erw [lift_fst]; exact Or.inl ⟨i, rfl⟩, by erw [lift_snd]; exact ⟨v₀, rfl⟩⟩
      have heq : leg ≫ boundaryTipMap n D ≫ a =
          lift (leg ≫ boundaryTipMap n D) (SSet.const v₀) ≫ g₀ := by
        dsimp only [a]
        rw [← Category.assoc, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
      rw [heq]
      exact g.hom.left.map_mem hmem
    · have hx' : SSet.const x =
          e ≫ fst (simplicialJoin (Δ[n + 1] : SSet.{u}) D) (Δ[0] : SSet.{u}) := hx
      change (e ≫ fst (simplicialJoin (Δ[n + 1] : SSet.{u}) D) (Δ[0] : SSet.{u})) ≫ l₁' ∈
        W.obj.left.marked
      rw [← hx', SSet.const_comp]; exact W.obj.left.const_mem _
  let l : box (joinFullObj N n σ hσ) ⟨⟨flat.obj (Δ[0] : SSet.{u}), ⟨⟨⟩⟩, yh⟩, hYp⟩ ⟶ W :=
    ObjectProperty.homMk (Over.homMk ⟨l₀, hl₀m⟩ (MarkedSSet.hom_ext hl₀w))
  refine ⟨l, MarkedOver.hom_ext ?_, MarkedOver.hom_ext ?_⟩
  · have h₀ : IsInitial (∂Δ[0] : SSet.{u}) := by rw [boundary_zero]; exact Subcomplex.isInitialBot
    exact (isInitial_tensor_right (simplicialJoin (Δ[n + 1] : SSet.{u}) D) h₀).hom_ext _ _
  · have hpt' : fst (simplicialJoin (∂Δ[n + 1] : SSet.{u}) D) (Δ[0] : SSet.{u}) ≫
        lift (𝟙 (simplicialJoin (∂Δ[n + 1] : SSet.{u}) D)) (SSet.const v₀) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let jι : simplicialJoin (∂Δ[n + 1] : SSet.{u}) D ⟶ simplicialJoin (Δ[n + 1] : SSet.{u}) D :=
      simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D)
    change (jι ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (fst (simplicialJoin (Δ[n + 1] : SSet.{u}) D) (Δ[0] : SSet.{u}) ≫ l₁') = g₀
    rw [← Category.assoc, tensorHom_fst, Category.assoc, hl₁']
    erw [← Category.assoc, hpt', Category.id_comp]

private theorem exists_extension_boxMap_joinBoundaryIncl_flat_pos {W : ProdOp.{u}}
    (hW : TestObject W) (N : FinitePointed.{u}) (n : ℕ)
    (σ : simplicialJoin (Δ[n + 1] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
      FinitePointed.nerve.{u})
    (hσ : atTip (n + 1) _ ≫ σ = inertCone N)
    {X Y : POp.{u}} (j : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (hX : X.obj.left = flat.obj (∂Δ[m] : SSet.{u}))
    (hY : Y.obj.left = flat.obj (Δ[m] : SSet.{u}))
    (hjEq : j.hom.left = eqToHom hX ≫ flat.map (boundary m).ι ≫ eqToHom hY.symm)
    (f : box (joinFullObj N n σ hσ) X ⟶ W) (g : box (joinBoundaryObj N n σ hσ) Y ⟶ W)
    (hfg : boxMap (joinBoundaryIncl N n σ hσ) (𝟙 X) ≫ f =
      boxMap (𝟙 (joinBoundaryObj N n σ hσ)) j ≫ g) :
    ∃ l : box (joinFullObj N n σ hσ) Y ⟶ W,
      boxMap (𝟙 (joinFullObj N n σ hσ)) j ≫ l = f ∧
        boxMap (joinBoundaryIncl N n σ hσ) (𝟙 Y) ≫ l = g := by
  have hinner : InnerFibration W.obj.hom.hom :=
    ((leftMarkedAnodyneOver_rlp_base_iff productEdges_const _).1 hW.1).1
  let wHom : W.obj.left.obj ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} := W.obj.hom.hom
  let D := nerve (Discrete (ULift.{u} (Fin N.arity)))
  let cone : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ FinitePointed.nerve.{u} := inertCone N
  obtain ⟨⟨Xl, ⟨⟨⟩⟩, xh⟩, hXp⟩ := X
  obtain ⟨⟨Yl, ⟨⟨⟩⟩, yh⟩, hYp⟩ := Y
  have hX' : Xl = flat.obj (∂Δ[m] : SSet.{u}) := hX
  have hY' : Yl = flat.obj (Δ[m] : SSet.{u}) := hY
  have hjEq' : j.hom.left = eqToHom hX' ≫
      { hom := (boundary m).ι
        map_mem := by rintro _ ⟨x, rfl⟩; exact ⟨_, (SSet.const_comp _ _).symm⟩ } ≫
      eqToHom hY'.symm := hjEq
  clear hX hY hjEq
  rcases hX' with rfl
  rcases hY' with rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hjEq'
  have hjhom : j.hom.left.hom = (boundary m).ι := congrArg MarkedSSet.Hom.hom hjEq'
  let xHom : (∂Δ[m] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := xh.hom
  let yHom : (Δ[m] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := yh.hom
  let f₀ : simplicialJoin (Δ[n + 1] : SSet.{u}) D ⊗ (∂Δ[m] : SSet.{u}) ⟶ W.obj.left.obj :=
    f.hom.left.hom
  let g₀ : simplicialJoin (∂Δ[n + 1] : SSet.{u}) D ⊗ (Δ[m] : SSet.{u}) ⟶ W.obj.left.obj :=
    g.hom.left.hom
  have hf₀ : f₀ ≫ wHom = σ ⊗ₘ xHom := hom_comp f
  have hg₀ : g₀ ≫ wHom = (simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ σ) ⊗ₘ yHom :=
    hom_comp g
  have hxy : (boundary m).ι ≫ yHom = xHom := by
    have hw : j.hom.left.hom ≫ yh.hom = xh.hom := hom_comp j
    rw [hjhom] at hw
    exact hw
  let c : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ W.obj.left.obj :=
    atTip (n + 1) D ≫ lift (𝟙 _) (SSet.const (boundaryLast hm)) ≫ f₀
  let s : FinitePointed.nerve.{u} _⦋0⦌ :=
    xHom.app (op ⦋0⦌) (boundaryLast hm)
  let d : simplicialJoin (Δ[0] : SSet.{u}) D ⟶
      FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} :=
    lift cone (SSet.const s)
  have hd : ProductCone d := ⟨inertCone N, s, specifiedCone_inertCone N, Or.inl rfl⟩
  have hcw : c ≫ wHom = d := by
    dsimp only [c, d]
    rw [Category.assoc, Category.assoc, hf₀]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, Category.assoc, tensorHom_fst]
      erw [lift_fst_assoc]
      rw [Category.id_comp]
      exact hσ
    · rw [lift_snd, Category.assoc, Category.assoc, tensorHom_snd]
      erw [lift_snd_assoc]
      rw [SSet.const_comp, SSet.comp_const]
  have hcm : ∀ i, discreteConeLeg i ≫ c ∈ W.obj.left.marked := by
    intro i
    let leg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := discreteConeLeg i
    have hmem : lift (leg ≫ atTip (n + 1) D) (SSet.const (boundaryLast hm)) ∈
        ((joinFullObj N n σ hσ).obj.left ⊗ flat.obj (∂Δ[m] : SSet.{u})).marked :=
      (MarkedSSet.mem_tensorObj_marked_iff
        (joinFullObj N n σ hσ).obj.left (flat.obj (∂Δ[m] : SSet.{u})) _).2
        ⟨by erw [lift_fst]; exact Or.inl ⟨i, rfl⟩,
         by erw [lift_snd]; exact ⟨boundaryLast hm, rfl⟩⟩
    have hleg : leg ≫ c =
        lift (leg ≫ atTip (n + 1) D) (SSet.const (boundaryLast hm)) ≫ f₀ := by
      dsimp only [c]
      rw [← Category.assoc, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    change leg ≫ c ∈ W.obj.left.marked
    rw [hleg]
    exact f.hom.left.map_mem hmem
  have hl : IsRelativeLimitDiagram wHom c := by
    have hlim := (hW.2 d hd).1
    unfold HasMarkedLimits at hlim
    rw [hom_base] at hlim
    exact hlim c ⟨hcw, hcm⟩
  have hfx : f₀ ≫ wHom =
      (simplicialJoin (Δ[n + 1] : SSet.{u}) D ◁ (boundary m).ι) ≫ (σ ⊗ₘ yHom) := by
    rw [hf₀, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hxy]
  have hgx : g₀ ≫ wHom =
      (simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ▷ Δ[m]) ≫ (σ ⊗ₘ yHom) := by
    rw [hg₀, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hcomm : (simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ▷ (∂Δ[m] : SSet.{u})) ≫
      f₀ = (simplicialJoin (∂Δ[n + 1] : SSet.{u}) D ◁ (boundary m).ι) ≫ g₀ := by
    have h1 : (simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ⊗ₘ 𝟙 (∂Δ[m] : SSet.{u})) ≫ f₀ =
        (𝟙 (simplicialJoin (∂Δ[n + 1] : SSet.{u}) D) ⊗ₘ j.hom.left.hom) ≫ g₀ :=
      congrArg (·.hom.left.hom) hfg
    rw [hjhom] at h1
    exact h1
  obtain ⟨l₀, hlp, hlf, hlg⟩ :=
    fill D (n + 1) m hm wHom (σ ⊗ₘ yHom) f₀ g₀ hfx hgx hcomm hl
  have hl₀m : ∀ {e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[n + 1] : SSet.{u}) D ⊗ Δ[m]},
      e ∈ ((joinFullObj N n σ hσ).obj.left ⊗ flat.obj (Δ[m] : SSet.{u})).marked →
        e ≫ l₀ ∈ W.obj.left.marked := by
    intro e he
    obtain ⟨he₁, v, hv⟩ := (MarkedSSet.mem_tensorObj_marked_iff
      (joinFullObj N n σ hσ).obj.left (flat.obj (Δ[m] : SSet.{u})) e).1 he
    let v' : (∂Δ[m] : SSet.{u}) _⦋0⦌ := ⟨v, by rw [boundary_obj_eq_univ 0 m hm]; trivial⟩
    have hv' : (SSet.const v' : (Δ[1] : SSet.{u}) ⟶ _) ≫ (boundary m).ι = SSet.const v := rfl
    have heq : e = lift (e ≫ fst _ _) (SSet.const v') ≫
        (simplicialJoin (Δ[n + 1] : SSet.{u}) D ◁ (boundary m).ι) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, hv']; exact hv.symm
    rw [heq, Category.assoc, hlf]
    exact f.hom.left.map_mem ((MarkedSSet.mem_tensorObj_marked_iff
      (joinFullObj N n σ hσ).obj.left (flat.obj (∂Δ[m] : SSet.{u})) _).2
      ⟨by erw [lift_fst]; exact he₁, by erw [lift_snd]; exact ⟨v', rfl⟩⟩)
  refine ⟨ObjectProperty.homMk (Over.homMk ⟨l₀, hl₀m⟩ (MarkedSSet.hom_ext hlp)),
    MarkedOver.hom_ext ?_, MarkedOver.hom_ext hlg⟩
  change (𝟙 _ ⊗ₘ j.hom.left.hom) ≫ l₀ = f₀
  rw [hjhom]
  exact hlf

private theorem exists_extension_boxMap_joinBoundaryIncl_edge {W : ProdOp.{u}}
    (N : FinitePointed.{u}) (n : ℕ)
    (σ : simplicialJoin (Δ[n + 1] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
      FinitePointed.nerve.{u})
    (hσ : atTip (n + 1) _ ≫ σ = inertCone N)
    {X Y : POp.{u}} (j : X ⟶ Y)
    (hX : X.obj.left = flat.obj (Δ[1] : SSet.{u}))
    (hY : Y.obj.left = sharp.obj (Δ[1] : SSet.{u}))
    (hjEq : j.hom.left = eqToHom hX ≫ flatToSharp.app (Δ[1] : SSet.{u}) ≫ eqToHom hY.symm)
    (f : box (joinFullObj N n σ hσ) X ⟶ W) (g : box (joinBoundaryObj N n σ hσ) Y ⟶ W)
    (hfg : boxMap (joinBoundaryIncl N n σ hσ) (𝟙 X) ≫ f =
      boxMap (𝟙 (joinBoundaryObj N n σ hσ)) j ≫ g) :
    ∃ l : box (joinFullObj N n σ hσ) Y ⟶ W,
      boxMap (𝟙 (joinFullObj N n σ hσ)) j ≫ l = f ∧
        boxMap (joinBoundaryIncl N n σ hσ) (𝟙 Y) ≫ l = g := by
  let wHom : W.obj.left.obj ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} := W.obj.hom.hom
  let D := nerve (Discrete (ULift.{u} (Fin N.arity)))
  obtain ⟨⟨Xl, ⟨⟨⟩⟩, xh⟩, hXp⟩ := X
  obtain ⟨⟨Yl, ⟨⟨⟩⟩, yh⟩, hYp⟩ := Y
  have hX' : Xl = flat.obj (Δ[1] : SSet.{u}) := hX
  have hY' : Yl = sharp.obj (Δ[1] : SSet.{u}) := hY
  have hjEq' : j.hom.left = eqToHom hX' ≫ flatToSharp.app (Δ[1] : SSet.{u}) ≫
      eqToHom hY'.symm := hjEq
  clear hX hY hjEq
  rcases hX' with rfl
  rcases hY' with rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hjEq'
  have hjhom : j.hom.left.hom = 𝟙 (Δ[1] : SSet.{u}) := congrArg MarkedSSet.Hom.hom hjEq'
  let xHom : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := xh.hom
  let yHom : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := yh.hom
  let f₀ : simplicialJoin (Δ[n + 1] : SSet.{u}) D ⊗ (Δ[1] : SSet.{u}) ⟶ W.obj.left.obj :=
    f.hom.left.hom
  let g₀ : simplicialJoin (∂Δ[n + 1] : SSet.{u}) D ⊗ (Δ[1] : SSet.{u}) ⟶ W.obj.left.obj :=
    g.hom.left.hom
  have hXw : xHom = yHom := by
    have hw : j.hom.left.hom ≫ yh.hom = xh.hom := hom_comp j
    rw [hjhom, Category.id_comp] at hw
    exact hw.symm
  have hfX : f₀ ≫ wHom = σ ⊗ₘ xHom := hom_comp f
  have hfY : f₀ ≫ wHom = σ ⊗ₘ yHom := hfX.trans (by rw [hXw])
  have hfg' : (simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      f₀ = g₀ := by
    have h1 : (simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
        f₀ = (𝟙 _ ⊗ₘ j.hom.left.hom) ≫ g₀ := congrArg (·.hom.left.hom) hfg
    rw [hjhom, id_tensorHom_id, Category.id_comp] at h1
    exact h1
  have hmarked : ∀ {e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[n + 1] : SSet.{u}) D ⊗ Δ[1]},
      e ∈ ((joinFullObj N n σ hσ).obj.left ⊗ sharp.obj (Δ[1] : SSet.{u})).marked →
        e ≫ f₀ ∈ W.obj.left.marked := by
    intro e he
    obtain ⟨he₁, he₂⟩ := (MarkedSSet.mem_tensorObj_marked_iff
      (joinFullObj N n σ hσ).obj.left (sharp.obj (Δ[1] : SSet.{u})) e).1 he
    have hex : ∃ a ∈ (joinBoundaryObj N n σ hσ).obj.left.marked,
        a ≫ simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) = e ≫ fst _ _ := by
      rcases he₁ with ⟨i, hi⟩ | ⟨v, hv⟩
      · let leg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := discreteConeLeg i
        exact ⟨leg ≫ boundaryTipMap n D, Or.inl ⟨i, rfl⟩,
          (Category.assoc _ _ _).trans ((congrArg (leg ≫ ·)
            (boundaryTipMap_comp_ι n D)).trans hi)⟩
      · obtain ⟨a, ha⟩ := joinBoundary_surjective_zero n D v
        exact ⟨SSet.const a, Or.inr ⟨a, rfl⟩, (SSet.const_comp a _).trans (ha.symm ▸ hv)⟩
    obtain ⟨a, ha, hae⟩ := hex
    have heq : e = lift a (e ≫ snd _ _) ≫
        (simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ⊗ₘ 𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [hae]
      · simp
    rw [heq, Category.assoc, hfg']
    exact g.hom.left.map_mem ((MarkedSSet.mem_tensorObj_marked_iff
      (joinBoundaryObj N n σ hσ).obj.left (sharp.obj (Δ[1] : SSet.{u})) _).2
      ⟨by erw [lift_fst]; exact ha, by erw [lift_snd]; exact he₂⟩)
  refine ⟨ObjectProperty.homMk (Over.homMk ⟨f₀, hmarked⟩ (MarkedSSet.hom_ext hfY)),
    MarkedOver.hom_ext ?_, MarkedOver.hom_ext hfg'⟩
  change (𝟙 _ ⊗ₘ j.hom.left.hom) ≫ f₀ = f₀
  rw [hjhom, id_tensorHom_id, Category.id_comp]

private theorem exists_extension_boxMap_joinBoundaryIncl {W : ProdOp.{u}} (hW : TestObject W)
    (N : FinitePointed.{u}) (n : ℕ)
    (σ : simplicialJoin (Δ[n + 1] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
      FinitePointed.nerve.{u})
    (hσ : atTip (n + 1) _ ≫ σ = inertCone N)
    (C : POp.{u}) (g : box (joinBoundaryObj N n σ hσ) C ⟶ W) :
    ∃ l : box (joinFullObj N n σ hσ) C ⟶ W,
      boxMap (joinBoundaryIncl N n σ hσ) (𝟙 C) ≫ l = g := by
  refine exists_extension_boxMap_of_generators (joinBoundaryIncl N n σ hσ) W
    (fun {X Y} j hj f g hfg ↦ ?_) C g
  rcases cases_cofibrationGenerators j hj with
    ⟨m, hX, hY, hjEq⟩ | ⟨hX, hY, hjEq⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact exists_extension_boxMap_joinBoundaryIncl_flat_zero hW N n σ hσ j hX hY hjEq f g
    · exact exists_extension_boxMap_joinBoundaryIncl_flat_pos hW N n σ hσ j m hm hX hY hjEq f g hfg
  · exact exists_extension_boxMap_joinBoundaryIncl_edge N n σ hσ j hX hY hjEq f g hfg

/-! ### Converting joined boundary extensions into `HasMarkedLimits` -/

private noncomputable def joinSuccIso (n : ℕ) (D : SSet.{u}) :
    simplicialJoin (Δ[n + 1] : SSet.{u}) D ≅
      simplicialJoin (Δ[n] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) D) :=
  simplicialJoinBifunctor.mapIso ((Fibrations.pointJoinIso.{u} n).symm.prod (Iso.refl D)) ≪≫
    simplicialJoinAssocIso Δ[n] Δ[0] D

private theorem atTip_comp_joinSuccIso_hom (n : ℕ) (D : SSet.{u}) :
    atTip (n + 1) D ≫ (joinSuccIso n D).hom =
      simplicialJoinInr (Δ[n] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) D) := by
  let e₀ : simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ≅ Δ[n + 1] := Fibrations.pointJoinIso.{u} n
  have h0 : (SSet.const (vertex (n + 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) ≫ e₀.inv =
      simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    exact (HigherToposTheory.simplicialJoinInr_stdIso n).symm
  change simplicialJoinBifunctor.map ((SSet.const (vertex (n + 1)) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 D) ≫
    simplicialJoinBifunctor.map (e₀.inv ×ₘ 𝟙 D) ≫ (simplicialJoinAssocIso Δ[n] Δ[0] D).hom = _
  rw [← Functor.map_comp_assoc, prod_comp, Category.id_comp, h0]
  exact HigherToposTheory.mapInr_simplicialJoinAssocIso_hom Δ[n] Δ[0] D

private theorem exists_joinBoundary_pushout (n : ℕ) (D : SSet.{u}) :
    ∃ (α : simplicialJoin (∂Δ[n] : SSet.{u}) Δ[0] ⟶ ∂Δ[n + 1])
      (β : (Δ[n] : SSet.{u}) ⟶ ∂Δ[n + 1]),
      IsPushout
        (simplicialJoinBifunctor.map (simplicialJoinInl (∂Δ[n] : SSet.{u}) Δ[0] ×ₘ 𝟙 D))
        (simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 D))
        (simplicialJoinBifunctor.map (α ×ₘ 𝟙 D))
        (simplicialJoinBifunctor.map (β ×ₘ 𝟙 D)) ∧
      (simplicialJoinBifunctor.map (α ×ₘ 𝟙 D) ≫
        simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ (joinSuccIso n D).hom =
        (simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] D).hom ≫
          simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (simplicialJoin Δ[0] D))) ∧
      (simplicialJoinBifunctor.map (β ×ₘ 𝟙 D) ≫
        simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ (joinSuccIso n D).hom =
        simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ simplicialJoinInr Δ[0] D)) ∧
      (simplicialJoinInr (∂Δ[n] : SSet.{u}) Δ[0] ≫ α = SSet.const (boundaryLastVertex n)) := by
  obtain ⟨α, β, po, hα, hβ⟩ := Fibrations.exists_boundary_pushout.{u} n
  let e₀ : simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ≅ Δ[n + 1] := Fibrations.pointJoinIso.{u} n
  let J_D : SSet.{u} ⥤ SSet.{u} := simplicialJoinUnderRight D ⋙ Under.forget D
  have : PreservesColimitsOfShape WalkingSpan (simplicialJoinUnderRight D) :=
    (simplicialJoinUnderRightAdjunction D).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : PreservesColimitsOfShape WalkingSpan J_D := comp_preservesColimitsOfShape _ _
  refine ⟨α, β, po.map J_D, ?_, ?_, ?_⟩
  · rw [← Category.assoc, HigherToposTheory.simplicialJoin_map_comp_map, Category.id_comp, hα]
    change simplicialJoinBifunctor.map
        ((simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ e₀.hom) ×ₘ 𝟙 D) ≫
        simplicialJoinBifunctor.map (e₀.inv ×ₘ 𝟙 D) ≫ (simplicialJoinAssocIso Δ[n] Δ[0] D).hom = _
    rw [← Category.assoc, HigherToposTheory.simplicialJoin_map_comp_map, Category.id_comp,
      Category.assoc, e₀.hom_inv_id, Category.comp_id]
    have hnat := HigherToposTheory.simplicialJoinAssocIso_naturality
      (boundary n).ι (𝟙 (Δ[0] : SSet.{u})) (𝟙 D)
    rwa [HigherToposTheory.simplicialJoin_map_id] at hnat
  · rw [← Category.assoc, HigherToposTheory.simplicialJoin_map_comp_map, Category.id_comp, hβ,
      ← LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base n]
    change simplicialJoinBifunctor.map ((simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ e₀.hom) ×ₘ 𝟙 D) ≫
        simplicialJoinBifunctor.map (e₀.inv ×ₘ 𝟙 D) ≫ (simplicialJoinAssocIso Δ[n] Δ[0] D).hom = _
    rw [← Category.assoc, HigherToposTheory.simplicialJoin_map_comp_map, Category.id_comp,
      Category.assoc, e₀.hom_inv_id, Category.comp_id]
    exact HigherToposTheory.mapInl_simplicialJoinAssocIso_hom Δ[n] Δ[0] D
  · apply (cancel_mono (boundary (n + 1)).ι).mp
    rw [Category.assoc, hα, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    change simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫
        (HigherToposTheory.simplicialJoinStdIso n 0).hom =
      SSet.const (boundaryLastVertex n) ≫ (boundary (n + 1)).ι
    rw [HigherToposTheory.simplicialJoinInr_stdIso]
    rfl

private theorem hasMarkedLimits_of_joinBoundaryExt {Y : POp.{u}} (N : FinitePointed.{u})
    (H : ∀ (n : ℕ)
      (σ : simplicialJoin (Δ[n + 1] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
        FinitePointed.nerve.{u})
      (hσ : atTip (n + 1) _ ≫ σ = inertCone N)
      (a : joinBoundaryObj N n σ hσ ⟶ Y),
      ∃ l : joinFullObj N n σ hσ ⟶ Y, joinBoundaryIncl N n σ hσ ≫ l = a) :
    HasMarkedLimits (inertCone N) ((isTerminalBase const_mem_inertEdges).from Y) := by
  let D := nerve (Discrete (ULift.{u} (Fin N.arity)))
  intro c hc
  rw [isRelativeLimitDiagram_iff, HigherToposTheory.trivialKanFibrations_iff]
  intro n
  refine ⟨fun {x y} sq ↦ ?_⟩
  refine JoinLiftingProblem.hasLift_of_ofOvercategory sq ?_
  let P := JoinLiftingProblem.ofOvercategory sq
  let yHom : Y.obj.left.obj ⟶ FinitePointed.nerve.{u} := Y.obj.hom.hom
  let pLeft : simplicialJoin (∂Δ[n] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) D) ⟶
      Y.obj.left.obj := P.left
  let pRight : simplicialJoin (Δ[n] : SSet.{u}) D ⟶ Y.obj.left.obj := P.right
  let pBase : simplicialJoin (Δ[n] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) D) ⟶
      FinitePointed.nerve.{u} := P.base
  let c₀ : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ Y.obj.left.obj := c
  have hc1 : c₀ ≫ yHom = inertCone N := hc.1
  have hPw : simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 D) ≫ pRight =
      simplicialJoinBifunctor.map (𝟙 (∂Δ[n] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) D) ≫
        pLeft := P.w
  have hPwL : pLeft ≫ yHom =
      simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (simplicialJoin (Δ[0] : SSet.{u}) D)) ≫
        pBase := by
    have h : pLeft ≫ ((isTerminalBase const_mem_inertEdges).from Y).hom.left.hom =
        simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (simplicialJoin (Δ[0] : SSet.{u}) D)) ≫
          pBase := P.w_left.symm
    rw [hom_base] at h
    exact h
  have hPwR : pRight ≫ yHom =
      simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) D) ≫
        pBase := by
    have h : pRight ≫ ((isTerminalBase const_mem_inertEdges).from Y).hom.left.hom =
        simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) D) ≫
          pBase := P.w_right.symm
    rw [hom_base] at h
    exact h
  have hPc : simplicialJoinInr (∂Δ[n] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) D) ≫ pLeft =
      c₀ := JoinLiftingProblem.inr_ofOvercategory_left sq
  let e := joinSuccIso n D
  obtain ⟨α, β, poD, hα_compat, hβ_compat, htip_α⟩ := exists_joinBoundary_pushout n D
  let a₁ : simplicialJoin (simplicialJoin (∂Δ[n] : SSet.{u}) Δ[0]) D ⟶ Y.obj.left.obj :=
    (simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] D).hom ≫ pLeft
  have ha₁₂ : simplicialJoinBifunctor.map (simplicialJoinInl (∂Δ[n] : SSet.{u}) Δ[0] ×ₘ 𝟙 D) ≫ a₁ =
      simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 D) ≫ pRight := by
    dsimp only [a₁]
    rw [← Category.assoc, HigherToposTheory.mapInl_simplicialJoinAssocIso_hom]
    exact hPw.symm
  let a₀ : simplicialJoin (∂Δ[n + 1] : SSet.{u}) D ⟶ Y.obj.left.obj :=
    poD.desc a₁ pRight ha₁₂
  have ha₀_α : simplicialJoinBifunctor.map (α ×ₘ 𝟙 D) ≫ a₀ = a₁ := poD.inl_desc _ _ _
  have ha₀_β : simplicialJoinBifunctor.map (β ×ₘ 𝟙 D) ≫ a₀ = pRight := poD.inr_desc _ _ _
  have hσ : atTip (n + 1) D ≫ e.hom ≫ pBase = inertCone N := by
    rw [← Category.assoc, atTip_comp_joinSuccIso_hom]
    have h2 : simplicialJoinInr (∂Δ[n] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) D) ≫
        simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (simplicialJoin (Δ[0] : SSet.{u}) D)) =
        simplicialJoinInr (Δ[n] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) D) :=
      (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
    rw [← h2, Category.assoc, ← hPwL, ← Category.assoc, hPc, hc1]
  have htip_a₀ : boundaryTipMap n D ≫ a₀ = c₀ := by
    have h1 : boundaryTipMap n D =
        simplicialJoinBifunctor.map (simplicialJoinInr (∂Δ[n] : SSet.{u}) Δ[0] ×ₘ 𝟙 D) ≫
          simplicialJoinBifunctor.map (α ×ₘ 𝟙 D) := by
      rw [HigherToposTheory.simplicialJoin_map_comp_map, Category.id_comp, htip_α]
    rw [h1, Category.assoc, ha₀_α]
    dsimp only [a₁]
    rw [← Category.assoc, HigherToposTheory.mapInr_simplicialJoinAssocIso_hom, hPc]
  have ha₀w : a₀ ≫ yHom =
      simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ (e.hom ≫ pBase) := by
    apply poD.hom_ext
    · rw [reassoc_of% ha₀_α, reassoc_of% hα_compat]
      dsimp only [a₁]
      rw [Category.assoc, hPwL]
    · rw [reassoc_of% ha₀_β, reassoc_of% hβ_compat]
      exact hPwR
  let aObj : joinBoundaryObj N n (e.hom ≫ pBase) hσ ⟶ Y :=
    ObjectProperty.homMk (Over.homMk
      { hom := a₀
        map_mem := by
          rintro _ (⟨i, rfl⟩ | ⟨x, rfl⟩)
          · let leg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) D := discreteConeLeg i
            change (leg ≫ boundaryTipMap n D) ≫ a₀ ∈ Y.obj.left.marked
            rw [Category.assoc, htip_a₀]
            exact hc.2 i
          · rw [SSet.const_comp]; exact Y.obj.left.const_mem _ }
      (MarkedSSet.hom_ext ha₀w))
  obtain ⟨lObj, hlObj⟩ := H n (e.hom ≫ pBase) hσ aObj
  have hl_left : simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ lObj.hom.left.hom =
      a₀ := congrArg (·.hom.left.hom) hlObj
  have hl_comp : lObj.hom.left.hom ≫ yHom = e.hom ≫ pBase := hom_comp lObj
  refine ⟨e.inv ≫ lObj.hom.left.hom, ?_, ?_, ?_⟩
  · change simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (simplicialJoin (Δ[0] : SSet.{u}) D)) ≫
        e.inv ≫ lObj.hom.left.hom = pLeft
    apply (cancel_epi (simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] D).hom).mp
    rw [← Category.assoc, ← hα_compat, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      hl_left, ha₀_α]
  · change simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ simplicialJoinInr Δ[0] D) ≫
        e.inv ≫ lObj.hom.left.hom = pRight
    rw [← hβ_compat, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hl_left, ha₀_β]
  · change (e.inv ≫ lObj.hom.left.hom) ≫ ((isTerminalBase const_mem_inertEdges).from Y).hom.left.hom =
        pBase
    rw [hom_base]
    change (e.inv ≫ lObj.hom.left.hom) ≫ yHom = pBase
    rw [Category.assoc, hl_comp, Iso.inv_hom_id_assoc]

/-! ### Smash functors, enriched right adjoints, and preservation of marked ∞-operads -/

section SmashFunctors

variable (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
  {h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity)}
  (ha : Action F h)

/-- Right tensoring with a fixed ∞-preoperad `C` over `F`. -/
@[expose] public def preoperadRightFunctor (C : POp.{u}) : POp.{u} ⥤ POp.{u} where
  obj X := preoperadProductOver F (fun f g hf hg ↦ isInert_map_of_smash F h ha f g hf hg) X C
  map f := preoperadProductMap F (fun f g hf hg ↦ isInert_map_of_smash F h ha f g hf hg) f (𝟙 C)
  map_id X := MarkedOver.hom_ext (id_tensorHom_id X.obj.left.obj C.obj.left.obj)
  map_comp f g := MarkedOver.hom_ext (by
    change (f.hom.left.hom ≫ g.hom.left.hom) ⊗ₘ 𝟙 C.obj.left.obj =
      (f.hom.left.hom ⊗ₘ 𝟙 C.obj.left.obj) ≫ (g.hom.left.hom ⊗ₘ 𝟙 C.obj.left.obj)
    rw [tensorHom_comp_tensorHom, Category.id_comp])

/-- Left tensoring with a fixed ∞-preoperad `C` over `F`. -/
@[expose] public def preoperadLeftFunctor (C : POp.{u}) : POp.{u} ⥤ POp.{u} where
  obj X := preoperadProductOver F (fun f g hf hg ↦ isInert_map_of_smash F h ha f g hf hg) C X
  map f := preoperadProductMap F (fun f g hf hg ↦ isInert_map_of_smash F h ha f g hf hg) (𝟙 C) f
  map_id X := MarkedOver.hom_ext (id_tensorHom_id C.obj.left.obj X.obj.left.obj)
  map_comp f g := MarkedOver.hom_ext (by
    change 𝟙 C.obj.left.obj ⊗ₘ (f.hom.left.hom ≫ g.hom.left.hom) =
      (𝟙 C.obj.left.obj ⊗ₘ f.hom.left.hom) ≫ (𝟙 C.obj.left.obj ⊗ₘ g.hom.left.hom)
    rw [tensorHom_comp_tensorHom, Category.id_comp])

/-- Right tensoring with `C` admits a right adjoint. -/
public theorem isLeftAdjoint_preoperadRightFunctor (C : POp.{u}) :
    (preoperadRightFunctor F ha C).IsLeftAdjoint :=
  MarkedOver.isLeftAdjoint_of_forgetBase_iso const_mem_inertEdges const_mem_inertEdges
    (preoperadRightFunctor F ha C) (tensorRight C.obj.left)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Left tensoring with `C` admits a right adjoint. -/
public theorem isLeftAdjoint_preoperadLeftFunctor (C : POp.{u}) :
    (preoperadLeftFunctor F ha C).IsLeftAdjoint :=
  MarkedOver.isLeftAdjoint_of_forgetBase_iso const_mem_inertEdges const_mem_inertEdges
    (preoperadLeftFunctor F ha C) (tensorLeft C.obj.left)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The canonical simplicial tensor strength of right tensoring with `C`. -/
public def preoperadRightStrength (C : POp.{u}) :
    MarkedOver.TensorStrength (preoperadRightFunctor F ha C) :=
  MarkedOver.rightStrength (preoperadRightFunctor F ha C) C.obj.left (fun _ ↦ Iso.refl _)
    (fun f ↦ by
      change 𝟙 _ ≫ (f.hom.left ⊗ₘ 𝟙 C.obj.left) = (f.hom.left ▷ C.obj.left) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, tensorHom_id])

/-- The canonical simplicial tensor strength of left tensoring with `C`. -/
public def preoperadLeftStrength (C : POp.{u}) :
    MarkedOver.TensorStrength (preoperadLeftFunctor F ha C) :=
  MarkedOver.rightStrength (preoperadLeftFunctor F ha C) C.obj.left
    (fun X ↦ β_ X.obj.left C.obj.left)
    (fun f ↦ by
      change (β_ _ _).hom ≫ (𝟙 C.obj.left ⊗ₘ f.hom.left) = (f.hom.left ▷ C.obj.left) ≫ (β_ _ _).hom
      rw [id_tensorHom, BraidedCategory.braiding_naturality_left])

/-- Maps out of `preoperadProductOver F hF A B` into `Z` correspond to maps `box A B ⟶ pull F Z`. -/
private def prodPullEquiv (A B Z : POp.{u}) :
    (preoperadProductOver F (fun f g hf hg ↦ isInert_map_of_smash F h ha f g hf hg) A B ⟶ Z) ≃
      (box A B ⟶ pull F Z) where
  toFun f := by
    have hf : f.hom.left.hom ≫ Z.obj.hom.hom = (box A B).obj.hom.hom ≫ baseMap F := hom_comp f
    refine ObjectProperty.homMk (Over.homMk ⟨pullback.lift _ _ hf, ?_⟩
      (MarkedSSet.hom_ext (pullback.lift_snd _ _ hf)))
    intro e he
    change ((e ≫ pullback.lift _ _ hf) ≫ pullback.fst _ _ ∈ Z.obj.left.marked) ∧
      ((e ≫ pullback.lift _ _ hf) ≫ pullback.snd _ _ ∈ productEdges)
    erw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_snd]
    exact ⟨f.hom.left.map_mem he, (box A B).property _ he⟩
  invFun g := ObjectProperty.homMk (Over.homMk
    (g.hom.left ≫ ⟨pullback.fst _ _, fun he ↦ he.1⟩) (MarkedSSet.hom_ext (by
      change (g.hom.left.hom ≫ pullback.fst Z.obj.hom.hom (baseMap F)) ≫ Z.obj.hom.hom =
        (box A B).obj.hom.hom ≫ baseMap F
      erw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ baseMap F) (hom_comp g))))
  left_inv f := MarkedOver.hom_ext (pullback.lift_fst _ _ _)
  right_inv g := by
    apply MarkedOver.hom_ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (hom_comp g).symm

private theorem prodPullEquiv_natural {A A' B B' Z : POp.{u}} (i : A ⟶ A') (j : B ⟶ B')
    (f : preoperadProductOver F (fun f g hf hg ↦ isInert_map_of_smash F h ha f g hf hg) A' B' ⟶ Z) :
    boxMap i j ≫ prodPullEquiv F ha A' B' Z f =
      prodPullEquiv F ha A B Z
        (preoperadProductMap F (fun f g hf hg ↦ isInert_map_of_smash F h ha f g hf hg) i j ≫ f) := by
  apply MarkedOver.hom_ext
  apply pullback.hom_ext
  · change ((i.hom.left.hom ⊗ₘ j.hom.left.hom) ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ =
      pullback.lift _ _ _ ≫ pullback.fst _ _
    erw [Category.assoc, pullback.lift_fst, pullback.lift_fst]; rfl
  · change ((i.hom.left.hom ⊗ₘ j.hom.left.hom) ≫ pullback.lift _ _ _) ≫ pullback.snd _ _ =
      pullback.lift _ _ _ ≫ pullback.snd _ _
    erw [Category.assoc, pullback.lift_snd, pullback.lift_snd, tensorHom_comp_tensorHom,
      hom_comp, hom_comp]
    rfl

private theorem isMarkedOperad_of_extensions {Y : POp.{u}}
    (hAnod : ∀ {A B : POp.{u}} (i : A ⟶ B), leftMarkedAnodyneOver inertEdges i →
      ∀ a : A ⟶ Y, ∃ l : B ⟶ Y, i ≫ l = a)
    (hCone : ∀ (N : FinitePointed.{u}) (a : discreteObj N ⟶ Y),
      ∃ l : coneObj N ⟶ Y, coneIncl N ≫ l = a)
    (hLim : ∀ (N : FinitePointed.{u}) (n : ℕ)
      (σ : simplicialJoin (Δ[n + 1] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶
        FinitePointed.nerve.{u})
      (hσ : atTip (n + 1) _ ≫ σ = inertCone N)
      (a : joinBoundaryObj N n σ hσ ⟶ Y),
      ∃ l : joinFullObj N n σ hσ ⟶ Y, joinBoundaryIncl N n σ hσ ≫ l = a) :
    IsMarkedOperad Y := by
  have : HasTerminal POp.{u} := (isTerminalBase const_mem_inertEdges).hasTerminal
  have hloc : IsLocal (leftMarkedAnodyneOver inertEdges) Y := by
    rw [isLocal_leftMarkedAnodyneOver_iff const_mem_inertEdges
      ((isTerminalBase const_mem_inertEdges).from Y)]
    intro A B i hi
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨l, hl⟩ := hAnod i hi a
    exact ⟨⟨⟨l, hl, (isTerminalBase const_mem_inertEdges).hom_ext _ _⟩⟩⟩
  obtain ⟨hiY, hmY, h₁⟩ := isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.1 hloc
  have : InnerFibration Y.obj.hom.hom := hiY
  have : Y.obj.left.obj.Quasicategory := quasicategory_of_innerFibration Y.obj.hom.hom
  have h₂ : HasSegalMappingSpaces Y.obj.hom.hom :=
    (hasMarkedLimits_inertCone_iff hmY).1 fun N ↦ hasMarkedLimits_of_joinBoundaryExt N (hLim N)
  have h₃ : HasSegalObjects Y.obj.hom.hom :=
    (liftsMarkedCones_inertCone_iff hmY).1 fun N z c' hc' hz ↦ by
      have hc'd : c' = inertCone N := (Category.comp_id _).symm.trans hc'.1
      subst hc'd
      have hzw : z ≫ Y.obj.hom.hom = simplicialLeftConeDiagram.app _ ≫ inertCone N := by
        rw [← hom_base]
        exact hz
      let a : discreteObj N ⟶ Y :=
        ObjectProperty.homMk (Over.homMk
          { hom := z
            map_mem := by
              rintro _ ⟨x, rfl⟩
              change SSet.const x ≫ z ∈ Y.obj.left.marked
              rw [SSet.const_comp]
              exact Y.obj.left.const_mem _ }
          (MarkedSSet.hom_ext hzw))
      obtain ⟨l, hl⟩ := hCone N a
      refine ⟨l.hom.left.hom, ⟨hom_comp l, fun i ↦ l.hom.left.map_mem (Or.inl ⟨i, rfl⟩)⟩,
        congrArg (·.hom.left.hom) hl, ?_⟩
      change l.hom.left.hom ≫ ((isTerminalBase const_mem_inertEdges).from Y).hom.left.hom =
        inertCone N
      rw [hom_base]
      exact hom_comp l
  exact ⟨inferInstance, ⟨h₁, h₂, h₃⟩, hmY⟩

/-- The right adjoint of right tensoring with any `C : POp` preserves marked ∞-operads. -/
public theorem isMarkedOperad_rightAdjoint_preoperadRight (C : POp.{u})
    {R : POp.{u} ⥤ POp.{u}} (adj : preoperadRightFunctor F ha C ⊣ R)
    {Z : POp.{u}} (hZ : IsMarkedOperad Z) : IsMarkedOperad (R.obj Z) := by
  have hW : TestObject (pull F Z) := pull_test ha hZ
  have extOf : ∀ {A B : POp.{u}} (i : A ⟶ B),
      (∀ g : box A C ⟶ pull F Z, ∃ l : box B C ⟶ pull F Z, boxMap i (𝟙 C) ≫ l = g) →
        ∀ a : A ⟶ R.obj Z, ∃ l : B ⟶ R.obj Z, i ≫ l = a := by
    intro A B i hbox a
    obtain ⟨l, hl⟩ := hbox (prodPullEquiv F ha A C Z ((adj.homEquiv A Z).symm a))
    refine ⟨adj.homEquiv B Z ((prodPullEquiv F ha B C Z).symm l), ?_⟩
    apply (adj.homEquiv A Z).symm.injective
    rw [adj.homEquiv_naturality_left_symm]
    erw [Equiv.symm_apply_apply]
    apply (prodPullEquiv F ha A C Z).injective
    erw [← prodPullEquiv_natural F ha i (𝟙 C), Equiv.apply_symm_apply]
    exact hl
  refine isMarkedOperad_of_extensions (fun i hi ↦ extOf i fun g ↦ ?_)
    (fun N ↦ extOf (coneIncl N) (exists_extension_boxMap_coneIncl hW N C))
    (fun N n σ hσ ↦ extOf (joinBoundaryIncl N n σ hσ)
      (exists_extension_boxMap_joinBoundaryIncl hW N n σ hσ C))
  have hboxAnod : leftMarkedAnodyneOver productEdges (boxMap i (𝟙 C)) :=
    HigherAlgebra.leftMarkedAnodyne_whiskerRight hi C.obj.left
  have sq : CommSq g (boxMap i (𝟙 C)) ((isTerminalBase productEdges_const).from (pull F Z))
      ((isTerminalBase productEdges_const).from _) :=
    ⟨(isTerminalBase productEdges_const).hom_ext _ _⟩
  have : HasLiftingProperty (boxMap i (𝟙 C)) ((isTerminalBase productEdges_const).from (pull F Z)) :=
    hW.1 _ hboxAnod
  exact ⟨sq.lift, sq.fac_left⟩

/-- The right adjoint of left tensoring with any `C : POp` preserves marked ∞-operads. -/
public theorem isMarkedOperad_rightAdjoint_preoperadLeft (C : POp.{u})
    {R : POp.{u} ⥤ POp.{u}} (adj : preoperadLeftFunctor F ha C ⊣ R)
    {Z : POp.{u}} (hZ : IsMarkedOperad Z) : IsMarkedOperad (R.obj Z) := by
  have hW : TestObject (swapProdOp (pull F Z)) := testObject_swap (pull_test ha hZ)
  have extOf : ∀ {A B : POp.{u}} (i : A ⟶ B),
      (∀ g : box A C ⟶ swapProdOp (pull F Z),
        ∃ l : box B C ⟶ swapProdOp (pull F Z), boxMap i (𝟙 C) ≫ l = g) →
        ∀ a : A ⟶ R.obj Z, ∃ l : B ⟶ R.obj Z, i ≫ l = a := by
    intro A B i hbox a
    let g₀ := prodPullEquiv F ha C A Z ((adj.homEquiv A Z).symm a)
    obtain ⟨l, hl⟩ := hbox (boxSwapEquiv A C (pull F Z) g₀)
    refine ⟨adj.homEquiv B Z ((prodPullEquiv F ha C B Z).symm
      ((boxSwapEquiv B C (pull F Z)).symm l)), ?_⟩
    apply (adj.homEquiv A Z).symm.injective
    rw [adj.homEquiv_naturality_left_symm]
    erw [Equiv.symm_apply_apply]
    apply (prodPullEquiv F ha C A Z).injective
    erw [← prodPullEquiv_natural F ha (𝟙 C) i, Equiv.apply_symm_apply]
    apply (boxSwapEquiv A C (pull F Z)).injective
    rw [← boxSwapEquiv_natural i (pull F Z), Equiv.apply_symm_apply]
    exact hl
  refine isMarkedOperad_of_extensions (fun i hi ↦ extOf i fun g ↦ ?_)
    (fun N ↦ extOf (coneIncl N) (exists_extension_boxMap_coneIncl hW N C))
    (fun N n σ hσ ↦ extOf (joinBoundaryIncl N n σ hσ)
      (exists_extension_boxMap_joinBoundaryIncl hW N n σ hσ C))
  have hboxAnod : leftMarkedAnodyneOver productEdges (boxMap i (𝟙 C)) :=
    HigherAlgebra.leftMarkedAnodyne_whiskerRight hi C.obj.left
  have sq : CommSq g (boxMap i (𝟙 C)) ((isTerminalBase productEdges_const).from _)
      ((isTerminalBase productEdges_const).from _) :=
    ⟨(isTerminalBase productEdges_const).hom_ext _ _⟩
  have : HasLiftingProperty (boxMap i (𝟙 C)) ((isTerminalBase productEdges_const).from _) :=
    hW.1 _ hboxAnod
  exact ⟨sq.lift, sq.fac_left⟩

/-- A simplicially enriched adjunction transfers `simplicialGeometricWeakEquivalences` on
mapping-space precomposition from the right adjoint to the left adjoint. -/
private theorem precomp_weakEquivalence_of_enrichedAdj {L : POp.{u} ⥤ POp.{u}}
    {G : EnrichedFunctor SSet.{u} POp.{u} POp.{u}} (adj : L ⊣ enrichedUnderlying G)
    (hiso : ∀ X Y : POp.{u}, IsIso (G.map (L.obj X) Y ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app X) (G.obj Y)))
    {A B : POp.{u}} (f : A ⟶ B) (Z : POp.{u})
    (hf : simplicialGeometricWeakEquivalences (precomp f (G.obj Z))) :
    simplicialGeometricWeakEquivalences (precomp (L.map f) Z) := by
  have := hiso A Z
  have := hiso B Z
  refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (asIso (G.map (L.obj B) Z ≫ eHomWhiskerRight SSet.{u} (adj.unit.app B) (G.obj Z)))
      (asIso (G.map (L.obj A) Z ≫ eHomWhiskerRight SSet.{u} (adj.unit.app A) (G.obj Z))) ?_)).2 hf
  have hg : eHomWhiskerRight SSet.{u} (L.map f) Z ≫ G.map (L.obj A) Z =
      G.map (L.obj B) Z ≫
        eHomWhiskerRight SSet.{u} ((enrichedUnderlying G).map (L.map f)) (G.obj Z) := by
    simp only [eHomWhiskerRight, Category.assoc, G.map_comp, tensorHom_def]
    rw [← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
    simp only [leftUnitor_inv_naturality_assoc, Equiv.apply_symm_apply]
  change (G.map (L.obj B) Z ≫ eHomWhiskerRight SSet.{u} (adj.unit.app B) (G.obj Z)) ≫
      precomp f (G.obj Z) =
    precomp (L.map f) Z ≫ G.map (L.obj A) Z ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app A) (G.obj Z)
  rw [precomp, precomp, ← Category.assoc (eHomWhiskerRight _ (L.map f) Z), hg,
    Category.assoc, Category.assoc, ← eHomWhiskerRight_comp, ← eHomWhiskerRight_comp]
  exact congrArg (G.map (L.obj B) Z ≫ eHomWhiskerRight SSet.{u} · (G.obj Z)) (adj.unit.naturality f)

/-- Right tensoring with any ∞-preoperad `C` preserves weak equivalences of ∞-preoperads. -/
public theorem simplicialGeometricWeakEquivalences_precomp_preoperadProductMap_left
    {A B : POp.{u}} (f : A ⟶ B) (C : POp.{u})
    (hf : ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))
    (Z : POp.{u}) (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences
      (precomp (preoperadProductMap F (fun f g hf hg ↦ isInert_map_of_smash F h ha f g hf hg)
        f (𝟙 C)) Z) := by
  let := isLeftAdjoint_preoperadRightFunctor F ha C
  let adj := Adjunction.ofIsLeftAdjoint (preoperadRightFunctor F ha C)
  let s := preoperadRightStrength F ha C
  exact precomp_weakEquivalence_of_enrichedAdj (s.enrichedAdjunction adj) (s.comparison_isIso adj)
    f Z (hf _ (isMarkedOperad_rightAdjoint_preoperadRight F ha C (s.enrichedAdjunction adj) hZ))

/-- Left tensoring with any ∞-preoperad `C` preserves weak equivalences of ∞-preoperads. -/
public theorem simplicialGeometricWeakEquivalences_precomp_preoperadProductMap_right
    {A B : POp.{u}} (f : A ⟶ B) (C : POp.{u})
    (hf : ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))
    (Z : POp.{u}) (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences
      (precomp (preoperadProductMap F (fun f g hf hg ↦ isInert_map_of_smash F h ha f g hf hg)
        (𝟙 C) f) Z) := by
  let := isLeftAdjoint_preoperadLeftFunctor F ha C
  let adj := Adjunction.ofIsLeftAdjoint (preoperadLeftFunctor F ha C)
  let s := preoperadLeftStrength F ha C
  exact precomp_weakEquivalence_of_enrichedAdj (s.enrichedAdjunction adj) (s.comparison_isIso adj)
    f Z (hf _ (isMarkedOperad_rightAdjoint_preoperadLeft F ha C (s.enrichedAdjunction adj) hZ))

private theorem mono_tensorHom_id_right {X Y Z : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Mono (f ⊗ₘ 𝟙 Z) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro a b hab
  change (f.app n a.1, a.2) = (f.app n b.1, b.2) at hab
  rcases Prod.mk.inj hab with ⟨h1, h2⟩
  exact Prod.ext ((mono_iff_injective (f.app n)).1 inferInstance h1) h2

/-- Right tensoring with any ∞-preoperad `C` is a left Quillen functor for any model structure on
`POp` whose cofibrations are the monomorphisms and whose weak equivalences are detected by
mapping spaces into marked ∞-operads. -/
public theorem isQuillenAdjunction_preoperadRightFunctor [ModelCategory POp.{u}]
    (hC : ∀ ⦃X Y : POp.{u}⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom)
    (hW : ∀ ⦃X Y : POp.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
      ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))
    (C : POp.{u}) {R : POp.{u} ⥤ POp.{u}} (adj : preoperadRightFunctor F ha C ⊣ R) :
    IsQuillenAdjunction adj where
  map_cofibration X Y f hf := by
    rw [← cofibration_iff, hC] at hf ⊢
    exact mono_tensorHom_id_right f.hom.left.hom
  map_trivialCofibration X Y f hf := by
    rw [mem_trivialCofibrations_iff] at hf ⊢
    refine ⟨(hC _).2 ?_, (hW _).2 ?_⟩
    · have : Mono f.hom.left.hom := (hC f).1 hf.1
      exact mono_tensorHom_id_right f.hom.left.hom
    · exact simplicialGeometricWeakEquivalences_precomp_preoperadProductMap_left F ha f C
        ((hW f).1 hf.2)

end SmashFunctors

end

end HigherAlgebra.Operad
