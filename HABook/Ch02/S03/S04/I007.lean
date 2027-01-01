module

public import HASpec.Ch02.S03.S04.I007
import HABook.Ch02.S03.S04.I006
import HigherToposTheory.Chapter1.EquivalenceCore
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.KappaContinuity

open CategoryTheory HomotopicalAlgebra HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

/-- Higher Algebra, Lemma 2.3.4.7, pp. 277–278. Extend the cone across an
anodyne inclusion into a Kan complex, then restrict along the composite. -/
public theorem HABook.weakEquivalenceOfShapesColimit :
    HASpec.WeakEquivalenceOfShapesColimit.{u} := by
  intro X Y f hf C _ p hp he
  let d : Y ⟶ C := simplicialRightConeDiagram.app Y ≫ p
  obtain ⟨g, hg⟩ := exists_lift_equivalenceCore_of_forall_isIso_edge d (by
    intro e
    have h := he (SSet.yonedaEquiv.symm e)
    unfold IsEquivalenceEdge at h
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h)
  have := hasSimplicialFunctorialFactorizations.{u}.1
  let F := MorphismProperty.factorizationData SSet.anodyneExtensions (fibrations SSet.{u}) g
  have : (SSet.equivalenceCore C : SSet.{u}).KanComplex := equivalenceCore_kanComplex C
  have : Fibration F.p := (fibration_iff _).2 F.hp
  have hZ : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hi := simplicialGeometricWeakEquivalences_of_anodyneExtensions F.hi
  have hcof := HABook.leftCofinalIntoKanOfWeakEquivalence Y F.Z F.i hi hZ
  have : Mono F.i := anodyneExtensions_le_monomorphisms _ F.hi
  have ha := (isCofinal_iff_isRightAnodyne_of_mono F.i).1 hcof
  -- Transpose the cone at its apex to obtain the top of the lifting square.
  let c := simplicialJoinInr Y Δ[0] ≫ p
  let t := (simplicialOvercategoryHomEquiv c Y).symm ⟨p, rfl⟩
  have ht : (simplicialOvercategoryHomEquiv c Y t).val = p := by
    exact congrArg Subtype.val ((simplicialOvercategoryHomEquiv c Y).apply_symm_apply ⟨p, rfl⟩)
  have sq : CommSq t F.i (simplicialOvercategoryProjection c)
      (F.p ≫ (SSet.equivalenceCore C).ι) := by
    constructor
    rw [simplicialOvercategoryProjection_homEquiv, ht, ← Category.assoc, F.fac, hg]
    rfl
  have : sq.HasLift :=
    (ha _ (isRightFibration_simplicialOvercategoryProjection c)).sq_hasLift sq
  let q : simplicialRightCone F.Z ⟶ C := (simplicialOvercategoryHomEquiv c F.Z sq.lift).val
  have hq : simplicialRightConeFunctor.map F.i ≫ q = p := by
    exact (simplicialOvercategoryHomEquiv_naturality c F.i sq.lift).symm.trans
      (by rw [sq.fac_left]; exact ht)
  have hc := (hcof.isColimitDiagram_reindex_iff q).1 (hq.symm ▸ hp)
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hcomp := HABook.leftCofinalIntoKanOfWeakEquivalence X F.Z (f ≫ F.i)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hf hi) hZ
  have hrestrict : simplicialRightConeFunctor.map (f ≫ F.i) ≫ q =
      simplicialRightConeFunctor.map f ≫ p :=
    (congrArg (· ≫ q) (simplicialRightConeFunctor.map_comp f F.i)).trans
      ((Category.assoc _ _ q).trans (congrArg (simplicialRightConeFunctor.map f ≫ ·) hq))
  exact (congrArg (IsColimitDiagram (K := X)) hrestrict).mp
    ((hcomp.isColimitDiagram_reindex_iff q).2 hc)
