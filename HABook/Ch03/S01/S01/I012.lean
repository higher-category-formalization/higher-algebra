module

public import HASpec.Ch03.S01.S01.I012
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Quasicategory.RelativeLimitExponent
import HigherAlgebra.Quasicategory.RelativeLimitPrism
-- Reuse the cell induction from the pinned proof of the diagram criterion.
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
-- The simplicial join case analysis and the parameter collapse are private at the pinned revisions.
import all HigherAlgebra.SimplicialSet.JoinSimplices
import all HigherToposTheory.Chapter5.SquareExtensionSpace
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.RelativeSliceFibrations
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Unary detection of relative operadic colimits

The comparison over unary destinations is the base change of the relative undercategory
comparison. For the converse we use the left-fibration criterion. In each comparison fiber,
transport a boundary to the unary destinations along the inert projections. The projections
form a relative limit cone, so the unary fillers extend to a filler at the original destination.
-/

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherAlgebra.SimplicialSet (joinCases JoinCases)
open BraidedCategory (braiding_naturality_left_assoc braiding_naturality_right_assoc)
open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose transpose_evalAtVertex)
open HigherAlgebra.Quasicategory (familyBase transpose_comp_boundaryFamilyComparison_iff
  exists_eq_familyBase comp_familyBase)
open HigherToposTheory.PointwiseKanExtension (boundaryFamilyComparison)
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.Quasicategory (discreteConeLeg discreteVertex existsUnique_discreteCone
  nonempty_isColimit_discreteVertex)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms leftAnodyneExtensions_simplicialJoinInl_point)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

/-- The forward implication is base change along the unary destination inclusion. -/
private theorem unaryDetection_forward {K C O U : SSet.{u}} (q : C ⟶ O)
    (c : simplicialRightCone K ⟶ C)
    (j : U ⟶ relativeSimplicialUndercategory (simplicialRightConeDiagram.app K) c q)
    (h : IsRelativeColimitDiagram q c) :
    trivialKanFibrations
      (pullback.snd (simplicialUndercategoryRelativeComparison
        (simplicialRightConeDiagram.app K) c q) j) :=
  trivialKanFibrations.pullback_snd _ _ h

/-- The inert projections of a destination form a relative limit cone, also in arity zero. -/
private theorem exists_unaryLimitCone {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (hO : Operad.IsInfinityOperad r) (hC : Operad.IsInfinityOperad (q ≫ r))
    (hq : Operad.IsOperadFibration (q ≫ r) r q)
    {x : C _⦋0⦌} {N : FinitePointed.{u}}
    (hx : (q ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ N) :
    ∃ χ : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ C,
      simplicialLeftConePoint.app _ ≫ χ = SSet.const x ∧
      (∀ i, discreteConeLeg i ≫ χ ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i)) ∧
      IsRelativeLimitDiagram q χ := by
  choose y e he using fun i ↦ hC.1 N _ (FinitePointed.ρ N i) (FinitePointed.isInert_ρ N i) x hx
  let f (i : ULift.{u} (Fin N.arity)) := SSet.yonedaEquiv.symm (e i).edge
  obtain ⟨χ, ⟨hχ, hlegs⟩, -⟩ := existsUnique_discreteCone x f fun i ↦ by
    simpa only [SSet.yonedaEquiv_symm_zero] using (e i).δ_one_yonedaEquiv_symm
  have hl (i) : (discreteConeLeg i ≫ χ) ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i) := by
    rw [hlegs i]
    exact (Operad.symm_edge_comp_eq_nerveEdge_iff (e i) _).2 (he i).1
  let α : (Σ _ : ULift.{u} (Fin N.arity), ULift.{u} (Fin 1)) ≃ ULift.{u} (Fin N.arity) :=
    { toFun := Sigma.fst
      invFun := fun i ↦ ⟨i, ⟨0⟩⟩
      left_inv := fun ⟨i, j⟩ ↦ congrArg (Sigma.mk i) (Subsingleton.elim _ j)
      right_inv := fun _ ↦ rfl }
  refine ⟨χ, hχ, fun i ↦ (Category.assoc _ _ _).symm.trans (hl i), ?_⟩
  refine hq.isRelativeLimitDiagram_of_isInertEdge hC.1 hC.2.1 hO.1 hO.2.1
    (g := FinitePointed.ρ N) α (fun s ↦ ?_) hx hχ (fun i ↦ ?_) hl
  · change (FinitePointed.ρ N s.1).toFun (some s.1) = some s.2
    rw [FinitePointed.ρ_toFun, ite_eq_left rfl, Subsingleton.elim (⟨0⟩ : ULift.{u} (Fin 1)) s.2]
  · exact ⟨⟨N, _, _, hl i, FinitePointed.isInert_ρ N i⟩, (hlegs i).symm ▸ (he i).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Assemble the coordinate fillers by attaching cells with a relative limit at their last vertex. -/
private theorem extendUnaryPrism {U V C O J : SSet.{u}} (q : C ⟶ O) [InnerFibration q]
    (i : U ⟶ V) [Mono i]
    (a : U ⊗ simplicialLeftCone J ⟶ C)
    (b : V ⊗ J ⟶ C) (e : V ⊗ simplicialLeftCone J ⟶ O)
    (ha : a ≫ q = i ▷ simplicialLeftCone J ≫ e)
    (hb : b ≫ q = V ◁ simplicialLeftConeDiagram.app J ≫ e)
    (hab : U ◁ simplicialLeftConeDiagram.app J ≫ a = i ▷ J ≫ b)
    (onto : Function.Surjective (i.app (op ⦋0⦌)))
    (last : ∀ (n : ℕ) (cell : SSet.relativeCellComplexOfMono.Cell i (n + 1)),
      ∃ v : U _⦋0⦌,
        i.app (op ⦋0⦌) v =
          cell.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) ∧
        IsRelativeLimitDiagram q (lift (SSet.const v) (𝟙 (simplicialLeftCone J)) ≫ a)) :
    ∃ l : V ⊗ simplicialLeftCone J ⟶ C, i ▷ simplicialLeftCone J ≫ l = a ∧
      V ◁ simplicialLeftConeDiagram.app J ≫ l = b ∧ l ≫ q = e := by
  let P := simplicialLeftCone J
  let j := simplicialLeftConeDiagram.app J
  let Q := boundaryFamilyComparison j q
  let R (v : ((ihom P).obj C) _⦋0⦌) :=
    IsRelativeLimitDiagram q
      (lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) ≫
        MonoidalClosed.uncurry (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _))
  have detect {T : SSet.{u}} (f : T ⊗ P ⟶ C) (x : T _⦋0⦌) :
      R ((transpose f).app (op ⦋0⦌) x) ↔
        IsRelativeLimitDiagram q (lift (SSet.const x) (𝟙 P) ≫ f) := by
    dsimp only [R]
    rw [← SSet.const_comp, comp_transpose]
    rw [transpose, MonoidalClosed.uncurry_curry, ← Category.assoc,
      CartesianMonoidalCategory.lift_braiding_hom, CartesianMonoidalCategory.lift_whiskerRight_assoc,
      SSet.comp_const]
  let sq : CommSq (transpose a) i Q.π (familyBase j q b e hb) := ⟨by
    rw [comp_familyBase]
    exact (transpose_comp_boundaryFamilyComparison_iff _).2 ⟨hab, ha⟩⟩
  have : sq.HasLift := by
    refine hasLift_of_lastVertices_of_cells sq R 0 onto (fun n _ ↦ Nat.zero_le n) ?_ ?_
    · intro n cell
      obtain ⟨v, hv, hl⟩ := last n cell
      exact ⟨v, hv, (detect a v).2 hl⟩
    · intro n _ f g s hf
      obtain ⟨f, rfl⟩ := transpose_bijective.2 f
      obtain ⟨g, σ, hσ, rfl⟩ := exists_eq_familyBase g
      have hw := s.w
      rw [comp_familyBase] at hw
      obtain ⟨h₁, h₂⟩ := (transpose_comp_boundaryFamilyComparison_iff _).1 hw
      have hl := (detect f (boundaryLastVertex n)).1 hf
      let P' := HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) J
      let j' := HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) J
      change _ ⊗ P' ⟶ C at f
      change _ ⊗ P' ⟶ O at σ
      change g ≫ q = _ ◁ j' ≫ σ at hσ
      change _ ◁ j' ≫ f = _ at h₁
      change f ≫ q = _ ▷ P' ≫ σ at h₂
      obtain ⟨l, hq, hleft, hright⟩ := HigherAlgebra.SimplicialSet.JoinPrism.fill_cone J
        (n + 1) (Nat.succ_pos _) q ((β_ P' _).hom ≫ σ) ((β_ P' _).hom ≫ f) ((β_ J _).hom ≫ g)
        (by rw [Category.assoc, h₂, ← braiding_naturality_right_assoc])
        (by rw [Category.assoc, hσ, ← braiding_naturality_left_assoc])
        (by
          rw [braiding_naturality_left_assoc, h₁]
          exact (braiding_naturality_right_assoc J (boundary (n + 1)).ι g).symm)
        (by
          change IsRelativeLimitDiagram q
            (lift (𝟙 P') (SSet.const (boundaryLastVertex n)) ≫ (β_ P' _).hom ≫ f)
          rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
          exact hl)
      refine ⟨⟨⟨transpose ((β_ _ P').hom ≫ l), ?_, ?_⟩⟩⟩
      · rw [comp_transpose]
        apply congrArg transpose
        change (boundary (n + 1)).ι ▷ P' ≫ (β_ _ P').hom ≫ l = _
        rw [braiding_naturality_left_assoc, hleft, SymmetricCategory.symmetry_assoc]
      · apply (transpose_comp_boundaryFamilyComparison_iff _).2
        constructor
        · change _ ◁ j' ≫ _ = _
          rw [braiding_naturality_right_assoc, hright, SymmetricCategory.symmetry_assoc]
        · rw [Category.assoc, hq, SymmetricCategory.symmetry_assoc]
  obtain ⟨l, hl⟩ := transpose_bijective.2 sq.lift
  refine ⟨l, transpose_bijective.1 ?_, (transpose_comp_boundaryFamilyComparison_iff hb).1 ?_⟩
  · rw [← comp_transpose, hl, sq.fac_left]
  · rw [hl, sq.fac_right]

set_option allowUnsafeReducibility true in
attribute [local reducible] SSet.opFunctor
private local instance : SSet.opFunctor.{u}.IsEquivalence :=
  inferInstanceAs SSet.opEquivalence.{u}.functor.IsEquivalence

private noncomputable abbrev joinMap {K L A B : SSet.{u}} (k : K ⟶ L) (i : A ⟶ B) :=
  simplicialJoinBifunctor.map (k ×ₘ i)

set_option backward.isDefEq.respectTransparency false in
private theorem prefixCollapse_left {P K L B : SSet.{u}} (k : K ⟶ L) :
    (P ◁ joinMap k (𝟙 B)) ≫ HigherToposTheory.prefixCollapse P L B =
      HigherToposTheory.prefixCollapse P K B ≫ joinMap k (𝟙 (P ⊗ B)) := by
  let O := SSet.opFunctor.{u}
  apply SSet.opFunctor.map_injective
  apply (cancel_mono (HigherToposTheory.joinOp L (P ⊗ B)).hom).1
  simp only [Functor.map_comp, Category.assoc]
  change (P.op ◁ O.map (joinMap k (𝟙 B))) ≫
      O.map (HigherToposTheory.prefixCollapse P L B) ≫
      (HigherToposTheory.joinOp L (P ⊗ B)).hom =
    O.map (HigherToposTheory.prefixCollapse P K B) ≫
      O.map (joinMap k (𝟙 (P ⊗ B))) ≫ (HigherToposTheory.joinOp L (P ⊗ B)).hom
  have h₁ := HigherToposTheory.joinOp_naturality k (𝟙 B)
  have h₂ := HigherToposTheory.joinOp_naturality k (𝟙 (P ⊗ B))
  rw [SSet.opFunctor.map_id] at h₁ h₂
  have hp := HigherToposTheory.op_prefixCollapse P L B
  have hp' := HigherToposTheory.op_prefixCollapse_assoc P K B (joinMap (𝟙 (P ⊗ B).op) (O.map k))
  refine (congrArg (P.op ◁ O.map (joinMap k (𝟙 B)) ≫ ·) hp).trans ?_
  refine Eq.trans ?_ ((congrArg (O.map (HigherToposTheory.prefixCollapse P K B) ≫ ·)
    h₂).trans hp').symm
  rw [← whiskerLeft_comp_assoc]
  have hh : O.map (joinMap k (𝟙 B)) ≫ (HigherToposTheory.joinOp L B).hom =
      (HigherToposTheory.joinOp K B).hom ≫ joinMap (𝟙 B.op) (O.map k) := h₁
  rw [hh, whiskerLeft_comp_assoc]
  exact congrArg _ (HigherToposTheory.productJoinCollapse_right
    (K := P.op) (A := B.op) (O.map k))

set_option backward.isDefEq.respectTransparency false in
private theorem prefixCollapse_inr (P L B : SSet.{u}) :
    (P ◁ simplicialJoinInr L B) ≫ HigherToposTheory.prefixCollapse P L B =
      simplicialJoinInr L (P ⊗ B) := by
  let O := SSet.opFunctor.{u}
  apply SSet.opFunctor.map_injective
  apply (cancel_mono (HigherToposTheory.joinOp L (P ⊗ B)).hom).1
  simp only [Functor.map_comp, Category.assoc, HigherToposTheory.op_prefixCollapse]
  change (P.op ◁ O.map (simplicialJoinInr L B)) ≫
      (P.op ◁ (HigherToposTheory.joinOp L B).hom) ≫
      productJoinCollapse P.op B.op L.op =
    O.map (simplicialJoinInr L (P ⊗ B)) ≫ (HigherToposTheory.joinOp L (P ⊗ B)).hom
  rw [← whiskerLeft_comp_assoc]
  have hinr (X Y : SSet.{u}) : O.map (simplicialJoinInr X Y) ≫
      (HigherToposTheory.joinOp X Y).hom = simplicialJoinInl Y.op X.op :=
    LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr X Y
  rw [hinr, hinr]
  exact productJoinCollapse_inl P.op B.op L.op

/-- Regard a varying undercategory simplex as a cylinder on an ordinary join. -/
private noncomputable def joinCylinder (L B P : SSet.{u}) :
    simplicialJoin L B ⊗ P ⟶ simplicialJoin L (B ⊗ P) :=
  (β_ _ _).hom ≫ HigherToposTheory.prefixCollapse P L B ≫ joinMap (𝟙 L) (β_ P B).hom

private theorem joinCylinder_left {K L B P : SSet.{u}} (k : K ⟶ L) :
    joinMap k (𝟙 B) ▷ P ≫ joinCylinder L B P =
      joinCylinder K B P ≫ joinMap k (𝟙 (B ⊗ P)) := by
  unfold joinCylinder
  simp only [Category.assoc, braiding_naturality_left_assoc, reassoc_of% (prefixCollapse_left k)]
  rw [← Functor.map_comp, ← Functor.map_comp]
  simp

private theorem joinCylinder_right {L A B P : SSet.{u}} (i : A ⟶ B) :
    joinMap (𝟙 L) i ▷ P ≫ joinCylinder L B P =
      joinCylinder L A P ≫ joinMap (𝟙 L) (i ▷ P) := by
  unfold joinCylinder
  simp only [Category.assoc, braiding_naturality_left_assoc,
    reassoc_of% (HigherToposTheory.prefixCollapse_right i)]
  rw [← Functor.map_comp, ← Functor.map_comp]
  simp only [prod_comp, Category.comp_id]
  rw [BraidedCategory.braiding_naturality_right]

private theorem joinCylinder_parameter {L B P Q : SSet.{u}} (f : P ⟶ Q) :
    simplicialJoin L B ◁ f ≫ joinCylinder L B Q =
      joinCylinder L B P ≫ joinMap (𝟙 L) (B ◁ f) := by
  unfold joinCylinder
  simp only [Category.assoc, braiding_naturality_right_assoc,
    reassoc_of% (HigherToposTheory.prefixCollapse_parameter f)]
  rw [← Functor.map_comp, ← Functor.map_comp]
  simp only [prod_comp, Category.comp_id]
  rw [BraidedCategory.braiding_naturality_left]

private theorem joinCylinder_inl (L B P : SSet.{u}) :
    simplicialJoinInl L B ▷ P ≫ joinCylinder L B P =
      fst L P ≫ simplicialJoinInl L (B ⊗ P) := by
  unfold joinCylinder
  have h := simplicialJoinInl_naturality (𝟙 L) (β_ P B).hom
  rw [Category.id_comp] at h
  rw [braiding_naturality_left_assoc, reassoc_of% (HigherToposTheory.prefixCollapse_inl P L B), h,
    CartesianMonoidalCategory.braiding_hom_snd_assoc]

private theorem joinCylinder_inr (L B P : SSet.{u}) :
    simplicialJoinInr L B ▷ P ≫ joinCylinder L B P =
      simplicialJoinInr L (B ⊗ P) := by
  unfold joinCylinder
  rw [braiding_naturality_left_assoc, reassoc_of% (prefixCollapse_inr P L B),
    simplicialJoinInr_naturality, SymmetricCategory.symmetry_assoc]

private theorem joinVertex {L B : SSet.{u}} (v : (simplicialJoin L B) _⦋0⦌) :
    v ∈ Set.range ((simplicialJoinInl L B).app (op ⦋0⦌)) ∨
      v ∈ Set.range ((simplicialJoinInr L B).app (op ⦋0⦌)) := by
  have h := joinCases (SSet.yonedaEquiv.symm v)
  generalize hz : SSet.yonedaEquiv.symm v = z at h
  cases h with
  | inl x => exact .inl ⟨SSet.yonedaEquiv x, by
      rw [← SSet.yonedaEquiv_comp, ← hz, Equiv.apply_symm_apply]⟩
  | inr x => exact .inr ⟨SSet.yonedaEquiv x, by
      rw [← SSet.yonedaEquiv_comp, ← hz, Equiv.apply_symm_apply]⟩

private theorem joinLastVertex {L B A : SSet.{u}} (i : A ⟶ B)
    {n : ℕ} (z : (Δ[n] : SSet.{u}) ⟶ simplicialJoin L B)
    (hz : ∀ w : (Δ[n] : SSet.{u}) ⟶ simplicialJoin L A, w ≫ joinMap (𝟙 L) i ≠ z) :
    ∃ v : B _⦋0⦌, (simplicialJoinInr L B).app (op ⦋0⦌) v =
      z.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  cases joinCases z with
  | inl x =>
    exact (hz (x ≫ simplicialJoinInl L A)
      (by rw [Category.assoc, simplicialJoinInl_naturality, Category.id_comp])).elim
  | inr y => exact ⟨y.app _ _, rfl⟩
  | @mixed p q w x y hl hr =>
    refine ⟨y.app _ (stdSimplex.obj₀Equiv.symm (Fin.last q)), ?_⟩
    have h := ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm (Fin.last q))
    simp only [NatTrans.comp_app_apply] at h
    rw [← h]
    congr 1
    apply stdSimplex.ext
    intro k
    change (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom (Fin.last q) =
      Fin.last (p + q + 1)
    apply Fin.ext
    rw [AugmentedSimplexCategory.inr'_eval]
    change p + 1 + q = p + q + 1
    omega

private noncomputable def cylinderExtension {L B P C : SSet.{u}} (c : L ⟶ C)
    (z : B ⊗ P ⟶ simplicialUndercategory c) : simplicialJoin L B ⊗ P ⟶ C :=
  joinCylinder L B P ≫ (simplicialUndercategoryHomEquiv c _ z).val

@[reassoc]
private theorem cylinderExtension_left {K L B P C : SSet.{u}} (k : K ⟶ L) (c : L ⟶ C)
    (z : B ⊗ P ⟶ simplicialUndercategory c) :
    joinMap k (𝟙 B) ▷ P ≫ cylinderExtension c z =
      cylinderExtension (k ≫ c) (z ≫ simplicialUndercategoryChange c k (𝟙 C) (by simp)) := by
  unfold cylinderExtension
  rw [← Category.assoc, joinCylinder_left, simplicialUndercategoryHomEquiv_change, Category.comp_id]
  rfl

@[reassoc]
private theorem cylinderExtension_right {L A B P C : SSet.{u}} (i : A ⟶ B) (c : L ⟶ C)
    (z : B ⊗ P ⟶ simplicialUndercategory c) :
    joinMap (𝟙 L) i ▷ P ≫ cylinderExtension c z =
      cylinderExtension c (i ▷ P ≫ z) := by
  unfold cylinderExtension
  rw [← Category.assoc, joinCylinder_right, simplicialUndercategoryHomEquiv_naturality]
  rfl

@[reassoc]
private theorem cylinderExtension_parameter {L B P Q C : SSet.{u}} (f : P ⟶ Q) (c : L ⟶ C)
    (z : B ⊗ Q ⟶ simplicialUndercategory c) :
    simplicialJoin L B ◁ f ≫ cylinderExtension c z = cylinderExtension c (B ◁ f ≫ z) := by
  unfold cylinderExtension
  rw [← Category.assoc, joinCylinder_parameter, simplicialUndercategoryHomEquiv_naturality]
  rfl

@[reassoc]
private theorem cylinderExtension_inl {L B P C : SSet.{u}} (c : L ⟶ C)
    (z : B ⊗ P ⟶ simplicialUndercategory c) :
    simplicialJoinInl L B ▷ P ≫ cylinderExtension c z = fst L P ≫ c := by
  unfold cylinderExtension
  rw [← Category.assoc, joinCylinder_inl, Category.assoc,
    (simplicialUndercategoryHomEquiv c _ z).property]

@[reassoc]
private theorem cylinderExtension_inr {L B P C : SSet.{u}} (c : L ⟶ C)
    (z : B ⊗ P ⟶ simplicialUndercategory c) :
    simplicialJoinInr L B ▷ P ≫ cylinderExtension c z =
      z ≫ simplicialUndercategoryProjection c := by
  unfold cylinderExtension
  rw [← Category.assoc, joinCylinder_inr, simplicialUndercategoryProjection_homEquiv]

@[reassoc]
private theorem cylinderExtension_postcomp {L B P C O : SSet.{u}} (c : L ⟶ C)
    (z : B ⊗ P ⟶ simplicialUndercategory c) (q : C ⟶ O) :
    cylinderExtension c z ≫ q =
      cylinderExtension (c ≫ q) (z ≫ simplicialUndercategoryChange c (𝟙 L) q (by simp)) := by
  unfold cylinderExtension
  rw [simplicialUndercategoryHomEquiv_change, show simplicialJoinBifunctor.map (𝟙 L ×ₘ 𝟙 (B ⊗ P)) =
    𝟙 _ from CategoryTheory.Functor.map_id simplicialJoinBifunctor _, Category.id_comp, Category.assoc]

private theorem cylinderExtension_point {L B P C : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ P)
    (c : L ⟶ C) (z : B ⊗ P ⟶ simplicialUndercategory c) :
    lift (𝟙 (simplicialJoin L B)) (stdSimplex.isTerminalObj₀.from _ ≫ v) ≫
      cylinderExtension c z =
    (simplicialUndercategoryHomEquiv c B
      (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B ≫ v) ≫ z)).val := by
  let s (M : SSet.{u}) := lift (𝟙 M) (stdSimplex.isTerminalObj₀.from M)
  have hs (M : SSet.{u}) : s M ≫ M ◁ v =
      lift (𝟙 M) (stdSimplex.isTerminalObj₀.from M ≫ v) := by
    rw [CartesianMonoidalCategory.lift_whiskerLeft]
  rw [← hs, Category.assoc, cylinderExtension_parameter, ← hs, Category.assoc,
    cylinderExtension, simplicialUndercategoryHomEquiv_naturality]
  have hs' (M : SSet.{u}) : s M ≫ fst M Δ[0] = 𝟙 _ := by simp [s]
  have : Mono (fst B (Δ[0] : SSet.{u})) := by
    constructor
    intro Z f g h
    exact CartesianMonoidalCategory.hom_ext _ _ h (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : Mono (joinMap (𝟙 L) (fst B (Δ[0] : SSet.{u}))) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono _ _
  have he : s (simplicialJoin L B) ≫ joinCylinder L B Δ[0] = joinMap (𝟙 L) (s B) := by
    apply (cancel_mono (joinMap (𝟙 L) (fst B (Δ[0] : SSet.{u})))).1
    simp only [joinMap, Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, hs',
      Category.comp_id]
    rw [joinCylinder, Category.assoc, Category.assoc]
    change _ ≫ _ ≫ _ ≫ simplicialJoinBifunctor.map _ ≫ simplicialJoinBifunctor.map _ = _
    rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
      CartesianMonoidalCategory.braiding_hom_fst]
    change s (simplicialJoin L B) ≫ (β_ _ _).hom ≫
      (HigherToposTheory.prefixCollapse Δ[0] L B ≫ joinMap (𝟙 L) (snd Δ[0] B)) = joinMap (𝟙 L) (𝟙 B)
    rw [HigherToposTheory.prefixCollapse_projection,
      CartesianMonoidalCategory.braiding_hom_snd, hs',
      show joinMap (𝟙 L) (𝟙 B) = 𝟙 _ from CategoryTheory.Functor.map_id simplicialJoinBifunctor _]
  rw [← Category.assoc, he]
  exact (congrArg (joinMap (𝟙 L) (s B) ≫ ·)
    (simplicialUndercategoryHomEquiv_naturality c (B ◁ v) z).symm).trans
      (simplicialUndercategoryHomEquiv_naturality c (s B) (B ◁ v ≫ z)).symm

set_option backward.isDefEq.respectTransparency false in
/-- A boundary transported to the legs of a relative limit can be filled at its apex
if it can be filled at every leg. -/
private theorem fillJoinAtRelativeLimit {K L A B C O J : SSet.{u}}
    (k : K ⟶ L) (i : A ⟶ B) [Mono k] [Mono i]
    (q : C ⟶ O) [InnerFibration q] (c : L ⟶ C)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone J)
    (t : B ⊗ simplicialLeftCone J ⟶ relativeSimplicialUndercategory k c q)
    (s : A ⊗ simplicialLeftCone J ⟶ simplicialUndercategory c)
    (b : B ⊗ J ⟶ simplicialUndercategory c)
    (hs : s ≫ simplicialUndercategoryRelativeComparison k c q = i ▷ _ ≫ t)
    (hb : b ≫ simplicialUndercategoryRelativeComparison k c q =
      B ◁ simplicialLeftConeDiagram.app J ≫ t)
    (hsb : A ◁ simplicialLeftConeDiagram.app J ≫ s = i ▷ J ≫ b)
    (hlim : ∀ x : B _⦋0⦌, IsRelativeLimitDiagram q
      (lift (SSet.const x) (𝟙 (simplicialLeftCone J)) ≫
        t ≫ relativeSimplicialUndercategoryProjection k c q)) :
    ∃ l : B ⟶ simplicialUndercategory c,
      i ≫ l = lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A ≫ v) ≫ s ∧
      l ≫ simplicialUndercategoryRelativeComparison k c q =
        lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B ≫ v) ≫ t := by
  let P := simplicialLeftCone J
  let j := simplicialLeftConeDiagram.app J
  let T := relativeSimplicialUndercategory k c q
  let T₁ := (pullback.fst _ _ : T ⟶ simplicialUndercategory (k ≫ c))
  let T₂ := (pullback.snd _ _ : T ⟶ simplicialUndercategory (c ≫ q))
  let W := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor) k i
  have wl : W.inl ≫ W.ι = joinMap (𝟙 L) i := W.inl_ι
  have wr : W.inr ≫ W.ι = joinMap k (𝟙 B) := W.inr_ι
  have : Mono W.ι := LeanFormalizations.Quasicategories.mono_of_isPushout_join k i W.isPushout.flip wr wl
  let po := W.isPushout.map (tensorRight P)
  have h₁ := congrArg (· ≫ T₁) hs
  have h₂ := congrArg (· ≫ T₂) hs
  simp only [T₁, T₂, Category.assoc, simplicialUndercategoryRelativeComparison_fst,
    simplicialUndercategoryRelativeComparison_snd] at h₁ h₂
  have kq : (t ≫ T₁) ≫ simplicialUndercategoryChange (r := k ≫ c ≫ q)
      (k ≫ c) (𝟙 K) q (by simp) =
      (t ≫ T₂) ≫ simplicialUndercategoryChange (r := k ≫ c ≫ q)
        (c ≫ q) k (𝟙 O) (by simp) := by simp only [T₁, T₂, Category.assoc, pullback.condition]
  let l₀ := cylinderExtension c s
  let r₀ := cylinderExtension (k ≫ c) (t ≫ T₁)
  let e := cylinderExtension (c ≫ q) (t ≫ T₂)
  have gl : joinMap k (𝟙 A) ▷ P ≫ l₀ = joinMap (𝟙 K) i ▷ P ≫ r₀ := by
    dsimp only [l₀, r₀]
    rw [cylinderExtension_left, cylinderExtension_right, h₁]
  let a := po.desc l₀ r₀ gl
  have al : W.inl ▷ P ≫ a = l₀ := po.inl_desc _ _ _
  have ar : W.inr ▷ P ≫ a = r₀ := po.inr_desc _ _ _
  have aeq : a ≫ q = W.ι ▷ P ≫ e := by
    apply po.hom_ext
    · change W.inl ▷ P ≫ a ≫ q = W.inl ▷ P ≫ W.ι ▷ P ≫ e
      rw [reassoc_of% al, ← comp_whiskerRight_assoc, wl]
      dsimp only [l₀, e]
      rw [cylinderExtension_postcomp, cylinderExtension_right, h₂]
    · change W.inr ▷ P ≫ a ≫ q = W.inr ▷ P ≫ W.ι ▷ P ≫ e
      rw [reassoc_of% ar, ← comp_whiskerRight_assoc, wr]
      dsimp only [r₀, e]
      rw [cylinderExtension_left]
      -- The two target extensions have the same restriction to K over q.
      have h := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv (k ≫ c ≫ q) _ u).val) kq
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
        show simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 (B ⊗ simplicialLeftCone J)) = 𝟙 _ from CategoryTheory.Functor.map_id simplicialJoinBifunctor _, Category.id_comp,
        Category.comp_id] at h
      unfold cylinderExtension
      rw [Category.assoc, h, simplicialUndercategoryHomEquiv_change, Category.comp_id]
  let d := cylinderExtension c b
  have b₂ := congrArg (· ≫ T₂) hb
  have b₁ := congrArg (· ≫ T₁) hb
  simp only [T₁, T₂, Category.assoc, simplicialUndercategoryRelativeComparison_fst,
    simplicialUndercategoryRelativeComparison_snd] at b₁ b₂
  have deq : d ≫ q = _ ◁ j ≫ e := by
    dsimp only [d, e]
    rw [cylinderExtension_postcomp, cylinderExtension_parameter, b₂]
  have adeq : W.pt ◁ j ≫ a = W.ι ▷ J ≫ d := by
    let pj := W.isPushout.map (tensorRight J)
    apply pj.hom_ext
    · change W.inl ▷ J ≫ W.pt ◁ j ≫ a = W.inl ▷ J ≫ W.ι ▷ J ≫ d
      rw [← whisker_exchange_assoc, al, ← comp_whiskerRight_assoc, wl]
      dsimp only [l₀, d]
      change simplicialJoin L A ◁ j ≫ _ = _
      rw [cylinderExtension_parameter, cylinderExtension_right, hsb]
    · change W.inr ▷ J ≫ W.pt ◁ j ≫ a = W.inr ▷ J ≫ W.ι ▷ J ≫ d
      rw [← whisker_exchange_assoc, ar, ← comp_whiskerRight_assoc, wr]
      dsimp only [r₀, d]
      change simplicialJoin K B ◁ j ≫ _ = _
      rw [cylinderExtension_parameter, cylinderExtension_left, b₁]
  let inRight : B ⟶ W.pt := simplicialJoinInr K B ≫ W.inr
  let inLeft : L ⟶ W.pt := simplicialJoinInl L A ≫ W.inl
  have inRight_fac : inRight ≫ W.ι = simplicialJoinInr L B := by
    dsimp only [inRight]
    rw [Category.assoc, wr, simplicialJoinInr_naturality, Category.id_comp]
  have inLeft_fac : inLeft ≫ W.ι = simplicialJoinInl L B := by
    dsimp only [inLeft]
    rw [Category.assoc, wl, simplicialJoinInl_naturality, Category.id_comp]
  have onto : Function.Surjective (W.ι.app (op ⦋0⦌)) := by
    intro x
    rcases joinVertex x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨inLeft.app _ y, ConcreteCategory.congr_hom (congr_app inLeft_fac _) y⟩
    · exact ⟨inRight.app _ y, ConcreteCategory.congr_hom (congr_app inRight_fac _) y⟩
  obtain ⟨l, hl, -, hq⟩ := extendUnaryPrism q W.ι a d e aeq deq adeq onto fun n cell ↦ by
    have hcell (w : (Δ[n + 1] : SSet.{u}) ⟶ simplicialJoin L A) :
        w ≫ joinMap (𝟙 L) i ≠ cell.map := fun eq ↦ by
      apply cell.notMem
      refine ⟨SSet.yonedaEquiv (w ≫ W.inl), ?_⟩
      rw [← SSet.yonedaEquiv_comp, Category.assoc, wl, eq,
        SSet.relativeCellComplexOfMono.Cell.map, Equiv.apply_symm_apply]
    obtain ⟨x, hx⟩ := joinLastVertex i cell.map hcell
    refine ⟨inRight.app _ x, (ConcreteCategory.congr_hom (congr_app inRight_fac _) x).trans hx, ?_⟩
    rw [← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerRight_assoc]
    dsimp only [inRight]
    rw [comp_whiskerRight_assoc, ar]
    dsimp only [r₀]
    rw [cylinderExtension_inr]
    exact hlim x
  let point (X : SSet.{u}) := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ v)
  have point_natural {X Y : SSet.{u}} (f : X ⟶ Y) : point X ≫ f ▷ P = f ≫ point Y := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [point]
      rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
        Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    · simp only [point, CartesianMonoidalCategory.whiskerRight_snd, Category.assoc,
        CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc f, stdSimplex.isTerminalObj₀.hom_ext
        (f ≫ stdSimplex.isTerminalObj₀.from Y) (stdSimplex.isTerminalObj₀.from X)]
  have l₁ : joinMap (𝟙 L) i ▷ P ≫ l = l₀ := by rw [← wl, comp_whiskerRight_assoc, hl, al]
  have l₂ : joinMap k (𝟙 B) ▷ P ≫ l = r₀ := by rw [← wr, comp_whiskerRight_assoc, hl, ar]
  let z := point (simplicialJoin L B) ≫ l
  have hz : simplicialJoinInl L B ≫ z = c := by
    dsimp only [z]
    rw [← reassoc_of% (point_natural (simplicialJoinInl L B)),
      show simplicialJoinInl L B = simplicialJoinInl L A ≫ joinMap (𝟙 L) i by
        rw [simplicialJoinInl_naturality, Category.id_comp],
      comp_whiskerRight, Category.assoc, l₁]
    dsimp only [l₀, point]
    rw [cylinderExtension_inl, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  let m := (simplicialUndercategoryHomEquiv c B).symm ⟨z, hz⟩
  have hm : (simplicialUndercategoryHomEquiv c B m).val = z :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  refine ⟨m, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv c A).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, hm]
    dsimp only [z]
    rw [← reassoc_of% (point_natural (joinMap (𝟙 L) i)), l₁]
    exact cylinderExtension_point v c s
  · apply pullback.hom_ext
    · change (m ≫ simplicialUndercategoryRelativeComparison k c q) ≫ T₁ =
        (point B ≫ t) ≫ T₁
      simp only [T₁, Category.assoc, simplicialUndercategoryRelativeComparison_fst]
      apply (simplicialUndercategoryHomEquiv (k ≫ c) B).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id, hm]
      dsimp only [z]
      rw [← reassoc_of% (point_natural (joinMap k (𝟙 B))), l₂]
      exact cylinderExtension_point v (k ≫ c) (t ≫ T₁)
    · change (m ≫ simplicialUndercategoryRelativeComparison k c q) ≫ T₂ =
        (point B ≫ t) ≫ T₂
      simp only [T₂, Category.assoc, simplicialUndercategoryRelativeComparison_snd]
      apply (simplicialUndercategoryHomEquiv (c ≫ q) B).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change,
        show simplicialJoinBifunctor.map (𝟙 L ×ₘ 𝟙 B) = 𝟙 _ from CategoryTheory.Functor.map_id simplicialJoinBifunctor _, Category.id_comp,
        hm]
      dsimp only [z]
      rw [Category.assoc, hq]
      exact cylinderExtension_point v (c ≫ q) (t ≫ T₂)

/-- Lift an extension problem through the unary destination pullback. -/
private theorem extendAtUnary {E T S A B : SSet.{u}} (φ : E ⟶ T) (d : T ⟶ S)
    (one : (Δ[0] : SSet.{u}) ⟶ S) (i : A ⟶ B) [Mono i]
    (h : trivialKanFibrations (pullback.snd φ (pullback.fst d one)))
    (t : (Δ[0] : SSet.{u}) ⟶ T) (ht : t ≫ d = one)
    (a : A ⟶ E) (ha : a ≫ φ = stdSimplex.isTerminalObj₀.from A ≫ t) :
    ∃ b : B ⟶ E, i ≫ b = a ∧ b ≫ φ = stdSimplex.isTerminalObj₀.from B ≫ t := by
  let l := pullback.lift t (𝟙 _) (ht.trans (Category.id_comp one).symm)
  let u : B ⟶ pullback d one := stdSimplex.isTerminalObj₀.from B ≫ l
  have hul : u ≫ pullback.fst d one = stdSimplex.isTerminalObj₀.from B ≫ t := by
    dsimp only [u, l]
    rw [Category.assoc, pullback.lift_fst]
  have hai : a ≫ φ = (i ≫ u) ≫ pullback.fst d one := by
    rw [Category.assoc, hul, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (i ≫ stdSimplex.isTerminalObj₀.from B) (stdSimplex.isTerminalObj₀.from A), ha]
  let sq : CommSq (pullback.lift a (i ≫ u) hai) i (pullback.snd φ (pullback.fst d one)) u :=
    ⟨pullback.lift_snd _ _ _⟩
  have : sq.HasLift := (trivialKanFibrations_eq_rlp_monomorphisms ▸ h) i
    (show MorphismProperty.monomorphisms _ i from inferInstance) |>.sq_hasLift sq
  refine ⟨sq.lift ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, sq.fac_right, hul]

set_option backward.isDefEq.respectTransparency false in
private theorem unaryDetection_fiber {K C O : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (hO : Operad.IsInfinityOperad r) (hC : Operad.IsInfinityOperad (q ≫ r))
    (hq : Operad.IsOperadFibration (q ≫ r) r q)
    (c : simplicialRightCone K ⟶ C)
    (h : trivialKanFibrations (pullback.snd
      (simplicialUndercategoryRelativeComparison (simplicialRightConeDiagram.app K) c q)
      (pullback.fst (relativeSimplicialUndercategoryProjection
        (simplicialRightConeDiagram.app K) c q ≫ q ≫ r)
        (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) : (Δ[0] : SSet.{u}) ⟶ _)))) :
    ∀ t : (Δ[0] : SSet.{u}) ⟶ _,
      HasSimplicialHomotopyInverse (terminal.from (pullback
        (simplicialUndercategoryRelativeComparison (simplicialRightConeDiagram.app K) c q) t)) := by
  intro t
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  let k := LeanFormalizations.Quasicategories.simplicialJoinInl K (Δ[0] : SSet.{u})
  let : Mono k := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  let T := relativeSimplicialUndercategory k c q
  let φ := simplicialUndercategoryRelativeComparison k c q
  let p := relativeSimplicialUndercategoryProjection k c q
  let one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
  have hφ := (isLeftFibration_iff_leftFibrations φ).1
    (isLeftFibration_simplicialUndercategoryRelativeComparison k c q)
  have hp := (isLeftFibration_iff_leftFibrations p).1
    (isLeftFibration_relativeSimplicialUndercategoryProjection k c q)
  let x := SSet.yonedaEquiv (t ≫ p)
  have hx : t ≫ p = SSet.const x := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let N := ((q ≫ r).app (op ⦋0⦌) x).obj 0
  have hN : (q ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ N := ComposableArrows.ext₀ rfl
  let I := ULift.{u} (Fin N.arity)
  let J := nerve (Discrete I)
  let P := simplicialLeftCone J
  let v := simplicialLeftConePoint.app J
  let j := simplicialLeftConeDiagram.app J
  obtain ⟨χ, hχ, hlegs, hlim⟩ := exists_unaryLimitCone r q hO hC hq hN
  have hv : LeanFormalizations.Quasicategories.leftAnodyneExtensions v :=
    leftAnodyneExtensions_simplicialJoinInl_point J
  let sq : CommSq t v p χ := ⟨hx.trans hχ.symm⟩
  have : sq.HasLift := (hv p hp).sq_hasLift sq
  let τ := sq.lift
  have hτ₀ : v ≫ τ = t := sq.fac_left
  have hτ : τ ≫ p = χ := sq.fac_right
  have unary (l : I) : (discreteVertex l ≫ j ≫ τ) ≫ p ≫ q ≫ r = one := by
    have hj : discreteVertex l ≫ j = stdSimplex.δ 0 ≫ discreteConeLeg l :=
      (HigherAlgebra.Quasicategory.δ_zero_discreteConeLeg l).symm
    calc
      _ = (discreteVertex l ≫ j) ≫ χ ≫ q ≫ r := by
        simp only [Category.assoc, reassoc_of% hτ]
      _ = stdSimplex.δ 0 ≫ nerveEdge (FinitePointed.ρ N l) := by
        rw [hj, Category.assoc, hlegs]
      _ = one := (nerve.edgeMk (FinitePointed.ρ N l)).δ_zero_yonedaEquiv_symm.trans
        (SSet.yonedaEquiv_symm_zero _)
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  refine (trivialKanFibrations_iff _).2 fun n ↦ ⟨fun {a b} sqF ↦ ?_⟩
  let A : SSet.{u} := ∂Δ[n]
  let B : SSet.{u} := Δ[n]
  let i : A ⟶ B := (boundary n).ι
  let a₀ := a ≫ pullback.fst φ t
  have ha₀ : a₀ ≫ φ = stdSimplex.isTerminalObj₀.from A ≫ t := by
    dsimp only [a₀]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ t) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let tP : B ⊗ P ⟶ T := snd B P ≫ τ
  let sqA : CommSq (fst A Δ[0] ≫ a₀) (A ◁ v) φ (i ▷ P ≫ tP) := ⟨by
    dsimp only [tP]
    rw [Category.assoc, ha₀, CartesianMonoidalCategory.whiskerRight_snd_assoc,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc, hτ₀, ← Category.assoc (fst A Δ[0])]
    exact congrArg (· ≫ t) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have : sqA.HasLift := (leftAnodyneExtensions_tensorParameter A hv _ hφ).sq_hasLift sqA
  let aP := sqA.lift
  have haP₀ : A ◁ v ≫ aP = fst A Δ[0] ≫ a₀ := sqA.fac_left
  have haP : aP ≫ φ = i ▷ P ≫ tP := sqA.fac_right
  let tLeaf (l : I) : (Δ[0] : SSet.{u}) ⟶ T := discreteVertex l ≫ j ≫ τ
  let atLeaf (X : SSet.{u}) (l : I) :=
    lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ discreteVertex l ≫ j)
  have hleaf (l : I) : atLeaf A l ≫ aP ≫ φ =
      stdSimplex.isTerminalObj₀.from A ≫ tLeaf l := by
    rw [haP]
    dsimp only [tP, atLeaf, tLeaf]
    rw [CartesianMonoidalCategory.whiskerRight_snd_assoc, CartesianMonoidalCategory.lift_snd_assoc,
      Category.assoc, Category.assoc]
  choose f hf hft using fun l ↦ extendAtUnary φ (p ≫ q ≫ r) one i h (tLeaf l)
    (unary l) (atLeaf A l ≫ aP) (by rw [Category.assoc, hleaf])
  let col := isColimitCofanMkObjOfIsColimit (tensorLeft B) _ _
    (nonempty_isColimit_discreteVertex I).some
  let bJ : B ⊗ J ⟶ simplicialUndercategory c := Cofan.IsColimit.desc col fun l ↦ fst B Δ[0] ≫ f l
  have bJ_def (l : I) : B ◁ discreteVertex l ≫ bJ = fst B Δ[0] ≫ f l :=
    Cofan.IsColimit.fac col _ l
  have hbJ : bJ ≫ φ = B ◁ j ≫ tP := by
    apply Cofan.IsColimit.hom_ext col
    intro l
    change B ◁ discreteVertex l ≫ bJ ≫ φ = B ◁ discreteVertex l ≫ B ◁ j ≫ tP
    rw [reassoc_of% (bJ_def l), hft]
    dsimp only [tLeaf, tP]
    rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      ← Category.assoc (fst B Δ[0]), stdSimplex.isTerminalObj₀.hom_ext (fst B Δ[0] ≫ stdSimplex.isTerminalObj₀.from B)
        (snd B Δ[0])]
  have habJ : A ◁ j ≫ aP = i ▷ J ≫ bJ := by
    let colA := isColimitCofanMkObjOfIsColimit (tensorLeft A) _ _
      (nonempty_isColimit_discreteVertex I).some
    apply Cofan.IsColimit.hom_ext colA
    intro l
    change A ◁ discreteVertex l ≫ A ◁ j ≫ aP = A ◁ discreteVertex l ≫ i ▷ J ≫ bJ
    rw [whisker_exchange_assoc, bJ_def, CartesianMonoidalCategory.whiskerRight_fst_assoc, hf]
    rw [← whiskerLeft_comp_assoc, ← Category.assoc]
    apply congrArg (· ≫ aP)
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [atLeaf]
      rw [CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.comp_id]
    · dsimp only [atLeaf]
      rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
        CartesianMonoidalCategory.lift_snd, ← Category.assoc (fst A Δ[0])]
      exact congrArg (· ≫ discreteVertex l ≫ j) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hrel (y : B _⦋0⦌) :
      IsRelativeLimitDiagram q (lift (SSet.const y) (𝟙 P) ≫ tP ≫ p) := by
    dsimp only [tP]
    rw [Category.assoc, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, hτ]
    exact hlim
  obtain ⟨f, hf, hf'⟩ := fillJoinAtRelativeLimit k i q c v tP aP bJ haP hbJ habJ hrel
  have h_f : f ≫ φ = stdSimplex.isTerminalObj₀.from B ≫ t := by
    dsimp only [tP] at hf'
    rwa [CartesianMonoidalCategory.lift_snd_assoc, Category.assoc, hτ₀] at hf'
  have h_i : i ≫ f = a₀ := by
    rw [← CartesianMonoidalCategory.lift_whiskerLeft_assoc, haP₀,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] at hf
    exact hf
  refine ⟨⟨⟨pullback.lift f (stdSimplex.isTerminalObj₀.from B) h_f, ?_, ?_⟩⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h_i]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact terminalIsTerminal.hom_ext _ _

/-- Higher Algebra, Lemma 3.1.1.12 (p. 323). Unary destinations detect relative operadic colimits. -/
public theorem relativeOperadicColimitUnaryDetection :
    HASpec.relativeOperadicColimitUnaryDetection.{u} := by
  change ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
      Operad.IsInfinityOperad r → Operad.IsInfinityOperad (q ≫ r) →
      Operad.IsOperadFibration (q ≫ r) r q →
      ∀ (K : SSet.{u}) (c : simplicialRightCone K ⟶ C),
        let i := simplicialRightConeDiagram.app K
        let t := relativeSimplicialUndercategoryProjection i c q ≫ q ≫ r
        let one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
          SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
        IsRelativeColimitDiagram q c ↔ trivialKanFibrations
          (pullback.snd (simplicialUndercategoryRelativeComparison i c q) (pullback.fst t one))
  intro O C _ _ r q hO hC hq K c i t one
  refine ⟨unaryDetection_forward q c (pullback.fst t one), fun h ↦ ?_⟩
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  let k := LeanFormalizations.Quasicategories.simplicialJoinInl K (Δ[0] : SSet.{u})
  let : Mono k := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  exact trivialKanFibrations_of_isLeftFibration_of_contractibleFibers _
    (isLeftFibration_simplicialUndercategoryRelativeComparison k c q)
    (unaryDetection_fiber r q hO hC hq c h)

end HABook
