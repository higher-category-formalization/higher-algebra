module

public import HigherAlgebra.ModelCategory.SimplicialResolutionMaps
public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedDiagramTensorCofibrations
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal

/-!
# Diagrams of simplicial sets of maps to a simplicial object

Let `S` be a simplicial object of a combinatorial model category `A`. Assume that restriction along
each cofibration of `A` is a Kan fibration on the simplicial sets of maps to `S`. We show that a
projective cofibration between small diagrams in `A` induces an injective fibration between the
diagrams of simplicial sets of maps to `S` (`injectiveFibrations_mapsTo`). So a projectively
cofibrant diagram gives an injectively fibrant diagram (`isInjectivelyFibrant_mapsTo`).

Maps to `S` carry colimits to limits. So the maps of diagrams with this property form a weakly
saturated class, and we only have to consider the free diagrams on cofibrations of `A`. A lifting
problem against such a map is a lifting problem at a single index.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite
open HigherToposTheory
open scoped Simplicial

universe w v u

namespace HigherAlgebra

attribute [local instance] kanQuillenModelCategory

variable {A : Type u} [Category.{v} A] {I : Type w} [SmallCategory I]

section Fibrancy

variable {J : Type*} [Category* J] {B : Type*} [Category* B] [ModelCategory B]

private theorem isInjectivelyFibrant_of_isTerminal {F T : J ⥤ B} (hT : IsTerminal T) (p : F ⟶ T)
    (hp : injectiveFibrations J B p) : IsInjectivelyFibrant F := by
  let hT' := Functor.isTerminalConst J (terminalIsTerminal (C := B))
  have h : p ≫ (hT.uniqueUpToIso hT').hom = hT'.from F := hT'.hom_ext _ _
  rw [IsInjectivelyFibrant, ← h]
  intro X Y i hi
  have := hp i hi
  infer_instance

/-- Restriction along an equivalence of index categories preserves injectively fibrant diagrams. -/
theorem _root_.HigherToposTheory.IsInjectivelyFibrant.whiskerLeft_equivalence {K : Type*}
    [Category* K] {F : J ⥤ B} (hF : IsInjectivelyFibrant F) (e : K ≌ J) :
    IsInjectivelyFibrant (e.functor ⋙ F) := by
  let hT := Functor.isTerminalConst J (terminalIsTerminal (C := B))
  let E : (K ⥤ B) ≌ (J ⥤ B) := e.congrLeft
  refine isInjectivelyFibrant_of_isTerminal
    (hT.isTerminalObj E.inverse) (E.inverse.map (hT.from F)) fun X Y i hi ↦ ?_
  exact (E.toAdjunction.hasLiftingProperty_iff i (hT.from F)).1
    (hF (E.functor.map i) ⟨fun j ↦ hi.1 (e.inverse.obj j), fun j ↦ hi.2 (e.inverse.obj j)⟩)

end Fibrancy

section Free

variable [HasCoproducts.{w} A]

/-- The diagram of simplicial sets of maps from the values of a diagram to `Y`. -/
private abbrev maps (F : I ⥤ A) (Y : SimplicialObject A) : Iᵒᵖ ⥤ SSet.{v} := F.op ⋙ mapsTo Y

private theorem ι_free_map (x : A) {i k k' : I} (g : i ⟶ k) (q : k ⟶ k') :
    Sigma.ι (fun _ : i ⟶ k ↦ x) g ≫ ((evaluationLeftAdjoint A i).obj x).map q =
      Sigma.ι (fun _ : i ⟶ k' ↦ x) (g ≫ q) := by
  exact Sigma.ι_comp_desc (fun g : i ⟶ k ↦ Sigma.ι (fun _ : i ⟶ k' ↦ x) (g ≫ q)) g

/-- The map `x ⟶ Y _⦋n⦌` of an element of a free diagram at the morphism `g`. -/
private theorem ι_app {Y : SimplicialObject A} {i : I} {x : A} {Z : Iᵒᵖ ⥤ SSet.{v}}
    (a : Z ⟶ maps ((evaluationLeftAdjoint A i).obj x) Y) {k : I} (g : i ⟶ k) (n)
    (z : (Z.obj (op k)).obj n) :
    Sigma.ι (fun _ : i ⟶ k ↦ x) g ≫ (show (∐ fun _ : i ⟶ k ↦ x) ⟶ Y.obj n from
        (a.app (op k)).app n z) =
      Sigma.ι (fun _ : i ⟶ i ↦ x) (𝟙 i) ≫ (show (∐ fun _ : i ⟶ i ↦ x) ⟶ Y.obj n from
        (a.app (op i)).app n ((Z.map g.op).app n z)) := by
  have h : (a.app (op i)).app n ((Z.map g.op).app n z) =
      ((evaluationLeftAdjoint A i).obj x).map g ≫ (a.app (op k)).app n z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality g.op) n) z
  refine Eq.trans ?_ (congrArg (Sigma.ι (fun _ : i ⟶ i ↦ x) (𝟙 i) ≫ ·) h.symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  exact (congrArg (Sigma.ι (fun _ : i ⟶ k ↦ x)) (Category.id_comp g).symm).trans
    (ι_free_map x _ g).symm

/-- A lifting problem against the map of a free diagram is a lifting problem at one index. -/
private theorem hasLiftingProperty_free (Y : SimplicialObject A) (i : I) {x x' : A} (f : x ⟶ x')
    {Z Z' : Iᵒᵖ ⥤ SSet.{v}} (j : Z ⟶ Z')
    (h : HasLiftingProperty (j.app (op i)) ((mapsTo Y).map f.op)) :
    HasLiftingProperty j (Functor.whiskerRight
      (NatTrans.op ((evaluationLeftAdjoint A i).map f)) (mapsTo Y)) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let r (t : A) : (mapsTo Y).obj (op (∐ fun _ : i ⟶ i ↦ t)) ⟶ (mapsTo Y).obj (op t) :=
    (mapsTo Y).map (Sigma.ι (fun _ : i ⟶ i ↦ t) (𝟙 i)).op
  have sqe (k : I) (n) (z : (Z.obj (op k)).obj n) :
      ((evaluationLeftAdjoint A i).map f).app k ≫ (show (∐ fun _ : i ⟶ k ↦ x') ⟶ Y.obj n from
        (a.app (op k)).app n z) = (b.app (op k)).app n ((j.app (op k)).app n z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq.w (op k)) n) z
  have hι (k : I) (g : i ⟶ k) : Sigma.ι (fun _ : i ⟶ k ↦ x) g ≫
      ((evaluationLeftAdjoint A i).map f).app k = f ≫ Sigma.ι (fun _ : i ⟶ k ↦ x') g :=
    Sigma.ι_comp_desc _ _
  have sq' : CommSq (a.app (op i) ≫ r x') (j.app (op i)) ((mapsTo Y).map f.op)
      (b.app (op i) ≫ r x) := ⟨by
    ext n z
    refine Eq.trans ?_ (congrArg (Sigma.ι (fun _ : i ⟶ i ↦ x) (𝟙 i) ≫ ·) (sqe i n z))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (hι i (𝟙 i)).symm)
    exact (Category.assoc _ _ _).symm⟩
  let l : Z'.obj (op i) ⟶ (mapsTo Y).obj (op x') := sq'.lift
  have hl (n) (z) : l.app n ((j.app (op i)).app n z) =
      Sigma.ι (fun _ : i ⟶ i ↦ x') (𝟙 i) ≫ (show (∐ fun _ : i ⟶ i ↦ x') ⟶ Y.obj n from
        (a.app (op i)).app n z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_left n) z
  have hl' (n) (z) : f ≫ (show x' ⟶ Y.obj n from l.app n z) =
      Sigma.ι (fun _ : i ⟶ i ↦ x) (𝟙 i) ≫ (show (∐ fun _ : i ⟶ i ↦ x) ⟶ Y.obj n from
        (b.app (op i)).app n z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right n) z
  let L (k : Iᵒᵖ) (n) (z : (Z'.obj k).obj n) : (∐ fun _ : i ⟶ k.unop ↦ x') ⟶ Y.obj n :=
    Sigma.desc fun g : i ⟶ k.unop ↦ l.app n ((Z'.map g.op).app n z)
  have hL (k : Iᵒᵖ) (n) (z : (Z'.obj k).obj n) (g : i ⟶ k.unop) :
      Sigma.ι (fun _ : i ⟶ k.unop ↦ x') g ≫ L k n z = l.app n ((Z'.map g.op).app n z) :=
    Sigma.ι_comp_desc _ _
  refine ⟨⟨⟨{ app := fun k ↦ { app := fun n ↦ ↾L k n, naturality := ?_ }
              naturality := ?_ }, ?_, ?_⟩⟩⟩
  · intro n m α
    ext z
    refine Sigma.hom_ext _ _ fun g ↦ (hL _ _ _ g).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ Y.map α) (hL _ _ _ g).symm)
    refine Eq.trans ?_ (l.naturality_apply α _)
    exact congrArg (l.app m) ((Z'.map g.op).naturality_apply α z)
  · intro k k' q
    ext n z
    refine Sigma.hom_ext _ _ fun g ↦ (hL _ _ _ g).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ L k n z) (ι_free_map x' g q.unop).symm)
    refine Eq.trans ?_ (hL _ _ _ (g ≫ q.unop)).symm
    refine congrArg (l.app n) ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Z'.map_comp q g.op) n) z).symm
  · ext k n z
    refine Sigma.hom_ext _ _ fun g ↦ (hL _ _ _ g).trans ?_
    refine Eq.trans ?_ (ι_app a g n z).symm
    refine Eq.trans ?_ (hl n _)
    exact congrArg (l.app n) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (j.naturality g.op) n) z).symm
  · ext k n z
    refine Sigma.hom_ext _ _ fun g ↦ ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L k n z) (hι _ g)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (hL k n z g)).trans ?_)
    exact (hl' n _).trans (ι_app b g n z).symm

end Free

variable (I) in
/-- The contravariant functor that sends a diagram to the simplicial sets of maps from its values to
`Y`, as a covariant functor to the opposite category. -/
private abbrev mapsFunctor (Y : SimplicialObject A) : (I ⥤ A) ⥤ (Iᵒᵖ ⥤ SSet.{v})ᵒᵖ :=
  (Functor.opHom I A ⋙ (Functor.whiskeringRight _ _ _).obj (mapsTo Y)).rightOp

private instance [UnivLE.{w, v}] : HasLimitsOfSize.{w, w} SSet.{v} :=
  functorCategoryHasLimitsOfSize

private instance [UnivLE.{w, v}] (Y : SimplicialObject A) :
    PreservesLimitsOfSize.{w, w} (mapsTo Y) := by
  have := preservesLimitsOfSize_shrink.{w, w, w, w} (coyoneda (C := A))
  exact comp_preservesLimits _ _

private instance [UnivLE.{w, v}] [HasColimitsOfSize.{w, w} A] (Y : SimplicialObject A) :
    PreservesColimitsOfSize.{w, w} (mapsFunctor I Y) := by
  have h : (Functor.opHom I A).IsEquivalence :=
    inferInstanceAs (Functor.opUnopEquiv I A).functor.IsEquivalence
  have : PreservesLimitsOfSize.{w, w} ((Functor.whiskeringRight Iᵒᵖ _ _).obj (mapsTo Y)) :=
    ⟨fun {_ _} ↦ inferInstance⟩
  exact preservesColimitsOfSize_rightOp _

variable [UnivLE.{w, v}] [ModelCategory A] [IsLocallyPresentable.{w} A]

/-- Let `S` be a simplicial object such that restriction along each cofibration `x ⟶ x'` of `A` is a
Kan fibration on the simplicial sets of maps to `S`. Then a projective cofibration of diagrams in
`A` induces an injective fibration on the diagrams of simplicial sets of maps to `S`. -/
theorem injectiveFibrations_mapsTo {G G' : MorphismProperty A} [IsSmall.{w} G] [IsSmall.{w} G']
    (hG : G.rlp = trivialFibrations A) (hG' : G'.rlp = fibrations A) {S : SimplicialObject A}
    (hY : ∀ ⦃x x' : A⦄ (i : x ⟶ x'), cofibrations A i →
      SSet.modelCategoryQuillen.J.rlp ((mapsTo S).map i.op))
    {F F' : I ⥤ A} (f : F ⟶ F') (hf : projectiveCofibrations I A f) :
    injectiveFibrations Iᵒᵖ SSet.{v} (Functor.whiskerRight (NatTrans.op f) (mapsTo S)) := by
  have hf' : weakSaturation.{w} (projectiveGenerators I G) f := by
    let := projectiveDiagramModelCategory I A G G' hG hG'
    have h := (projectiveDiagramModelCategory_generators (J := I) G G' hG hG').1
    rw [(projectiveDiagramModelCategory_classes (J := I) G G' hG hG').2.2] at h
    exact h ▸ hf
  let W : MorphismProperty (Iᵒᵖ ⥤ SSet.{v}) :=
    injectiveCofibrations Iᵒᵖ SSet.{v} ⊓ diagramWeakEquivalences Iᵒᵖ SSet.{v}
  have := EnrichedModel.isWeaklySaturated_inverseImage_of_preservesColimits.{w}
    (mapsFunctor I S) W.op.llp
  have hle : weakSaturation.{w} (projectiveGenerators I G) ≤
      W.op.llp.inverseImage (mapsFunctor I S) := by
    refine weakSaturation_le ?_
    rw [projectiveGenerators_eq_ofHoms]
    intro B B' _ h
    obtain ⟨i, g⟩ := h
    intro Z Z' j hj
    have hg : cofibrations A (G.homFamily g) := by
      rw [← trivialFibrations_llp, ← hG]
      exact le_llp_rlp _ _ g.prop
    refine (HasLiftingProperty.iff_op).1 (hasLiftingProperty_free S i _ j.unop ?_)
    have hj : trivialCofibrations SSet.{v} (j.unop.app (op i)) := ⟨hj.1 (op i), hj.2 (op i)⟩
    have hYg := hY _ hg
    rw [← SSet.modelCategoryQuillen.fibrations_eq] at hYg
    exact hasLiftingProperty_of_wfs _ _ hj hYg
  intro Z Z' j hj
  exact (HasLiftingProperty.iff_op).2 (hle _ hf' j.op hj)

/-- Let `S` be a simplicial object such that restriction along each cofibration `x ⟶ x'` of `A` is a
Kan fibration on the simplicial sets of maps to `S`. Then the simplicial sets of maps from the
values of a projectively cofibrant diagram to `S` form an injectively fibrant diagram. -/
theorem isInjectivelyFibrant_mapsTo {G G' : MorphismProperty A} [IsSmall.{w} G] [IsSmall.{w} G']
    (hG : G.rlp = trivialFibrations A) (hG' : G'.rlp = fibrations A) {S : SimplicialObject A}
    (hS : ∀ ⦃x x' : A⦄ (i : x ⟶ x'), cofibrations A i →
      SSet.modelCategoryQuillen.J.rlp ((mapsTo S).map i.op))
    {F : I ⥤ A} (hF : IsProjectivelyCofibrant F) : IsInjectivelyFibrant (F.op ⋙ mapsTo S) := by
  have hT : IsTerminal (((Functor.const I).obj (⊥_ A)).op ⋙ mapsTo S) :=
    CategoryTheory.Functor.isTerminal fun _ ↦ CategoryTheory.Functor.isTerminal fun n ↦
      (Types.isTerminalEquivUnique _).symm
        { default := (initial.to _ : ⊥_ A ⟶ S.obj n)
          uniq f := initial.hom_ext (f : ⊥_ A ⟶ S.obj n) _ }
  exact isInjectivelyFibrant_of_isTerminal hT _ (injectiveFibrations_mapsTo hG hG' hS _ hF)

end HigherAlgebra
