module

public import HigherAlgebra.Operad.PreoperadMonoidal
public import HigherAlgebra.Operad.SmashConeMarkings
public import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherAlgebra.MarkedSimplicialSet.Cofibrations
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherToposTheory.Appendix.TerminalExtension
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import LeanFormalizations.Quasicategories.SuffixPointJoinHorn
-- The explicit limit/cone map constructors and the boundary pushout in all dimensions are private.
import all HigherAlgebra.MarkedSimplicialSet.MarkedCones
import all HigherAlgebra.Fibrations.RelativeInitialVertices

/-!
# Pushout-products of operadic anodyne maps with cofibrations

We prove the categorical-pattern pushout-product theorem (Higher Algebra, Proposition B.1.9)
for the operadic pattern of `POp = MarkedOver inertEdges` and its product pattern on
`ProdOp = MarkedOver productEdges`.

Let `G ⊔ ⨆ N, operadicConeFamily N` be the small generating set for the operadic local objects
(left marked anodyne maps together with the limit and cone lifting maps over `inertCone N`).
For every generator `u` in this set, every cofibration `j` in `POp`, and every product-pattern
test object `W : ProdOp`, the pushout-product `boxPushoutProduct u j` has the left lifting
property against `terminal.from W`.

We reduce `j` to the two classes of cofibration generators in `MarkedSSet`:
* Left marked anodyne generators `u` are handled directly by `leftMarkedAnodyne_pushoutObjObj`.
* For the edge-marking generator `(Δ[1])♭ ⟶ (Δ[1])♯`, cone maps use `SmashPattern.marked_cone_left`
  while limit maps are already surjective on vertices and marked edges.
* For flat boundary inclusions `(∂Δ[m])♭ ⟶ (Δ[m])♭`, dimension `m = 0` reduces to the cone and
  limit tests on `TestObject W`, while `m > 0` applies `JoinPrism.fill_cone` and
  `JoinPrism.fill_iso` (using join associativity and `Fibrations.exists_boundary_pushout`).

By associativity of `box` with the simplicial tensor `MarkedOver.tensor`, lifting against all
test objects for all cofibrations `j` implies that `boxPushoutProduct u j` is a
`ProductEquivalence` for every operadic anodyne map `u` and every cofibration `j`.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherAlgebra.MarkedOver HigherAlgebra.Operad.SmashPattern HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory HigherAlgebra.SimplicialSet
open HigherToposTheory (IsCocartesianEdge MarkedSSet MarkedSSetOver
  simplicialGeometricWeakEquivalences simplicialJoin simplicialJoinAssocIso
  simplicialJoinAssocIso_naturality simplicialJoinBifunctor simplicialJoinFixedRight
  simplicialJoinFixedRight_preservesConnectedColimits simplicialJoinInl simplicialJoinInr
  simplicialJoinInl_naturality simplicialJoinInr_naturality simplicialLeftCone
  simplicialLeftConeDiagram simplicialLeftConePoint mapInl_simplicialJoinAssocIso_hom
  mapInr_simplicialJoinAssocIso_hom weakSaturation)
open HigherToposTheory.MarkedSSet (cofibrationGenerators edgeMarkingGenerator flat
  flatBoundaryGenerators sharp)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.TerminalExtension (hasLiftingProperty_iff_of_isTerminal)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Operad

noncomputable section

/-! ### Generating operadic anodyne maps -/

/-- For each finite pointed set `N`, the maps for relative limits and for lifting marked cones
over `inertCone N`. -/
def operadicConeFamily (N : FinitePointed.{u}) : MorphismProperty POp.{u} :=
  limitMaps (inertCone N) const_mem_inertEdges (leg_inertCone_mem N) ⊔
    coneMaps (inertCone N) const_mem_inertEdges (leg_inertCone_mem N)

/-- The union of two small morphism properties is small. -/
theorem isSmall_sup {C : Type*} [Category* C] (P Q : MorphismProperty C) [IsSmall.{u} P]
    [IsSmall.{u} Q] : IsSmall.{u} (P ⊔ Q) :=
  ⟨(inferInstance : Small.{u} (P.toSet ∪ Q.toSet : Set _))⟩

instance isSmall_operadicConeFamily (N : FinitePointed.{u}) :
    IsSmall.{u} (operadicConeFamily N) :=
  isSmall_sup _ _

/-- The cone family maps are cofibrations in `POp`. -/
theorem operadicConeFamily_le_cofibrations (N : FinitePointed.{u}) :
    operadicConeFamily N ≤ MarkedOver.cofibrations inertEdges :=
  sup_le (limitMaps_le_cofibrations _ _ _) (coneMaps_le_cofibrations _ _ _)

private theorem iSup_operadicConeFamily_rlp_iff {X Y : POp.{u}} (F : X ⟶ Y) :
    (⨆ N, operadicConeFamily N).rlp F ↔
      (∀ N, HasMarkedLimits (inertCone N) F) ∧ ∀ N, LiftsMarkedCones (inertCone N) F := by
  simp_rw [← limitMaps_rlp_iff _ const_mem_inertEdges (leg_inertCone_mem _),
    ← coneMaps_rlp_iff _ const_mem_inertEdges (leg_inertCone_mem _), ← forall_and]
  constructor
  · intro h N
    exact ⟨fun _ _ i hi ↦ h i ((le_iSup operadicConeFamily N) _ (Or.inl hi)),
      fun _ _ i hi ↦ h i ((le_iSup operadicConeFamily N) _ (Or.inr hi))⟩
  · intro h A B i hi
    obtain ⟨N, hi | hi⟩ := (iSup_iff _ _).1 hi
    · exact (h N).1 i hi
    · exact (h N).2 i hi

/-- The local objects for `G ⊔ ⨆ N, operadicConeFamily N` are the marked ∞-operads. -/
theorem isLocal_operadicGenerators_iff [HasTerminal POp.{u}]
    {G : MorphismProperty POp.{u}} (hG : G.rlp = (leftMarkedAnodyneOver inertEdges).rlp)
    {Z : POp.{u}} :
    IsLocal (G ⊔ ⨆ N, operadicConeFamily N) Z ↔ IsMarkedOperad Z := by
  have hbase : IsMarkedOperad Z ↔
      IsLocal (leftMarkedAnodyneOver inertEdges) Z ∧
        (∀ N, HasMarkedLimits (inertCone N) ((isTerminalBase const_mem_inertEdges).from Z)) ∧
        ∀ N, LiftsMarkedCones (inertCone N) ((isTerminalBase const_mem_inertEdges).from Z) := by
    rw [isLocal_leftMarkedAnodyneOver_iff_hasInertLifts]
    constructor
    · rintro ⟨_, ⟨h₁, h₂, h₃⟩, hm⟩
      have : InnerFibration Z.obj.hom.hom :=
        (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
      exact ⟨⟨this, hm, h₁⟩, (hasMarkedLimits_inertCone_iff hm).2 h₂,
        (liftsMarkedCones_inertCone_iff hm).2 h₃⟩
    · rintro ⟨⟨h, hm, h₁⟩, h₂, h₃⟩
      have := quasicategory_of_innerFibration Z.obj.hom.hom
      exact ⟨this, ⟨h₁, (hasMarkedLimits_inertCone_iff hm).1 h₂,
        (liftsMarkedCones_inertCone_iff hm).1 h₃⟩, hm⟩
  rw [hbase, ← iSup_operadicConeFamily_rlp_iff, IsLocal, IsLocal, ← hG]
  have h : (⨆ N, operadicConeFamily N).rlp (terminal.from Z) ↔
      (⨆ N, operadicConeFamily N).rlp ((isTerminalBase const_mem_inertEdges).from Z) :=
    forall₃_congr fun _ _ i ↦ imp_congr_right fun _ ↦
      hasLiftingProperty_iff_of_isTerminal i _ _ terminalIsTerminal
        (isTerminalBase const_mem_inertEdges)
  rw [← h]
  exact ⟨fun H ↦ ⟨fun _ _ i hi ↦ H i (Or.inl hi), fun _ _ i hi ↦ H i (Or.inr hi)⟩,
    fun H _ _ i hi ↦ hi.elim (H.1 i) (H.2 i)⟩

/-! ### Pushout-products for `boxFunctor` -/

/-- The pushout-product map in `ProdOp` of two morphisms in `POp`. -/
abbrev boxPushoutProduct [HasFiniteColimits ProdOp.{u}] {A A' B B' : POp.{u}}
    (u : A ⟶ A') (j : B ⟶ B') :=
  (Functor.PushoutObjObj.ofHasPushout boxFunctor.{u} u j).ι

/-- The pushout-product of two cofibrations in `POp` is a cofibration in `ProdOp`. -/
theorem cofibrations_boxPushoutProduct {A A' B B' : POp.{u}} (u : A ⟶ A') (j : B ⟶ B')
    (hu : MarkedOver.cofibrations inertEdges u) (hj : MarkedOver.cofibrations inertEdges j)
    (P : boxFunctor.{u}.PushoutObjObj u j) :
    MarkedOver.cofibrations productEdges P.ι := by
  have := underlying_isLeftAdjoint productEdges_const.{u}
  have : Mono u.hom.left.hom := hu
  have : Mono j.hom.left.hom := hj
  let Q : (curriedTensor SSet.{u}).PushoutObjObj u.hom.left.hom j.hom.left.hom :=
    { pt := (underlying productEdges).obj P.pt
      inl := (underlying productEdges).map P.inl
      inr := (underlying productEdges).map P.inr
      isPushout := P.isPushout.map (underlying productEdges)
      ι := (underlying productEdges).map P.ι
      inl_ι := ((underlying productEdges).map_comp _ _).symm.trans
        (congrArg (underlying productEdges).map P.inl_ι)
      inr_ι := ((underlying productEdges).map_comp _ _).symm.trans
        (congrArg (underlying productEdges).map P.inr_ι) }
  exact SSet.mono_pushoutProduct Q

/-- Unpacking lifting of a pushout-product `boxPushoutProduct u j` against a terminal map. -/
private theorem hasLiftingProperty_boxPushoutProduct_terminal_iff [HasTerminal ProdOp.{u}]
    {A A' B B' : POp.{u}} (u : A ⟶ A') (j : B ⟶ B')
    (P : boxFunctor.{u}.PushoutObjObj u j) (W : ProdOp.{u}) :
    HasLiftingProperty P.ι (terminal.from W) ↔
      ∀ (f : box A' B ⟶ W) (g : box A B' ⟶ W),
        boxMap u (𝟙 B) ≫ f = boxMap (𝟙 A) j ≫ g →
          ∃ l : box A' B' ⟶ W, boxMap (𝟙 A') j ≫ l = f ∧ boxMap u (𝟙 B') ≫ l = g := by
  constructor
  · intro h f g hfg
    let a : P.pt ⟶ W := P.isPushout.desc f g hfg
    have sq : CommSq a P.ι (terminal.from W) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    refine ⟨sq.lift, ?_, ?_⟩
    · have h1 : (boxFunctor.obj A').map j ≫ sq.lift = f := by
        rw [← P.inl_ι, Category.assoc, sq.fac_left]
        exact P.isPushout.inl_desc f g hfg
      exact h1
    · have h2 : (boxFunctor.map u).app B' ≫ sq.lift = g := by
        rw [← P.inr_ι, Category.assoc, sq.fac_left]
        exact P.isPushout.inr_desc f g hfg
      exact h2
  · intro h
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨l, hl₁, hl₂⟩ := h (P.inl ≫ a) (P.inr ≫ a) (P.isPushout.w_assoc a)
    let l' : (boxFunctor.obj A').obj B' ⟶ W := l
    refine ⟨⟨⟨l', P.isPushout.hom_ext ?_ ?_, terminal.hom_ext _ _⟩⟩⟩
    · rw [P.inl_ι_assoc]
      exact hl₁
    · rw [P.inr_ι_assoc]
      exact hl₂

/-! ### Case 1: Left marked anodyne maps -/

private theorem hasLift_box_leftMarkedAnodyne [HasTerminal ProdOp.{u}]
    {A A' B B' : POp.{u}} {u : A ⟶ A'} {j : B ⟶ B'}
    (hu : leftMarkedAnodyneOver inertEdges u) (hj : MarkedOver.cofibrations inertEdges j)
    (P : boxFunctor.{u}.PushoutObjObj u j) {W : ProdOp.{u}} (hW : TestObject W) :
    HasLiftingProperty P.ι (terminal.from W) := by
  have := forgetBase_isLeftAdjoint productEdges_const.{u}
  let Q : (curriedTensor MarkedSSet.{u}).PushoutObjObj u.hom.left j.hom.left :=
    { pt := (forgetBase productEdges).obj P.pt
      inl := (forgetBase productEdges).map P.inl
      inr := (forgetBase productEdges).map P.inr
      isPushout := P.isPushout.map (forgetBase productEdges)
      ι := (forgetBase productEdges).map P.ι
      inl_ι := ((forgetBase productEdges).map_comp _ _).symm.trans
        (congrArg (forgetBase productEdges).map P.inl_ι)
      inr_ι := ((forgetBase productEdges).map_comp _ _).symm.trans
        (congrArg (forgetBase productEdges).map P.inr_ι) }
  have hL : leftMarkedAnodyneOver productEdges P.ι :=
    leftMarkedAnodyne_pushoutObjObj hu ((MarkedSSet.cofibrations_iff _).2 hj) Q
  exact (hasLiftingProperty_iff_of_isTerminal P.ι _ _ terminalIsTerminal
    (isTerminalBase productEdges_const)).2 (hW.1 P.ι hL)

/-! ### Helpers for cofibration generators -/

private theorem flatBoundary_iso {X Y : MarkedSSet.{u}} {g : X ⟶ Y}
    (hg : flatBoundaryGenerators g) :
    ∃ (m : ℕ) (e₁ : flat.obj (∂Δ[m] : SSet.{u}) ≅ X) (e₂ : flat.obj Δ[m] ≅ Y),
      e₁.hom ≫ g = flat.map (boundary m).ι ≫ e₂.hom := by
  cases hg with
  | mk m => exact ⟨m, Iso.refl _, Iso.refl _, by simp⟩

private theorem edgeMarking_isIso_hom {X Y : MarkedSSet.{u}} {g : X ⟶ Y}
    (hg : edgeMarkingGenerator g) : IsIso g.hom := by
  cases hg with
  | mk => exact inferInstanceAs (IsIso (𝟙 (Δ[1] : SSet.{u})))

/-! ### Case (2, II): Cone maps with an isomorphism on underlying simplicial sets -/

private theorem hasLift_box_cone_isIso_hom [HasTerminal ProdOp.{u}]
    (N : FinitePointed.{u}) {A A' B B' : POp.{u}} {u : A ⟶ A'} {j : B ⟶ B'}
    (hu : coneMaps (inertCone N) const_mem_inertEdges (leg_inertCone_mem N) u)
    [IsIso j.hom.left.hom] (P : boxFunctor.{u}.PushoutObjObj u j)
    {W : ProdOp.{u}} (hW : TestObject W) :
    HasLiftingProperty P.ι (terminal.from W) := by
  obtain ⟨⟨⟩⟩ := hu
  rw [hasLiftingProperty_boxPushoutProduct_terminal_iff]
  intro f g hfg
  let J := ULift.{u} (Fin N.arity)
  let D := nerve (Discrete J)
  let C := shape J
  let jInv : B'.obj.left.obj ⟶ B.obj.left.obj := inv j.hom.left.hom
  let fHom : C ⊗ B.obj.left.obj ⟶ W.obj.left.obj := f.hom.left.hom
  let gHom : D ⊗ B'.obj.left.obj ⟶ W.obj.left.obj := g.hom.left.hom
  let F : C ⊗ B'.obj.left.obj ⟶ W.obj.left.obj := (C ◁ jInv) ≫ fHom
  have hjB : jInv ≫ B.obj.hom.hom = B'.obj.hom.hom := by
    rw [IsIso.inv_comp_eq]
    exact (MarkedOver.hom_comp j).symm
  have hFbase : F ≫ W.obj.hom.hom = inertCone N ⊗ₘ B'.obj.hom.hom := by
    dsimp only [F, fHom]
    erw [Category.assoc, MarkedOver.hom_comp f]
    change (C ◁ jInv) ≫ (inertCone N ⊗ₘ B.obj.hom.hom) = _
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hjB]
  have hFf : (C ◁ j.hom.left.hom) ≫ F = fHom := by
    dsimp only [F]
    rw [← Category.assoc, ← whiskerLeft_comp, IsIso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  have hFg : (simplicialLeftConeDiagram.app D ▷ B'.obj.left.obj) ≫ F = gHom := by
    have h1 := congrArg (fun m ↦ m.hom.left.hom) hfg
    change (simplicialLeftConeDiagram.app D ⊗ₘ 𝟙 B.obj.left.obj) ≫ fHom =
      (𝟙 D ⊗ₘ j.hom.left.hom) ≫ gHom at h1
    apply (cancel_epi (D ◁ j.hom.left.hom)).1
    rw [← Category.assoc, whisker_exchange, Category.assoc, hFf, ← id_tensorHom]
    simpa only [tensorHom_id] using h1
  have hlegs : ∀ (x : B'.obj.left.obj _⦋0⦌) (k : J),
      lift (discreteConeLeg k) (SSet.const x) ≫ F ∈ W.obj.left.marked := by
    intro x k
    let x₀ : B.obj.left.obj _⦋0⦌ := jInv.app (op ⦋0⦌) x
    have hx : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ _) ≫ jInv = SSet.const x₀ :=
      SSet.const_comp x jInv
    have eq : lift (discreteConeLeg k) (SSet.const x) ≫ F =
        lift (discreteConeLeg k) (SSet.const x₀) ≫ fHom := by
      dsimp only [F]
      rw [← Category.assoc, lift_whiskerLeft, hx]
    rw [eq]
    exact f.hom.left.map_mem ⟨by erw [lift_fst]; exact Or.inl ⟨k, rfl⟩,
      by erw [lift_snd]; exact B.obj.left.const_mem x₀⟩
  have hleaves : ∀ e ∈ B'.obj.left.marked, ∀ k : J,
      lift (SSet.const (SSet.yonedaEquiv (discreteVertex k ≫ simplicialLeftConeDiagram.app D))) e ≫
        F ∈ W.obj.left.marked := by
    intro e he k
    let v : D _⦋0⦌ := SSet.yonedaEquiv (discreteVertex k)
    have hv : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ _) ≫ simplicialLeftConeDiagram.app D =
        SSet.const (SSet.yonedaEquiv (discreteVertex k ≫ simplicialLeftConeDiagram.app D)) := by
      rw [SSet.const_comp]
      congr 1
    have eq : lift (SSet.const (SSet.yonedaEquiv (discreteVertex k ≫
        simplicialLeftConeDiagram.app D))) e ≫ F = lift (SSet.const v) e ≫ gHom := by
      rw [← hFg, ← Category.assoc (lift (SSet.const v) e), lift_whiskerRight, hv]
    rw [eq]
    exact g.hom.left.map_mem ⟨by erw [lift_fst]; exact Or.inr ⟨v, rfl⟩,
      by erw [lift_snd]; exact he⟩
  have hFmarked : ∀ c ∈ ((MarkedSSet.ofEdges C (Set.range discreteConeLeg)) ⊗ B'.obj.left).marked,
      c ≫ F ∈ W.obj.left.marked := by
    intro c ⟨hc₁, hc₂⟩
    have hc : c = lift (c ≫ fst _ _) (c ≫ snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (lift_fst _ _).symm
      · exact (lift_snd _ _).symm
    rw [hc]
    exact marked_cone_left hW (specifiedCone_inertCone N) F hFbase hlegs hleaves _ hc₂ _ hc₁
  refine ⟨ObjectProperty.homMk (Over.homMk ⟨F, fun {_} h ↦ hFmarked _ h⟩
      (MarkedSSet.hom_ext hFbase)),
    MarkedOver.hom_ext ?_, MarkedOver.hom_ext ?_⟩
  · change (𝟙 C ⊗ₘ j.hom.left.hom) ≫ F = f.hom.left.hom
    rw [id_tensorHom]
    exact hFf
  · change (simplicialLeftConeDiagram.app D ⊗ₘ 𝟙 B'.obj.left.obj) ≫ F = g.hom.left.hom
    rw [tensorHom_id]
    exact hFg

/-! ### Case (3, II): Limit maps with an isomorphism on underlying simplicial sets -/

/-- Every vertex of `Δ[n] ⋆ C(J)` lies in the image of `(joinPushout J n).ι`. -/
private theorem joinPushout_surjective_zero (J : Type u) (n : ℕ) :
    Function.Surjective ((joinPushout J n).ι.app (op ⦋0⦌)) := by
  intro v
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ :=
    HigherToposTheory.simplicialJoin_vertex_mem_range (Δ[n] : SSet.{u}) (shape J) v
  · refine ⟨((simplicialJoinInl Δ[n] (nerve (Discrete J)) ≫
      (joinPushout J n).inl).app (op ⦋0⦌)) x, ?_⟩
    change ((simplicialJoinInl Δ[n] (nerve (Discrete J)) ≫ (joinPushout J n).inl) ≫
      (joinPushout J n).ι).app (op ⦋0⦌) x = _
    rw [Category.assoc, (joinPushout J n).inl_ι]
    change (simplicialJoinInl Δ[n] (nerve (Discrete J)) ≫
      simplicialJoinBifunctor.map
        (𝟙 Δ[n] ×ₘ simplicialLeftConeDiagram.app (nerve (Discrete J)))).app (op ⦋0⦌) x = _
    rw [simplicialJoinInl_naturality, Category.id_comp]
  · refine ⟨((simplicialJoinInr (∂Δ[n] : SSet.{u}) (shape J) ≫
      (joinPushout J n).inr).app (op ⦋0⦌)) y, ?_⟩
    change ((simplicialJoinInr (∂Δ[n] : SSet.{u}) (shape J) ≫ (joinPushout J n).inr) ≫
      (joinPushout J n).ι).app (op ⦋0⦌) y = _
    rw [Category.assoc, (joinPushout J n).inr_ι]
    change (simplicialJoinInr (∂Δ[n] : SSet.{u}) (shape J) ≫
      simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (shape J))).app (op ⦋0⦌) y = _
    rw [simplicialJoinInr_naturality, Category.id_comp]

private theorem hasLift_box_limit_isIso_hom [HasTerminal ProdOp.{u}]
    (N : FinitePointed.{u}) {A A' B B' : POp.{u}} {u : A ⟶ A'} {j : B ⟶ B'}
    (hu : limitMaps (inertCone N) const_mem_inertEdges (leg_inertCone_mem N) u)
    [IsIso j.hom.left.hom] (P : boxFunctor.{u}.PushoutObjObj u j)
    (W : ProdOp.{u}) :
    HasLiftingProperty P.ι (terminal.from W) := by
  obtain ⟨⟨n, σ, hσ⟩⟩ := hu
  rw [hasLiftingProperty_boxPushoutProduct_terminal_iff]
  intro f g hfg
  let J := ULift.{u} (Fin N.arity)
  let K := (joinPushout J n).pt
  let L := simplicialJoin Δ[n] (shape J)
  let ι := (joinPushout J n).ι
  let jInv : B'.obj.left.obj ⟶ B.obj.left.obj := inv j.hom.left.hom
  let fHom : L ⊗ B.obj.left.obj ⟶ W.obj.left.obj := f.hom.left.hom
  let gHom : K ⊗ B'.obj.left.obj ⟶ W.obj.left.obj := g.hom.left.hom
  let F : L ⊗ B'.obj.left.obj ⟶ W.obj.left.obj := (L ◁ jInv) ≫ fHom
  have hjB : jInv ≫ B.obj.hom.hom = B'.obj.hom.hom := by
    rw [IsIso.inv_comp_eq]
    exact (MarkedOver.hom_comp j).symm
  have hFbase : F ≫ W.obj.hom.hom = σ ⊗ₘ B'.obj.hom.hom := by
    dsimp only [F, fHom]
    erw [Category.assoc, MarkedOver.hom_comp f]
    change (L ◁ jInv) ≫ (σ ⊗ₘ B.obj.hom.hom) = _
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hjB]
  have hFf : (L ◁ j.hom.left.hom) ≫ F = fHom := by
    dsimp only [F]
    rw [← Category.assoc, ← whiskerLeft_comp, IsIso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  have hFg : (ι ▷ B'.obj.left.obj) ≫ F = gHom := by
    have h1 := congrArg (fun m ↦ m.hom.left.hom) hfg
    change (ι ⊗ₘ 𝟙 B.obj.left.obj) ≫ fHom =
      (𝟙 K ⊗ₘ j.hom.left.hom) ≫ gHom at h1
    apply (cancel_epi (K ◁ j.hom.left.hom)).1
    rw [← Category.assoc, whisker_exchange, Category.assoc]
    change (ι ▷ B.obj.left.obj) ≫ (L ◁ j.hom.left.hom) ≫ F = _
    rw [hFf, ← id_tensorHom]
    simpa only [tensorHom_id] using h1
  have hFmarked : ∀ c ∈ ((MarkedSSet.ofEdges L ((· ≫ ι) '' limitEdges J n)) ⊗ B'.obj.left).marked,
      c ≫ F ∈ W.obj.left.marked := by
    intro c ⟨hc₁, hc₂⟩
    let c' : (Δ[1] : SSet.{u}) ⟶ L ⊗ B'.obj.left.obj := c
    have hc : c' = lift (c' ≫ fst L B'.obj.left.obj) (c' ≫ snd L B'.obj.left.obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (lift_fst _ _).symm
      · exact (lift_snd _ _).symm
    change c' ≫ F ∈ W.obj.left.marked
    rw [hc]
    rcases hc₁ with ⟨e₀, he₀, heq⟩ | ⟨v, hv⟩
    · change e₀ ≫ ι = c' ≫ fst L B'.obj.left.obj at heq
      rw [← heq]
      have eq : lift (e₀ ≫ ι) (c' ≫ snd L B'.obj.left.obj) ≫ F =
          lift e₀ (c' ≫ snd L B'.obj.left.obj) ≫ gHom := by
        rw [← hFg, ← Category.assoc (lift e₀ _), lift_whiskerRight]
      rw [eq]
      exact g.hom.left.map_mem ⟨by erw [lift_fst]; exact Or.inl he₀,
        by erw [lift_snd]; exact hc₂⟩
    · obtain ⟨v₀, hv₀⟩ := joinPushout_surjective_zero J n v
      have eqv : (SSet.const v₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ι = SSet.const v := by
        rw [SSet.const_comp, hv₀]
      change SSet.const v = c' ≫ fst L B'.obj.left.obj at hv
      rw [← hv, ← eqv]
      have eq : lift ((SSet.const v₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ ι) (c' ≫ snd L B'.obj.left.obj) ≫ F =
          lift (SSet.const v₀) (c' ≫ snd L B'.obj.left.obj) ≫ gHom := by
        rw [← hFg, ← Category.assoc (lift (SSet.const v₀) _), lift_whiskerRight]
      rw [eq]
      exact g.hom.left.map_mem ⟨by erw [lift_fst]; exact Or.inr ⟨v₀, rfl⟩,
        by erw [lift_snd]; exact hc₂⟩
  refine ⟨ObjectProperty.homMk (Over.homMk ⟨F, fun {_} h ↦ hFmarked _ h⟩
      (MarkedSSet.hom_ext hFbase)),
    MarkedOver.hom_ext ?_, MarkedOver.hom_ext ?_⟩
  · change (𝟙 L ⊗ₘ j.hom.left.hom) ≫ F = f.hom.left.hom
    rw [id_tensorHom]
    exact hFf
  · change (ι ⊗ₘ 𝟙 B'.obj.left.obj) ≫ F = g.hom.left.hom
    rw [tensorHom_id]
    exact hFg

/-! ### Helper for preserving flat-factor markings when `0 < m` -/

private theorem flat_boundary_marked_lift {X : MarkedSSet.{u}} {m : ℕ} (hm : 0 < m)
    {W : MarkedSSet.{u}} (l : X.obj ⊗ Δ[m] ⟶ W.obj) (f : X ⊗ flat.obj (∂Δ[m] : SSet.{u}) ⟶ W)
    (hf : (X.obj ◁ (boundary m).ι) ≫ l = f.hom) :
    ∀ c ∈ (X ⊗ flat.obj Δ[m]).marked, c ≫ l ∈ W.marked := by
  intro c ⟨hc₁, hc₂⟩
  let c' : (Δ[1] : SSet.{u}) ⟶ X.obj ⊗ Δ[m] := c
  obtain ⟨v, hv⟩ : ∃ v : (Δ[m] : SSet.{u}) _⦋0⦌, c' ≫ snd X.obj Δ[m] = SSet.const v := by
    obtain ⟨v, hv⟩ := hc₂
    exact ⟨v, hv.symm⟩
  let v' : (∂Δ[m] : SSet.{u}) _⦋0⦌ := ⟨v, by rw [boundary_obj_eq_univ 0 m hm]; trivial⟩
  have hv' : (SSet.const v' : (Δ[1] : SSet.{u}) ⟶ _) ≫ (boundary m).ι = SSet.const v :=
    SSet.const_comp (X := (Δ[1] : SSet.{u})) v' (boundary m).ι
  have hc : c' = lift (c' ≫ fst X.obj Δ[m]) (SSet.const v') ≫ (X.obj ◁ (boundary m).ι) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [hv, hv']
  change c' ≫ l ∈ W.marked
  rw [hc, Category.assoc, hf]
  exact f.map_mem ⟨by erw [lift_fst]; exact hc₁, by erw [lift_snd]; exact ⟨v', rfl⟩⟩

/-! ### Case (2, I): Cone maps with flat boundary inclusions -/

private theorem hasLift_box_cone_flatBoundary [HasTerminal ProdOp.{u}]
    (N : FinitePointed.{u}) {A A' B B' : POp.{u}} {u : A ⟶ A'} {j : B ⟶ B'}
    (hu : coneMaps (inertCone N) const_mem_inertEdges (leg_inertCone_mem N) u)
    (hj : flatBoundaryGenerators j.hom.left) (P : boxFunctor.{u}.PushoutObjObj u j)
    {W : ProdOp.{u}} (hW : TestObject W) :
    HasLiftingProperty P.ι (terminal.from W) := by
  obtain ⟨⟨⟩⟩ := hu
  obtain ⟨m, eB, eB', hej⟩ := flatBoundary_iso hj
  have : IsIso eB.hom.hom := (MarkedSSet.forget.mapIso eB).isIso_hom
  have : IsIso eB'.hom.hom := (MarkedSSet.forget.mapIso eB').isIso_hom
  let eB'Hom : (Δ[m] : SSet.{u}) ⟶ B'.obj.left.obj := eB'.hom.hom
  let eB'Inv : B'.obj.left.obj ⟶ (Δ[m] : SSet.{u}) := eB'.inv.hom
  have hej' : eB.hom.hom ≫ j.hom.left.hom = (boundary m).ι ≫ eB'Hom :=
    congrArg MarkedSSet.Hom.hom hej
  have heB'_inv : eB'Hom ≫ eB'Inv = 𝟙 (Δ[m] : SSet.{u}) := by
    change (eB'.hom ≫ eB'.inv).hom = 𝟙 _
    rw [eB'.hom_inv_id, MarkedSSet.id_hom]
  rw [hasLiftingProperty_boxPushoutProduct_terminal_iff]
  intro f g hfg
  let J := ULift.{u} (Fin N.arity)
  let D := nerve (Discrete J)
  let C := shape J
  let q : Δ[m] ⟶ FinitePointed.nerve.{u} := eB'Hom ≫ B'.obj.hom.hom
  let f₀ : MarkedSSet.ofEdges C (Set.range discreteConeLeg) ⊗ flat.obj (∂Δ[m] : SSet.{u}) ⟶
      W.obj.left :=
    (MarkedSSet.ofEdges C (Set.range discreteConeLeg) ◁ eB.hom) ≫ f.hom.left
  let g₀ : MarkedSSet.ofEdges D ∅ ⊗ flat.obj Δ[m] ⟶ W.obj.left :=
    (MarkedSSet.ofEdges D ∅ ◁ eB'.hom) ≫ g.hom.left
  let f₀Hom : C ⊗ (∂Δ[m] : SSet.{u}) ⟶ W.obj.left.obj := f₀.hom
  let g₀Hom : D ⊗ Δ[m] ⟶ W.obj.left.obj := g₀.hom
  have hf₀_base : f₀Hom ≫ W.obj.hom.hom = (C ◁ (boundary m).ι) ≫ (inertCone N ⊗ₘ q) := by
    dsimp only [f₀Hom, f₀, q]
    erw [Category.assoc, MarkedOver.hom_comp f]
    have hq : eB.hom.hom ≫ B.obj.hom.hom = (boundary m).ι ≫ eB'Hom ≫ B'.obj.hom.hom := by
      rw [← MarkedOver.hom_comp j, ← Category.assoc, ← Category.assoc, hej']
    change (C ◁ eB.hom.hom) ≫ (inertCone N ⊗ₘ B.obj.hom.hom) = _
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hq, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]
  have hg₀_base : g₀Hom ≫ W.obj.hom.hom = (simplicialLeftConeDiagram.app D ▷ Δ[m]) ≫
      (inertCone N ⊗ₘ q) := by
    dsimp only [g₀Hom, g₀, q]
    erw [Category.assoc, MarkedOver.hom_comp g]
    change (D ◁ eB'Hom) ≫ ((simplicialLeftConeDiagram.app D ≫ inertCone N) ⊗ₘ B'.obj.hom.hom) =
      (simplicialLeftConeDiagram.app D ▷ Δ[m]) ≫ (inertCone N ⊗ₘ (eB'Hom ≫ B'.obj.hom.hom))
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp]
  have hcompat : (simplicialLeftConeDiagram.app D ▷ (∂Δ[m] : SSet.{u})) ≫ f₀Hom =
      (D ◁ (boundary m).ι) ≫ g₀Hom := by
    have h1 := congrArg (fun k ↦ k.hom.left.hom) hfg
    let fHom : C ⊗ B.obj.left.obj ⟶ W.obj.left.obj := f.hom.left.hom
    let gHom : D ⊗ B'.obj.left.obj ⟶ W.obj.left.obj := g.hom.left.hom
    change (simplicialLeftConeDiagram.app D ⊗ₘ 𝟙 B.obj.left.obj) ≫ fHom =
      (𝟙 D ⊗ₘ j.hom.left.hom) ≫ gHom at h1
    change (simplicialLeftConeDiagram.app D ▷ (∂Δ[m] : SSet.{u})) ≫ (C ◁ eB.hom.hom) ≫ fHom =
      (D ◁ (boundary m).ι) ≫ (D ◁ eB'Hom) ≫ gHom
    rw [← whisker_exchange_assoc, ← tensorHom_id, h1, ← Category.assoc, id_tensorHom]
    change (D ◁ eB.hom.hom ≫ D ◁ j.hom.left.hom) ≫ gHom = _
    rw [← whiskerLeft_comp, hej', whiskerLeft_comp, Category.assoc]
  suffices ∃ l₀ : MarkedSSet.ofEdges C (Set.range discreteConeLeg) ⊗ flat.obj Δ[m] ⟶ W.obj.left,
      l₀.hom ≫ W.obj.hom.hom = inertCone N ⊗ₘ q ∧
      (C ◁ (boundary m).ι) ≫ l₀.hom = f₀Hom ∧
      (simplicialLeftConeDiagram.app D ▷ Δ[m]) ≫ l₀.hom = g₀Hom by
    obtain ⟨l₀, hlbase, hlf, hlg⟩ := this
    let l₀Hom : C ⊗ Δ[m] ⟶ W.obj.left.obj := l₀.hom
    let l_m : MarkedSSet.ofEdges C (Set.range discreteConeLeg) ⊗ B'.obj.left ⟶ W.obj.left :=
      (MarkedSSet.ofEdges C (Set.range discreteConeLeg) ◁ eB'.inv) ≫ l₀
    have hlb : l_m.hom ≫ W.obj.hom.hom = inertCone N ⊗ₘ B'.obj.hom.hom := by
      dsimp only [l_m]
      erw [Category.assoc, hlbase]
      change (C ◁ eB'Inv) ≫ (inertCone N ⊗ₘ (eB'Hom ≫ B'.obj.hom.hom)) = _
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ← Category.assoc,
        ← MarkedSSet.comp_hom, eB'.inv_hom_id, MarkedSSet.id_hom, Category.id_comp]
    refine ⟨ObjectProperty.homMk (Over.homMk l_m (MarkedSSet.hom_ext hlb)),
      MarkedOver.hom_ext ?_, MarkedOver.hom_ext ?_⟩
    · apply (cancel_epi (C ◁ eB.hom.hom)).1
      change (C ◁ eB.hom.hom) ≫ (𝟙 C ⊗ₘ j.hom.left.hom) ≫ (C ◁ eB'Inv) ≫ l₀Hom = f₀Hom
      rw [id_tensorHom, ← Category.assoc, ← whiskerLeft_comp, hej', whiskerLeft_comp,
        Category.assoc, ← whiskerLeft_comp_assoc (f := eB'Hom) (g := eB'Inv), heB'_inv,
        whiskerLeft_id, Category.id_comp]
      exact hlf
    · apply (cancel_epi (D ◁ eB'Hom)).1
      change (D ◁ eB'Hom) ≫ (simplicialLeftConeDiagram.app D ⊗ₘ 𝟙 _) ≫ (C ◁ eB'Inv) ≫ l₀Hom = g₀Hom
      rw [tensorHom_id, whisker_exchange_assoc]
      change (simplicialLeftConeDiagram.app D ▷ Δ[m]) ≫ (C ◁ eB'Hom) ≫ (C ◁ eB'Inv) ≫ l₀Hom = g₀Hom
      rw [← whiskerLeft_comp_assoc (f := eB'Hom) (g := eB'Inv), heB'_inv, whiskerLeft_id,
        Category.id_comp]
      exact hlg
  cases m with
  | zero =>
    let s : FinitePointed.nerve.{u} _⦋0⦌ := SSet.yonedaEquiv q
    have hq : q = SSet.const s := (SSet.yonedaEquiv.symm_apply_apply q).symm.trans
      (SSet.yonedaEquiv_symm_zero s)
    let d : C ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} := lift (inertCone N) (SSet.const s)
    have hd : ProductCone d := ⟨inertCone N, s, specifiedCone_inertCone N, Or.inl rfl⟩
    let v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let z : D ⟶ W.obj.left.obj := lift (𝟙 D) (SSet.const v0) ≫ g₀Hom
    have hz : z ≫ W.obj.hom.hom = simplicialLeftConeDiagram.app D ≫ d := by
      dsimp only [z]
      rw [Category.assoc, hg₀_base]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, tensorHom_fst, whiskerRight_fst_assoc]
        dsimp only [Functor.id_obj]
        rw [lift_fst_assoc, Category.id_comp, Category.assoc, lift_fst]
      · rw [Category.assoc, Category.assoc, tensorHom_snd, whiskerRight_snd_assoc]
        dsimp only [Functor.id_obj]
        rw [lift_snd_assoc, hq, SSet.comp_const, Category.assoc, lift_snd, SSet.comp_const]
    have hdc : IsMarkedCone d (base productEdges_const) d := ⟨Category.comp_id _, fun i ↦ by
      change (discreteConeLeg i ≫ d) ≫ fst _ _ ∈ inertEdges ∧
        (discreteConeLeg i ≫ d) ≫ snd _ _ ∈ inertEdges
      dsimp only [d]
      rw [Category.assoc, lift_fst, Category.assoc, lift_snd, SSet.comp_const]
      exact ⟨leg_inertCone_mem N i, const_mem_inertEdges s⟩⟩
    obtain ⟨c, ⟨hc₁, hc₂⟩, hcz, _⟩ := (hW.2 d hd).2 z d hdc
      (by rw [hom_base]; exact hz)
    let l_hom : C ⊗ Δ[0] ⟶ W.obj.left.obj := fst C Δ[0] ≫ c
    have hl_marked : ∀ e ∈ (MarkedSSet.ofEdges C (Set.range discreteConeLeg) ⊗
        flat.obj (Δ[0] : SSet.{u})).marked, e ≫ l_hom ∈ W.obj.left.marked := by
      intro e ⟨he₁, _⟩
      let e' : (Δ[1] : SSet.{u}) ⟶ C ⊗ Δ[0] := e
      change e' ≫ fst C Δ[0] ≫ c ∈ W.obj.left.marked
      rw [← Category.assoc]
      rcases he₁ with ⟨k, hk⟩ | ⟨x, hx⟩
      · change discreteConeLeg k = e' ≫ fst C Δ[0] at hk
        rw [← hk]
        exact hc₂ k
      · change SSet.const x = e' ≫ fst C Δ[0] at hx
        rw [← hx, SSet.const_comp]
        exact W.obj.left.const_mem _
    have hinv : fst D Δ[0] ≫ lift (𝟙 D) (SSet.const v0) = 𝟙 (D ⊗ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hinit : IsInitial (C ⊗ (∂Δ[0] : SSet.{u})) := by
      have h0 : IsInitial (∂Δ[0] : SSet.{u}) := by rw [boundary_zero]; exact Subcomplex.isInitialBot
      exact h0.isInitialObj (tensorLeft C)
    refine ⟨⟨l_hom, fun {_} h ↦ hl_marked _ h⟩, ?_, hinit.hom_ext _ _, ?_⟩
    · change (fst C Δ[0] ≫ c) ≫ W.obj.hom.hom = inertCone N ⊗ₘ q
      rw [Category.assoc, hc₁]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, tensorHom_fst]
      · rw [Category.assoc, lift_snd, tensorHom_snd, hq, SSet.comp_const, SSet.comp_const]
    · change (simplicialLeftConeDiagram.app D ▷ Δ[0]) ≫ fst C Δ[0] ≫ c = g₀Hom
      rw [whiskerRight_fst_assoc, hcz]
      change (fst D Δ[0] ≫ lift (𝟙 D) (SSet.const v0)) ≫ g₀Hom = g₀Hom
      rw [hinv, Category.id_comp]
  | succ m =>
    have hm : 0 < m + 1 := Nat.succ_pos m
    have hInner : InnerFibration W.obj.hom.hom :=
      ((leftMarkedAnodyneOver_rlp_base_iff productEdges_const _).1 hW.1).1
    let s : FinitePointed.nerve.{u} _⦋0⦌ := q.app (op ⦋0⦌) (JoinPrism.vertex (m + 1))
    let d : C ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} :=
      lift (inertCone N) (SSet.const s)
    have hd : ProductCone d := ⟨inertCone N, s, specifiedCone_inertCone N, Or.inl rfl⟩
    let c_last : C ⟶ W.obj.left.obj :=
      lift (𝟙 C) (SSet.const (JoinPrism.boundaryLast hm)) ≫ f₀Hom
    have hclast : IsMarkedCone d W c_last := by
      refine ⟨?_, fun k ↦ ?_⟩
      · dsimp only [c_last]
        rw [Category.assoc, hf₀_base]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, tensorHom_fst, whiskerLeft_fst_assoc, lift_fst_assoc,
            Category.id_comp, lift_fst]
        · rw [Category.assoc, Category.assoc, tensorHom_snd, whiskerLeft_snd_assoc, lift_snd_assoc,
            SSet.const_comp, lift_snd]
          rfl
      · dsimp only [c_last]
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
        exact f₀.map_mem ⟨by erw [lift_fst]; exact Or.inl ⟨k, rfl⟩,
          by erw [lift_snd]; exact ⟨JoinPrism.boundaryLast hm, rfl⟩⟩
    have hlim : IsRelativeLimitDiagram W.obj.hom.hom c_last := by
      have hL := (hW.2 d hd).1 c_last hclast
      rwa [hom_base] at hL
    obtain ⟨l_hom, hlbase, hlf, hlg⟩ :=
      JoinPrism.fill_cone D (m + 1) hm W.obj.hom.hom (inertCone N ⊗ₘ q) f₀Hom g₀Hom
        hf₀_base hg₀_base hcompat hlim
    exact ⟨⟨l_hom, fun {_} h ↦ flat_boundary_marked_lift hm l_hom f₀ hlf _ h⟩, hlbase, hlf, hlg⟩

/-! ### Case (3, I): Limit maps with flat boundary inclusions -/

/-- Identify the join pushout `(∂Δ[n] ⋆ C(J)) ⊔ (Δ[n] ⋆ D) ⟶ Δ[n] ⋆ C(J)` with
`∂Δ[n + 1] ⋆ D ⟶ Δ[n + 1] ⋆ D`, sending the last vertex `n + 1` to the distinguished cone `C(J)`. -/
private theorem joinPushout_iso (J : Type u) (n : ℕ) :
    let D := nerve (Discrete J)
    ∃ (d : simplicialJoin (∂Δ[n + 1] : SSet.{u}) D ≅ (joinPushout J n).pt)
      (e : simplicialJoin (Δ[n + 1] : SSet.{u}) D ≅ simplicialJoin Δ[n] (shape J)),
      d.hom ≫ (joinPushout J n).ι =
        simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫ e.hom ∧
      JoinPrism.atTip (n + 1) D ≫ e.hom = simplicialJoinInr Δ[n] (shape J) := by
  intro D
  let pIso := Fibrations.pointJoinIso.{u} n
  let e : simplicialJoin (Δ[n + 1] : SSet.{u}) D ≅ simplicialJoin Δ[n] (shape J) :=
    (simplicialJoinBifunctor.mapIso (pIso.symm.prod (Iso.refl D))) ≪≫
      simplicialJoinAssocIso Δ[n] Δ[0] D
  obtain ⟨α, β, po, hα, hβ⟩ := Fibrations.exists_boundary_pushout.{u} n
  have := simplicialJoinFixedRight_preservesConnectedColimits WalkingSpan D
  let poD := po.map (simplicialJoinFixedRight D)
  have hpo_adj : IsPushout
      (simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 D))
      (simplicialJoinBifunctor.map (𝟙 (∂Δ[n] : SSet.{u}) ×ₘ simplicialLeftConeDiagram.app D))
      (simplicialJoinBifunctor.map (β ×ₘ 𝟙 D))
      ((simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] D).inv ≫
        simplicialJoinBifunctor.map (α ×ₘ 𝟙 D)) := by
    refine IsPushout.of_iso poD.flip (Iso.refl _) (Iso.refl _)
      (simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] D) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl
    · rw [Iso.refl_hom, Category.id_comp]
      exact mapInl_simplicialJoinAssocIso_hom (∂Δ[n] : SSet.{u}) Δ[0] D
    · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl
    · rw [Iso.refl_hom, Category.comp_id]
      change simplicialJoinBifunctor.map (α ×ₘ 𝟙 D) =
        (simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] D).hom ≫
          (simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] D).inv ≫
          simplicialJoinBifunctor.map (α ×ₘ 𝟙 D)
      rw [Iso.hom_inv_id_assoc]
  let d : simplicialJoin (∂Δ[n + 1] : SSet.{u}) D ≅ (joinPushout J n).pt :=
    hpo_adj.isoIsPushout _ _ (joinPushout J n).isPushout
  refine ⟨d, e, ?_, ?_⟩
  · apply hpo_adj.hom_ext
    · have h1 : simplicialJoinBifunctor.map (β ×ₘ 𝟙 D) ≫ d.hom = (joinPushout J n).inl :=
        hpo_adj.inl_isoIsPushout_hom _ _ (joinPushout J n).isPushout
      rw [← Category.assoc, h1, (joinPushout J n).inl_ι]
      dsimp only [e]
      change simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ simplicialLeftConeDiagram.app D) =
        simplicialJoinBifunctor.map (β ×ₘ 𝟙 D) ≫
          simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫
          simplicialJoinBifunctor.map (pIso.inv ×ₘ 𝟙 D) ≫
          (simplicialJoinAssocIso Δ[n] Δ[0] D).hom
      have hβ' : stdSimplex.δ (Fin.last (n + 1)) ≫ pIso.inv = simplicialJoinInl Δ[n] Δ[0] := by
        rw [Iso.comp_inv_eq]
        exact (LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base n).symm
      rw [← Category.assoc, HigherToposTheory.simplicialJoin_map_comp_map, Category.comp_id,
        ← Category.assoc, HigherToposTheory.simplicialJoin_map_comp_map, Category.comp_id,
        hβ, hβ']
      exact (mapInl_simplicialJoinAssocIso_hom Δ[n] Δ[0] D).symm
    · have h2 : ((simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] D).inv ≫
          simplicialJoinBifunctor.map (α ×ₘ 𝟙 D)) ≫ d.hom = (joinPushout J n).inr :=
        hpo_adj.inr_isoIsPushout_hom _ _ (joinPushout J n).isPushout
      erw [← Category.assoc, h2, (joinPushout J n).inr_ι]
      dsimp only [e]
      change simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (shape J)) =
        ((simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] D).inv ≫
          simplicialJoinBifunctor.map (α ×ₘ 𝟙 D)) ≫
          simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 D) ≫
          simplicialJoinBifunctor.map (pIso.inv ×ₘ 𝟙 D) ≫
          (simplicialJoinAssocIso Δ[n] Δ[0] D).hom
      rw [Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map (α ×ₘ 𝟙 D)),
        HigherToposTheory.simplicialJoin_map_comp_map, Category.comp_id,
        ← Category.assoc (simplicialJoinBifunctor.map ((α ≫ (boundary (n + 1)).ι) ×ₘ 𝟙 D)),
        HigherToposTheory.simplicialJoin_map_comp_map, Category.comp_id,
        hα, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        simplicialJoinAssocIso_naturality, Iso.inv_hom_id_assoc,
        HigherToposTheory.simplicialJoin_map_id]
      rfl
  · dsimp only [e, JoinPrism.atTip]
    change simplicialJoinBifunctor.map ((SSet.const (JoinPrism.vertex (n + 1)) :
        (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 D) ≫
      simplicialJoinBifunctor.map (pIso.inv ×ₘ 𝟙 D) ≫
        (simplicialJoinAssocIso Δ[n] Δ[0] D).hom = simplicialJoinInr Δ[n] (shape J)
    rw [← Category.assoc, HigherToposTheory.simplicialJoin_map_comp_map, Category.id_comp]
    have htip : (SSet.const (JoinPrism.vertex (n + 1)) : (Δ[0] : SSet.{u}) ⟶ _) ≫ pIso.inv =
        simplicialJoinInr Δ[n] Δ[0] := by
      rw [Iso.comp_inv_eq]
      change (SSet.const (JoinPrism.vertex (n + 1)) : (Δ[0] : SSet.{u}) ⟶ _) =
        LeanFormalizations.Quasicategories.simplicialJoinInr Δ[n] Δ[0] ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).hom
      rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr n 0]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro j
      fin_cases j
      rfl
    rw [htip]
    exact mapInr_simplicialJoinAssocIso_hom Δ[n] Δ[0] D

private theorem hasLift_box_limit_flatBoundary [HasTerminal ProdOp.{u}]
    (N : FinitePointed.{u}) {A A' B B' : POp.{u}} {u : A ⟶ A'} {j : B ⟶ B'}
    (hu : limitMaps (inertCone N) const_mem_inertEdges (leg_inertCone_mem N) u)
    (hj : flatBoundaryGenerators j.hom.left) (P : boxFunctor.{u}.PushoutObjObj u j)
    {W : ProdOp.{u}} (hW : TestObject W) :
    HasLiftingProperty P.ι (terminal.from W) := by
  obtain ⟨⟨n, σ, hσ⟩⟩ := hu
  obtain ⟨m, eB, eB', hej⟩ := flatBoundary_iso hj
  have : IsIso eB.hom.hom := (MarkedSSet.forget.mapIso eB).isIso_hom
  have : IsIso eB'.hom.hom := (MarkedSSet.forget.mapIso eB').isIso_hom
  let eB'Hom : (Δ[m] : SSet.{u}) ⟶ B'.obj.left.obj := eB'.hom.hom
  let eB'Inv : B'.obj.left.obj ⟶ (Δ[m] : SSet.{u}) := eB'.inv.hom
  have hej' : eB.hom.hom ≫ j.hom.left.hom = (boundary m).ι ≫ eB'Hom :=
    congrArg MarkedSSet.Hom.hom hej
  have heB'_inv : eB'Hom ≫ eB'Inv = 𝟙 (Δ[m] : SSet.{u}) := by
    change (eB'.hom ≫ eB'.inv).hom = 𝟙 _
    rw [eB'.hom_inv_id, MarkedSSet.id_hom]
  rw [hasLiftingProperty_boxPushoutProduct_terminal_iff]
  intro f g hfg
  let J := ULift.{u} (Fin N.arity)
  let D := nerve (Discrete J)
  let C := shape J
  let K := (joinPushout J n).pt
  let L := simplicialJoin Δ[n] C
  let ι : K ⟶ L := (joinPushout J n).ι
  let q : Δ[m] ⟶ FinitePointed.nerve.{u} := eB'Hom ≫ B'.obj.hom.hom
  let f₀ : MarkedSSet.ofEdges L ((· ≫ ι) '' limitEdges J n) ⊗ flat.obj (∂Δ[m] : SSet.{u}) ⟶
      W.obj.left :=
    (MarkedSSet.ofEdges L ((· ≫ ι) '' limitEdges J n) ◁ eB.hom) ≫ f.hom.left
  let g₀ : MarkedSSet.ofEdges K (limitEdges J n) ⊗ flat.obj Δ[m] ⟶ W.obj.left :=
    (MarkedSSet.ofEdges K (limitEdges J n) ◁ eB'.hom) ≫ g.hom.left
  let f₀Hom : L ⊗ (∂Δ[m] : SSet.{u}) ⟶ W.obj.left.obj := f₀.hom
  let g₀Hom : K ⊗ Δ[m] ⟶ W.obj.left.obj := g₀.hom
  have hf₀_base : f₀Hom ≫ W.obj.hom.hom = (L ◁ (boundary m).ι) ≫ (σ ⊗ₘ q) := by
    dsimp only [f₀Hom, f₀, q]
    erw [Category.assoc, MarkedOver.hom_comp f]
    have hq : eB.hom.hom ≫ B.obj.hom.hom = (boundary m).ι ≫ eB'Hom ≫ B'.obj.hom.hom := by
      rw [← MarkedOver.hom_comp j, ← Category.assoc, ← Category.assoc, hej']
    change (L ◁ eB.hom.hom) ≫ (σ ⊗ₘ B.obj.hom.hom) = _
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hq, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]
  have hg₀_base : g₀Hom ≫ W.obj.hom.hom = (ι ▷ Δ[m]) ≫ (σ ⊗ₘ q) := by
    dsimp only [g₀Hom, g₀, q]
    erw [Category.assoc, MarkedOver.hom_comp g]
    change (K ◁ eB'Hom) ≫ ((ι ≫ σ) ⊗ₘ B'.obj.hom.hom) =
      (ι ▷ Δ[m]) ≫ (σ ⊗ₘ (eB'Hom ≫ B'.obj.hom.hom))
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp]
  have hcompat : (ι ▷ (∂Δ[m] : SSet.{u})) ≫ f₀Hom = (K ◁ (boundary m).ι) ≫ g₀Hom := by
    have h1 := congrArg (fun k ↦ k.hom.left.hom) hfg
    let fHom : L ⊗ B.obj.left.obj ⟶ W.obj.left.obj := f.hom.left.hom
    let gHom : K ⊗ B'.obj.left.obj ⟶ W.obj.left.obj := g.hom.left.hom
    change (ι ⊗ₘ 𝟙 B.obj.left.obj) ≫ fHom = (𝟙 K ⊗ₘ j.hom.left.hom) ≫ gHom at h1
    change (ι ▷ (∂Δ[m] : SSet.{u})) ≫ (L ◁ eB.hom.hom) ≫ fHom =
      (K ◁ (boundary m).ι) ≫ (K ◁ eB'Hom) ≫ gHom
    rw [← whisker_exchange_assoc, ← tensorHom_id, h1, ← Category.assoc, id_tensorHom]
    change (K ◁ eB.hom.hom ≫ K ◁ j.hom.left.hom) ≫ gHom = _
    rw [← whiskerLeft_comp, hej', whiskerLeft_comp, Category.assoc]
  suffices ∃ l₀ : MarkedSSet.ofEdges L ((· ≫ ι) '' limitEdges J n) ⊗ flat.obj Δ[m] ⟶ W.obj.left,
      l₀.hom ≫ W.obj.hom.hom = σ ⊗ₘ q ∧
      (L ◁ (boundary m).ι) ≫ l₀.hom = f₀Hom ∧
      (ι ▷ Δ[m]) ≫ l₀.hom = g₀Hom by
    obtain ⟨l₀, hlbase, hlf, hlg⟩ := this
    let l₀Hom : L ⊗ Δ[m] ⟶ W.obj.left.obj := l₀.hom
    let l_m : MarkedSSet.ofEdges L ((· ≫ ι) '' limitEdges J n) ⊗ B'.obj.left ⟶ W.obj.left :=
      (MarkedSSet.ofEdges L ((· ≫ ι) '' limitEdges J n) ◁ eB'.inv) ≫ l₀
    have hlb : l_m.hom ≫ W.obj.hom.hom = σ ⊗ₘ B'.obj.hom.hom := by
      dsimp only [l_m]
      erw [Category.assoc, hlbase]
      change (L ◁ eB'Inv) ≫ (σ ⊗ₘ (eB'Hom ≫ B'.obj.hom.hom)) = _
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ← Category.assoc,
        ← MarkedSSet.comp_hom, eB'.inv_hom_id, MarkedSSet.id_hom, Category.id_comp]
    refine ⟨ObjectProperty.homMk (Over.homMk l_m (MarkedSSet.hom_ext hlb)),
      MarkedOver.hom_ext ?_, MarkedOver.hom_ext ?_⟩
    · apply (cancel_epi (L ◁ eB.hom.hom)).1
      change (L ◁ eB.hom.hom) ≫ (𝟙 L ⊗ₘ j.hom.left.hom) ≫ (L ◁ eB'Inv) ≫ l₀Hom = f₀Hom
      rw [id_tensorHom, ← Category.assoc, ← whiskerLeft_comp, hej', whiskerLeft_comp,
        Category.assoc, ← whiskerLeft_comp_assoc (f := eB'Hom) (g := eB'Inv), heB'_inv,
        whiskerLeft_id, Category.id_comp]
      exact hlf
    · apply (cancel_epi (K ◁ eB'Hom)).1
      change (K ◁ eB'Hom) ≫ (ι ⊗ₘ 𝟙 _) ≫ (L ◁ eB'Inv) ≫ l₀Hom = g₀Hom
      rw [tensorHom_id, whisker_exchange_assoc]
      change (ι ▷ Δ[m]) ≫ (L ◁ eB'Hom) ≫ (L ◁ eB'Inv) ≫ l₀Hom = g₀Hom
      rw [← whiskerLeft_comp_assoc (f := eB'Hom) (g := eB'Inv), heB'_inv, whiskerLeft_id,
        Category.id_comp]
      exact hlg
  cases m with
  | zero =>
    let s : FinitePointed.nerve.{u} _⦋0⦌ := SSet.yonedaEquiv q
    have hq : q = SSet.const s := (SSet.yonedaEquiv.symm_apply_apply q).symm.trans
      (SSet.yonedaEquiv_symm_zero s)
    let d : C ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} :=
      lift (inertCone N) (SSet.const s)
    have hd : ProductCone d := ⟨inertCone N, s, specifiedCone_inertCone N, Or.inl rfl⟩
    have hd_leg (k : J) : discreteConeLeg k ≫ d ∈ productEdges.{u} := by
      change (discreteConeLeg k ≫ d) ≫ fst _ _ ∈ inertEdges ∧
        (discreteConeLeg k ≫ d) ≫ snd _ _ ∈ inertEdges
      dsimp only [d]
      rw [Category.assoc, lift_fst, Category.assoc, lift_snd, SSet.comp_const]
      exact ⟨leg_inertCone_mem N k, const_mem_inertEdges s⟩
    let σ' : L ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} := lift σ (SSet.const s)
    have hσ' : simplicialJoinInr Δ[n] C ≫ σ' = d := by
      dsimp only [σ', d]
      rw [CartesianMonoidalCategory.comp_lift, hσ, SSet.comp_const]
    have hlim := (limitMaps_rlp_iff d productEdges_const hd_leg
      ((isTerminalBase productEdges_const).from W)).2 (hW.2 d hd).1 _ ⟨⟨n, σ', hσ'⟩⟩
    let v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let a : K ⟶ W.obj.left.obj := lift (𝟙 K) (SSet.const v0) ≫ g₀Hom
    have ha_marked : ∀ e ∈ limitEdges J n, e ≫ a ∈ W.obj.left.marked := by
      intro e he
      dsimp only [a]
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
      exact g₀.map_mem ⟨by erw [lift_fst]; exact Or.inl he, by erw [lift_snd]; exact ⟨v0, rfl⟩⟩
    have ha_base : a ≫ W.obj.hom.hom = ι ≫ σ' := by
      dsimp only [a]
      rw [Category.assoc, hg₀_base]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, tensorHom_fst, whiskerRight_fst_assoc, lift_fst_assoc,
          Category.id_comp, Category.assoc, lift_fst]
      · rw [Category.assoc, Category.assoc, tensorHom_snd, whiskerRight_snd_assoc, lift_snd_assoc,
          hq, SSet.comp_const, Category.assoc, lift_snd, SSet.comp_const]
    obtain ⟨l₁, hl₁, hlp, hl₁_m⟩ := (map'_hasLift_iff productEdges_const _ _ _ _ _ _
      ((isTerminalBase productEdges_const).from W)).1 hlim a σ' ha_marked
      (fun e he ↦ limitEdges_mem d hd_leg ⟨n, σ', hσ'⟩ e he)
      (by rw [hom_base]; exact ha_base) (Category.comp_id _)
    have hlp' : l₁ ≫ W.obj.hom.hom = σ' := by rw [← hom_base productEdges_const]; exact hlp
    let l_hom : L ⊗ Δ[0] ⟶ W.obj.left.obj := fst L Δ[0] ≫ l₁
    have hl_marked : ∀ e ∈ (MarkedSSet.ofEdges L ((· ≫ ι) '' limitEdges J n) ⊗
        flat.obj (Δ[0] : SSet.{u})).marked, e ≫ l_hom ∈ W.obj.left.marked := by
      intro e ⟨he₁, _⟩
      let e' : (Δ[1] : SSet.{u}) ⟶ L ⊗ Δ[0] := e
      change e' ≫ fst L Δ[0] ≫ l₁ ∈ W.obj.left.marked
      rw [← Category.assoc]
      rcases he₁ with he₁ | ⟨x, hx⟩
      · exact hl₁_m _ he₁
      · change SSet.const x = e' ≫ fst L Δ[0] at hx
        rw [← hx, SSet.const_comp]
        exact W.obj.left.const_mem _
    have hinv : fst K Δ[0] ≫ lift (𝟙 K) (SSet.const v0) = 𝟙 (K ⊗ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hinit : IsInitial (L ⊗ (∂Δ[0] : SSet.{u})) := by
      have h0 : IsInitial (∂Δ[0] : SSet.{u}) := by rw [boundary_zero]; exact Subcomplex.isInitialBot
      exact h0.isInitialObj (tensorLeft L)
    refine ⟨⟨l_hom, fun {_} h ↦ hl_marked _ h⟩, ?_, hinit.hom_ext _ _, ?_⟩
    · change (fst L Δ[0] ≫ l₁) ≫ W.obj.hom.hom = σ ⊗ₘ q
      rw [Category.assoc, hlp']
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, tensorHom_fst]
      · rw [Category.assoc, lift_snd, tensorHom_snd, hq, SSet.comp_const, SSet.comp_const]
    · change (ι ▷ Δ[0]) ≫ fst L Δ[0] ≫ l₁ = g₀Hom
      rw [whiskerRight_fst_assoc, hl₁]
      change (fst K Δ[0] ≫ lift (𝟙 K) (SSet.const v0)) ≫ g₀Hom = g₀Hom
      rw [hinv, Category.id_comp]
  | succ m =>
    have hm : 0 < m + 1 := Nat.succ_pos m
    have hInner : InnerFibration W.obj.hom.hom :=
      ((leftMarkedAnodyneOver_rlp_base_iff productEdges_const _).1 hW.1).1
    obtain ⟨d_join, e_join, hde, htip⟩ := joinPushout_iso J n
    let s : FinitePointed.nerve.{u} _⦋0⦌ := q.app (op ⦋0⦌) (JoinPrism.vertex (m + 1))
    let d : C ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} :=
      lift (inertCone N) (SSet.const s)
    have hd : ProductCone d := ⟨inertCone N, s, specifiedCone_inertCone N, Or.inl rfl⟩
    let c_last : C ⟶ W.obj.left.obj :=
      simplicialJoinInr Δ[n] C ≫ lift (𝟙 L) (SSet.const (JoinPrism.boundaryLast hm)) ≫ f₀Hom
    have hclast : IsMarkedCone d W c_last := by
      refine ⟨?_, fun k ↦ ?_⟩
      · dsimp only [c_last]
        rw [Category.assoc, Category.assoc, hf₀_base]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, Category.assoc, tensorHom_fst, whiskerLeft_fst_assoc,
            lift_fst_assoc, Category.id_comp, hσ, lift_fst]
        · rw [Category.assoc, Category.assoc, Category.assoc, tensorHom_snd, whiskerLeft_snd_assoc,
            lift_snd_assoc, SSet.const_comp, SSet.comp_const, lift_snd]
          rfl
      · dsimp only [c_last]
        rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
          Category.comp_id, SSet.comp_const]
        have hleg : discreteConeLeg k ≫ simplicialJoinInr Δ[n] C ∈
            (· ≫ ι) '' limitEdges J n := by
          refine ⟨discreteConeLeg k ≫ simplicialJoinInr (∂Δ[n] : SSet.{u}) C ≫
            (joinPushout J n).inr, ⟨k, rfl⟩, ?_⟩
          dsimp only
          rw [Category.assoc, Category.assoc, (joinPushout J n).inr_ι]
          change discreteConeLeg k ≫ simplicialJoinInr (∂Δ[n] : SSet.{u}) C ≫
            simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 C) = _
          rw [simplicialJoinInr_naturality, Category.id_comp]
        exact f₀.map_mem ⟨by erw [lift_fst]; exact Or.inl hleg,
          by erw [lift_snd]; exact ⟨JoinPrism.boundaryLast hm, rfl⟩⟩
    have htip' : JoinPrism.atTip (n + 1) D ≫ e_join.hom ≫
        lift (𝟙 L) (SSet.const (JoinPrism.boundaryLast hm)) ≫ f₀Hom = c_last := by
      change (JoinPrism.atTip (n + 1) D ≫ e_join.hom) ≫
        lift (𝟙 L) (SSet.const (JoinPrism.boundaryLast hm)) ≫ f₀Hom = c_last
      rw [htip]
      rfl
    have hlim : IsRelativeLimitDiagram W.obj.hom.hom
        (JoinPrism.atTip (n + 1) D ≫ e_join.hom ≫
          lift (𝟙 L) (SSet.const (JoinPrism.boundaryLast hm)) ≫ f₀Hom) := by
      have hL : IsRelativeLimitDiagram W.obj.hom.hom c_last := by
        have h := (hW.2 d hd).1 c_last hclast
        rwa [hom_base] at h
      exact htip'.symm ▸ hL
    obtain ⟨l_hom, hlbase, hlf, hlg⟩ :=
      JoinPrism.fill_iso D (n + 1) (m + 1) hm ι d_join e_join hde W.obj.hom.hom
        (σ ⊗ₘ q) f₀Hom g₀Hom hf₀_base hg₀_base hcompat hlim
    exact ⟨⟨l_hom, fun {_} h ↦ flat_boundary_marked_lift hm l_hom f₀ hlf _ h⟩, hlbase, hlf, hlg⟩

/-! ### Assembling all generators and weak saturation -/

/-- For every operadic generator `u`, every cofibration `j` in `POp`, and every product-pattern
test object `W`, `boxPushoutProduct u j` lifts against `terminal.from W`. -/
theorem hasLift_boxPushoutProduct_of_generator [HasFiniteColimits ProdOp.{u}] [HasTerminal ProdOp.{u}]
    {G : MorphismProperty POp.{u}} (hG' : G ≤ leftMarkedAnodyneOver inertEdges)
    {A A' B B' : POp.{u}} {u : A ⟶ A'} {j : B ⟶ B'}
    (hu : (G ⊔ ⨆ N, operadicConeFamily N) u)
    (hj : MarkedOver.cofibrations inertEdges j)
    (P : boxFunctor.{u}.PushoutObjObj u j)
    {W : ProdOp.{u}} (hW : TestObject W) :
    HasLiftingProperty P.ι (terminal.from W) := by
  have := isLocallyPresentable const_mem_inertEdges.{u}
  have := isLocallyPresentable productEdges_const.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := POp.{u})
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := ProdOp.{u})
  have : HasFiniteLimits POp.{u} := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteLimits ProdOp.{u} := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  let Q := Functor.PullbackObjObj.ofHasPullback boxRightHom.{u} u (terminal.from W)
  let S : MorphismProperty POp.{u} := fun _ _ k ↦ HasLiftingProperty k Q.π
  have hS_iff : ∀ {X Y : POp.{u}} (k : X ⟶ Y) (Pk : boxFunctor.{u}.PushoutObjObj u k),
      S k ↔ HasLiftingProperty Pk.ι (terminal.from W) :=
    fun k Pk ↦ (boxRightParamAdj.hasLiftingProperty_iff Pk Q).symm
  have hS_ws : HigherToposTheory.IsWeaklySaturated.{u} S := by
    have : S = (MorphismProperty.ofHoms fun _ : PUnit.{u + 1} ↦ Q.π).llp := by
      ext X Y k
      exact ⟨fun h _ _ _ ⟨_⟩ ↦ h, fun h ↦ h _ ⟨PUnit.unit⟩⟩
    rw [this]
    infer_instance
  have hcof : MarkedOver.cofibrations inertEdges.{u} =
      weakSaturation.{u} (cofibrationGenerators.inverseImage (forgetBase inertEdges.{u})) := by
    have hG := HigherToposTheory.MarkedSSet.weakSaturation_cofibrationGenerators.{u}
    have : IsSmall.{u} cofibrationGenerators.{u} :=
      HigherToposTheory.MarkedCartesianExcellentModel.isSmall_cofibrationGenerators
    have : IsSmall.{u} (cofibrationGenerators.inverseImage (forgetBase inertEdges.{u})) :=
      isSmall_inverseImage_forgetBase _
    apply le_antisymm
    · rw [HigherToposTheory.weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
      intro X Y f hf U V p hp
      have h : MarkedSSet.cofibrations.rlp p.hom.left := by
        rw [← hG, HigherToposTheory.rlp_weakSaturation]
        exact (rlp_inverseImage_forgetBase_iff _ p).1 hp
      have hlift := h f.hom.left ((MarkedSSet.cofibrations_iff _).2 hf)
      refine ⟨fun {a b} sq ↦ ?_⟩
      have sq' : CommSq a.hom.left f.hom.left p.hom.left b.hom.left :=
        ⟨congrArg (fun k ↦ k.hom.left) sq.w⟩
      have hw : sq'.lift ≫ U.obj.hom = Y.obj.hom := by
        rw [← Over.w p.hom, sq'.fac_right_assoc, Over.w b.hom]
      exact ⟨⟨⟨ObjectProperty.homMk (Over.homMk sq'.lift hw),
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq'.fac_left),
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq'.fac_right)⟩⟩⟩
    · have := underlying_isLeftAdjoint const_mem_inertEdges.{u}
      have hc : MarkedOver.cofibrations inertEdges.{u} =
          (monomorphisms SSet.{u}).inverseImage (underlying inertEdges.{u}) := rfl
      have : HigherToposTheory.IsWeaklySaturated.{u} (MarkedOver.cofibrations inertEdges.{u}) :=
        hc ▸ HigherToposTheory.isWeaklySaturated_inverseImage
          (Adjunction.ofIsLeftAdjoint (underlying inertEdges.{u})) _
      exact HigherToposTheory.weakSaturation_le fun X Y f hf ↦
        (MarkedSSet.cofibrations_iff _).1
          (HigherToposTheory.MarkedSSet.cofibrationGenerators_le_cofibrations _ hf)
  rw [← hS_iff j P]
  rw [hcof] at hj
  refine HigherToposTheory.weakSaturation_le (W := S) (fun X Y k hk ↦ ?_) j hj
  let Pk := Functor.PushoutObjObj.ofHasPushout boxFunctor.{u} u k
  rw [hS_iff k Pk]
  rcases hu with hu | hu
  · exact hasLift_box_leftMarkedAnodyne (hG' u hu)
      ((MarkedSSet.cofibrations_iff _).1
        (HigherToposTheory.MarkedSSet.cofibrationGenerators_le_cofibrations _ hk)) Pk hW
  · obtain ⟨N, hu | hu⟩ := (iSup_iff _ _).1 hu
    · rcases hk with hk | hk
      · exact hasLift_box_limit_flatBoundary N hu hk Pk hW
      · have : IsIso k.hom.left.hom := edgeMarking_isIso_hom hk
        exact hasLift_box_limit_isIso_hom N hu Pk W
    · rcases hk with hk | hk
      · exact hasLift_box_cone_flatBoundary N hu hk Pk hW
      · have : IsIso k.hom.left.hom := edgeMarking_isIso_hom hk
        exact hasLift_box_cone_isIso_hom N hu Pk hW

/-! ### Associativity of `box` with the simplicial tensor `MarkedOver.tensor` -/

/-- Moving a simplicial tensor factor from outside `box A B` into the second argument `B`. -/
def boxTensorRightIso (A B : POp.{u}) (K : SSet.{u}) :
    ((tensor productEdges).obj ((boxFunctor.obj A).obj B)).obj K ≅
      (boxFunctor.obj A).obj (((tensor inertEdges).obj B).obj K) :=
  ObjectProperty.isoMk _ (Over.isoMk (α_ A.obj.left B.obj.left (sharp.obj K))
    (MarkedSSet.hom_ext (by
      change (α_ A.obj.left.obj B.obj.left.obj K).hom ≫
        (A.obj.hom.hom ⊗ₘ (fst B.obj.left.obj K ≫ B.obj.hom.hom)) =
        fst (A.obj.left.obj ⊗ B.obj.left.obj) K ≫ (A.obj.hom.hom ⊗ₘ B.obj.hom.hom)
      apply CartesianMonoidalCategory.hom_ext <;> simp)))

private theorem boxTensorRightIso_nat_u {A A' : POp.{u}} (u : A ⟶ A') (B : POp.{u}) (K : SSet.{u}) :
    ((tensor productEdges).map ((boxFunctor.map u).app B)).app K ≫ (boxTensorRightIso A' B K).hom =
      (boxTensorRightIso A B K).hom ≫ (boxFunctor.map u).app (((tensor inertEdges).obj B).obj K) :=
  MarkedOver.hom_ext (by
    change ((u.hom.left.hom ⊗ₘ 𝟙 B.obj.left.obj) ▷ K) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ (u.hom.left.hom ⊗ₘ 𝟙 (B.obj.left.obj ⊗ K))
    rw [← tensorHom_id, ← id_tensorHom_id, associator_naturality])

private theorem boxTensorRightIso_nat_j (A : POp.{u}) {B B' : POp.{u}} (j : B ⟶ B') (K : SSet.{u}) :
    ((tensor productEdges).map ((boxFunctor.obj A).map j)).app K ≫ (boxTensorRightIso A B' K).hom =
      (boxTensorRightIso A B K).hom ≫ (boxFunctor.obj A).map (((tensor inertEdges).map j).app K) :=
  MarkedOver.hom_ext (by
    change ((𝟙 A.obj.left.obj ⊗ₘ j.hom.left.hom) ▷ K) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ (𝟙 A.obj.left.obj ⊗ₘ (j.hom.left.hom ▷ K))
    rw [← tensorHom_id, ← tensorHom_id, associator_naturality])

private theorem boxTensorRightIso_nat_k (A B : POp.{u}) {K L : SSet.{u}} (k : K ⟶ L) :
    ((tensor productEdges).obj ((boxFunctor.obj A).obj B)).map k ≫ (boxTensorRightIso A B L).hom =
      (boxTensorRightIso A B K).hom ≫ (boxFunctor.obj A).map (((tensor inertEdges).obj B).map k) :=
  MarkedOver.hom_ext (by
    change ((A.obj.left.obj ⊗ B.obj.left.obj) ◁ k) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ (𝟙 A.obj.left.obj ⊗ₘ (B.obj.left.obj ◁ k))
    rw [← id_tensorHom, ← id_tensorHom_id, ← id_tensorHom, associator_naturality])

/-- Lifting the pushout tensor of `boxPushoutProduct u j` with `k` reduces to lifting
`boxPushoutProduct u (pushoutTensor j k)`. -/
private theorem hasLift_pushoutTensor_boxPushoutProduct
    [HasTerminal ProdOp.{u}]
    {A A' B B' : POp.{u}} {K L : SSet.{u}} (u : A ⟶ A') (j : B ⟶ B') (k : K ⟶ L)
    (P₁ : boxFunctor.{u}.PushoutObjObj u j)
    (Q₁ : (tensor productEdges).PushoutObjObj P₁.ι k)
    (P₂ : (tensor inertEdges).PushoutObjObj j k)
    (Q₂ : boxFunctor.{u}.PushoutObjObj u P₂.ι)
    (W : ProdOp.{u})
    (h : HasLiftingProperty Q₂.ι (terminal.from W)) :
    HasLiftingProperty Q₁.ι (terminal.from W) := by
  have hT (X : SSet.{u}) : ((tensor productEdges).flip.obj X).IsLeftAdjoint :=
    ((tensorCotensor productEdges_const).tensorCotensor.adj X).isLeftAdjoint
  have hB (X : POp.{u}) : (boxFunctor.obj X).IsLeftAdjoint :=
    (boxLeftAdjunction X).isLeftAdjoint
  refine ⟨fun {a b} sq ↦ ?_⟩
  let aK : ((tensor productEdges).obj ((boxFunctor.obj A').obj B')).obj K ⟶ W := Q₁.inl ≫ a
  let aL : ((tensor productEdges).obj P₁.pt).obj L ⟶ W := Q₁.inr ≫ a
  -- Components on `box A' (B' ⊗ K)`, `box A' (B ⊗ L)`, and `box A (B' ⊗ L)`.
  let c₁ : (boxFunctor.obj A').obj (((tensor inertEdges).obj B').obj K) ⟶ W :=
    (boxTensorRightIso A' B' K).inv ≫ aK
  let c₂ : (boxFunctor.obj A').obj (((tensor inertEdges).obj B).obj L) ⟶ W :=
    (boxTensorRightIso A' B L).inv ≫ ((tensor productEdges).map P₁.inl).app L ≫ aL
  let d : (boxFunctor.obj A).obj (((tensor inertEdges).obj B').obj L) ⟶ W :=
    (boxTensorRightIso A B' L).inv ≫ ((tensor productEdges).map P₁.inr).app L ≫ aL
  -- Glue `c₁` and `c₂` on `box A' P₂.pt`.
  have hc_compat : (boxFunctor.obj A').map (((tensor inertEdges).map j).app K) ≫ c₁ =
      (boxFunctor.obj A').map (((tensor inertEdges).obj B).map k) ≫ c₂ := by
    dsimp only [c₁, c₂, aK, aL]
    apply (cancel_epi (boxTensorRightIso A' B K).hom).1
    have eq1 : ((boxTensorRightIso A' B K).hom ≫
        (boxFunctor.obj A').map (((tensor inertEdges).map j).app K)) ≫
          (boxTensorRightIso A' B' K).inv =
        ((tensor productEdges).map ((boxFunctor.obj A').map j)).app K := by
      rw [Iso.comp_inv_eq]
      exact (boxTensorRightIso_nat_j A' j K).symm
    have eq2 : ((boxTensorRightIso A' B K).hom ≫
        (boxFunctor.obj A').map (((tensor inertEdges).obj B).map k)) ≫
          (boxTensorRightIso A' B L).inv =
        ((tensor productEdges).obj ((boxFunctor.obj A').obj B)).map k := by
      rw [Iso.comp_inv_eq]
      exact (boxTensorRightIso_nat_k A' B k).symm
    rw [← Category.assoc, ← Category.assoc, eq1]
    rw [← Category.assoc (boxTensorRightIso A' B K).hom,
      ← Category.assoc _ (boxTensorRightIso A' B L).inv, eq2]
    have hcomm : ((tensor productEdges).obj ((boxFunctor.obj A').obj B)).map k ≫
        ((tensor productEdges).map P₁.inl).app L =
        ((tensor productEdges).map P₁.inl).app K ≫
          ((tensor productEdges).obj P₁.pt).map k :=
      (((tensor productEdges).map P₁.inl).naturality k).symm
    rw [← Category.assoc _ _ (Q₁.inr ≫ a), hcomm, Category.assoc,
      ← Q₁.isPushout.w_assoc a,
      ← Category.assoc (((tensor productEdges).map P₁.inl).app K),
      ← NatTrans.comp_app, ← Functor.map_comp, P₁.inl_ι]
  let poA' := P₂.isPushout.map (boxFunctor.obj A')
  let f₂ : (boxFunctor.obj A').obj P₂.pt ⟶ W := poA'.desc c₁ c₂ hc_compat
  have hfd : (boxFunctor.map u).app P₂.pt ≫ f₂ = (boxFunctor.obj A).map P₂.ι ≫ d := by
    let poA := P₂.isPushout.map (boxFunctor.obj A)
    apply poA.hom_ext
    · -- leg `box A (B' ⊗ K)`
      rw [← Category.assoc, (boxFunctor.map u).naturality P₂.inl, Category.assoc, poA'.inl_desc,
        ← Category.assoc ((boxFunctor.obj A).map P₂.inl), ← (boxFunctor.obj A).map_comp, P₂.inl_ι]
      dsimp only [c₁, d, aK, aL]
      apply (cancel_epi (boxTensorRightIso A B' K).hom).1
      have eqL : ((boxTensorRightIso A B' K).hom ≫ (boxFunctor.map u).app _) ≫
          (boxTensorRightIso A' B' K).inv =
          ((tensor productEdges).map ((boxFunctor.map u).app B')).app K := by
        rw [Iso.comp_inv_eq]
        exact (boxTensorRightIso_nat_u u B' K).symm
      have eqR : ((boxTensorRightIso A B' K).hom ≫
          (boxFunctor.obj A).map (((tensor inertEdges).obj B').map k)) ≫
          (boxTensorRightIso A B' L).inv =
          ((tensor productEdges).obj ((boxFunctor.obj A).obj B')).map k := by
        rw [Iso.comp_inv_eq]
        exact (boxTensorRightIso_nat_k A B' k).symm
      rw [← Category.assoc, ← Category.assoc, eqL]
      rw [← Category.assoc (boxTensorRightIso A B' K).hom,
        ← Category.assoc _ (boxTensorRightIso A B' L).inv, eqR]
      have hcomm2 : ((tensor productEdges).obj ((boxFunctor.obj A).obj B')).map k ≫
          ((tensor productEdges).map P₁.inr).app L =
          ((tensor productEdges).map P₁.inr).app K ≫
            ((tensor productEdges).obj P₁.pt).map k :=
        (((tensor productEdges).map P₁.inr).naturality k).symm
      rw [← Category.assoc _ _ (Q₁.inr ≫ a), hcomm2, Category.assoc,
        ← Q₁.isPushout.w_assoc a,
        ← Category.assoc (((tensor productEdges).map P₁.inr).app K),
        ← NatTrans.comp_app, ← Functor.map_comp, P₁.inr_ι]
    · -- leg `box A (B ⊗ L)`
      rw [← Category.assoc, (boxFunctor.map u).naturality P₂.inr, Category.assoc, poA'.inr_desc,
        ← Category.assoc ((boxFunctor.obj A).map P₂.inr), ← (boxFunctor.obj A).map_comp, P₂.inr_ι]
      dsimp only [c₂, d, aL]
      apply (cancel_epi (boxTensorRightIso A B L).hom).1
      have eqL : ((boxTensorRightIso A B L).hom ≫ (boxFunctor.map u).app _) ≫
          (boxTensorRightIso A' B L).inv =
          ((tensor productEdges).map ((boxFunctor.map u).app B)).app L := by
        rw [Iso.comp_inv_eq]
        exact (boxTensorRightIso_nat_u u B L).symm
      have eqR : ((boxTensorRightIso A B L).hom ≫
          (boxFunctor.obj A).map (((tensor inertEdges).map j).app L)) ≫
          (boxTensorRightIso A B' L).inv =
          ((tensor productEdges).map ((boxFunctor.obj A).map j)).app L := by
        rw [Iso.comp_inv_eq]
        exact (boxTensorRightIso_nat_j A j L).symm
      rw [← Category.assoc, ← Category.assoc, eqL]
      rw [← Category.assoc (boxTensorRightIso A B L).hom,
        ← Category.assoc _ (boxTensorRightIso A B' L).inv, eqR]
      rw [← Category.assoc _ _ (Q₁.inr ≫ a), ← NatTrans.comp_app, ← Functor.map_comp,
        ← Category.assoc _ _ (Q₁.inr ≫ a), ← NatTrans.comp_app, ← Functor.map_comp, P₁.isPushout.w]
  obtain ⟨l₂, hl₂f, hl₂d⟩ := (hasLiftingProperty_boxPushoutProduct_terminal_iff u P₂.ι Q₂ W).1 h
    f₂ d hfd
  let l₂' : (boxFunctor.obj A').obj (((tensor inertEdges).obj B').obj L) ⟶ W := l₂
  have hl₂f' : (boxFunctor.obj A').map P₂.ι ≫ l₂' = f₂ := hl₂f
  have hl₂d' : (boxFunctor.map u).app (((tensor inertEdges).obj B').obj L) ≫ l₂' = d := hl₂d
  let l : ((tensor productEdges).obj ((boxFunctor.obj A').obj B')).obj L ⟶ W :=
    (boxTensorRightIso A' B' L).hom ≫ l₂'
  refine ⟨⟨⟨l, Q₁.isPushout.hom_ext ?_ ?_, terminal.hom_ext _ _⟩⟩⟩
  · -- Check `Q₁.inl ≫ Q₁.ι ≫ l = Q₁.inl ≫ a = aK`
    rw [Q₁.inl_ι_assoc]
    dsimp only [l]
    rw [← Category.assoc, boxTensorRightIso_nat_k A' B' k, Category.assoc, ← P₂.inl_ι,
      (boxFunctor.obj A').map_comp, Category.assoc, hl₂f', poA'.inl_desc]
    dsimp only [c₁]
    rw [Iso.hom_inv_id_assoc]
  · -- Check `Q₁.inr ≫ Q₁.ι ≫ l = Q₁.inr ≫ a = aL`
    rw [Q₁.inr_ι_assoc]
    let poL := P₁.isPushout.map ((tensor productEdges).flip.obj L)
    apply poL.hom_ext
    · change ((tensor productEdges).map P₁.inl).app L ≫
        ((tensor productEdges).map P₁.ι).app L ≫ l = ((tensor productEdges).map P₁.inl).app L ≫ aL
      rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, P₁.inl_ι]
      dsimp only [l]
      rw [← Category.assoc, boxTensorRightIso_nat_j A' j L, Category.assoc, ← P₂.inr_ι,
        (boxFunctor.obj A').map_comp, Category.assoc, hl₂f', poA'.inr_desc]
      dsimp only [c₂]
      rw [Iso.hom_inv_id_assoc]
    · change ((tensor productEdges).map P₁.inr).app L ≫
        ((tensor productEdges).map P₁.ι).app L ≫ l = ((tensor productEdges).map P₁.inr).app L ≫ aL
      rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, P₁.inr_ι]
      dsimp only [l]
      rw [← Category.assoc, boxTensorRightIso_nat_u u B' L, Category.assoc, hl₂d']
      dsimp only [d]
      rw [Iso.hom_inv_id_assoc]

/-! ### From generators to `ProductEquivalence` for all operadic anodyne maps -/

/-- A cofibration in `ProdOp` is a `ProductEquivalence` if and only if for every test object `W`
and every monomorphism `k : K ⟶ L` of simplicial sets, its pushout tensor with `k` lifts against
`terminal.from W`. -/
theorem productEquivalence_iff_pushoutTensor [HasFiniteColimits ProdOp.{u}] [HasTerminal ProdOp.{u}]
    [HasFiniteLimits ProdOp.{u}]
    {X Y : ProdOp.{u}} (f : X ⟶ Y) (hf : MarkedOver.cofibrations productEdges f) :
    ProductEquivalence f ↔
      ∀ (W : ProdOp.{u}), TestObject W →
        ∀ ⦃K L : SSet.{u}⦄ (k : K ⟶ L) [Mono k],
          HasLiftingProperty (pushoutTensor (tensorCotensor productEdges_const) f k)
            (terminal.from W) := by
  let := HigherToposTheory.KanModelStructure.originalKanModel.{u}
  refine forall₂_congr fun W hW ↦ ?_
  have hloc : IsLocal (leftMarkedAnodyneOver productEdges) W :=
    (isLocal_leftMarkedAnodyneOver_iff productEdges_const _).2 hW.1
  have hfib : HomotopicalAlgebra.Fibration (precomp f W) :=
    fibration_precomp productEdges_const hloc f hf
  rw [← HigherToposTheory.rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration]
  constructor
  · intro h K L k _
    exact (pushoutTensor_hasLift_iff_precomp (tensorCotensor productEdges_const) f k).2
      (h k (MorphismProperty.monomorphisms.infer_property k))
  · intro h K L k hk
    have : Mono k := hk
    exact (pushoutTensor_hasLift_iff_precomp (tensorCotensor productEdges_const) f k).1 (h k)

/-- The pushout-product of any operadic anodyne map (in `weakSaturation (G ⊔ ⨆ N, coneFamily N)`)
with any cofibration in `POp` is a `ProductEquivalence`. -/
theorem productEquivalence_boxPushoutProduct_of_weakSaturation
    {G : MorphismProperty POp.{u}} (hG' : G ≤ leftMarkedAnodyneOver inertEdges)
    {A A' B B' : POp.{u}} (u : A ⟶ A') (j : B ⟶ B')
    (hu : weakSaturation.{u} (G ⊔ ⨆ N, operadicConeFamily N) u)
    (hj : MarkedOver.cofibrations inertEdges j)
    (P : boxFunctor.{u}.PushoutObjObj u j) :
    ProductEquivalence P.ι := by
  have := isLocallyPresentable const_mem_inertEdges.{u}
  have := isLocallyPresentable productEdges_const.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := POp.{u})
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := ProdOp.{u})
  have : HasFiniteLimits POp.{u} := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteLimits ProdOp.{u} := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits POp.{u} := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  have : HasFiniteColimits ProdOp.{u} := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  have : HasTerminal ProdOp.{u} := (isTerminalBase productEdges_const).hasTerminal
  have : swapFunctor.{u}.IsEquivalence := swapEquiv.{u}.isEquivalence_functor
  have huc : MarkedOver.cofibrations inertEdges u := by
    have := underlying_isLeftAdjoint const_mem_inertEdges.{u}
    have hc : MarkedOver.cofibrations inertEdges.{u} =
        (monomorphisms SSet.{u}).inverseImage (underlying inertEdges.{u}) := rfl
    have : HigherToposTheory.IsWeaklySaturated.{u} (MarkedOver.cofibrations inertEdges.{u}) :=
      hc ▸ HigherToposTheory.isWeaklySaturated_inverseImage
        (Adjunction.ofIsLeftAdjoint (underlying inertEdges.{u})) _
    exact HigherToposTheory.weakSaturation_le
      (sup_le (hG'.trans leftMarkedAnodyneOver_le_cofibrations)
        (iSup_le operadicConeFamily_le_cofibrations)) u hu
  rw [productEquivalence_iff_pushoutTensor P.ι (cofibrations_boxPushoutProduct u j huc hj P)]
  intro W hW K L k _
  let P₂ := Functor.PushoutObjObj.ofHasPushout (tensor inertEdges) j k
  let Q₂ := Functor.PushoutObjObj.ofHasPushout boxFunctor.{u} u P₂.ι
  refine hasLift_pushoutTensor_boxPushoutProduct u j k P _ P₂ Q₂ W ?_
  have hj' : MarkedOver.cofibrations inertEdges P₂.ι :=
    cofibrations_pushoutObjObj const_mem_inertEdges hj P₂
  let Q := Functor.PullbackObjObj.ofHasPullback boxRightHom.{u} P₂.ι (terminal.from (swapFunctor.obj W))
  let S : MorphismProperty POp.{u} := fun _ _ v ↦ HasLiftingProperty v Q.π
  have hS_ws : HigherToposTheory.IsWeaklySaturated.{u} S := by
    have : S = (MorphismProperty.ofHoms fun _ : PUnit.{u + 1} ↦ Q.π).llp := by
      ext X Y v
      exact ⟨fun h _ _ _ ⟨_⟩ ↦ h, fun h ↦ h _ ⟨PUnit.unit⟩⟩
    rw [this]
    infer_instance
  have hS_iff : ∀ {X Y : POp.{u}} (v : X ⟶ Y) (Pv : boxFunctor.{u}.PushoutObjObj v P₂.ι),
      S v ↔ HasLiftingProperty Pv.ι (terminal.from W) := by
    intro X Y v Pv
    let R : POp.{u} := ((tensor inertEdges).obj B').obj L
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
    let Pv' : boxFunctor.{u}.PushoutObjObj P₂.ι v :=
      { pt := swapFunctor.obj Pv.pt
        inl := (sIso X R).inv ≫ swapFunctor.map Pv.inr
        inr := (sIso Y P₂.pt).inv ≫ swapFunctor.map Pv.inl
        isPushout := by
          refine IsPushout.of_iso (Pv.isPushout.map swapFunctor).flip
            (sIso X P₂.pt) (sIso X R) (sIso Y P₂.pt) (Iso.refl _) ?_ ?_ ?_ ?_
          · exact (hnatR X P₂.ι).symm
          · exact (hnatL v P₂.pt).symm
          · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
          · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
        ι := swapFunctor.map Pv.ι ≫ (sIso Y R).hom
        inl_ι := by
          rw [Category.assoc, ← swapFunctor.map_comp_assoc, Pv.inr_ι, Iso.inv_comp_eq]
          exact (hnatL v R).symm
        inr_ι := by
          rw [Category.assoc, ← swapFunctor.map_comp_assoc, Pv.inl_ι, Iso.inv_comp_eq]
          exact (hnatR Y P₂.ι).symm }
    refine (boxRightParamAdj.hasLiftingProperty_iff Pv' Q).symm.trans ?_
    have h1 : HasLiftingProperty Pv'.ι (terminal.from (swapFunctor.obj W)) ↔
        HasLiftingProperty (swapFunctor.map Pv.ι) (terminal.from (swapFunctor.obj W)) :=
      HasLiftingProperty.iff_of_arrow_iso_left
        (Arrow.isoMk (f := Arrow.mk Pv'.ι) (g := Arrow.mk (swapFunctor.map Pv.ι))
          (Iso.refl _) (sIso Y R).symm (by
            change 𝟙 _ ≫ swapFunctor.map Pv.ι =
              (swapFunctor.map Pv.ι ≫ (sIso Y R).hom) ≫ (sIso Y R).inv
            rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id])) _
    rw [h1]
    have ht : IsTerminal (swapEquiv.inverse.obj (⊤_ ProdOp.{u})) :=
      terminalIsTerminal.isTerminalObj swapEquiv.inverse _
    have hWiso : swapEquiv.inverse.obj (swapFunctor.obj W) ≅ W := swapInvolutive.app W
    exact (swapEquiv.toAdjunction.hasLiftingProperty_iff Pv.ι
      (terminal.from (swapFunctor.obj W))).trans
        (HasLiftingProperty.iff_of_arrow_iso_right Pv.ι
          (Arrow.isoMk (f := Arrow.mk (swapEquiv.inverse.map (terminal.from (swapFunctor.obj W))))
            (g := Arrow.mk (terminal.from W)) hWiso (ht.uniqueUpToIso terminalIsTerminal)
            (terminalIsTerminal.hom_ext _ _)))
  rw [← hS_iff u Q₂]
  refine HigherToposTheory.weakSaturation_le (W := S) (fun X Y v hv ↦ ?_) u hu
  let Pv := Functor.PushoutObjObj.ofHasPushout boxFunctor.{u} v P₂.ι
  rw [hS_iff v Pv]
  exact hasLift_boxPushoutProduct_of_generator hG' hv hj' Pv hW

/-- For every operadic anodyne map `u : A ⟶ A'` and every object `B : POp`,
`boxMap u (𝟙 B) : box A B ⟶ box A' B` is a `ProductEquivalence`. -/
theorem productEquivalence_boxMap_left_of_weakSaturation
    {G : MorphismProperty POp.{u}} (hG' : G ≤ leftMarkedAnodyneOver inertEdges)
    {A A' : POp.{u}} (u : A ⟶ A')
    (hu : weakSaturation.{u} (G ⊔ ⨆ N, operadicConeFamily N) u) (B : POp.{u}) :
    ProductEquivalence (boxMap u (𝟙 B)) := by
  have := isLocallyPresentable const_mem_inertEdges.{u}
  have : HasFiniteColimits POp.{u} := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  have := isLocallyPresentable productEdges_const.{u}
  have : HasFiniteColimits ProdOp.{u} := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  have : (boxFunctor.obj A).IsLeftAdjoint := (boxLeftAdjunction A).isLeftAdjoint
  have : (boxFunctor.obj A').IsLeftAdjoint := (boxLeftAdjunction A').isLeftAdjoint
  let P := Functor.PushoutObjObj.ofIsInitialRight boxFunctor.{u} u (initial.to B) initialIsInitial
  exact productEquivalence_boxPushoutProduct_of_weakSaturation hG' u (initial.to B) hu
    (cofibrations_initial const_mem_inertEdges B) P

end

end HigherAlgebra.Operad
