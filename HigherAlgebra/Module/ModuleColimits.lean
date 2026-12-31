module

public import HigherAlgebra.Module.ForgetfulFibration
public import HigherAlgebra.Module.LeftModuleFactorization
public import HigherAlgebra.Module.LeftModuleDecomposition
import HigherAlgebra.Fibrations.SectionColimits
import HigherAlgebra.Limits.JointReflection
import HigherAlgebra.Module.ModuleSectionEvaluation
import HigherAlgebra.Operad.Generalized.InertProducts
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.EdgeTransportIdentity
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Colimits of modules over a fixed algebra

Let `p` be a diagram of left modules over an algebra `a`. Suppose that the underlying diagram has a
colimit `p₀`, and that the action of every object of the algebra color preserves this colimit.

- `exists_isColimitDiagram_leftModulesOver`: then `p` has a colimit, and the underlying cone is a
  colimit.
- `isColimitDiagram_leftModulesOver_iff`: a cone on `p` is a colimit if and only if the underlying
  cone is.

The left modules over `a` are sections of a locally coCartesian fibration over the left module
operad. The values of these sections are determined by their components at `m`, and each operation
with target `m` acts on these components as an object of the algebra color. So the pointwise
colimits are relative colimits, and the theorem on colimits of sections applies.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  IsRelativeColimitDiagram isColimitDiagram_iff_of_areHomotopic simplicialRightCone
  simplicialRightConeDiagram evalAtVertex strictFiberSectionEvaluation)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra

open LeftModuleOperators

variable {X K : SSet.{u}} {q : X ⟶ nerve LeftModuleOperators.{u}} [X.Quasicategory]

omit [X.Quasicategory] in
private theorem innerFibration_of_isCocartesianFibration (hq : IsCocartesianFibration q) :
    InnerFibration q :=
  ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1

private theorem mono_rightConeDiagram (K : SSet.{u}) : Mono (simplicialRightConeDiagram.app K) :=
  LeanFormalizations.Quasicategories.mono_rightConeInclusion K

/-- A cone lifts along a categorical equivalence, with a given lift of its base. -/
private theorem exists_cone_lift {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D}
    (he : categoricalEquivalences e) (d : K ⟶ C) (w : simplicialRightCone K ⟶ D)
    (h : AreHomotopic (simplicialRightConeDiagram.app K ≫ w) (d ≫ e)) :
    ∃ c, simplicialRightConeDiagram.app K ≫ c = d ∧ AreHomotopic (c ≫ e) w := by
  obtain ⟨r, hr, hr'⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  replace hr : AreHomotopic (e ≫ r) (𝟙 _) :=
    (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
  replace hr' : AreHomotopic (r ≫ e) (𝟙 _) :=
    (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr'
  have := mono_rightConeDiagram K
  obtain ⟨c, hc, hc'⟩ := Quasicategories.exists_areHomotopic_extension
    (simplicialRightConeDiagram.app K) (w ≫ r)
    ((h.comp_right r).trans (hr.comp_left d))
  exact ⟨c, hc.trans (Category.comp_id _), (hc'.symm.comp_right e).trans (hr'.comp_left w)⟩

section Fibers

variable {A : nerve FiberOrderedOperators.{u} ⟶ X} (hA : A ≫ q = associativeInclusion)
  (hq : IsCocartesianFibration q) (hX : IsInfinityOperad (q ≫ leftModuleOperad))
  {p₀ : simplicialRightCone K ⟶ ModuleFiber q} (hp₀ : IsColimitDiagram p₀)

include hq hX in
/-- Colimits in the fiber over `x` are computed on the components at `m`. -/
private theorem isColimitDiagram_fiber_iff {x : LeftModuleOperators.{u}}
    (c : simplicialRightCone K ⟶ strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x)) :
    IsColimitDiagram c ↔ ∀ {g : x ⟶ moduleColor}, FinitePointed.IsInert (projection.map g) →
      ∀ {F H}, IsEdgeTransport q (operatorEdge g) F H →
        IsColimitDiagram (c ≫ FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ F) := by
  obtain ⟨J, _, g, hg, hg', hE⟩ := FixedAlgebra.exists_fiberDecomposition hA hq hX x
  choose F H hF using fun j ↦ exists_isEdgeTransport hq (operatorEdge (g j))
  replace hE := hE hF
  have := quasicategory_moduleFiber hq
  have : (∏ᶜ fun _ : J ↦ ModuleFiber q).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have : InnerFibration (FixedAlgebra.base hA) :=
    (FixedAlgebra.isLocallyCocartesianFibration_base hA hq hX).1
  have : (strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x)).Quasicategory :=
    quasicategory_strictFiber _
  refine ((HigherToposTheory.isColimitDiagram_comp_iff_of_categoricalEquivalences hE c).symm.trans
    (HigherToposTheory.isColimitDiagram_pi_iff _)).trans ?_
  have hj (j) : (c ≫ FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ Pi.lift F) ≫
      Pi.π _ j = c ≫ FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ F j := by
    rw [Category.assoc, Category.assoc, Pi.lift_comp_π]
  refine ⟨fun h g' hi F' H' hF' ↦ ?_, fun h j ↦ (congrArg _ (hj j)).mpr (h (hg j) (hF j))⟩
  obtain ⟨j, rfl⟩ := hg' _ hi
  exact (isColimitDiagram_iff_of_areHomotopic
    ((((hF j).areHomotopic hq hF').comp_left _).comp_left c)).1 ((congrArg _ (hj j)).mp (h j))

include hq hX hp₀ in
/-- A diagram in the fiber over `x` whose components at `m` are equivalent to the base of the cone
`p₀` has a colimit. -/
private theorem exists_isColimitDiagram_fiber {x : LeftModuleOperators.{u}}
    (d : K ⟶ strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x))
    (hd : ∀ {g : x ⟶ moduleColor}, FinitePointed.IsInert (projection.map g) →
      ∀ {F H}, IsEdgeTransport q (operatorEdge g) F H →
        AreHomotopic (d ≫ FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ F)
          (simplicialRightConeDiagram.app K ≫ p₀)) :
    ∃ c, simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c := by
  obtain ⟨J, _, g, hg, hg', hE⟩ := FixedAlgebra.exists_fiberDecomposition hA hq hX x
  choose F H hF using fun j ↦ exists_isEdgeTransport hq (operatorEdge (g j))
  replace hE := hE hF
  have := quasicategory_moduleFiber hq
  have : (∏ᶜ fun _ : J ↦ ModuleFiber q).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have : InnerFibration (FixedAlgebra.base hA) :=
    (FixedAlgebra.isLocallyCocartesianFibration_base hA hq hX).1
  have : (strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x)).Quasicategory :=
    quasicategory_strictFiber _
  have := mono_rightConeDiagram K
  choose w hw hw' using fun j ↦ Quasicategories.exists_areHomotopic_extension
    (simplicialRightConeDiagram.app K) p₀
    (hd (hg j) (hF j)).symm
  have hcol : IsColimitDiagram (Pi.lift w) :=
    (HigherToposTheory.isColimitDiagram_pi_iff _).2 fun j ↦
      (congrArg _ (Pi.lift_comp_π _ _)).mpr ((isColimitDiagram_iff_of_areHomotopic (hw' j)).1 hp₀)
  obtain ⟨c, hc, hc'⟩ := exists_cone_lift hE d (Pi.lift w) (by
    rw [show simplicialRightConeDiagram.app K ≫ Pi.lift w =
      d ≫ FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ Pi.lift F from
        Pi.hom_ext _ _ fun j ↦ by simp only [Category.assoc, Pi.lift_comp_π, hw]]
    exact .refl _)
  refine ⟨c, hc, ?_⟩
  exact (HigherToposTheory.isColimitDiagram_comp_iff_of_categoricalEquivalences hE c).1
    ((isColimitDiagram_iff_of_areHomotopic hc').2 hcol)

variable {l : actionObject.{u} ⟶ algebraColor} {r act : actionObject.{u} ⟶ moduleColor}
  (h : IsActionDiagram l r act) {FA FM L HA HM HL} (hFA : IsEdgeTransport q (operatorEdge l) FA HA)
  (hFM : IsEdgeTransport q (operatorEdge r) FM HM) (hL : IsEdgeTransport q (operatorEdge act) L HL)
  {T : strictFiber q (ComposableArrows.mk₀ algebraColor) ⊗ ModuleFiber q ⟶ ModuleFiber q}
  (hT : AreHomotopic (lift FA FM ≫ T) L)
  (hA' : ∀ {y : FiberOrderedOperators.{u}} (e : y ⟶ ⟨1⟩),
      FinitePointed.IsInert (projection.map (ofAssociative.map e)) →
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (nerve.edgeMk e).edge ≫ A))
  {c₁ : (strictFiber q (ComposableArrows.mk₀ algebraColor)) _⦋0⦌}
  (hc₁ : (pullback.fst q _).app (op ⦋0⦌) c₁ =
    A.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨1⟩ : FiberOrderedOperators.{u})))
  (hpT : ∀ c, IsColimitDiagram (p₀ ≫ lift (SSet.const c) (𝟙 _) ≫ T))

/-- The components at `m` of the family `c` of objects in the fiber over `x` are equivalent to
`p₀`. -/
private abbrev HasComponents {x : LeftModuleOperators.{u}}
    (p₀ : simplicialRightCone K ⟶ ModuleFiber q)
    (c : simplicialRightCone K ⟶ strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x)) :
    Prop :=
  ∀ {g : x ⟶ moduleColor}, FinitePointed.IsInert (projection.map g) →
    ∀ {F H}, IsEdgeTransport q (operatorEdge g) F H →
      AreHomotopic (c ≫ FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ F) p₀

include hq hX hpT h hFA hFM hL hT hA' hc₁ in
private theorem HasComponents.isRelativeColimitDiagram {x : LeftModuleOperators.{u}}
    {c : simplicialRightCone K ⟶ strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x)}
    (hc : HasComponents hA p₀ c) :
    IsRelativeColimitDiagram (FixedAlgebra.base hA) (c ≫ pullback.fst _ _) := by
  have := quasicategory_moduleFiber hq
  have : InnerFibration q := innerFibration_of_isCocartesianFibration hq
  have key {k : x ⟶ moduleColor} {F H} (hF : IsEdgeTransport q (operatorEdge k) F H) :
      IsColimitDiagram (c ≫ FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ F) := by
    obtain ⟨d, rfl, hd⟩ := exists_factorization_isInert h k
    obtain ⟨c₂, -, hc₂⟩ := FixedAlgebra.exists_action hA hq hFA hFM hL hT hA' hc₁ d
    obtain ⟨G, HG, hG⟩ := exists_isEdgeTransport hq (operatorEdge (d ≫ r))
    refine (isColimitDiagram_iff_of_areHomotopic (((hc₂ hF hG).comp_left c).trans ?_)).2 (hpT c₂)
    exact (hc hd hG).comp_right (lift (SSet.const c₂) (𝟙 _) ≫ T)
  refine Fibrations.isRelativeColimitDiagram_of_isLocallyCocartesianTransport
    (FixedAlgebra.isLocallyCocartesianFibration_base hA hq hX) c fun {t} f {b H} hH ↦ ?_
  obtain ⟨y, rfl⟩ : ∃ y : LeftModuleOperators.{u}, t = ComposableArrows.mk₀ y :=
    ⟨t.obj 0, ComposableArrows.ext₀ rfl⟩
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective f
  refine (isColimitDiagram_fiber_iff hA hq hX b).2 fun {g'} hg' F H' hF ↦ ?_
  obtain ⟨G, HG, hG⟩ := exists_isEdgeTransport hq (operatorEdge g)
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff g g' (g ≫ g')).2 rfl
  obtain ⟨_, hGF⟩ := IsEdgeTransport.exists_comp τ hG hF
  exact (isColimitDiagram_iff_of_areHomotopic (FixedAlgebra.areHomotopic_transport hA hq hX hG hg'
    hF c b H hH.ι₀_comp hH.ι₁_comp hH.comp_eq hH.isLocallyCocartesianEdge)).2 (key hGF)

include hq hX in
private theorem HasComponents.of_isLocallyCocartesianTransport {x y : LeftModuleOperators.{u}}
    {c : simplicialRightCone K ⟶ strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x)}
    (hc : HasComponents hA p₀ c) {g : x ⟶ y} (hg : FinitePointed.IsInert (projection.map g))
    {b : simplicialRightCone K ⟶ strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ y)} {H}
    (hH : Fibrations.IsLocallyCocartesianTransport (operatorEdge g) c b H) :
    HasComponents hA p₀ b := by
  have : InnerFibration q := innerFibration_of_isCocartesianFibration hq
  intro g' hg' F H' hF
  obtain ⟨G, HG, hG⟩ := exists_isEdgeTransport hq (operatorEdge g)
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff g g' (g ≫ g')).2 rfl
  obtain ⟨_, hGF⟩ := IsEdgeTransport.exists_comp τ hG hF
  refine (FixedAlgebra.areHomotopic_transport hA hq hX hG hg' hF
    c b H hH.ι₀_comp hH.ι₁_comp hH.comp_eq hH.isLocallyCocartesianEdge).trans (hc ?_ hGF)
  rw [Functor.map_comp]
  exact FinitePointed.IsInert.comp hg hg'

end Fibers

/-- A map of modules over a fixed algebra is an equivalence if the map of underlying modules is. -/
private theorem isEquivalenceEdge_of_underlyingModuleOver (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) {a : (LeftModuleAlgebras q) _⦋0⦌}
    (f : (Δ[1] : SSet.{u}) ⟶ LeftModulesOver q a)
    (hf : HigherToposTheory.IsEquivalenceEdge (f ≫ underlyingModuleOver q a)) :
    HigherToposTheory.IsEquivalenceEdge f := by
  have := quasicategory_moduleFiber hq
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver q a).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (forgetModule q) (SSet.const a))
  have h : HigherToposTheory.IsCartesianEdge (forgetModule q) (f ≫ pullback.fst _ _) :=
    (isCartesianEdge_forgetModule_iff hq hX _).2
      ((congrArg HigherToposTheory.IsEquivalenceEdge (Category.assoc _ _ _)).mpr hf)
  have h' := (HigherToposTheory.isCartesianEdge_iff_isIso_homMk_of_isTerminal (pullback.snd _ _)
    stdSimplex.isTerminalObj₀ (Edge.mk' (SSet.yonedaEquiv f))).1
      ((congrArg _ (Equiv.symm_apply_apply _ _)).mpr
        (HigherToposTheory.isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) f h))
  exact h'

variable {l : actionObject.{u} ⟶ algebraColor} {r act : actionObject.{u} ⟶ moduleColor}
  (h : IsActionDiagram l r act) {FA FM L HA HM HL} (hFA : IsEdgeTransport q (operatorEdge l) FA HA)
  (hFM : IsEdgeTransport q (operatorEdge r) FM HM) (hL : IsEdgeTransport q (operatorEdge act) L HL)
  {T : strictFiber q (ComposableArrows.mk₀ algebraColor) ⊗ ModuleFiber q ⟶ ModuleFiber q}
  (hT : AreHomotopic (lift FA FM ≫ T) L)

include h hFA hFM hL hT in
/-- Let `p` be a diagram of left modules over the algebra `a`. Suppose that the underlying diagram
of modules has a colimit `p₀` that is preserved by the action of every object of the algebra color.
Then `p` has a colimit whose underlying cone is a colimit. -/
theorem exists_isColimitDiagram_leftModulesOver (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) {a : (LeftModuleAlgebras q) _⦋0⦌}
    (p : K ⟶ LeftModulesOver q a) {p₀ : simplicialRightCone K ⟶ ModuleFiber q}
    (hp : simplicialRightConeDiagram.app K ≫ p₀ = p ≫ underlyingModuleOver q a)
    (hp₀ : IsColimitDiagram p₀) (hpT : ∀ c, IsColimitDiagram (p₀ ≫ lift (SSet.const c) (𝟙 _) ≫ T)) :
    ∃ c, simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ underlyingModuleOver q a) := by
  obtain ⟨A, hA, hA', ha⟩ := FixedAlgebra.exists_algebraMap a
  have hA'' {y : FiberOrderedOperators.{u}} (e : y ⟶ ⟨1⟩) :=
    isCocartesianEdge_of_isOperadMap_associative hq hA hA' e
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : (strictFiber q (ComposableArrows.mk₀ algebraColor)) _⦋0⦌,
      (pullback.fst q _).app (op ⦋0⦌) c₁ =
        A.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨1⟩ : FiberOrderedOperators.{u})) :=
    ⟨_, HigherToposTheory.strictFiberVertex_fst q _
      ((congrArg (fun f ↦ f.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨1⟩ : FiberOrderedOperators.{u})))
        hA).trans (ComposableArrows.ext₀ rfl))⟩
  obtain ⟨m, hm, hm'⟩ :=
    FixedAlgebra.exists_categoricalEquivalence_edgeCocartesianSections hA hq hX a ha
  have hv := ModuleSections.comp_value_moduleVertex hA m hm'
  have := quasicategory_moduleFiber hq
  have : InnerFibration q := innerFibration_of_isCocartesianFibration hq
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver q a).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (forgetModule q) (SSet.const a))
  have hbase := FixedAlgebra.isLocallyCocartesianFibration_base hA hq hX
  have : InnerFibration (FixedAlgebra.base hA) := hbase.1
  let ev (x : LeftModuleOperators.{u}) := (HigherToposTheory.edgeCocartesianSections
    (FixedAlgebra.base hA) inertEdgesToModule).ι ≫
      strictFiberSectionEvaluation (FixedAlgebra.base hA) (ComposableArrows.mk₀ x)
  have hd (x : LeftModuleOperators.{u}) {g : x ⟶ moduleColor}
      (hg : FinitePointed.IsInert (projection.map g)) {F H}
      (hF : IsEdgeTransport q (operatorEdge g) F H) :
      AreHomotopic (((p ≫ m) ≫ ev x) ≫ FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ F)
        (simplicialRightConeDiagram.app K ≫ p₀) := by
    have h := (ModuleSections.areHomotopic_value hA hq hX hg hF).comp_left (p ≫ m)
    have h₁ : (p ≫ m) ≫ ModuleSections.value hA moduleVertex =
        simplicialRightConeDiagram.app K ≫ p₀ :=
      (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) hv).trans hp.symm)
    exact h₁ ▸ h
  have hgood (x : LeftModuleOperators.{u}) (c : simplicialRightCone K ⟶
      strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x))
      (hc : simplicialRightConeDiagram.app K ≫ c = (p ≫ m) ≫ ev x) (hc' : IsColimitDiagram c) :
      HasComponents hA p₀ c := by
    intro g hg F H hF
    refine HigherToposTheory.areHomotopic_of_isColimitDiagram_of_areHomotopic_base
      ((isColimitDiagram_fiber_iff hA hq hX c).1 hc' hg hF) hp₀ ?_
    exact (congrArg (AreHomotopic · _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) hc))).mpr (hd x hg hF)
  have hcolim {s} (c : simplicialRightCone K ⟶ strictFiber (FixedAlgebra.base hA) s)
      (hc : IsRelativeColimitDiagram (FixedAlgebra.base hA) (c ≫ pullback.fst _ _)) :
      IsColimitDiagram c :=
    (HigherToposTheory.isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal
      stdSimplex.isTerminalObj₀ (pullback.snd _ _) c).1
        (HigherToposTheory.isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback _ _) c
          hc)
  obtain ⟨c, hc, hc', hc''⟩ := Fibrations.exists_isColimitDiagram_edgeCocartesianSections hbase
    inertEdgesToModule (p ≫ m) (fun s ↦ by
      obtain ⟨x, rfl⟩ : ∃ x : LeftModuleOperators.{u}, s = ComposableArrows.mk₀ x :=
        ⟨s.obj 0, ComposableArrows.ext₀ rfl⟩
      obtain ⟨c, hc, hc'⟩ := exists_isColimitDiagram_fiber hA hq hX hp₀ ((p ≫ m) ≫ ev x) (hd x)
      exact ⟨c, hc, HasComponents.isRelativeColimitDiagram hA hq hX h hFA hFM hL hT hA'' hc₁ hpT
        (hgood x c hc hc')⟩)
    (fun {s t} g hg c hc hc' {b H} hH ↦ by
      obtain ⟨x, rfl⟩ : ∃ x : LeftModuleOperators.{u}, s = ComposableArrows.mk₀ x :=
        ⟨s.obj 0, ComposableArrows.ext₀ rfl⟩
      obtain ⟨y, rfl⟩ : ∃ y : LeftModuleOperators.{u}, t = ComposableArrows.mk₀ y :=
        ⟨t.obj 0, ComposableArrows.ext₀ rfl⟩
      obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
      have hgi : FinitePointed.IsInert (projection.map g) := by
        obtain ⟨s', g', hg', he⟩ := hg
        exact (congrArg (fun a : ComposableArrows LeftModuleOperators.{u} 1 ↦
          FinitePointed.IsInert (projection.map a.hom))
            (SSet.yonedaEquiv.symm.injective he)).mpr hg'
      exact HasComponents.isRelativeColimitDiagram hA hq hX h hFA hFM hL hT hA'' hc₁ hpT
        (HasComponents.of_isLocallyCocartesianTransport hA hq hX
          (hgood x c hc (hcolim c hc')) hgi hH))
  have := HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration
    (FixedAlgebra.base hA) (𝟙 _)
  have : (ModuleSections hA).Quasicategory :=
    HigherToposTheory.fullSubcategory_quasicategory _
  obtain ⟨d, hd, hd'⟩ := exists_cone_lift hm p c (hc ▸ .refl _)
  refine ⟨d, hd, (HigherToposTheory.isColimitDiagram_comp_iff_of_categoricalEquivalences hm d).1
    ((isColimitDiagram_iff_of_areHomotopic hd').2 hc'), ?_⟩
  have h₁ : HasComponents hA p₀ (c ≫ ev moduleColor) :=
    hgood _ _ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc)) (hcolim _
      ((congrArg (IsRelativeColimitDiagram _) ((congrArg (c ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm)).mp (hc'' moduleVertex)))
  have h₂ := h₁ ((congrArg FinitePointed.IsInert (projection.map_id _)).mpr
    fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩) (isEdgeTransport_edgeMk_id q moduleColor.{u})
  have h₃ : AreHomotopic (d ≫ underlyingModuleOver q a) p₀ := by
    refine (congrArg (AreHomotopic · _) ?_).mp
      ((hd'.comp_right (ModuleSections.value hA moduleVertex)).trans
        ((congrArg (AreHomotopic · _) ?_).mp h₂))
    · exact (Category.assoc _ _ _).trans (congrArg (d ≫ ·) hv)
    · exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (by
        simp only [ev, ModuleSections.value, Category.assoc])
  exact (isColimitDiagram_iff_of_areHomotopic h₃).2 hp₀

include h hFA hFM hL hT in
/-- Under the same assumptions, a cone on `p` is a colimit if and only if the underlying cone of
modules is a colimit. -/
theorem isColimitDiagram_leftModulesOver_iff (hq : IsCocartesianFibration q)
    (hX : IsInfinityOperad (q ≫ leftModuleOperad)) {a : (LeftModuleAlgebras q) _⦋0⦌}
    (c : simplicialRightCone K ⟶ LeftModulesOver q a) {p₀ : simplicialRightCone K ⟶ ModuleFiber q}
    (hp : simplicialRightConeDiagram.app K ≫ p₀ =
      simplicialRightConeDiagram.app K ≫ c ≫ underlyingModuleOver q a)
    (hp₀ : IsColimitDiagram p₀) (hpT : ∀ c, IsColimitDiagram (p₀ ≫ lift (SSet.const c) (𝟙 _) ≫ T)) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ underlyingModuleOver q a) := by
  have := quasicategory_moduleFiber hq
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver q a).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (forgetModule q) (SSet.const a))
  obtain ⟨d, hd, hd', hd''⟩ := exists_isColimitDiagram_leftModulesOver h hFA hFM hL hT hq hX
    (simplicialRightConeDiagram.app K ≫ c) (hp.trans (Category.assoc _ _ _).symm) hp₀ hpT
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hcd : AreHomotopic (simplicialRightConeDiagram.app K ≫ c)
        (simplicialRightConeDiagram.app K ≫ d) :=
      (congrArg (AreHomotopic _) hd).mpr (.refl _)
    have hcd' := HigherToposTheory.areHomotopic_of_isColimitDiagram_of_areHomotopic_base hc hd' hcd
    exact (isColimitDiagram_iff_of_areHomotopic (hcd'.comp_right (underlyingModuleOver q a))).2 hd''
  · exact Limits.isColimitDiagram_of_jointlyReflectsEquivalences
      (fun _ : Unit ↦ underlyingModuleOver q a)
      (fun f hf ↦ isEquivalenceEdge_of_underlyingModuleOver hq hX f (hf ())) hd.symm hd'
      (fun _ ↦ hd'') fun _ ↦ hc

end HigherAlgebra
