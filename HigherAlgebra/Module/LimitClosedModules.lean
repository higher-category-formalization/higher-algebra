module

public import HigherAlgebra.Module.ForgetfulFibration
public import HigherAlgebra.Module.LeftModuleFactorization
public import HigherAlgebra.Module.LeftModuleDecomposition
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherAlgebra.Fibrations.LimitClosedSections
import HigherAlgebra.Module.ModuleSectionEvaluation
import HigherAlgebra.Nerve.Countable
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.EdgeTransportIdentity
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Modules in a limit closed subcategory

Let `C` be a replete subcategory of `∞`-categories that is closed under limits. If `C` contains the
`∞`-category of underlying modules and the functor given by the action of an algebra `a`, then it
contains the `∞`-category of left modules over `a`. A functor to the left modules over `a` belongs
to `C` exactly if its composite with the forgetful functor does
(`limitClosed_leftModulesOver`).

The left modules over `a` are sections of a locally coCartesian fibration over the left module
operad. Its fiber over an object is a finite product of copies of the `∞`-category of underlying
modules. The components of its transport functors are iterated actions of `a`. So all of them belong
to `C`, and the theorem on sections applies.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (AreHomotopic IsCocartesianFibration LimitClosedCatSubcategory
  areHomotopic_iff_functionSpaceIsoClass_eq evalAtVertex strictFiberSectionEvaluation)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe w u

namespace HigherAlgebra

open LeftModuleOperators

private instance : CountableCategory LeftModuleOperators.{u} where
  countableObj := inferInstanceAs
    (Countable (Σ n : ULift.{u} ℕ, Set (ULift.{u} (Fin n.down))))
  countableHom X Y := by
    have : Finite (FiberOrderedOperators.toFinitePointed X.1 ⟶
        FiberOrderedOperators.toFinitePointed Y.1) :=
      Finite.of_injective (fun f ↦ f.toFun) fun f g h ↦ Pointed.Hom.ext h
    have (I : Type u) [Finite I] : Finite (LinearOrdering I) :=
      inferInstanceAs (Finite { r : I → I → Prop // _ })
    have : Finite (X.1 ⟶ Y.1) := inferInstanceAs
      (Finite (Σ α : FiberOrderedOperators.toFinitePointed X.1 ⟶
        FiberOrderedOperators.toFinitePointed Y.1, ∀ j, LinearOrdering (FinitePointed.Fiber α j)))
    exact inferInstanceAs (Countable { f : X.1 ⟶ Y.1 // IsOperation X Y f })

variable {X : SSet.{u}} {q : X ⟶ nerve LeftModuleOperators.{u}} [X.Quasicategory]
  {A : nerve FiberOrderedOperators.{u} ⟶ X} (hA : A ≫ q = associativeInclusion)
  (hq : IsCocartesianFibration q) (hX : IsInfinityOperad (q ≫ leftModuleOperad))
  (C : LimitClosedCatSubcategory.{w, u}) (hC : C.Obj (ModuleFiber q))

private theorem mor_congr {Y Z : SSet.{u}} {f g : Y ⟶ Z} (h : AreHomotopic f g) (hf : C.Mor f) :
    C.Mor g :=
  C.mor_congr ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h) hf

private theorem exists_eq_mk₀ (s : (nerve LeftModuleOperators.{u}) _⦋0⦌) :
    ∃ x : LeftModuleOperators.{u}, s = ComposableArrows.mk₀ x :=
  ⟨s.obj 0, ComposableArrows.ext₀ rfl⟩

include hq hX hC in
/-- The fiber of `FixedAlgebra hA` over `x` is the product of the components at `m`. -/
private theorem fiber_mem (x : LeftModuleOperators.{u}) :
    C.Obj (strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x)) ∧
    (∀ {g : x ⟶ moduleColor}, FinitePointed.IsInert (projection.map g) → ∀ {F H},
      IsEdgeTransport q (operatorEdge g) F H →
        C.Mor (FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ F)) ∧
    ∀ {Z : SSet.{u}} (f : Z ⟶ strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x)),
      C.Obj Z → (∀ {g : x ⟶ moduleColor}, FinitePointed.IsInert (projection.map g) → ∀ {F H},
        IsEdgeTransport q (operatorEdge g) F H →
          C.Mor (f ≫ FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ F)) → C.Mor f := by
  obtain ⟨J, _, g, hg, hg', hE⟩ := FixedAlgebra.exists_fiberDecomposition hA hq hX x
  choose F H hF using fun j ↦ exists_isEdgeTransport hq (operatorEdge (g j))
  have hE := hE hF
  let E := FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ Pi.lift F
  obtain ⟨hP, hπ, hP'⟩ := C.product (productIsProduct fun _ : J ↦ ModuleFiber q) fun _ ↦ hC
  have : InnerFibration (FixedAlgebra.base hA) :=
    (FixedAlgebra.isLocallyCocartesianFibration_base hA hq hX).1
  have : (strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x)).Quasicategory :=
    quasicategory_strictFiber _
  have hO : C.Obj (strictFiber (FixedAlgebra.base hA) (ComposableArrows.mk₀ x)) :=
    C.obj_of_categoricalEquivalence_source E hP hE
  refine ⟨hO, fun hi F' H' hF' ↦ ?_, fun f hZ hf ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := hg' _ hi
    refine mor_congr C (((hF j).areHomotopic hq hF').comp_left _) ?_
    have := C.mor_comp (C.mor_of_categoricalEquivalence E hO hP hE) (hπ j)
    rwa [Fan.proj, Fan.mk_π_app, Category.assoc, Pi.lift_comp_π] at this
  · refine (C.mor_iff_comp_of_categoricalEquivalence E hO hP hE f).2 ((hP' hZ _).2 fun j ↦ ?_)
    rw [Fan.proj, Fan.mk_π_app, Category.assoc, Category.assoc, Pi.lift_comp_π]
    exact hf (hg j) (hF j)

variable {l : actionObject.{u} ⟶ algebraColor} {r act : actionObject.{u} ⟶ moduleColor}
  (h : IsActionDiagram l r act) {FA FM L HA HM HL} (hFA : IsEdgeTransport q (operatorEdge l) FA HA)
  (hFM : IsEdgeTransport q (operatorEdge r) FM HM) (hL : IsEdgeTransport q (operatorEdge act) L HL)
  {T : strictFiber q (ComposableArrows.mk₀ algebraColor) ⊗ ModuleFiber q ⟶ ModuleFiber q}
  (hT : AreHomotopic (lift FA FM ≫ T) L)

include hq hX hC h hFA hFM hL hT in
private theorem mor_fiberObject_comp
    (hA' : ∀ {y : FiberOrderedOperators.{u}} (e : y ⟶ ⟨1⟩),
      FinitePointed.IsInert (projection.map (ofAssociative.map e)) →
        HigherToposTheory.IsCocartesianEdge q (SSet.yonedaEquiv.symm (nerve.edgeMk e).edge ≫ A))
    {c : (strictFiber q (ComposableArrows.mk₀ algebraColor)) _⦋0⦌}
    (hc : (pullback.fst q _).app (op ⦋0⦌) c =
      A.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨1⟩ : FiberOrderedOperators.{u})))
    (hcT : C.Mor (lift (SSet.const c) (𝟙 _) ≫ T)) {x : LeftModuleOperators.{u}}
    (g : x ⟶ moduleColor) : ∀ {F H}, IsEdgeTransport q (operatorEdge g) F H →
      C.Mor (FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ F) := by
  refine operation_induction (P := fun g ↦ ∀ {F H}, IsEdgeTransport q (operatorEdge g) F H →
      C.Mor (FixedAlgebra.fiberObject hA (ComposableArrows.mk₀ x) ≫ F)) h
    (fun g hg ↦ (fiber_mem hA hq hX C hC x).2.1 hg) (fun d hd hr F H hF ↦ ?_) g
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have := quasicategory_moduleFiber hq
  have : (strictFiber q (ComposableArrows.mk₀ algebraColor.{u})).Quasicategory :=
    quasicategory_strictFiber _
  obtain ⟨c', hc', hd'⟩ := FixedAlgebra.exists_action hA hq hFA hFM hL hT hA' hc d
  obtain ⟨G, HG, hG⟩ := exists_isEdgeTransport hq (operatorEdge (d ≫ r))
  refine mor_congr C (hd' hF hG).symm (C.mor_comp (hr hG) (mor_congr C ?_ hcT))
  exact (AreHomotopic.lift (hc' hd _).symm (.refl _)).comp_right T

include hq hX hC h hFA hFM hL hT in
/-- Let `𝒞` be a limit closed subcategory that contains the module fiber and the action of the
algebra `a`. Then it contains the quasicategory of left modules over `a`, and a functor to these
modules belongs to `𝒞` exactly if the functor to the underlying modules does. -/
theorem limitClosed_leftModulesOver (a : (LeftModuleAlgebras q) _⦋0⦌)
    {c : (strictFiber q (ComposableArrows.mk₀ algebraColor)) _⦋0⦌}
    (hc : (pullback.fst q _).app (op ⦋0⦌) c =
      (relativeAlgebraInclusion leftModuleOperad associativeInclusion q ≫ evalAtVertex
        (ComposableArrows.mk₀ ⟨1⟩ : (nerve FiberOrderedOperators.{u}) _⦋0⦌) X).app (op ⦋0⦌) a)
    (hcT : C.Mor (lift (SSet.const c) (𝟙 _) ≫ T)) :
    C.Obj (LeftModulesOver q a) ∧ ∀ {Z : SSet.{u}}, C.Obj Z → ∀ f : Z ⟶ LeftModulesOver q a,
      C.Mor f ↔ C.Mor (f ≫ underlyingModuleOver q a) := by
  obtain ⟨A, hA, hA', ha⟩ := FixedAlgebra.exists_algebraMap a
  have hA'' {y : FiberOrderedOperators.{u}} (e : y ⟶ ⟨1⟩) :=
    isCocartesianEdge_of_isOperadMap_associative hq hA hA' e
  have hc' : (pullback.fst q _).app (op ⦋0⦌) c =
      A.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨1⟩ : FiberOrderedOperators.{u})) :=
    hc.trans ((congrArg ((evalAtVertex _ X).app _) ha).trans
      (HigherToposTheory.evalAtVertex_functionSpaceVertexEquiv _ _))
  have hF {x : LeftModuleOperators.{u}} (g : x ⟶ moduleColor) {F H} :=
    mor_fiberObject_comp hA hq hX C hC h hFA hFM hL hT hA'' hc' hcT g (F := F) (H := H)
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  obtain ⟨m, hm, hm'⟩ :=
    FixedAlgebra.exists_categoricalEquivalence_edgeCocartesianSections hA hq hX a ha
  have hbase := FixedAlgebra.isLocallyCocartesianFibration_base hA hq hX
  have : InnerFibration (FixedAlgebra.base hA) := hbase.1
  have hS := Fibrations.limitClosed_edgeCocartesianSections C (fun n ↦
      have := Nerve.countable_nerve_obj LeftModuleOperators.{u} n
      Countable.toSmall _)
    (FixedAlgebra.categoricalFibrations_base hA hq) hbase
    (fun s ↦ by
      obtain ⟨x, rfl⟩ := exists_eq_mk₀ s
      exact (fiber_mem hA hq hX C hC x).1)
    (fun {s t} f Φ K h₀ h₁ hK hK' ↦ by
      obtain ⟨y, rfl⟩ := exists_eq_mk₀ s
      obtain ⟨x, rfl⟩ := exists_eq_mk₀ t
      obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective f
      refine (fiber_mem hA hq hX C hC x).2.2 Φ (fiber_mem hA hq hX C hC y).1
        fun {g'} hg' F H hF' ↦ ?_
      obtain ⟨G, HG, hG⟩ := exists_isEdgeTransport hq (operatorEdge g)
      obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff g g' (g ≫ g')).2 rfl
      obtain ⟨_, hGF⟩ := IsEdgeTransport.exists_comp τ hG hF'
      refine mor_congr C (FixedAlgebra.areHomotopic_transport hA hq hX hG hg' hF' (𝟙 _) Φ K
        (h₀.trans (Category.id_comp _).symm) h₁ hK hK').symm ?_
      rw [Category.id_comp]
      exact hF (g ≫ g') hGF)
    inertEdgesToModule
  obtain ⟨hSO, hSM⟩ := hS
  have := innerFibration_forgetModule hq
  have : (LeftModulesOver q a).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (forgetModule q) (SSet.const a))
  have hO : C.Obj (LeftModulesOver q a) := C.obj_of_categoricalEquivalence_source m hSO hm
  have hv := ModuleSections.comp_value_moduleVertex hA m hm'
  refine ⟨hO, fun hZ f ↦ ⟨fun hf ↦ C.mor_comp hf ?_, fun hf ↦ ?_⟩⟩
  · rw [← hv]
    refine C.mor_comp (C.mor_of_categoricalEquivalence m hO hSO hm) ?_
    have h₁ := (hSM hSO (𝟙 _)).1 (C.mor_id hSO) moduleVertex
    have h₂ : C.Mor (FixedAlgebra.fiberObject hA moduleVertex) := by
      have h := (fiber_mem hA hq hX C hC moduleColor).2.1
        ((congrArg FinitePointed.IsInert (projection.map_id _)).mpr
          fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩) (isEdgeTransport_edgeMk_id q moduleColor.{u})
      exact (congrArg C.Mor (Category.comp_id _)).mp h
    rw [Category.id_comp] at h₁
    exact (congrArg C.Mor (Category.assoc _ _ _)).mp (C.mor_comp h₁ h₂)
  · refine (C.mor_iff_comp_of_categoricalEquivalence m hO hSO hm f).2 ((hSM hZ _).2 fun s ↦ ?_)
    obtain ⟨x, rfl⟩ := exists_eq_mk₀ s
    refine (fiber_mem hA hq hX C hC x).2.2 _ hZ fun hg F H hF' ↦ ?_
    have h := (ModuleSections.areHomotopic_value hA hq hX hg hF').comp_left (f ≫ m)
    refine mor_congr C (f := (f ≫ m) ≫ ModuleSections.value hA moduleVertex) ?_ ?_
    · exact (congrArg (AreHomotopic · _)
        (by simp only [ModuleSections.value, Category.assoc])).mp h.symm
    · exact (congrArg C.Mor ((congrArg (f ≫ ·) hv.symm).trans (Category.assoc _ _ _).symm)).mp hf

end HigherAlgebra
