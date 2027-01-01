module

public import HigherAlgebra.Operad.InertEdge
public import HigherAlgebra.Quasicategory.LocallyConstantLimits
public import HigherAlgebra.Quasicategory.NerveFiberMap
public import HigherToposTheory.Chapter2.InfinityColimits
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Fibrations.RelativeInitialVertices
import HigherAlgebra.Quasicategory.CartesianCofinality
import HigherToposTheory.Chapter2.FullSubcategoryBoundarySections
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne

/-!
# Relative limits over a single elementary projection

In [HA 2.3.3.23(2), pp. 267–268](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=267),
fix an object of arity M and an input i. In its undercategory first keep the
inert arrows, then fix their image to be the projection ρᵢ. A coCartesian
lift gives an initial vertex in this category O(i).

Pull back the target functor along f to remember an object of the source.
This is the pullback model for the i-th part of the unary diagram. The
target functor factors through the unary fiber, so the pullback is weakly
contractible under the weak homotopy hypothesis on the unary comparison.
Local constancy gives a relative limit on this part. Assembling these
limits over all inputs is a separate step.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.UnaryInertComponent

/-- A relatively initial vertex remains initial in its fiber after
restricting to any full subcategory containing it. -/
private theorem initial {X S : SSet.{u}} (p : X ⟶ S) {v : X _⦋0⦌}
    (h : IsRelativeInitialVertex p v) {s : S _⦋0⦌}
    (hv : p.app (op ⦋0⦌) v = s) (P : ObjectProperty X.HomotopyCategory)
    (hP : P (HomotopyCategory.mk v)) :
    ∃ u, IsInitial (pullback ((fullSubcategory X P).ι ≫ p) (SSet.const s : Δ[0] ⟶ S)) u := by
  let j := (fullSubcategory X P).ι
  let z : (fullSubcategory X P : SSet.{u}) _⦋0⦌ := ⟨v, (mem_fullSubcategory_obj_zero P v).mpr hP⟩
  let t : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let f := pullback.fst (j ≫ p) t
  let b : Δ[0] ⟶ pullback (j ≫ p) t := pullback.lift (SSet.const z) (𝟙 _) (by
    rw [Category.id_comp, SSet.const_comp]
    exact congrArg SSet.const hv)
  have hb : (f ≫ j).app (op ⦋0⦌) (SSet.yonedaEquiv b) = v := by
    rw [← SSet.yonedaEquiv_comp, ← Category.assoc, show b ≫ f = _ from pullback.lift_fst _ _ _,
      SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  refine ⟨SSet.yonedaEquiv b, isInitial_iff_boundary.mpr ?_⟩
  intro n a ha
  have w : (a ≫ f ≫ j) ≫ p = (boundary (n+1)).ι ≫ SSet.const s := by
    simp only [f, Category.assoc, pullback.condition, t, SSet.comp_const]
  obtain ⟨⟨l, hl, hl'⟩⟩ := (isRelativeInitialVertex_iff_boundary _ _).mp h n ⟨w⟩
    ((congrArg ((f ≫ j).app (op ⦋0⦌)) ha).trans hb)
  rw [← Category.assoc] at hl
  obtain ⟨m, hm, hm', -⟩ := exists_fullSubcategoryBoundaryLift_of_ambient p P (a ≫ f) l hl hl'
  have hmt : m ≫ j ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ t :=
    hm'.trans (SSet.comp_const _ _).symm
  refine ⟨pullback.lift m _ hmt, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  rw [Category.assoc, pullback.lift_fst]
  exact hm

private theorem contractible {X : SSet.{u}} {v : X _⦋0⦌} (h : IsInitial X v) :
    IsWeaklyContractible X :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
        h.leftAnodyneExtensions_point))).mp (isWeaklyContractible_stdSimplex _)

variable {E O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : E ⟶ O)
  (x : (Δ[0] : SSet.{u}) ⟶ O)

noncomputable section

/-- Objects of the undercategory represented by inert arrows. -/
def inert : ObjectProperty (simplicialUndercategory x).HomotopyCategory := fun z ↦
  IsInertEdge p ((simplicialJoinStdIso 0 0).inv ≫
    (simplicialUndercategoryVertexEquiv x (HomotopyCategory.objEquiv z)).val)

/-- The induced map to the undercategory of the arity. -/
abbrev arityMap := (fullSubcategory _ (inert p x)).ι ≫ simplicialUndercategoryPostcomp x p

/-- Target in the operad of an inert arrow out of x. -/
abbrev inertTarget := (fullSubcategory _ (inert p x)).ι ≫ simplicialUndercategoryProjection x

variable (d : (simplicialUndercategory (x ≫ p)) _⦋0⦌)

/-- The category O(i) when d represents the i-th projection. -/
abbrev Family := pullback (arityMap p x) (SSet.const d : Δ[0] ⟶ _)

/-- Evaluation at the target of the inert arrow. -/
abbrev target : Family p x d ⟶ O := pullback.fst _ _ ≫ inertTarget p x

/-- Pairs of an arrow in the specified part and an object over its target. -/
abbrev LiftFamily := pullback f (target p x d)

/-- Regard an edge with specified source as a vertex of the undercategory. -/
abbrev vertex (e : (Δ[1] : SSet.{u}) ⟶ O) (hx : stdSimplex.δ 1 ≫ e = x) :
    (simplicialUndercategory x) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv x).symm ⟨(simplicialJoinStdIso 0 0).hom ≫ e,
    by rw [← Category.assoc,
      show simplicialJoinInl Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom = stdSimplex.δ 1 from
        (simplicialJoinStdIso_inl 0 0).trans
          ((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm.trans
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl), hx]⟩

/-- An inert lift gives an initial vertex over its arity arrow. -/
theorem exists_initial (e : (Δ[1] : SSet.{u}) ⟶ O) (hx : stdSimplex.δ 1 ≫ e = x)
    (he : IsInertEdge p e)
    (hd : (simplicialUndercategoryPostcomp x p).app (op ⦋0⦌) (vertex x e hx) = d) :
    ∃ u, IsInitial (Family p x d) u := by
  have h : IsRelativeInitialVertex (simplicialUndercategoryPostcomp x p) (vertex x e hx) := by
    unfold vertex
    exact Fibrations.isRelativeInitialVertex_of_isCocartesianEdge he.2 _ (Category.id_comp _)
  refine initial _ h hd (inert p x) ?_
  change IsInertEdge p ((simplicialJoinStdIso 0 0).inv ≫
    (simplicialUndercategoryVertexEquiv x (vertex x e hx)).val)
  rw [vertex, Equiv.apply_symm_apply]
  simp only [Iso.inv_hom_id_assoc]
  exact he

/-- Every target is unary, including on higher simplices. -/
theorem target_over
    (hd : (simplicialUndercategoryProjection (x ≫ p)).app (op ⦋0⦌) d =
      nerveVertex (FinitePointed.obj 1)) :
    target p x d ≫ p = SSet.const (nerveVertex (FinitePointed.obj 1)) := by
  have w : arityMap p x ≫ simplicialUndercategoryProjection (x ≫ p) = inertTarget p x ≫ p := by
    unfold arityMap inertTarget
    rw [Category.assoc, Category.assoc, ← simplicialUndercategoryChange_projection x (𝟙 _) p
      (Category.id_comp _)]
  rw [target, Category.assoc, ← w, ← Category.assoc, pullback.condition,
    Category.assoc, SSet.const_comp, hd, SSet.comp_const]

private theorem vertex_map (e : (Δ[1] : SSet.{u}) ⟶ O) (hx : stdSimplex.δ 1 ≫ e = x)
    {a : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    (ha : stdSimplex.δ 1 ≫ a = x ≫ p) (h : e ≫ p = a) :
    (simplicialUndercategoryPostcomp x p).app (op ⦋0⦌) (vertex x e hx) = vertex (x ≫ p) a ha := by
  apply (simplicialUndercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialUndercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    show simplicialUndercategoryPostcomp x p =
      simplicialUndercategoryChange x (𝟙 _) p (Category.id_comp _) from rfl,
    simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, ← simplicialUndercategoryVertexEquiv_apply_val]
  simp only [vertex, Equiv.apply_symm_apply, Category.assoc, h]

private theorem vertex_target {a : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    (ha : stdSimplex.δ 1 ≫ a = x ≫ p)
    (ht : stdSimplex.δ 0 ≫ a = SSet.const (nerveVertex (FinitePointed.obj 1))) :
    (simplicialUndercategoryProjection (x ≫ p)).app (op ⦋0⦌) (vertex (x ≫ p) a ha) =
      nerveVertex (FinitePointed.obj 1) := by
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (vertex (x ≫ p) a ha),
    ← SSet.yonedaEquiv_comp, simplicialUndercategoryProjection_homEquiv,
    ← simplicialUndercategoryVertexEquiv_apply_val, vertex, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ (simplicialJoinStdIso 0 0).hom ≫ a) = _
  rw [← Category.assoc, show simplicialJoinInr Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
    stdSimplex.δ 0 from
      (simplicialJoinStdIso_inr 0 0).trans
        ((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm.trans
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr),
    ht, SSet.yonedaEquiv_const]

variable (c : O _⦋0⦌) (M : FinitePointed.{u}) (hc : p.app (op ⦋0⦌) c = ComposableArrows.mk₀ M)
  (i : ULift.{u} (Fin M.arity))

/-- The vertex of the arity undercategory represented by the projection to i. -/
abbrev projectionVertex :=
  vertex ((SSet.const c : (Δ[0] : SSet.{u}) ⟶ O) ≫ p) (nerveEdge (FinitePointed.ρ M i))
    ((δ_one_nerveEdge (FinitePointed.ρ M i)).trans
      ((congrArg SSet.const hc.symm).trans (SSet.const_comp c p).symm))

/-- The component of the unary diagram used for the input i. -/
abbrev Component := LiftFamily p f (SSet.const c) (projectionVertex p c M hc i)

/-- Forget the arrow but retain the chosen object over its target. -/
abbrev forget : Component p f c M hc i ⟶ E := pullback.fst _ _

/-- The component projects into the strict unary fiber. -/
theorem forget_comp :
    forget p f c M hc i ≫ f ≫ p = SSet.const (nerveVertex (FinitePointed.obj 1)) := by
  have w := target_over p (SSet.const c) (projectionVertex p c M hc i)
    (vertex_target p _ _ (δ_zero_nerveEdge (FinitePointed.ρ M i)))
  rw [forget, ← Category.assoc, pullback.condition, Category.assoc, w, SSet.comp_const]

/-- The original component has an initial vertex, and the component
with the source object remembered is weakly contractible. -/
theorem initial_and_weaklyContractible (hp : HasInertLifts p) (hf : categoricalFibrations f)
    (hk : (nerveFiber p (FinitePointed.obj 1)).KanComplex)
    (hw : simplicialGeometricWeakEquivalences
      (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1))) :
    (∃ b, IsInitial (Family p (SSet.const c) (projectionVertex p c M hc i)) b) ∧
      IsWeaklyContractible (Component p f c M hc i) := by
  let z := (SSet.const c : (Δ[0] : SSet.{u}) ⟶ O)
  let d := projectionVertex p c M hc i
  let u := nerveEdge (FinitePointed.ρ M i)
  obtain ⟨_, e, he⟩ := hp _ _ _ (FinitePointed.isInert_ρ M i) c hc
  let a := SSet.yonedaEquiv.symm e.edge
  have hx : stdSimplex.δ 1 ≫ a = z :=
    e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have ha : a ≫ p = u := (symm_edge_comp_eq_nerveEdge_iff e _).mpr he.1
  have h₀ := exists_initial p z d a hx ⟨⟨M, _, _, ha, FinitePointed.isInert_ρ M i⟩, he.2⟩
    (vertex_map p z a hx _ ha)
  refine ⟨h₀, ?_⟩
  obtain ⟨b, hb⟩ := h₀
  have ht := target_over p z d (vertex_target p z _ (δ_zero_nerveEdge (FinitePointed.ρ M i)))
  let t : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve := SSet.const (nerveVertex (FinitePointed.obj 1))
  let k : Family p z d ⟶ pullback p t := pullback.lift (target p z d)
    (stdSimplex.isTerminalObj₀.from _) (ht.trans (SSet.comp_const _ _).symm)
  have : (pullback p t).KanComplex := hk
  have co := (cofinalities_of_isPullback_over_kanBase
    (IsPullback.of_hasPullback f (target p z d))
    (isPullback_baseChangeMap (q := p) rfl t) k (pullback.lift_fst _ _ _) hf hw).1
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_isCofinal co)).mpr (contractible hb)

/-- The individual relative limit in HA 2.3.3.23(2). Only the
commuting triangle and local constancy of the algebra are needed here. -/
theorem exists_relativeLimit (hp : HasInertLifts p) (hf : categoricalFibrations f)
    (hk : (nerveFiber p (FinitePointed.obj 1)).KanComplex)
    (hw : simplicialGeometricWeakEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)))
    {Y : SSet.{u}} [Y.Quasicategory] (q : Y ⟶ FinitePointed.nerve.{u})
    (A : E ⟶ Y) (ha : A ≫ q = f ≫ p)
    (hl : ∀ e : (Δ[1] : SSet.{u}) ⟶ E,
      e ≫ f ≫ p = nerveEdge (𝟙 (FinitePointed.obj 1)) → IsEquivalenceEdge (e ≫ A)) :
    let K := Component p f c M hc i
    ∃ L : simplicialLeftCone K ⟶ Y,
      simplicialLeftConeDiagram.app K ≫ L = forget p f c M hc i ≫ A ∧
      L ≫ q = SSet.const (nerveVertex (FinitePointed.obj 1)) ∧
      IsRelativeLimitDiagram q L ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone K, IsEquivalenceEdge (e ≫ L) := by
  have h := (initial_and_weaklyContractible p f c M hc i hp hf hk hw).2
  have w := forget_comp p f c M hc i
  refine exists_isRelativeLimitDiagram_of_locallyConstant q _ h _
    (by rw [Category.assoc, ha, w]) ?_
  intro e
  rw [← Category.assoc]
  apply hl
  rw [Category.assoc, w, SSet.comp_const]
  exact (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq (FinitePointed.obj 1)).symm).symm

end

end HigherAlgebra.Operad.UnaryInertComponent
