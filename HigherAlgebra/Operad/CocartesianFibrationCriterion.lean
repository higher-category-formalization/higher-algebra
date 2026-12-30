module

public import HigherAlgebra.Operad.DirectSum
public import HigherAlgebra.Quasicategory.EdgeTransport
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.Data.List.TFAE
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Operads.InertImage
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.TransportObjects
import HigherAlgebra.Quasicategory.TransportRelativeLimits
import HigherToposTheory.Chapter5.AccessibleProducts

/-!
# CoCartesian fibrations over an ∞-operad

Let `r : O ⟶ N(Fin∗)` be an ∞-operad and let `p : X ⟶ O` be a coCartesian fibration. We show that
the composite of `p` and `r` is an ∞-operad if and only if, for every direct sum `T` of a family of
objects `T' i` of `O`, the fiber of `p` over `T` is equivalent to the product of the fibers over the
`T' i` by transport along the edges `T ⟶ T' i` (`isInfinityOperad_comp_tfae`). It does not matter
whether this is asked for all choices of the direct sums and transports or for one choice for each
`T`.

The edges `T ⟶ T' i` form a limit cone relative to `r`. Hence coCartesian lifts of these edges to
`X` form a limit cone relative to the composite if and only if they do relative to `p`. The first
condition is the decomposition of mapping spaces in an ∞-operad, and the second one says that
transport is an equivalence on mapping spaces. The existence of direct sums in `X` corresponds to
essential surjectivity.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory Opposite
  SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (
  categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
  HasSimplicialHomotopyInverse rightMappingSpaceMap)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

variable {O X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}

/-! ### Lifts of inert morphisms -/

/-- A `p`-coCartesian edge over an `r`-coCartesian lift of `f` is a coCartesian lift of `f` for the
composite. -/
private theorem isCocartesianLift_comp {M N : FinitePointed.{u}}
    {f : M ⟶ N} {s t : O _⦋0⦌} {g : Edge s t} (hg : IsCocartesianLift r g f) {x y : X _⦋0⦌}
    {e : Edge x y} (he : p.app (op ⦋1⦌) e.edge = g.edge)
    (hc : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) : IsCocartesianLift (p ≫ r) e f :=
  ⟨(congrArg (r.app (op ⦋1⦌)) he).trans hg.1, Operads.isCocartesianEdge_comp p r _ hc (by
    rw [SSet.yonedaEquiv_symm_comp, he]
    exact hg.2)⟩

variable [O.Quasicategory] [X.Quasicategory]

/-- Let `p` be a coCartesian fibration and suppose that inert morphisms have `r`-coCartesian lifts.
A coCartesian lift of an inert morphism for the composite is `p`-coCartesian, and its image under
`p` is an `r`-coCartesian lift. -/
theorem HasInertLifts.isCocartesianLift_map (hr : HasInertLifts r) (hp : IsCocartesianFibration p)
    {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f) {x y : X _⦋0⦌} {e : Edge x y}
    (he : IsCocartesianLift (p ≫ r) e f) :
    IsCocartesianLift r (e.map p) f ∧ IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have : InnerFibration (p ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨t, g, hg, hgc⟩ := hr M N f hf (p.app (op ⦋0⦌) x) he.1.source
  have hs : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm g.edge =
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e.edge ≫ p := by
    rw [SSet.yonedaEquiv_symm_comp, g.δ_one_yonedaEquiv_symm]
    exact (e.map p).δ_one_yonedaEquiv_symm.symm
  have hb : SSet.yonedaEquiv.symm g.edge ≫ r = SSet.yonedaEquiv.symm e.edge ≫ p ≫ r := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg _ (hg.trans he.1.symm)
  refine ⟨⟨he.1, ?_⟩, Operads.isCocartesianEdge_of_comp_of_exists_lift p r hp _ he.2
    ⟨_, hs, hb, hgc⟩⟩
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  exact Operads.isCocartesianEdge_map_of_exists_lift p r hp _ he.2 _ hs hb hgc

omit [O.Quasicategory] [X.Quasicategory] in
/-- Let `p` be a coCartesian fibration and suppose that inert morphisms have `r`-coCartesian lifts.
Then inert morphisms have coCartesian lifts for the composite. -/
theorem HasInertLifts.comp (hr : HasInertLifts r) (hp : IsCocartesianFibration p) :
    HasInertLifts (p ≫ r) := by
  intro M N f hf x hx
  obtain ⟨t, g, hg⟩ := hr M N f hf (p.app (op ⦋0⦌) x) hx
  obtain ⟨y, e, he, hc⟩ := exists_cocartesian_edge hp g rfl
  exact ⟨y, e, isCocartesianLift_comp hg he hc⟩

/-! ### Mapping spaces -/

variable {N : FinitePointed.{u}} {T : O _⦋0⦌} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌}
  {g : ∀ i, Edge T (T' i)} {F : strictFiber p T ⟶ ∏ᶜ fun i ↦ strictFiber p (T' i)}
  {H : ULift.{u} (Fin N.arity) → (strictFiber p T ⊗ Δ[1] ⟶ X)}

/-- Let `T` be a direct sum of the objects `T' i` and let the components of `F` be transports along
the edges `g i : T ⟶ T' i`. For an object `y` of the fiber over `T`, mapping spaces of `X` with
target `y` decompose along the edges of the transports at `y` if and only if `F` is a homotopy
equivalence on mapping spaces with target `y`. -/
private theorem forall_isMappingSpaceProduct_iff (hr : HasSegalMappingSpaces r)
    (hp : IsCocartesianFibration p) (hT : IsDirectSum r T' T g)
    (hH : ∀ i, IsEdgeTransport p (g i) (F ≫ Pi.π _ i) (H i)) (y : (strictFiber p T) _⦋0⦌)
    {z : ULift.{u} (Fin N.arity) → X _⦋0⦌}
    {e : ∀ i, Edge ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) y) (z i)}
    (he : ∀ i, SSet.yonedaEquiv.symm (e i).edge = lift (SSet.const y) (𝟙 _) ≫ H i)
    (he' : ∀ i, p.app (op ⦋1⦌) (e i).edge = (g i).edge) :
    (∀ (a : X _⦋0⦌) (M : FinitePointed.{u}) (f : M ⟶ N),
      (p ≫ r).app (op ⦋0⦌) a = ComposableArrows.mk₀ M →
        IsMappingSpaceProduct (p ≫ r) (ρ N) f a _ z e) ↔
      ∀ x, HasSimplicialHomotopyInverse (rightMappingSpaceMap F x y) := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  obtain ⟨c, ⟨hc, hl⟩, -⟩ := existsUnique_discreteCone
    ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) y) (fun i ↦ SSet.yonedaEquiv.symm (e i).edge)
      fun i ↦ (e i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hy : p.app (op ⦋0⦌) ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) y) = T :=
    strictFiber_over y
  have hO : HigherToposTheory.PointwiseKanExtension.IsRelativeLimitDiagram r (c ≫ p) :=
    (isRelativeLimitDiagram_iff_isMappingSpaceProduct (x := T) (e := g)
      (by rw [← Category.assoc, hc, SSet.const_comp, hy])
      (fun i ↦ by rw [← Category.assoc, hl, SSet.yonedaEquiv_symm_comp, he'])
      (fun i ↦ (hT.2 i).1) hT.1).2 fun a M f ha ↦ hr M N f a T ha hT.1 T' g hT.2
  rw [← isRelativeLimitDiagram_iff_isMappingSpaceProduct (p := p ≫ r) hc hl
    (fun i ↦ (congrArg (r.app (op ⦋1⦌)) (he' i)).trans (hT.2 i).1)
    ((congrArg (r.app (op ⦋0⦌)) hy).trans hT.1), ← isRelativeLimitDiagram_iff_comp p r hO]
  exact isRelativeLimitDiagram_iff_of_isEdgeTransport hp hH y hc fun i ↦ (hl i).trans (he i)

/-! ### Objects -/

/-- Suppose that every family of objects of `X` over `⟨1⟩` has a direct sum. Then a family of
objects over the summands of a direct sum `T` consists of the targets of `p`-coCartesian lifts of
the edges `g i`, with a common source over `T`. -/
private theorem exists_edge_of_isDirectSum (hr₁ : HasInertLifts r) (hr₂ : HasSegalMappingSpaces r)
    (hp : IsCocartesianFibration p) (h : HasSegalObjects (p ≫ r)) (hT : IsDirectSum r T' T g)
    (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (hz : ∀ i, p.app (op ⦋0⦌) (z i) = T' i) :
    ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)), p.app (op ⦋0⦌) y = T ∧
      ∀ i, p.app (op ⦋1⦌) (e i).edge = (g i).edge ∧
        IsCocartesianEdge p (SSet.yonedaEquiv.symm (e i).edge) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  obtain rfl : (fun i ↦ p.app (op ⦋0⦌) (z i)) = T' := funext hz
  obtain ⟨y₀, d, hy₀, hd⟩ := h N z fun i ↦ (hT.2 i).1.target
  have hd' (i) := hr₁.isCocartesianLift_map hp (FinitePointed.isInert_ρ N i) (hd i)
  have hy₀' : IsDirectSum r _ (p.app (op ⦋0⦌) y₀) fun i ↦ (d i).map p :=
    ⟨hy₀, fun i ↦ (hd' i).1⟩
  obtain ⟨u, -, -, τ, -⟩ := hy₀'.exists_invStruct hr₂ hT
  obtain ⟨y, v, hv, hvc⟩ := exists_cocartesian_edge hp u rfl
  choose e he σ using fun i ↦ exists_edge_of_compStruct hvc (d i) (τ i).some hv rfl
  refine ⟨y, e, ?_, fun i ↦ ⟨he i, (isCocartesianEdge_iff_of_compStruct (σ i).some hvc).2
    (hd' i).2⟩⟩
  exact (v.map p).tgt_eq.symm.trans ((congrArg (O.δ 0) hv).trans u.tgt_eq)

omit [O.Quasicategory] in
/-- A coCartesian lift followed by an invertible edge over the identity is a coCartesian lift. -/
private theorem exists_isCocartesianLift_of_invStruct {q : X ⟶ FinitePointed.nerve.{u}}
    {x y z : X _⦋0⦌} {e : Edge x y} {M N : FinitePointed.{u}} {f : M ⟶ N}
    (he : IsCocartesianLift q e f) {k : Edge y z} (I : k.InvStruct) (hk : EdgeOver q k (𝟙 N)) :
    ∃ e' : Edge x z, IsCocartesianLift q e' f := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨e', ⟨τ⟩⟩ := exists_compStruct e k
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 ⟨I⟩
  exact ⟨e', Category.comp_id f ▸ he.1.comp τ hk, (isCocartesianEdge_iff_of_compStruct τ he.2).1
    (isCocartesianEdge_of_isIso_homMk q k)⟩

/-- Suppose that every object `T` of `O` over `N` is a direct sum of objects `T' i` such that the
fiber over `T` maps to the product of the fibers over the `T' i` by an essentially surjective map
whose components are transports. Then every family of objects of `X` over `⟨1⟩` has a direct sum. -/
private theorem hasSegalObjects_comp (hr₃ : HasSegalObjects r) (hp : IsCocartesianFibration p)
    (h : ∀ (N : FinitePointed.{u}) (T : O _⦋0⦌), r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N →
      ∃ (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (g : ∀ i, Edge T (T' i))
        (F : strictFiber p T ⟶ ∏ᶜ fun i ↦ strictFiber p (T' i))
        (H : ULift.{u} (Fin N.arity) → (strictFiber p T ⊗ Δ[1] ⟶ X)), IsDirectSum r T' T g ∧
          (∀ i, IsEdgeTransport p (g i) (F ≫ Pi.π _ i) (H i)) ∧
            (mapHomotopyCategory F).EssSurj) : HasSegalObjects (p ≫ r) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  intro N z hz
  obtain ⟨T, g, hT, hg⟩ := hr₃ N (fun i ↦ p.app (op ⦋0⦌) (z i)) hz
  obtain ⟨T', g', F, H, hT', hH, hF⟩ := h N T hT
  -- move the objects `z i` to the fibers over the objects `T' i`
  choose k hk hkN _ using fun i ↦ IsDirectSum.exists_invStruct_component ⟨hT, hg⟩ hT' i
  choose z' l hl hlc using fun i ↦ exists_cocartesian_edge hp (k i) (x := z i) rfl
  have hl' (i) : Nonempty (l i).InvStruct := nonempty_invStruct_of_isCocartesianEdge (p := p) (l i)
    (hlc i) ⟨(hk i).some.ofEq (hl i).symm⟩
  obtain ⟨y, hy⟩ := exists_invStruct_of_essSurj (F := F) z' fun i ↦
    ((l i).map p).tgt_eq.symm.trans ((congrArg (O.δ 0) (hl i)).trans (k i).tgt_eq)
  have key (i) : ∃ e : Edge ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) y) (z i),
      IsCocartesianLift (p ≫ r) e (ρ N i) := by
    obtain ⟨m, hm, hmT⟩ := hy i
    obtain ⟨d, -, hd, hdc⟩ := (hH i).exists_edge y
    obtain ⟨d', hd'⟩ := exists_isCocartesianLift_of_invStruct
      (isCocartesianLift_comp (hT'.2 i) hd hdc) hm.some
      ((congrArg (r.app (op ⦋1⦌)) hmT).trans (EdgeOver.id (hT'.2 i).1.target))
    have hk' : EdgeOver (p ≫ r) (l i) (𝟙 _) := (congrArg (r.app (op ⦋1⦌)) (hl i)).trans (hkN i)
    exact exists_isCocartesianLift_of_invStruct hd' (hl' i).some.invStructInv (hk'.inv _)
  choose e he using key
  exact ⟨_, e, (congrArg (r.app (op ⦋0⦌)) (strictFiber_over y)).trans hT, he⟩

/-! ### The criterion -/

/-- Let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a coCartesian fibration whose composite
with `r` is an ∞-operad. Let `T` be a direct sum of objects `T' i` of `O`. Then every map from the
fiber over `T` to the product of the fibers over the `T' i` whose components are transports along
the edges `T ⟶ T' i` is an equivalence. -/
theorem IsInfinityOperad.categoricalEquivalences_lift (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (h : IsInfinityOperad (p ≫ r)) (hT : IsDirectSum r T' T g)
    {F : ∀ i, strictFiber p T ⟶ strictFiber p (T' i)}
    (hF : ∀ i, ∃ H, IsEdgeTransport p (g i) (F i) H) : categoricalEquivalences (Pi.lift F) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have : (∏ᶜ fun i ↦ strictFiber p (T' i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  choose H hH using hF
  have hH' (i) : IsEdgeTransport p (g i) (Pi.lift F ≫ Pi.π _ i) (H i) := by
    rw [Limits.Pi.lift_comp_π]
    exact hH i
  refine (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).2
    ⟨essSurj_mapHomotopyCategory_of_isEdgeTransport hH' fun z hz ↦
      exists_edge_of_isDirectSum hr.1 hr.2.1 hp h.2.2 hT z hz, fun x y ↦ ?_⟩
  choose e he he' hec using fun i ↦ (hH' i).exists_edge y
  exact (forall_isMappingSpaceProduct_iff hr.2.1 hp hT hH' y he he').1 (fun a M f ha ↦
    h.2.1 M N f a _ ha ((congrArg (r.app (op ⦋0⦌)) (strictFiber_over y)).trans hT.1) _ e fun i ↦
      isCocartesianLift_comp (hT.2 i) (he' i) (hec i)) x

/-- Let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a coCartesian fibration. Suppose that every
object `T` of `O` is the direct sum of a family `T' i` for which some map from the fiber over `T` to
the product of the fibers over the `T' i`, with transports as components, is an equivalence. Then
the composite of `p` and `r` is an ∞-operad. -/
theorem IsInfinityOperad.comp_of_categoricalEquivalences (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p)
    (h : ∀ (N : FinitePointed.{u}) (T : O _⦋0⦌), r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N →
      ∃ (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (g : ∀ i, Edge T (T' i))
        (F : ∀ i, strictFiber p T ⟶ strictFiber p (T' i)), IsDirectSum r T' T g ∧
          (∀ i, ∃ H, IsEdgeTransport p (g i) (F i) H) ∧ categoricalEquivalences (Pi.lift F)) :
    IsInfinityOperad (p ≫ r) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have h' : ∀ (N : FinitePointed.{u}) (T : O _⦋0⦌), r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N →
      ∃ (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (g : ∀ i, Edge T (T' i))
        (F : strictFiber p T ⟶ ∏ᶜ fun i ↦ strictFiber p (T' i))
        (H : ULift.{u} (Fin N.arity) → (strictFiber p T ⊗ Δ[1] ⟶ X)), IsDirectSum r T' T g ∧
          (∀ i, IsEdgeTransport p (g i) (F ≫ Pi.π _ i) (H i)) ∧
            (mapHomotopyCategory F).EssSurj ∧
              ∀ x y, HasSimplicialHomotopyInverse (rightMappingSpaceMap F x y) := by
    intro N T hT
    obtain ⟨T', g, F, hg, hF, hc⟩ := h N T hT
    have : (∏ᶜ fun i ↦ strictFiber p (T' i)).Quasicategory :=
      HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
    choose H hH using hF
    refine ⟨T', g, Pi.lift F, H, hg, fun i ↦ ?_,
      (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hc⟩
    rw [Limits.Pi.lift_comp_π]
    exact hH i
  refine isInfinityOperad_iff.2 ⟨hr.1.comp hp, fun M N f x y hx hy ↦ ?_,
    hasSegalObjects_comp hr.2.2 hp fun N T hT ↦ ?_⟩
  · obtain ⟨T', g, F, H, hT, hH, -, hF⟩ := h' N (p.app (op ⦋0⦌) y) hy
    obtain ⟨y', hy'⟩ : ∃ y' : (strictFiber p (p.app (op ⦋0⦌) y)) _⦋0⦌,
        (pullback.fst p (SSet.const (p.app (op ⦋0⦌) y))).app (op ⦋0⦌) y' = y :=
      ⟨_, HigherToposTheory.strictFiberVertex_fst p y rfl⟩
    choose e he he' hec using fun i ↦ (hH i).exists_edge y'
    have key := (forall_isMappingSpaceProduct_iff hr.2.1 hp hT hH y' he he').2
      (fun x ↦ hF x y') x M f hx
    have hl (i) := isCocartesianLift_comp (hT.2 i) (he' i) (hec i)
    generalize (pullback.fst p (SSet.const (p.app (op ⦋0⦌) y))).app (op ⦋0⦌) y' = y₁ at *
    subst hy'
    exact ⟨_, e, hl, key⟩
  · obtain ⟨T', g, F, H, hT, hH, hF, -⟩ := h' N T hT
    exact ⟨T', g, F, H, hT, hH, hF⟩

/-- Let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a coCartesian fibration. The following are
equivalent.
* The composite of `p` and `r` is an ∞-operad.
* If an object `T` of `O` is the direct sum of a family `T' i`, then every map from the fiber over
  `T` to the product of the fibers over the `T' i` whose components are transports along the edges
  `T ⟶ T' i` is an equivalence.
* Every object `T` of `O` is the direct sum of a family `T' i` for which some map of this kind is an
  equivalence. -/
theorem isInfinityOperad_comp_tfae (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) :
    [IsInfinityOperad (p ≫ r),
      ∀ (N : FinitePointed.{u}) (T : O _⦋0⦌) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌)
        (g : ∀ i, Edge T (T' i)), IsDirectSum r T' T g →
        ∀ F : ∀ i, strictFiber p T ⟶ strictFiber p (T' i),
          (∀ i, ∃ H, IsEdgeTransport p (g i) (F i) H) → categoricalEquivalences (Pi.lift F),
      ∀ (N : FinitePointed.{u}) (T : O _⦋0⦌), r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N →
        ∃ (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (g : ∀ i, Edge T (T' i))
          (F : ∀ i, strictFiber p T ⟶ strictFiber p (T' i)), IsDirectSum r T' T g ∧
            (∀ i, ∃ H, IsEdgeTransport p (g i) (F i) H) ∧
              categoricalEquivalences (Pi.lift F)].TFAE := by
  tfae_have 1 → 2 := fun h _ _ _ _ hT _ hF ↦ hr.categoricalEquivalences_lift hp h hT hF
  tfae_have 2 → 3 := fun h N T hT ↦ by
    obtain ⟨T', g, -, hg⟩ := hr.1.exists_isDirectSum hT
    choose F hF using fun i ↦ exists_isEdgeTransport hp (g i)
    exact ⟨T', g, F, hg, hF, h N T T' g hg F hF⟩
  tfae_have 3 → 1 := hr.comp_of_categoricalEquivalences hp
  tfae_finish

end HigherAlgebra.Operad
