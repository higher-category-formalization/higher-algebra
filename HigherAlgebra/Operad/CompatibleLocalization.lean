module

public import HigherAlgebra.Operad.FullSubcategory
public import HigherAlgebra.Operad.MultimorphismSpace
public import HigherAlgebra.Operad.TensorFunctor
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherAlgebra.Localization.FiberwiseLocalization
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.SheafStalks

/-!
# Compatible families of localizations

Let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a coCartesian fibration of ∞-operads. For every
object `T` of `O` let `L T` be a functor from the fiber of `p` over `T` to itself, and let `L T` be
a localization functor if `T` lies over `⟨1⟩`. The family `L` is compatible (`IsCompatibleFamily`)
if the tensor functors of `p` send families of edges inverted by `L` to edges inverted by `L`.

An object over `⟨1⟩` is local if it lies in the essential image of the functor on its fiber
(`IsLocalObject`). We show that every object of `X` is the source of a localization morphism for the
direct sums of local objects, and that its image in `O` is invertible
(`IsCompatibleFamily.exists_isLocalizationMorphism_over`).

Let `T` be a direct sum of objects `T' i` over `⟨1⟩`. The fiber over `T` is equivalent to the
product of the fibers over the `T' i`, and the direct sums of local objects correspond to the
essential image of the product of the functors `L (T' i)`. This gives localization morphisms in the
fiber. They are localization morphisms in `X` because the transports between the fibers preserve the
edges inverted by the direct sums of local objects (`IsCompatibleFamily.comp_mem_arrowsInvertedBy`).
To see this, one can assume that the target lies over `⟨1⟩`. An edge of `O` with such a target is a
coCartesian lift of an inert morphism followed by an edge over the active morphism to `⟨1⟩`, and
compatibility applies to the second edge.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Localization HigherAlgebra.Quasicategory HomotopicalAlgebra Limits
  Opposite SSet
open CartesianMonoidalCategory (fst lift)
open HigherAlgebra.FinitePointed (IsInert allToOne isInert_ρ ρ ρ_toFun)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsLocalizationEndofunctor IsLocalizationMorphism arrowsInvertedBy essentialImageProperty
  isEquivalenceEdge_iff_of_areHomotopic)
open HigherToposTheory.PresentableFibrations (strictFiber)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}
  {L : ∀ T : O _⦋0⦌, strictFiber p T ⟶ strictFiber p T}

/-! ### Compatible families -/

/-- For every operation, some tensor functor sends a family of edges inverted by the functors `L` to
an edge inverted by `L`. -/
def IsCompatibleFamily (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
    (L : ∀ T : O _⦋0⦌, strictFiber p T ⟶ strictFiber p T) : Prop :=
  ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
    (g : ∀ i, Edge T (T' i)) (f : Edge T U), IsDirectSum r T' T g → EdgeOver r f (allToOne N) →
      ∃ G, IsTensorFunctor p g f G ∧ ∀ k : ∀ i, (Δ[1] : SSet.{u}) ⟶ strictFiber p (T' i),
        (∀ i, IsEquivalenceEdge (k i ≫ L (T' i))) → IsEquivalenceEdge ((Pi.lift k ≫ G) ≫ L U)

/-- The objects of the fibers over the objects over `⟨1⟩` that lie in the essential images of the
functors `L`. -/
def IsLocalObject (r : O ⟶ FinitePointed.nerve.{u}) {p : X ⟶ O}
    (L : ∀ T : O _⦋0⦌, strictFiber p T ⟶ strictFiber p T) (x : X _⦋0⦌) : Prop :=
  ∃ (T : O _⦋0⦌) (c : (strictFiber p T) _⦋0⦌),
    r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) ∧
      (pullback.fst p (SSet.const T)).app (op ⦋0⦌) c = x ∧
        essentialImageProperty (L T) (HomotopyCategory.mk c)

variable [X.Quasicategory] [O.Quasicategory]

/-- For a compatible family every tensor functor sends families of edges inverted by the functors
`L` to edges inverted by `L`. -/
theorem IsCompatibleFamily.isEquivalenceEdge_comp (h : IsCompatibleFamily r p L)
    (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r))
    {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌}
    {g : ∀ i, Edge T (T' i)} {f : Edge T U} (hT : IsDirectSum r T' T g)
    (hf : EdgeOver r f (allToOne N)) {G : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U}
    (hG : IsTensorFunctor p g f G) (k : ∀ i, (Δ[1] : SSet.{u}) ⟶ strictFiber p (T' i))
    (hk : ∀ i, IsEquivalenceEdge (k i ≫ L (T' i))) :
    IsEquivalenceEdge ((Pi.lift k ≫ G) ≫ L U) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨G', hG', h'⟩ := h N T' T U g f hT hf
  have e := hr.areHomotopic_of_isTensorFunctor hp hq hT (fun i ↦ Edge.CompStruct.idComp (g i))
    (Edge.CompStruct.idComp f) hG hG'
  rw [Category.assoc, isEquivalenceEdge_iff_of_areHomotopic ((e.comp_right (L U)).comp_left _),
    ← Category.assoc]
  exact h' k hk

/-! ### Transport along edges over the identity -/

private theorem allToOne_one : allToOne (FinitePointed.obj.{u} 1) = 𝟙 _ := by
  refine Pointed.Hom.ext (funext ?_)
  rintro (_ | ⟨i⟩)
  · rfl
  · exact congrArg some (congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _))

private theorem ρ_one (i : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity)) :
    ρ (FinitePointed.obj.{u} 1) i = 𝟙 _ := by
  have hi : ∀ j : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity), j = ⟨0⟩ := fun ⟨j⟩ ↦
    congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _)
  refine Pointed.Hom.ext (funext ?_)
  rintro (_ | j)
  · simp [ρ_toFun]
    rfl
  · obtain rfl := hi i
    obtain rfl := hi j
    simp [ρ_toFun]
    rfl

/-- The degenerate edge at `y`, as a map from the simplex, is constant. -/
private theorem yonedaEquiv_symm_id {Y : SSet.{u}} (y : Y _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id y).edge = (SSet.const y : (Δ[1] : SSet.{u}) ⟶ Y) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ Y.map k.op y) (Subsingleton.elim _ _)

private theorem isCocartesianEdge_const {Y S : SSet.{u}} [Y.Quasicategory] [S.Quasicategory]
    (q : Y ⟶ S) [InnerFibration q] (y : Y _⦋0⦌) : IsCocartesianEdge q (SSet.const y) := by
  have : IsIso (homMk (Edge.id y)) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  rw [← yonedaEquiv_symm_id]
  exact isCocartesianEdge_of_isIso_homMk q (Edge.id y)

/-- The identity of a fiber is a transport along the degenerate edge. -/
private theorem isEdgeTransport_id [InnerFibration p] (T : O _⦋0⦌) :
    IsEdgeTransport p (Edge.id T) (𝟙 (strictFiber p T)) (fst _ _ ≫ pullback.fst _ _) where
  ι₀_comp := by rw [← Category.assoc, ι₀_fst, Category.id_comp]
  ι₁_comp := by rw [← Category.assoc, ι₁_fst]
  comp_eq := by
    rw [Category.assoc, pullback.condition, yonedaEquiv_symm_id, SSet.comp_const, SSet.comp_const,
      SSet.comp_const]
  isCocartesianEdge c := by
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
    exact isCocartesianEdge_const p _

/-- An object over `⟨1⟩` is the direct sum of the family that consists only of it. -/
private theorem isDirectSum_one {T : O _⦋0⦌}
    (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    IsDirectSum r (N := FinitePointed.obj 1) (fun _ ↦ T) T fun _ ↦ Edge.id T := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  refine ⟨hT, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [ρ_one]
    exact EdgeOver.id hT
  · rw [yonedaEquiv_symm_id]
    exact isCocartesianEdge_const r T

/-- Transport along an edge over the identity of `⟨1⟩` preserves the edges inverted by a compatible
family. -/
private theorem IsCompatibleFamily.comp_transport_of_id (h : IsCompatibleFamily r p L)
    (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r))
    {T U : O _⦋0⦌} {f : Edge T U} (hf : EdgeOver r f (𝟙 (FinitePointed.obj 1)))
    {G : strictFiber p T ⟶ strictFiber p U} (hG : ∃ H, IsEdgeTransport p f G H)
    {k : (Δ[1] : SSet.{u}) ⟶ strictFiber p T} (hk : IsEquivalenceEdge (k ≫ L T)) :
    IsEquivalenceEdge ((k ≫ G) ≫ L U) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have h' := h.isEquivalenceEdge_comp hr hp hq (isDirectSum_one hf.source) (f := f)
    (by rwa [allToOne_one]) (G := Pi.π (fun _ ↦ strictFiber p T) ⟨0⟩ ≫ G)
    ⟨fun _ ↦ 𝟙 _, G, fun _ ↦ ⟨_, isEdgeTransport_id T⟩, hG, by
      rw [← Category.assoc, Pi.lift_comp_π, Category.id_comp]
      exact AreHomotopic.refl _⟩ (fun _ ↦ k) fun _ ↦ hk
  rwa [← Category.assoc, Pi.lift_comp_π] at h'

/-- A transport along an invertible edge is an equivalence. -/
private theorem categoricalEquivalences_of_isEdgeTransport (hp : IsCocartesianFibration p)
    {T U : O _⦋0⦌} {f : Edge T U} (I : f.InvStruct) {G : strictFiber p T ⟶ strictFiber p U}
    (hG : ∃ H, IsEdgeTransport p f G H) : categoricalEquivalences G := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨H, hG⟩ := hG
  obtain ⟨G', H', hG'⟩ := exists_isEdgeTransport hp I.inv
  obtain ⟨_, h₁⟩ := hG.exists_comp I.homInvId hG'
  obtain ⟨_, h₂⟩ := hG'.exists_comp I.invHomId hG
  exact (SSet.categoricalEquivalences_iff_exists_inverse G).2 ⟨G',
    (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (h₁.areHomotopic hp (isEdgeTransport_id T)),
    (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (h₂.areHomotopic hp (isEdgeTransport_id U))⟩

omit [X.Quasicategory] in
/-- Two coCartesian lifts of an edge with the same source have equivalent targets in the fiber. -/
private theorem nonempty_iso_of_isCocartesianEdge [InnerFibration p] {T U : O _⦋0⦌} {f : Edge T U}
    {x : X _⦋0⦌} {a b : (strictFiber p U) _⦋0⦌}
    {d : Edge x ((pullback.fst p (SSet.const U)).app (op ⦋0⦌) a)}
    {e : Edge x ((pullback.fst p (SSet.const U)).app (op ⦋0⦌) b)}
    (hd : p.app (op ⦋1⦌) d.edge = f.edge)
    (hdc : IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge))
    (he : p.app (op ⦋1⦌) e.edge = f.edge)
    (hec : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) :
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) := by
  have := quasicategory_strictFiber (p := p) U
  obtain ⟨k, -, ⟨τ⟩, hk⟩ := exists_invStruct_of_isCocartesianEdge d e hdc hec (hd.trans he.symm)
  obtain ⟨l, hl⟩ := exists_strictFiber_edge k (hk.trans (congrArg _ (strictFiber_over a)))
    ((isCocartesianEdge_iff_of_compStruct τ hdc).2 hec)
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct l).2 hl
  exact ⟨asIso (homMk l)⟩

/-! ### Local objects -/

omit [X.Quasicategory] [O.Quasicategory] in
/-- An object of the fiber over an object over `⟨1⟩` is local if and only if it lies in the
essential image of the localization of this fiber. -/
theorem isLocalObject_iff {T : O _⦋0⦌}
    (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (c : (strictFiber p T) _⦋0⦌) :
    IsLocalObject r L ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) c) ↔
      essentialImageProperty (L T) (HomotopyCategory.mk c) := by
  refine ⟨?_, fun h ↦ ⟨T, c, hT, rfl, h⟩⟩
  rintro ⟨T', c', -, h, h'⟩
  obtain rfl : T' = T := by rw [← strictFiber_over c', h, strictFiber_over]
  have : c' = c := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact this ▸ h'

/-- The local objects of a compatible family of localizations are closed under equivalences over the
identity. -/
theorem IsCompatibleFamily.isRepleteClass (h : IsCompatibleFamily r p L)
    (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r))
    (hL : ∀ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsLocalizationEndofunctor (L T)) : IsRepleteClass (p ≫ r) (IsLocalObject r L) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  refine ⟨?_, ?_⟩
  · rintro x ⟨T, c, hT, rfl, -⟩
    exact (congrArg _ (strictFiber_over c)).trans hT
  · rintro x y k hk ⟨I⟩ ⟨T, c, hT, hx, hc⟩
    have hU := hk.target
    -- a transport `G` along the inverse of the image of `k`
    let k' : Edge (p.app (op ⦋0⦌) y) T :=
      (I.inv.map p).ofEq rfl ((congrArg _ hx.symm).trans (strictFiber_over c))
    have I' : k'.InvStruct := ((Edge.InvStruct.invStructInv I).map p).ofEq rfl
    obtain ⟨G, H, hG⟩ := exists_isEdgeTransport hp k'
    let y' := HigherToposTheory.strictFiberVertex p y rfl
    have hy : (pullback.fst p (SSet.const (p.app (op ⦋0⦌) y))).app (op ⦋0⦌) y' = y :=
      HigherToposTheory.strictFiberVertex_fst p y rfl
    have hk' : EdgeOver r k' (𝟙 (FinitePointed.obj 1)) := hk.inv I
    refine ⟨_, y', hU, hy, essentialImageProperty_of_map
      (categoricalEquivalences_of_isEdgeTransport hp I' ⟨H, hG⟩) (hL _ hU) (hL T hT)
      (fun m hm ↦ h.comp_transport_of_id hr hp hq hk' ⟨H, hG⟩ hm) ?_⟩
    obtain ⟨e, -, he, hec⟩ := hG.exists_edge y'
    have hinv : IsIso (homMk (I.inv.ofEq hy.symm hx.symm)) :=
      (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
        ⟨(Edge.InvStruct.invStructInv I).ofEq rfl⟩
    obtain ⟨i⟩ := nonempty_iso_of_isCocartesianEdge (f := k') (d := I.inv.ofEq hy.symm hx.symm)
      (e := e) rfl (isCocartesianEdge_of_isIso_homMk p _) he hec
    exact (essentialImageProperty (L T)).prop_of_iso i hc

section

variable {N : FinitePointed.{u}} {T : O _⦋0⦌} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌}
  {g : ∀ i, Edge T (T' i)} {F : ∀ i, strictFiber p T ⟶ strictFiber p (T' i)}

omit [O.Quasicategory] in
/-- Let `T` be a direct sum of objects `T' i`. An object over `T` is a direct sum of local objects
if and only if its image in the product of the fibers over the `T' i` lies in the essential image of
the product of the localizations. -/
private theorem inverseImage_directSums (hD : IsRepleteClass (p ≫ r) (IsLocalObject r L))
    (hp : IsCocartesianFibration p) (hT : IsDirectSum r T' T g)
    (hF : ∀ i, ∃ H, IsEdgeTransport p (g i) (F i) H) :
    (directSums (p ≫ r) (IsLocalObject r L)).inverseImage
        (mapHomotopyCategory (pullback.fst p (SSet.const T))) =
      (essentialImageProperty (Limits.Pi.map fun i ↦ L (T' i))).inverseImage
        (mapHomotopyCategory (Pi.lift F)) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  ext z
  induction z using SSet.HomotopyCategory.rec with
  | mk z =>
    choose H hH using hF
    choose e he he' hec using fun i ↦ (hH i).exists_edge z
    have hz : IsDirectSum (p ≫ r) _ _ e := by
      refine ⟨(congrArg _ (strictFiber_over z)).trans hT.1, fun i ↦ ⟨?_, ?_⟩⟩
      · exact (congrArg _ (he' i)).trans (hT.2 i).1
      · refine Operads.isCocartesianEdge_comp p r _ (hec i) ?_
        rw [SSet.yonedaEquiv_symm_comp, he']
        exact (hT.2 i).2
    refine (hD.directSums_iff hz).trans ((essentialImageProperty_piMap_iff _).trans
      (forall_congr' fun i ↦ ?_)).symm
    rw [isLocalObject_iff (hT.2 i).1.target]
    have : (Pi.π (fun i ↦ strictFiber p (T' i)) i).app (op ⦋0⦌) ((Pi.lift F).app (op ⦋0⦌) z) =
        (F i).app (op ⦋0⦌) z :=
      ConcreteCategory.congr_hom (congr_app (Limits.Pi.lift_comp_π F i) (op ⦋0⦌)) z
    rw [← this]
    rfl

/-- The property that the inclusion of the fiber over `T` pulls back from the direct sums of local
objects. -/
private abbrev fiberProperty (r : O ⟶ FinitePointed.nerve.{u}) {p : X ⟶ O}
    (L : ∀ T : O _⦋0⦌, strictFiber p T ⟶ strictFiber p T) (T : O _⦋0⦌) :
    ObjectProperty (strictFiber p T).HomotopyCategory :=
  (directSums (p ≫ r) (IsLocalObject r L)).inverseImage
    (mapHomotopyCategory (pullback.fst p (SSet.const T)))

variable (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r))
  (hL : ∀ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
    IsLocalizationEndofunctor (L T)) (h : IsCompatibleFamily r p L)

include hr hp hq hL h in
/-- Let `T` be a direct sum of objects `T' i`. An edge of the fiber over `T` is inverted by the
direct sums of local objects if and only if its images in the fibers over the `T' i` are inverted by
the localizations. -/
private theorem mem_arrowsInvertedBy_fiberProperty_iff (hT : IsDirectSum r T' T g)
    (hF : ∀ i, ∃ H, IsEdgeTransport p (g i) (F i) H) (k : (Δ[1] : SSet.{u}) ⟶ strictFiber p T) :
    k ∈ arrowsInvertedBy (fiberProperty r L T) ↔
      ∀ i, IsEquivalenceEdge ((k ≫ F i) ≫ L (T' i)) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have : (∏ᶜ fun i ↦ strictFiber p (T' i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  rw [fiberProperty, inverseImage_directSums (h.isRepleteClass hr hp hq hL) hp hT hF,
    mem_arrowsInvertedBy_inverseImage_iff (hr.categoricalEquivalences_lift hp hq hT hF)
      (isLocalizationEndofunctor_piMap fun i ↦ hL _ (hT.2 i).1.target),
    isEquivalenceEdge_comp_piMap_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Category.assoc k, Limits.Pi.lift_comp_π]

include hr hp hq hL h in
/-- Every object of a fiber is the source of a localization morphism in the fiber for the direct
sums of local objects. -/
theorem IsCompatibleFamily.exists_isLocalizationMorphism (T : O _⦋0⦌) (a : (strictFiber p T) _⦋0⦌) :
    ∃ (b : (strictFiber p T) _⦋0⦌) (e : Edge a b), IsLocalizationMorphism
      ((directSums (p ≫ r) (IsLocalObject r L)).inverseImage
        (mapHomotopyCategory (pullback.fst p (SSet.const T)))) (SSet.yonedaEquiv.symm e.edge) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (r.app (op ⦋0⦌) T)
  obtain ⟨T', g, -, hT⟩ := hr.1.exists_isDirectSum hN
  choose F hF using fun i ↦ exists_isEdgeTransport hp (g i)
  have : (∏ᶜ fun i ↦ strictFiber p (T' i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  rw [inverseImage_directSums (h.isRepleteClass hr hp hq hL) hp hT hF]
  exact exists_isLocalizationMorphism_inverseImage (hr.categoricalEquivalences_lift hp hq hT hF)
    (isLocalizationEndofunctor_piMap fun i ↦ hL _ (hT.2 i).1.target) a

include hr hp hq hL h in
/-- A transport along a coCartesian lift of a morphism `ρ N i` sends edges inverted by the direct
sums of local objects to edges inverted by the localization. -/
private theorem comp_transport_ρ {N : FinitePointed.{u}} {T U : O _⦋0⦌} {f : Edge T U}
    {i : ULift.{u} (Fin N.arity)} (hf : IsCocartesianLift r f (ρ N i))
    {G : strictFiber p T ⟶ strictFiber p U} (hG : ∃ H, IsEdgeTransport p f G H)
    {k : (Δ[1] : SSet.{u}) ⟶ strictFiber p T} (hk : k ∈ arrowsInvertedBy (fiberProperty r L T)) :
    IsEquivalenceEdge ((k ≫ G) ≫ L U) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨T', g, -, hT⟩ := hr.1.exists_isDirectSum hf.1.source
  choose F hF using fun i ↦ exists_isEdgeTransport hp (g i)
  obtain ⟨m, -, ⟨τ⟩, hm⟩ := (hT.2 i).exists_invStruct hf
  obtain ⟨M, HM, hM⟩ := exists_isEdgeTransport hp m
  obtain ⟨_, hFM⟩ := (hF i).choose_spec.exists_comp τ hM
  obtain ⟨_, hG⟩ := hG
  rw [Category.assoc, isEquivalenceEdge_iff_of_areHomotopic
    (((hG.areHomotopic hp hFM).comp_right (L U)).comp_left k), ← Category.assoc, ← Category.assoc]
  exact h.comp_transport_of_id hr hp hq hm ⟨_, hM⟩
    ((mem_arrowsInvertedBy_fiberProperty_iff hr hp hq hL h hT hF k).1 hk i)

omit [X.Quasicategory] in
/-- An edge with target over `⟨1⟩` is a coCartesian lift of an inert morphism, followed by an edge
over the active morphism to `⟨1⟩`. -/
private theorem exists_factorization (hr : HasInertLifts r) {T U : O _⦋0⦌} (f : Edge T U)
    (hU : r.app (op ⦋0⦌) U = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    ∃ (S : O _⦋0⦌) (e : Edge T S) (k : Edge S U) (M N : FinitePointed.{u}) (a : M ⟶ N),
      Nonempty (Edge.CompStruct e k f) ∧ IsInert a ∧ IsCocartesianLift r e a ∧
        EdgeOver r k (allToOne N) := by
  obtain ⟨σ, h₁, h₂, M, K, b, hb, hb'⟩ := hr.isFactorizationSystem.exists_factorization
    (SSet.yonedaEquiv.symm f.edge)
  obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  rw [stdSimplex.δ_comp_yonedaEquiv_symm] at h₁ h₂ hb
  have h₁ : O.δ 1 σ = f.edge := SSet.yonedaEquiv.symm.injective h₁
  let e : Edge T (O.δ 0 (O.δ 2 σ)) := Edge.mk (O.δ 2 σ)
    ((O.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) σ).trans
      ((congrArg _ h₁).trans f.src_eq)) rfl
  let k : Edge (O.δ 0 (O.δ 2 σ)) U := Edge.mk (O.δ 0 σ)
    (O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) σ).symm
    ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) σ).symm.trans
      ((congrArg _ h₁).trans f.tgt_eq))
  have hk : EdgeOver r k b := (symm_edge_comp_eq_nerveEdge_iff k b).1 hb
  obtain ⟨M', N, a, ha, he⟩ := isInertEdge_iff (e := e).1 h₂
  obtain rfl : M = N := nerveEquiv.symm.injective (hk.source.symm.trans he.1.target)
  obtain rfl : K = FinitePointed.obj 1 := nerveEquiv.symm.injective (hk.target.symm.trans hU)
  obtain rfl := (FinitePointed.preimage_none_eq_iff b).1 hb'
  exact ⟨_, e, k, M', M, a, ⟨Edge.CompStruct.mk σ rfl rfl h₁⟩, ha, he, hk⟩

include hr hp hq hL h in
/-- A transport to a fiber over an object over `⟨1⟩` sends edges inverted by the direct sums of
local objects to edges inverted by the localization. -/
private theorem comp_transport_one {T U : O _⦋0⦌} (f : Edge T U)
    (hU : r.app (op ⦋0⦌) U = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {G : strictFiber p T ⟶ strictFiber p U} (hG : ∃ H, IsEdgeTransport p f G H)
    {k : (Δ[1] : SSet.{u}) ⟶ strictFiber p T} (hk : k ∈ arrowsInvertedBy (fiberProperty r L T)) :
    IsEquivalenceEdge ((k ≫ G) ≫ L U) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨S, c, d, M, N, a, ⟨τ⟩, ha, hc, hd⟩ := exists_factorization hr.1 f hU
  obtain ⟨T', g, -, hS⟩ := hr.1.exists_isDirectSum hc.1.target
  obtain ⟨A, _, hA⟩ := exists_isEdgeTransport hp c
  obtain ⟨K, hK⟩ := hr.exists_isTensorFunctor hp hq hS d
  obtain ⟨F, B, hF, ⟨_, hB⟩, hFB⟩ := id hK
  obtain ⟨_, hAB⟩ := hA.exists_comp τ hB
  obtain ⟨_, hG⟩ := hG
  have e := ((hFB.comp_left A).trans (hAB.areHomotopic hp hG)).comp_right (L U)
  rw [Category.assoc, ← isEquivalenceEdge_iff_of_areHomotopic (e.comp_left k)]
  have h' := h.isEquivalenceEdge_comp hr hp hq hS hd hK (fun i ↦ (k ≫ A) ≫ F i) fun i ↦ by
    obtain ⟨j, hj⟩ := exists_comp_ρ_eq ha i
    obtain ⟨e, ⟨σ⟩⟩ := exists_compStruct c (g i)
    obtain ⟨_, hAF⟩ := hA.exists_comp σ (hF i).choose_spec
    rw [Category.assoc k]
    exact comp_transport_ρ hr hp hq hL h (f := e) (i := j)
      ⟨hj ▸ hc.1.comp σ (hS.2 i).1, (isCocartesianEdge_iff_of_compStruct σ hc.2).1 (hS.2 i).2⟩
      ⟨_, hAF⟩ hk
  have w : Pi.lift (fun i ↦ (k ≫ A) ≫ F i) = k ≫ A ≫ Pi.lift F := by
    refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
    simp only [Category.assoc, Limits.Pi.lift_comp_π]
  rw [w] at h'
  simpa only [Category.assoc] using h'

include hr hp hq hL h in
/-- The transports between the fibers preserve the edges inverted by the direct sums of local
objects. -/
theorem IsCompatibleFamily.comp_mem_arrowsInvertedBy {T U : O _⦋0⦌} {f : Edge T U}
    {G : strictFiber p T ⟶ strictFiber p U} (hG : ∃ H, IsEdgeTransport p f G H)
    {k : (Δ[1] : SSet.{u}) ⟶ strictFiber p T}
    (hk : k ∈ arrowsInvertedBy ((directSums (p ≫ r) (IsLocalObject r L)).inverseImage
      (mapHomotopyCategory (pullback.fst p (SSet.const T))))) :
    k ≫ G ∈ arrowsInvertedBy ((directSums (p ≫ r) (IsLocalObject r L)).inverseImage
      (mapHomotopyCategory (pullback.fst p (SSet.const U)))) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (r.app (op ⦋0⦌) U)
  obtain ⟨T', g, hT', hU⟩ := hr.1.exists_isDirectSum hN
  choose F hF using fun i ↦ exists_isEdgeTransport hp (g i)
  refine (mem_arrowsInvertedBy_fiberProperty_iff hr hp hq hL h hU hF _).2 fun i ↦ ?_
  obtain ⟨e, ⟨σ⟩⟩ := exists_compStruct f (g i)
  obtain ⟨_, hG⟩ := hG
  obtain ⟨_, hGF⟩ := hG.exists_comp σ (hF i).choose_spec
  rw [Category.assoc k]
  exact comp_transport_one hr hp hq hL h e (hT' i) ⟨_, hGF⟩ hk

/-! ### Localization morphisms of the total space -/

include hr hp hq hL h in
/-- The localization morphisms of a fiber for the direct sums of local objects are localization
morphisms in the total space. -/
theorem IsCompatibleFamily.isLocalizationMorphism_comp_fst {T : O _⦋0⦌}
    {k : (Δ[1] : SSet.{u}) ⟶ strictFiber p T}
    (hk : IsLocalizationMorphism ((directSums (p ≫ r) (IsLocalObject r L)).inverseImage
      (mapHomotopyCategory (pullback.fst p (SSet.const T)))) k) :
    IsLocalizationMorphism (directSums (p ≫ r) (IsLocalObject r L))
      (k ≫ pullback.fst p (SSet.const T)) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  refine isLocalizationMorphism_of_isEdgeTransport hp hk.1 fun V g ↦ ?_
  obtain ⟨G, H, hG⟩ := exists_isEdgeTransport hp g
  exact ⟨G, H, hG, h.comp_mem_arrowsInvertedBy hr hp hq hL ⟨H, hG⟩
    ((HigherToposTheory.isLocalizationMorphism_iff_mem_arrowsInvertedBy _ k).1 hk).2⟩

include hr hp hq hL h in
/-- Over an object over `⟨1⟩`, the localization morphisms of the fiber are localization morphisms in
the total space. -/
theorem IsCompatibleFamily.isLocalizationMorphism_comp_fst_of_one {T : O _⦋0⦌}
    (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {k : (Δ[1] : SSet.{u}) ⟶ strictFiber p T}
    (hk : IsLocalizationMorphism (essentialImageProperty (L T)) k) :
    IsLocalizationMorphism (directSums (p ≫ r) (IsLocalObject r L))
      (k ≫ pullback.fst p (SSet.const T)) := by
  refine h.isLocalizationMorphism_comp_fst hr hp hq hL ?_
  convert hk using 1
  ext c
  induction c using SSet.HomotopyCategory.rec with
  | mk c =>
    exact ((h.isRepleteClass hr hp hq hL).directSums_iff_of_one
      ((congrArg _ (strictFiber_over c)).trans hT)).trans (isLocalObject_iff hT c)

include hr hp hq hL h in
/-- Every object of the total space is the source of a localization morphism for the direct sums of
local objects whose image in the base is invertible. -/
theorem IsCompatibleFamily.exists_isLocalizationMorphism_over (x : X _⦋0⦌) :
    ∃ (y : X _⦋0⦌) (e : Edge x y), IsLocalizationMorphism (directSums (p ≫ r) (IsLocalObject r L))
      (SSet.yonedaEquiv.symm e.edge) ∧ IsIso (homMk (e.map p)) := by
  have hx := HigherToposTheory.strictFiberVertex_fst p x rfl
  obtain ⟨b, e, he⟩ := h.exists_isLocalizationMorphism hr hp hq hL _
    (HigherToposTheory.strictFiberVertex p x rfl)
  have he' := h.isLocalizationMorphism_comp_fst hr hp hq hL he
  rw [SSet.yonedaEquiv_symm_comp] at he'
  refine ⟨_, (e.map (pullback.fst p (SSet.const _))).ofEq hx rfl, he', ?_⟩
  refine (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
    ⟨(Edge.InvStruct.invStructId (p.app (op ⦋0⦌) x)).ofEq ?_⟩
  exact (strictFiber_edge_over e).symm

end

end HigherAlgebra.Operad
