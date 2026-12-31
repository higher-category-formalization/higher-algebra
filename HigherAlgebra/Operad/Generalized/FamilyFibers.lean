module

public import HigherAlgebra.Operad.Generalized.Criterion
public import HigherAlgebra.Operad.Generalized.FamilyEdges
public import HigherAlgebra.Operad.Generalized.PullbackFibers
public import HigherAlgebra.Quasicategory.RelativelyFinal
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.Generalized.SquareExtensions
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.SourceTransport
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness

/-!
# Fibers of families of ∞-operads

Let `p : O ⟶ C ⊗ N(Fin∗)` be an inner fibration such that inert morphisms have coCartesian lifts
inside the fibers over `C`. We compare the projection of `O` to `N(Fin∗)` with its restrictions to
the fibers over the objects of `C`.

* The fiber over `c` is the base change of `p` along the inclusion of `{c} ⊗ N(Fin∗)`
  (`isPullback_familyFiber`). It has coCartesian lifts of inert morphisms
  (`HasFiberwiseInertLifts.hasInertLifts_familyFiberMap`).
* If objects are products relative to `p` along inert edges, then the same holds in the fibers
  (`HasInertProducts.familyFiberMap`).
* If coCartesian edges over inert squares extend in `O` and the objects over `⟨0⟩` are final
  relative to `p`, then objects over `⟨n⟩` and `⟨1⟩` can be glued inside each fiber
  (`HasInertSquareExtensions.hasInertGluing_familyFiberMap`).
* If the fibers are ∞-operads, then coCartesian edges over inert squares extend in `O`
  (`HasOperadFibers.hasInertSquareExtensions`).

For the last two results we move objects of `O` into a fiber along equivalences of `C`.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert)

variable {C O : SSet.{u}} {p : O ⟶ C ⊗ FinitePointed.nerve.{u}} {c : C _⦋0⦌}

variable (p c) in
/-- The inclusion of the fiber over an object of `C`. -/
private noncomputable abbrev fiberι : familyFiber p c ⟶ O :=
  pullback.fst (p ≫ fst C FinitePointed.nerve.{u}) (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)

private theorem fiberι_comp_fst : fiberι p c ≫ p ≫ fst C FinitePointed.nerve.{u} =
    SSet.const c :=
  pullback.condition.trans (SSet.comp_const _ _)

variable (p c) in
/-- The fiber of `p : O ⟶ C ⊗ N(Fin∗)` over an object `c` of `C` is the base change of `p` along
the inclusion of `{c} ⊗ N(Fin∗)`. For fibers over the second factor this is
`HigherToposTheory.isPullback_bifibrationFiberProj`. -/
theorem isPullback_familyFiber : IsPullback
    (pullback.fst (p ≫ fst C FinitePointed.nerve.{u}) (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
    (familyFiberMap p c) p (lift (SSet.const c) (𝟙 FinitePointed.nerve.{u})) := by
  refine ⟨⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ pullback.lift s.fst (stdSimplex.isTerminalObj₀.from _) ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    fun s m h h' ↦ ?_⟩⟩
  · rw [Category.assoc, Category.assoc, lift_fst, SSet.comp_const]
    exact fiberι_comp_fst
  · rw [Category.assoc, Category.assoc, lift_snd, Category.comp_id]
  · rw [← Category.assoc, s.condition, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
  · exact pullback.lift_fst _ _ _
  · rw [pullback.lift_fst_assoc, ← Category.assoc, s.condition, Category.assoc, lift_snd,
      Category.comp_id]
  · exact pullback.hom_ext (h.trans (pullback.lift_fst _ _ _).symm)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem fiberι_over (x : (familyFiber p c) _⦋0⦌) :
    (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) ((fiberι p c).app _ x) = c := by
  apply const_vertex_injective
  rw [← SSet.const_comp, ← SSet.const_comp, Category.assoc, fiberι_comp_fst, SSet.comp_const]

private theorem exists_fiber_vertex {x : O _⦋0⦌}
    (hx : (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = c) :
    ∃ z : (familyFiber p c) _⦋0⦌, (fiberι p c).app _ z = x := by
  obtain ⟨z, hz, -⟩ := Types.exists_of_isPullback ((isPullback_familyFiber p c).app (op ⦋0⦌)) x
    ((p ≫ snd C FinitePointed.nerve.{u}).app _ x) (by
      apply const_vertex_injective
      rw [← SSet.const_comp, ← SSet.const_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.const_comp, hx, Category.assoc, lift_fst, SSet.comp_const]
      · rw [Category.assoc, SSet.const_comp, Category.assoc, lift_snd, Category.comp_id])
  exact ⟨z, hz⟩

/-- The objects of the fiber over `c` that lie over `M`, as objects of `O`. -/
theorem exists_familyFiber_vertex_iff {M : FinitePointed.{u}} :
    (∃ z : (familyFiber p c) _⦋0⦌, (familyFiberMap p c).app _ z = ComposableArrows.mk₀ M) ↔
      ∃ x : O _⦋0⦌, (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = ComposableArrows.mk₀ M ∧
        (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = c := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, fiberι_over z⟩
  · rintro ⟨x, hx, hc⟩
    obtain ⟨z, rfl⟩ := exists_fiber_vertex hc
    exact ⟨z, hx⟩

private theorem exists_fiber_edge {x y : (familyFiber p c) _⦋0⦌}
    (e : Edge ((fiberι p c).app _ x) ((fiberι p c).app _ y))
    (he : SSet.yonedaEquiv.symm e.edge ≫ p ≫ fst C FinitePointed.nerve.{u} = SSet.const c) :
    ∃ l : Edge x y, l.map (fiberι p c) = e := by
  obtain ⟨l, hl, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_isPullback
    (isPullback_familyFiber p c) e
    (e.map (p ≫ snd C FinitePointed.nerve.{u})) (by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, he, Category.assoc, lift_fst, SSet.comp_const]
      · simp only [Category.assoc, lift_snd, Category.comp_id])
  exact ⟨l, hl⟩

variable (p c) in
/-- The fibers of an inner fibration to `C ⊗ N(Fin∗)` over the objects of `C` are
quasicategories. -/
theorem quasicategory_familyFiber [InnerFibration p] : (familyFiber p c).Quasicategory := by
  have : InnerFibration (familyFiberMap p c) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (isPullback_familyFiber p c) (mem_innerFibrations p))
  exact quasicategory_of_innerFibration (familyFiberMap p c)

private theorem isCocartesianLift_fiber {x y : (familyFiber p c) _⦋0⦌} {l : Edge x y}
    {M N : FinitePointed.{u}} {f : M ⟶ N}
    (h : EdgeOver (p ≫ snd C FinitePointed.nerve.{u}) (l.map (fiberι p c)) f)
    (h' : IsCocartesianEdge p (SSet.yonedaEquiv.symm (l.map (fiberι p c)).edge)) :
    IsCocartesianLift (familyFiberMap p c) l f :=
  ⟨h, HigherToposTheory.isCocartesianEdge_of_isPullback (isPullback_familyFiber p c) _ (by
    rwa [SSet.yonedaEquiv_symm_comp])⟩

variable [C.Quasicategory] [InnerFibration p]

/-- Inert morphisms have coCartesian lifts in the fibers over `C`, which are coCartesian for `p`. -/
private theorem exists_fiber_lift (h : HasFiberwiseInertLifts p) {M N : FinitePointed.{u}}
    {α : M ⟶ N} (hα : IsInert α) {x : (familyFiber p c) _⦋0⦌}
    (hx : (familyFiberMap p c).app _ x = ComposableArrows.mk₀ M) :
    ∃ (y : (familyFiber p c) _⦋0⦌) (l : Edge x y), IsCocartesianLift (familyFiberMap p c) l α ∧
      IsCocartesianLift (p ≫ snd C FinitePointed.nerve.{u}) (l.map (fiberι p c)) α ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm (l.map (fiberι p c)).edge) := by
  obtain ⟨y, e, he, he', heC⟩ := h.exists_edge hα (x := (fiberι p c).app _ x) hx
  rw [fiberι_over] at heC
  obtain ⟨y, rfl⟩ := exists_fiber_vertex (p := p) (c := c) (x := y) (by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, ← e.δ_zero_yonedaEquiv_symm,
      Category.assoc, heC, SSet.comp_const])
  obtain ⟨l, rfl⟩ := exists_fiber_edge e heC
  exact ⟨y, l, isCocartesianLift_fiber he.1 he', he, he'⟩

variable [O.Quasicategory]

omit [O.Quasicategory] in
/-- The fibers of a family over `C` have coCartesian lifts of inert morphisms. -/
theorem HasFiberwiseInertLifts.hasInertLifts_familyFiberMap (h : HasFiberwiseInertLifts p) :
    HasInertLifts (familyFiberMap p c) := fun M N f hf x hx ↦ by
  obtain ⟨y, l, hl, -⟩ := exists_fiber_lift h hf hx
  exact ⟨y, l, hl⟩

/-- The inclusion of a fiber sends coCartesian lifts of inert morphisms to coCartesian edges. -/
private theorem isCocartesianLift_map_fiberι (h : HasFiberwiseInertLifts p)
    {x y : (familyFiber p c) _⦋0⦌} {l : Edge x y} {M N : FinitePointed.{u}} {f : M ⟶ N}
    (hf : IsInert f) (hl : IsCocartesianLift (familyFiberMap p c) l f) :
    IsCocartesianLift (p ≫ snd C FinitePointed.nerve.{u}) (l.map (fiberι p c)) f := by
  have := quasicategory_familyFiber p c
  have : InnerFibration (p ≫ snd C FinitePointed.nerve.{u}) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨y', l', hl₁, hl₂, -⟩ := exists_fiber_lift h hf hl.1.source
  obtain ⟨k, hk, ⟨τ⟩, -⟩ := hl₁.exists_invStruct hl
  refine ⟨hl.1, (isCocartesianEdge_iff_of_compStruct (τ.map (fiberι p c)) hl₂.2).1 ?_⟩
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (k.map (fiberι p c))).2
    (hk.map fun I ↦ I.map _)
  exact isCocartesianEdge_of_isIso_homMk _ _

/-- If objects are products relative to `p` along inert edges, then the same holds in the fibers
over `C`. -/
theorem HasInertProducts.familyFiberMap (h : HasFiberwiseInertLifts p)
    (h' : HasInertProducts p (p ≫ snd C FinitePointed.nerve.{u})) :
    HasInertProducts (familyFiberMap p c) (familyFiberMap p c) := by
  intro N x hx z e he
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ := existsUnique_discreteCone x
    (fun i ↦ SSet.yonedaEquiv.symm (e i).edge) fun i ↦ by
      rw [(e i).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  refine ⟨a, ha, ha', isRelativeLimitDiagram_of_isPullback (isPullback_familyFiber p c)
    ((isRelativeProduct_iff ?_ fun j ↦ ?_).1 (h' N ((fiberι p c).app _ x) hx _
      (fun i ↦ (e i).map (fiberι p c))
      fun i ↦ isCocartesianLift_map_fiberι h (FinitePointed.isInert_ρ N i) (he i)))⟩
  · rw [← Category.assoc, ha, SSet.const_comp]
  · rw [← Category.assoc, ha', SSet.yonedaEquiv_symm_comp]
    rfl

/-! ### Square extensions -/

omit [C.Quasicategory] [O.Quasicategory] [InnerFibration p] in
private theorem symm_edge_comp_eq_const_iff {x y : O _⦋0⦌} (e : Edge x y) (F : O ⟶ C) :
    SSet.yonedaEquiv.symm e.edge ≫ F = SSet.const c ↔ F.app _ e.edge = C.σ 0 c := by
  rw [SSet.yonedaEquiv_symm_comp, ← HigherToposTheory.yonedaEquiv_symm_σ_zero,
    EmbeddingLike.apply_eq_iff_eq]

omit [C.Quasicategory] [O.Quasicategory] [InnerFibration p] in
private theorem map_fiberι_edge {x y : (familyFiber p c) _⦋0⦌} (l : Edge x y) :
    (p ≫ fst C FinitePointed.nerve.{u}).app _ (l.map (fiberι p c)).edge = C.σ 0 c := by
  rw [← symm_edge_comp_eq_const_iff, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
    fiberι_comp_fst, SSet.comp_const]

omit [O.Quasicategory] [InnerFibration p] in
/-- An equivalence with target `b` has an inverse whose composite is a degenerate edge at `b`. -/
private theorem exists_inverse_edge {a b : C _⦋0⦌} (α : Edge a b) [IsIso (homMk α)] (hb : b = c) :
    ∃ (v : Edge c a) (w : Edge c b), Nonempty v.InvStruct ∧ Nonempty (Edge.CompStruct v α w) ∧
      w.edge = C.σ 0 c := by
  subst hb
  obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct α).1 ‹_›
  exact ⟨I.inv, Edge.id b, ⟨⟨α, I.invHomId, I.homInvId⟩⟩, ⟨I.invHomId⟩, rfl⟩

omit [O.Quasicategory] [InnerFibration p] in
/-- Two equivalences with common source that agree after composition with degenerate edges have a
common inverse. -/
private theorem exists_common_inverse_edge {a b b' w : C _⦋0⦌} {α : Edge a b} {β : Edge a b'}
    {δ : Edge b w} {ε : Edge b' w} {γ : Edge a w} [IsIso (homMk α)]
    (τ : Nonempty (Edge.CompStruct α δ γ)) (τ' : Nonempty (Edge.CompStruct β ε γ)) (hb : b = c)
    (hb' : b' = c) (hw : w = c) (hδ : δ.edge = C.σ 0 c) (hε : ε.edge = C.σ 0 c) :
    ∃ (v : Edge c a) (v₁ : Edge c b) (v₂ : Edge c b'), Nonempty v.InvStruct ∧
      Nonempty (Edge.CompStruct v α v₁) ∧ Nonempty (Edge.CompStruct v β v₂) ∧
      v₁.edge = C.σ 0 c ∧ v₂.edge = C.σ 0 c := by
  subst hb hb' hw
  obtain rfl : δ = Edge.id _ := Edge.ext hδ
  obtain rfl : ε = Edge.id _ := Edge.ext hε
  have h : homMk α = homMk β := by
    have h₁ := homMk_comp_homMk τ.some
    have h₂ := homMk_comp_homMk τ'.some
    rw [HomotopyCategory.homMk_id, Category.comp_id] at h₁ h₂
    exact h₁.trans h₂.symm
  obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct α).1 ‹_›
  refine ⟨I.inv, Edge.id _, Edge.id _, ⟨⟨α, I.invHomId, I.homInvId⟩⟩, ⟨I.invHomId⟩, ?_, rfl, rfl⟩
  exact nonempty_compStruct_iff.2 (h ▸ homMk_comp_homMk I.invHomId)

omit [InnerFibration p] in
/-- Cocartesian edges over inert morphisms are sent to equivalences of `C`. -/
private theorem isIso_map_fst (hp : IsCategoricalFibration p) (h : HasFiberwiseInertLifts p)
    {x y : O _⦋0⦌} {e : Edge x y} {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f)
    (he : IsCocartesianLift (p ≫ snd C FinitePointed.nerve.{u}) e f) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) ∧
      IsIso (homMk (e.map (p ≫ fst C FinitePointed.nerve.{u}))) := by
  have : InnerFibration p := IsCategoricalFibration.innerFibration hp
  have h' := (isFamilyInertEdge_iff ((hasFiberwiseInertLifts_iff hp).1 h).2).2
    (isInertEdge_iff.2 ⟨M, N, f, hf, he⟩)
  refine ⟨h'.1, ?_⟩
  have := h'.2.2
  rw [SSet.yonedaEquiv_symm_comp] at this
  exact (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).1 this

omit [InnerFibration p] in
/-- **Gluing in the fibers.** Suppose that coCartesian edges over inert squares extend for the
projection to `N(Fin∗)`, and that the objects over `⟨0⟩` are final relative to `p`. Then objects of
a fiber over `⟨n⟩` and `⟨1⟩` can be glued inside this fiber. -/
theorem HasInertSquareExtensions.hasInertGluing_familyFiberMap (hp : IsCategoricalFibration p)
    (h : HasFiberwiseInertLifts p)
    (h' : HasInertSquareExtensions (p ≫ snd C FinitePointed.nerve.{u}))
    (h₀ : ∀ w : O _⦋0⦌, (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) w =
      ComposableArrows.mk₀ (FinitePointed.obj 0) → IsRelativelyFinal p w) :
    HasInertGluing (familyFiberMap p c) := by
  have : InnerFibration p := IsCategoricalFibration.innerFibration hp
  have : (familyFiber p c).Quasicategory := quasicategory_familyFiber p c
  have : InnerFibration (familyFiberMap p c) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  intro n y y' hy hy'
  obtain ⟨w, d, hd⟩ := h.hasInertLifts_familyFiberMap _ _ _ (FinitePointed.isInert_toZero _) y hy
  obtain ⟨w', e, he⟩ :=
    h.hasInertLifts_familyFiberMap _ _ _ (FinitePointed.isInert_toZero _) y' hy'
  have hw (v : (familyFiber p c) _⦋0⦌) (hv : (familyFiberMap p c).app _ v =
      ComposableArrows.mk₀ (FinitePointed.obj 0)) : IsRelativelyFinal (familyFiberMap p c) v :=
    IsRelativelyFinal.of_isPullback (isPullback_familyFiber p c) (h₀ _ hv)
  obtain ⟨k, -, hk⟩ := (hw w' he.1.target).exists_invStruct (hw w hd.1.target)
    (he.1.target.trans hd.1.target.symm)
  obtain ⟨e', ⟨τ⟩⟩ := exists_compStruct e k
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 hk
  obtain ⟨f, hf⟩ := exists_edgeOver e' hy' hd.1.target
  rw [FinitePointed.zero_isZero_obj.isTerminal.hom_ext f (FinitePointed.toZero _)] at hf
  have he' : IsCocartesianLift (familyFiberMap p c) e' (FinitePointed.toZero _) :=
    ⟨hf, (isCocartesianEdge_iff_of_compStruct τ he.2).1 (isCocartesianEdge_of_isIso_homMk _ k)⟩
  obtain ⟨x, a, b, g, ha, hb, τ₁, τ₂⟩ := h' _ _ _ _ _ _ _ _
    (FinitePointed.isInertPushoutSquare_dropLast n) _ _ _ _ _
    (isCocartesianLift_map_fiberι h (FinitePointed.isInert_toZero _) hd)
    (isCocartesianLift_map_fiberι h (FinitePointed.isInert_toZero _) he')
  obtain ⟨ha₁, ha₂⟩ := isIso_map_fst hp h (FinitePointed.isInert_dropLast n) ha
  obtain ⟨hb₁, -⟩ := isIso_map_fst hp h (FinitePointed.isInert_ρ _ _) hb
  obtain ⟨v, v₁, v₂, hv, hva, hvb, hv₁, hv₂⟩ := exists_common_inverse_edge
    (α := a.map (p ≫ fst C FinitePointed.nerve.{u})) (β := b.map (p ≫ fst C _))
    (δ := (d.map (fiberι p c)).map (p ≫ fst C _)) (ε := (e'.map (fiberι p c)).map (p ≫ fst C _))
    (τ₁.map fun σ ↦ σ.map (p ≫ fst C FinitePointed.nerve.{u}))
    (τ₂.map fun σ ↦ σ.map (p ≫ fst C FinitePointed.nerve.{u})) (fiberι_over y) (fiberι_over y')
    (fiberι_over w) (map_fiberι_edge d) (map_fiberι_edge e')
  -- move the new object into the fiber
  obtain ⟨x₁, k₁, hk₁, hx₁, -, H⟩ := exists_source_transport_prod hp v hv
  obtain ⟨a₁, ⟨σ₁⟩, ha₃, ha₄⟩ := H _ a v₁ hva
  obtain ⟨b₁, ⟨σ₂⟩, hb₃, hb₄⟩ := H _ b v₂ hvb
  obtain ⟨x₁, rfl⟩ := exists_fiber_vertex hx₁
  obtain ⟨a₂, rfl⟩ := exists_fiber_edge a₁ ((symm_edge_comp_eq_const_iff _ _).2 (ha₃.trans hv₁))
  obtain ⟨b₂, rfl⟩ := exists_fiber_edge b₁ ((symm_edge_comp_eq_const_iff _ _).2 (hb₃.trans hv₂))
  have : IsIso (homMk k₁) := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k₁).2 hk₁
  have : (C ⊗ FinitePointed.nerve.{u}).Quasicategory :=
    quasicategory_of_innerFibration (snd C FinitePointed.nerve.{u})
  have hk₂ := isCocartesianEdge_of_isIso_homMk p k₁
  exact ⟨x₁, a₂, b₂,
    isCocartesianLift_fiber (ha₄.trans ha.1) ((isCocartesianEdge_iff_of_compStruct σ₁ hk₂).1 ha₁),
    isCocartesianLift_fiber (hb₄.trans hb.1) ((isCocartesianEdge_iff_of_compStruct σ₂ hk₂).1 hb₁)⟩

omit [InnerFibration p] in
/-- **Square extensions from the fibers.** If inert morphisms have coCartesian lifts inside the
fibers over `C` and the fibers are ∞-operads, then coCartesian edges over inert squares extend for
the projection to `N(Fin∗)`. -/
theorem HasOperadFibers.hasInertSquareExtensions (hp : IsCategoricalFibration p)
    (h : HasFiberwiseInertLifts p) (h' : HasOperadFibers p) :
    HasInertSquareExtensions (p ≫ snd C FinitePointed.nerve.{u}) := by
  have : InnerFibration p := IsCategoricalFibration.innerFibration hp
  have : InnerFibration (p ≫ snd C FinitePointed.nerve.{u}) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have : (C ⊗ FinitePointed.nerve.{u}).Quasicategory :=
    quasicategory_of_innerFibration (snd C FinitePointed.nerve.{u})
  intro M N M' N' f g h₁ k H y y' w d e hd he
  obtain ⟨-, hf, hg, hh, hk, -⟩ := id H
  obtain ⟨c, hc⟩ : ∃ c, (p ≫ fst C FinitePointed.nerve.{u}).app _ w = c := ⟨_, rfl⟩
  obtain ⟨w, rfl⟩ := exists_fiber_vertex hc
  -- replace the sources by objects of the fiber over `c`
  have key {y : O _⦋0⦌} {K L : FinitePointed.{u}} {m : K ⟶ L} (hm : IsInert m)
      {d : Edge y ((fiberι p c).app _ w)}
      (hd : IsCocartesianLift (p ≫ snd C FinitePointed.nerve.{u}) d m) :
      ∃ (z : (familyFiber p c) _⦋0⦌) (l : Edge ((fiberι p c).app _ z) y) (d₁ : Edge z w),
        IsIso (homMk l) ∧ EdgeOver (p ≫ snd C FinitePointed.nerve.{u}) l (𝟙 K) ∧
          homMk l ≫ homMk d = homMk (d₁.map (fiberι p c)) ∧
            IsCocartesianLift (familyFiberMap p c) d₁ m := by
    obtain ⟨hd', hd''⟩ := isIso_map_fst hp h hm hd
    obtain ⟨v, v₁, hv, hva, hv₁⟩ := exists_inverse_edge (d.map (p ≫ fst C _)) hc
    obtain ⟨z, l, hl, hz, hl', H⟩ := exists_source_transport_prod hp v hv
    obtain ⟨d₁, ⟨σ⟩, hd₁, hd₂⟩ := H _ d v₁ hva
    obtain ⟨z, rfl⟩ := exists_fiber_vertex hz
    obtain ⟨d₁, rfl⟩ := exists_fiber_edge d₁ ((symm_edge_comp_eq_const_iff _ _).2 (hd₁.trans hv₁))
    have : IsIso (homMk l) := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct l).2 hl
    refine ⟨z, l, d₁, this, ?_, homMk_comp_homMk σ, isCocartesianLift_fiber (hd₂.trans hd.1)
      ((isCocartesianEdge_iff_of_compStruct σ (isCocartesianEdge_of_isIso_homMk p l)).1 hd')⟩
    refine hl'.trans ?_
    rw [hd.1.source]
    exact nerve.σ₀_mk₀_eq K
  obtain ⟨z, l, d₁, hl, hl', hd₁, hd₂⟩ := key hh hd
  obtain ⟨z', l', e₁, hl₁, hl₁', he₁, he₂⟩ := key hk he
  obtain ⟨hF, hF'⟩ := h' c
  obtain ⟨x, a, b, r, ha, hb, ⟨τ₁⟩, ⟨τ₂⟩⟩ :=
    hF'.hasInertSquareExtensions _ _ _ _ _ _ _ _ H z z' w d₁ e₁ hd₂ he₂
  have ha' := isCocartesianLift_map_fiberι h hf ha
  have hb' := isCocartesianLift_map_fiberι h hg hb
  obtain ⟨a₁, ⟨σ₁⟩⟩ := exists_compStruct (a.map (fiberι p c)) l
  obtain ⟨b₁, ⟨σ₂⟩⟩ := exists_compStruct (b.map (fiberι p c)) l'
  refine ⟨(fiberι p c).app _ x, a₁, b₁, r.map (fiberι p c), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have := ha'.1.comp σ₁ hl'
    rwa [Category.comp_id] at this
  · exact (isCocartesianEdge_iff_of_compStruct σ₁ ha'.2).1 (isCocartesianEdge_of_isIso_homMk _ l)
  · have := hb'.1.comp σ₂ hl₁'
    rwa [Category.comp_id] at this
  · exact (isCocartesianEdge_iff_of_compStruct σ₂ hb'.2).1 (isCocartesianEdge_of_isIso_homMk _ l')
  · rw [nonempty_compStruct_iff, ← homMk_comp_homMk σ₁, Category.assoc, hd₁]
    exact homMk_comp_homMk (τ₁.map _)
  · rw [nonempty_compStruct_iff, ← homMk_comp_homMk σ₂, Category.assoc, he₁]
    exact homMk_comp_homMk (τ₂.map _)

end HigherAlgebra.Operad
