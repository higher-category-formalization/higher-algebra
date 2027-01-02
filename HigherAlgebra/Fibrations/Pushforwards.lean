module

public import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.TransportNaturality

/-!
# Pushforwards of maps to the fibers of a coCartesian fibration

Let `p : X ⟶ S` be a coCartesian fibration, `e : s ⟶ t` an edge of `S` and `F`, `G` maps from a
simplicial set to the fibers over `s` and `t`. Then `G` is a pushforward of `F` along `e` if it is
homotopic to the composite of `F` with the transport along `e` (`IsPushforward`). Pushforwards are
compatible with composition of edges and with maps between coCartesian fibrations that preserve
coCartesian edges.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits MonoidalCategory
open Opposite SSet
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

variable {X Y S S' A B : SSet.{u}} {p : X ⟶ S} {s t r : S _⦋0⦌}

/-- The map `G` to the fiber over `t` is homotopic to the composite of the map `F` to the fiber over
`s` with a transport along the edge `e`. -/
def IsPushforward (p : X ⟶ S) (e : Edge s t) (F : A ⟶ strictFiber p s) (G : A ⟶ strictFiber p t) :
    Prop :=
  ∃ T H, IsEdgeTransport p e T H ∧ AreHomotopic (F ≫ T) G

namespace IsPushforward

/-- The composite with a transport along `e` is a pushforward along `e`. -/
theorem of_isEdgeTransport {e : Edge s t} {T H} (h : IsEdgeTransport p e T H)
    (F : A ⟶ strictFiber p s) : IsPushforward p e F (F ≫ T) := ⟨T, H, h, .refl _⟩

variable [S.Quasicategory] {e : Edge s t} {F F' : A ⟶ strictFiber p s} {G G' : A ⟶ strictFiber p t}
  {K : A ⟶ strictFiber p r}

/-- In a coCartesian fibration, a pushforward of `F` is homotopic to the composite of `F` with every
transport along `e`. -/
theorem areHomotopic_comp (h : IsPushforward p e F G) (hp : IsCocartesianFibration p) {T H}
    (hT : IsEdgeTransport p e T H) : AreHomotopic (F ≫ T) G := by
  obtain ⟨_, _, hT', h⟩ := h
  exact ((hT.areHomotopic hp hT').comp_left F).trans h

/-- Pushforwards along an edge are unique up to homotopy. -/
theorem areHomotopic (hp : IsCocartesianFibration p) (h : IsPushforward p e F G)
    (h' : IsPushforward p e F G') : AreHomotopic G G' := by
  obtain ⟨_, _, hT, h⟩ := h
  exact h.symm.trans (h'.areHomotopic_comp hp hT)

omit [S.Quasicategory] in
/-- Pushforwards are invariant under homotopy. -/
theorem of_areHomotopic (h : IsPushforward p e F G) (hF : AreHomotopic F F')
    (hG : AreHomotopic G G') : IsPushforward p e F' G' :=
  let ⟨T, H, hT, h⟩ := h
  ⟨T, H, hT, (hF.symm.comp_right _).trans (h.trans hG)⟩

omit [S.Quasicategory] in
/-- Pushforwards are compatible with precomposition. -/
theorem comp_left (h : IsPushforward p e F G) (f : B ⟶ A) : IsPushforward p e (f ≫ F) (f ≫ G) :=
  let ⟨T, H, hT, h⟩ := h
  ⟨T, H, hT, by simpa only [Category.assoc] using h.comp_left f⟩

/-- Pushforwards along composable edges compose. -/
theorem comp (hp : IsCocartesianFibration p) {e' : Edge t r} {e'' : Edge s r}
    (τ : Edge.CompStruct e e' e'') (h : IsPushforward p e F G) (h' : IsPushforward p e' G K) :
    IsPushforward p e'' F K := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  obtain ⟨T, H, hT, h⟩ := h
  obtain ⟨T', H', hT', h'⟩ := h'
  obtain ⟨_, hT''⟩ := hT.exists_comp τ hT'
  refine (of_isEdgeTransport hT'' F).of_areHomotopic (.refl _) ?_
  rw [← Category.assoc]
  exact (h.comp_right T').trans h'

/-- Two pushforwards of `F` along `e` and along a composite of `e` and `e'` are related by `e'`. -/
theorem of_comp (hp : IsCocartesianFibration p) {e' : Edge t r} {e'' : Edge s r}
    (τ : Edge.CompStruct e e' e'') (h : IsPushforward p e F G) (h' : IsPushforward p e'' F K) :
    IsPushforward p e' G K := by
  obtain ⟨T, H, hT⟩ := exists_isEdgeTransport hp e'
  exact ⟨T, H, hT, (h.comp hp τ (of_isEdgeTransport hT G)).areHomotopic hp h'⟩

/-- A homotopy over `e` that is a coCartesian edge at each object exhibits a pushforward. -/
theorem of_homotopy (hp : IsCocartesianFibration p) {H : A ⊗ (Δ[1] : SSet.{u}) ⟶ X}
    (h₀ : ι₀ ≫ H = F ≫ pullback.fst _ _) (h₁ : ι₁ ≫ H = G ≫ pullback.fst _ _)
    (h : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (hH : ∀ c : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)) :
    IsPushforward p e F G := by
  obtain ⟨T, H', hT⟩ := exists_isEdgeTransport hp e
  exact ⟨T, H', hT, areHomotopic_of_isCocartesianEdge hp (H := F ▷ _ ≫ H')
    (by rw [ι₀_comp_assoc, hT.ι₀_comp, h₀]) (by rw [ι₁_comp_assoc, hT.ι₁_comp, Category.assoc]) h₁
    (by rw [Category.assoc, hT.comp_eq, whiskerRight_snd_assoc, h])
    (fun c ↦ by
      rw [lift_whiskerRight_assoc, SSet.const_comp]
      exact hT.isCocartesianEdge _) hH⟩

section

variable [S'.Quasicategory] {q : Y ⟶ S'} (hq : IsCocartesianFibration q) {φ : X ⟶ Y} {b : S ⟶ S'}
  (w : φ ≫ q = p ≫ b)
  (hφ : ∀ d : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p d → IsCocartesianEdge q (d ≫ φ))
  {s' t' : S' _⦋0⦌} {e' : Edge s' t'} (he : b.app (op ⦋1⦌) e.edge = e'.edge)
  {f : strictFiber p s ⟶ strictFiber q s'} {g : strictFiber p t ⟶ strictFiber q t'}
  (hf : f ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ)
  (hg : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ)

include hq w hφ he hf hg

omit [S.Quasicategory] in
/-- A map of coCartesian fibrations that preserves coCartesian edges sends a transport to a
pushforward. -/
theorem of_isEdgeTransport_comp {T H} (hT : IsEdgeTransport p e T H) :
    IsPushforward q e' f (T ≫ g) :=
  of_homotopy hq (H := H ≫ φ) (by rw [← Category.assoc, hT.ι₀_comp, hf])
    (by rw [← Category.assoc, hT.ι₁_comp, Category.assoc, Category.assoc, hg])
    (by rw [Category.assoc, w, ← Category.assoc, hT.comp_eq, Category.assoc,
      SSet.yonedaEquiv_symm_comp, he])
    fun c ↦ by
      rw [← Category.assoc]
      exact hφ _ (hT.isCocartesianEdge c)

end

end IsPushforward

end HigherAlgebra.Fibrations
