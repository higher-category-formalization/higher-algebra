module

public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
-- The cancellation lemma `inertTriangle` for inert edges.
import all HigherAlgebra.Operad.InertFactorizations
-- The two triangles of a square of simplicial sets and their edges.
import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.InertPullbackLimits
import HigherAlgebra.Operad.BifunctorEdges
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Objects of a relative function object that preserve inert edges

The objects of a pushforward whose fiber functor preserves inert edges are closed under equivalence.
An equivalence of objects is a map from the walking isomorphism. It gives a family of edges over
the walking isomorphism, and the two ends of such a family are inert at the same time.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Operad HigherAlgebra.Module.OperadicModuleTildeAlgebras
open HigherToposTheory (IsEquivalenceEdge)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

/-- In a square of edges whose top, left and right edges are inert, the bottom edge is inert. -/
private theorem isInertEdge_bottom {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (ht : IsInertEdge p (lift (𝟙 Δ[1]) (SSet.const v0) ≫ S))
    (hl : IsInertEdge p (lift (SSet.const v0) (𝟙 Δ[1]) ≫ S))
    (hr : IsInertEdge p (lift (SSet.const v1) (𝟙 Δ[1]) ≫ S)) :
    IsInertEdge p (lift (𝟙 Δ[1]) (SSet.const v1) ≫ S) := by
  have hd : IsInertEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) ≫ S) := by
    rw [← δ1_squareUpperTriangle, Category.assoc]
    refine isInertEdge_of_simplex _ ?_ ?_
    · rw [← Category.assoc, δ2_squareUpperTriangle, squareTopEdge, Category.comp_id]
      exact ht
    · rw [← Category.assoc, δ0_squareUpperTriangle, squareRightEdge, Category.comp_id]
      exact hr
  rw [← δ0_lowerSquareTriangle, Category.assoc]
  refine inertTriangle p _ ?_ ?_
  · rw [← Category.assoc, δ2_lowerSquareTriangle]
    exact hl
  · rw [← Category.assoc, δ1_lowerSquareTriangle]
    exact hd

/-- The ends of a family of edges over an invertible edge are inert at the same time. -/
private theorem isInertEdge_transport {X J : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {a b : J _⦋0⦌} (κ : Edge a b) (I : κ.InvStruct)
    (H : (Δ[1] : SSet.{u}) ⊗ J ⟶ X) (h : IsInertEdge p (lift (𝟙 Δ[1]) (SSet.const a) ≫ H)) :
    IsInertEdge p (lift (𝟙 Δ[1]) (SSet.const b) ≫ H) := by
  let k : (Δ[1] : SSet.{u}) ⟶ J := SSet.yonedaEquiv.symm κ.edge
  have hk0 : SSet.const v0 ≫ k = (SSet.const a : (Δ[1] : SSet.{u}) ⟶ J) := by
    rw [SSet.const_comp]
    congr 1
    have h := SSet.yonedaEquiv_const (k.app (op ⦋0⦌) v0)
    rw [← SSet.const_comp, v0, ← stdSimplex.δ_one_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply, κ.src_eq] at h
    exact h.symm
  have hk1 : SSet.const v1 ≫ k = (SSet.const b : (Δ[1] : SSet.{u}) ⟶ J) := by
    rw [SSet.const_comp]
    congr 1
    have h := SSet.yonedaEquiv_const (k.app (op ⦋0⦌) v1)
    rw [← SSet.const_comp, v1, ← stdSimplex.δ_zero_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply, κ.tgt_eq] at h
    exact h.symm
  have side (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
      IsInertEdge p (lift (SSet.const t) (𝟙 Δ[1]) ≫ ((Δ[1] : SSet.{u}) ◁ k) ≫ H) := by
    have e : lift (SSet.const t) (𝟙 Δ[1]) ≫ ((Δ[1] : SSet.{u}) ◁ k) ≫ H =
        SSet.yonedaEquiv.symm (κ.map (lift (SSet.const t) (𝟙 J) ≫ H)).edge := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← Category.assoc, ← Category.assoc]
      congr 1
    rw [e]
    refine isInertEdge_of_isEquivalenceEdge ((isEquivalenceEdge_edge_iff _).2 ?_)
    exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.map _⟩
  have hb := isInertEdge_bottom (p := p) (((Δ[1] : SSet.{u}) ◁ k) ≫ H) ?_ (side v0) (side v1)
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, hk1] at hb
    exact hb
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, hk0]
    exact h

variable {O C K P : SSet.{u}} [O.Quasicategory] [C.Quasicategory] [P.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} {a₀ a₁ : K ⟶ O} {π : P ⟶ O}
  {ev : pullback π a₀ ⟶ C}

/-- If `a₀` is a categorical fibration, then the objects of the pushforward whose fiber functor
preserves inert edges are closed under equivalence. -/
theorem isClosedUnderIsomorphisms_fiberPreservesInert (ha : categoricalFibrations a₀) :
    ObjectProperty.IsClosedUnderIsomorphisms fun v : P.HomotopyCategory ↦
      FiberPreservesInert r q K a₀ a₁ P π ev (HomotopyCategory.objEquiv v) := by
  refine ⟨fun {X Y} φ hX e h₀ h₁ ↦ ?_⟩
  obtain ⟨h, hx, hy⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices
      (x := HomotopyCategory.objEquiv X) (y := HomotopyCategory.objEquiv Y) φ
  let J := coherentIso.{u}
  have point (c : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (v : P _⦋0⦌) :
      c ≫ SSet.yonedaEquiv.symm v = SSet.const v := by
    rw [show SSet.yonedaEquiv.symm v = SSet.const v from
      SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]),
      SSet.comp_const]
  let end₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ J := lift (𝟙 _) (SSet.const coherentIso.x₁)
  let end₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ J := lift (𝟙 _) (SSet.const coherentIso.x₀)
  have : Mono end₁ := mono_of_mono_fac (CartesianMonoidalCategory.lift_fst _ _)
  have : HasLiftingProperty end₁ a₀ :=
    ha _ ⟨inferInstance, coherentIso.categoricalEquivalence_cylinder_endpoint _ _⟩
  have sq : CommSq (e ≫ pullback.snd _ _) end₁ a₀ (snd _ J ≫ h ≫ π) := by
    refine ⟨?_⟩
    rw [Category.assoc, ← pullback.condition, CartesianMonoidalCategory.lift_snd_assoc,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, SSet.const_comp, hy]
    congr 1
    exact point _ _
  let L : (Δ[1] : SSet.{u}) ⊗ J ⟶ K := sq.lift
  let G : (Δ[1] : SSet.{u}) ⊗ J ⟶ pullback π a₀ :=
    pullback.lift (snd _ J ≫ h) L (by rw [Category.assoc]; exact sq.fac_right.symm)
  let c : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hc (v : P _⦋0⦌) : c ≫ SSet.yonedaEquiv.symm v = SSet.const v := point c v
  let e' : (Δ[1] : SSet.{u}) ⟶
      pullback (SSet.yonedaEquiv.symm (HomotopyCategory.objEquiv X) ≫ π) a₀ :=
    pullback.lift c (end₀ ≫ L) (by
      rw [← Category.assoc, hc, Category.assoc, sq.fac_right,
        CartesianMonoidalCategory.lift_snd_assoc, ← Category.assoc, SSet.const_comp,
        SSet.const_comp, SSet.const_comp, hx])
  have hL : end₁ ≫ L = e ≫ pullback.snd _ _ := sq.fac_left
  have hX' := hX e' ?_ ?_
  · have hG : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ G ≫ ev = e' ≫ pullback.map _ a₀ π a₀
        (SSet.yonedaEquiv.symm (HomotopyCategory.objEquiv X)) (𝟙 K) (𝟙 O) (by simp) (by simp) ≫
          ev := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
          CartesianMonoidalCategory.lift_snd_assoc, pullback.lift_fst_assoc, hc,
          SSet.const_comp, hx]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
          pullback.lift_snd_assoc, Category.comp_id]
    have hG' : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ G ≫ ev = e ≫ pullback.map _ a₀ π a₀
        (SSet.yonedaEquiv.symm (HomotopyCategory.objEquiv Y)) (𝟙 K) (𝟙 O) (by simp) (by simp) ≫
          ev := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
          CartesianMonoidalCategory.lift_snd_assoc, ← Category.assoc e, point, SSet.const_comp, hy]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.comp_id]
        exact hL
    have := isInertEdge_transport (p := q ≫ r) coherentIso.hom coherentIso.invStructHom (G ≫ ev)
      (by rw [hG]; exact hX')
    rw [hG'] at this
    exact this
  · rw [pullback.lift_snd_assoc, Category.assoc, sq.fac_right,
      CartesianMonoidalCategory.lift_snd_assoc, ← Category.assoc, SSet.const_comp, SSet.const_comp]
    exact isInertEdge_const r _
  · rw [pullback.lift_snd_assoc, Category.assoc]
    refine isInertEdge_transport (p := r) (b := coherentIso.x₀) coherentIso.inv
      coherentIso.invStructHom.invStructInv (L ≫ a₁) ?_
    change IsInertEdge r (end₁ ≫ L ≫ a₁)
    rw [← Category.assoc, hL, Category.assoc]
    exact h₁

end HigherAlgebra.Module
