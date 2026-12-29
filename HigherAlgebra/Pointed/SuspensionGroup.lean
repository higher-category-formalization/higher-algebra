module

public import HigherAlgebra.Pointed.ZeroSquares
import HigherAlgebra.Pointed.LoopTransport

/-!
# The group of morphisms from a suspension

A suspension square is a zero square from `X` to `S` which is a pushout square. So `S` is a
suspension of `X`. For every zero square `q` from `X` to `Y` there is exactly one morphism from `S`
to `Y` in the homotopy category such that the suspension square maps to `q` by the identity at 00
and this morphism at 11. We say that the morphism classifies `q`.

This gives a bijection between the morphisms from `S` to `Y` and the loop classes of zero squares
from `X` to `Y`. The composition of loops makes the set of morphisms a group. The group structure is
natural in `Y`, and natural in `S` for the maps of suspension squares. The transposed square is
classified by the inverse morphism.

The library LeanFormalizations compares the mapping space out of a suspension with the based loops
of a mapping space, for one suspension and one target
(`exists_suspension_loop_basedMappingSpaceEquivalences` in
`LeanFormalizations.Quasicategories.BasedKanMappingLoops`). That result gives homotopy equivalences,
but no compatibility with maps of squares. Here we need the morphism that a given square classifies,
and its behavior under maps in both variables and under transposition.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Limits (HasSquareMap)
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

open nullTriangles

variable {C : SSet.{u}}

/-- The square `q` is a pushout square with `X` at 00, `S` at 11 and zero objects at 10 and 01. -/
structure IsSuspensionSquare (X S : C _⦋0⦌) (q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :
    Prop extends IsZeroSquare X S q where
  isPushoutSquare : IsPushoutSquare ((SSet.functionSpaceVertexEquiv _ C).symm q)

variable [C.Quasicategory] {X S Y : C _⦋0⦌}
variable {s q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}

namespace IsSuspensionSquare

/-- Let `s` be a suspension square and let `q` be a zero square. Every morphism between the vertices
00 is the value of a map from `s` to `q`, and this map has exactly one value at 11. -/
theorem existsUnique (hs : IsSuspensionSquare X S s) {X' : C _⦋0⦌} (hq : IsZeroSquare X' Y q)
    (φ : SSet.HomotopyCategory.mk X ⟶ SSet.HomotopyCategory.mk X') :
    ∃! θ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y, HasSquareMap s q φ θ :=
  HasSquareMap.existsUnique hs.isPushoutSquare (Equiv.apply_symm_apply _ _) hq.one_zero.2
    hq.zero_one.2 hs.zero_zero hq.zero_zero hs.one_one hq.one_one φ

/-- Every morphism from `S` classifies a zero square. -/
theorem exists_hasSquareMap (hs : IsSuspensionSquare X S s)
    (θ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) :
    ∃ q, IsZeroSquare X Y q ∧ HasSquareMap s q (𝟙 (SSet.HomotopyCategory.mk X)) θ := by
  obtain ⟨t⟩ := nullTriangles.nonempty hs.one_zero X S
  obtain ⟨t'⟩ := nullTriangles.nonempty hs.one_zero X Y
  obtain ⟨κ, -, h⟩ := exists_monoidHom_loop_target θ t t'
  exact h hs.toIsZeroSquare

private theorem loop_eq_of_hasSquareMap (hs : IsSuspensionSquare X S s)
    (t : (nullTriangles X Y) _⦋0⦌) {q' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hq : IsZeroSquare X Y q) (hq' : IsZeroSquare X Y q')
    {θ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y}
    (h : HasSquareMap s q (𝟙 (SSet.HomotopyCategory.mk X)) θ)
    (h' : HasSquareMap s q' (𝟙 (SSet.HomotopyCategory.mk X)) θ) : loop t hq = loop t hq' := by
  obtain ⟨t'⟩ := nullTriangles.nonempty hs.one_zero X S
  obtain ⟨κ, w, -⟩ := exists_monoidHom_loop_target θ t' t
  exact (w hs.toIsZeroSquare hq h).symm.trans (w hs.toIsZeroSquare hq' h')

/-- The morphisms from the suspension `S` to `Y` correspond to the loop classes of zero squares from
`X` to `Y`: a morphism corresponds to the loop class of the zero squares which it classifies. -/
noncomputable def loopEquiv (hs : IsSuspensionSquare X S s) (t : (nullTriangles X Y) _⦋0⦌) :
    (SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) ≃
      Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t)) :=
  .ofBijective (fun θ => loop t (hs.exists_hasSquareMap θ).choose_spec.1) <| by
    refine ⟨fun θ θ' h => ?_, fun g => ?_⟩
    · have H := (loop_eq_loop_iff t _ _).1 h
      refine (hs.existsUnique (hs.exists_hasSquareMap θ').choose_spec.1 (𝟙 _)).unique ?_
        (hs.exists_hasSquareMap θ').choose_spec.2
      have := (hs.exists_hasSquareMap θ).choose_spec.2.comp H
      rwa [Category.id_comp, Category.comp_id] at this
    · obtain ⟨q, hq, rfl⟩ := exists_loop_eq t g
      obtain ⟨θ, hθ, -⟩ := hs.existsUnique hq (𝟙 _)
      exact ⟨θ, hs.loop_eq_of_hasSquareMap t _ hq (hs.exists_hasSquareMap θ).choose_spec.2 hθ⟩

/-- The loop class of `θ` is the loop class of the zero square `q` exactly when `θ` classifies
`q`. -/
theorem loopEquiv_eq_loop_iff (hs : IsSuspensionSquare X S s) (t : (nullTriangles X Y) _⦋0⦌)
    (hq : IsZeroSquare X Y q) {θ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y} :
    hs.loopEquiv t θ = loop t hq ↔ HasSquareMap s q (𝟙 (SSet.HomotopyCategory.mk X)) θ := by
  have w {θ} (hθ : HasSquareMap s q (𝟙 (SSet.HomotopyCategory.mk X)) θ) :
      hs.loopEquiv t θ = loop t hq :=
    hs.loop_eq_of_hasSquareMap t _ hq (hs.exists_hasSquareMap θ).choose_spec.2 hθ
  refine ⟨fun h => ?_, w⟩
  obtain ⟨θ', hθ', -⟩ := hs.existsUnique hq (𝟙 _)
  rwa [(hs.loopEquiv t).injective (h.trans (w hθ').symm)]

private theorem autMulEquivOfIso_loopEquiv (hs : IsSuspensionSquare X S s)
    (t t' : (nullTriangles X Y) _⦋0⦌) (θ) :
    Aut.autMulEquivOfIso (pathIso t t') (hs.loopEquiv t θ) = hs.loopEquiv t' θ := by
  obtain ⟨q, hq, h⟩ := hs.exists_hasSquareMap θ
  rw [(hs.loopEquiv_eq_loop_iff t hq).2 h, (hs.loopEquiv_eq_loop_iff t' hq).2 h,
    autMulEquivOfIso_pathIso_loop]

/-- The group of morphisms from the suspension `S` to `Y`, with the composition of loops. -/
@[implicit_reducible] noncomputable def group (hs : IsSuspensionSquare X S s) (Y : C _⦋0⦌) :
    Group (SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) :=
  (hs.loopEquiv (nullTriangles.nonempty hs.one_zero X Y).some).group

/-- The bijection between morphisms and loop classes is an isomorphism of groups for every base
point. -/
noncomputable def loopMulEquiv (hs : IsSuspensionSquare X S s) (t : (nullTriangles X Y) _⦋0⦌) :
    letI := hs.group Y
    (SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) ≃*
      Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t)) :=
  letI := hs.group Y
  { hs.loopEquiv t with
    map_mul' θ θ' := by
      let t₀ := (nullTriangles.nonempty hs.one_zero X Y).some
      have w : hs.loopEquiv t₀ (θ * θ') = hs.loopEquiv t₀ θ * hs.loopEquiv t₀ θ' :=
        Equiv.apply_symm_apply _ _
      change hs.loopEquiv t (θ * θ') = hs.loopEquiv t θ * hs.loopEquiv t θ'
      rw [← hs.autMulEquivOfIso_loopEquiv t₀ t (θ * θ'), w, map_mul (Aut.autMulEquivOfIso _),
        autMulEquivOfIso_loopEquiv, autMulEquivOfIso_loopEquiv] }

/-- The loop class of `θ` is the loop class of the zero square `q` exactly when `θ` classifies
`q`. -/
theorem loopMulEquiv_eq_loop_iff (hs : IsSuspensionSquare X S s) (t : (nullTriangles X Y) _⦋0⦌)
    (hq : IsZeroSquare X Y q) {θ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y} :
    hs.loopMulEquiv t θ = loop t hq ↔ HasSquareMap s q (𝟙 (SSet.HomotopyCategory.mk X)) θ :=
  hs.loopEquiv_eq_loop_iff t hq

/-- If `θ` classifies the zero square `q`, then `θ⁻¹` classifies the transposed square. -/
theorem hasSquareMap_swap (hs : IsSuspensionSquare X S s) (hq : IsZeroSquare X Y q)
    {θ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y}
    (h : HasSquareMap s q (𝟙 (SSet.HomotopyCategory.mk X)) θ) :
    letI := hs.group Y
    HasSquareMap s (((pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app C).app _ q)
      (𝟙 (SSet.HomotopyCategory.mk X)) θ⁻¹ := by
  let := hs.group Y
  obtain ⟨t⟩ := nullTriangles.nonempty hs.one_zero X Y
  rw [← hs.loopMulEquiv_eq_loop_iff t hq.swap, map_inv, loop_swap,
    (hs.loopMulEquiv_eq_loop_iff t hq).2 h]

/-- Composition with a morphism from `Y` to `Y'` is a homomorphism of groups. -/
theorem mul_comp (hs : IsSuspensionSquare X S s) {Y' : C _⦋0⦌}
    (θ θ' : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y)
    (ψ : SSet.HomotopyCategory.mk Y ⟶ SSet.HomotopyCategory.mk Y') :
    letI := hs.group Y
    letI := hs.group Y'
    (θ * θ') ≫ ψ = (θ ≫ ψ) * (θ' ≫ ψ) := by
  let := hs.group Y
  let := hs.group Y'
  obtain ⟨t⟩ := nullTriangles.nonempty hs.one_zero X Y
  obtain ⟨t'⟩ := nullTriangles.nonempty hs.one_zero X Y'
  obtain ⟨κ, h, h'⟩ := exists_monoidHom_loop_target ψ t t'
  have w (θ) : hs.loopMulEquiv t' (θ ≫ ψ) = κ (hs.loopMulEquiv t θ) := by
    obtain ⟨q, hq, H⟩ := hs.exists_hasSquareMap θ
    obtain ⟨q', hq', H'⟩ := h' hq
    rw [(hs.loopMulEquiv_eq_loop_iff t hq).2 H, h hq hq' H', hs.loopMulEquiv_eq_loop_iff t' hq']
    have := H.comp H'
    rwa [Category.id_comp] at this
  apply (hs.loopMulEquiv t').injective
  rw [w, map_mul, map_mul, map_mul, w, w]

/-- Composition with the value at 11 of a map of suspension squares is a homomorphism of groups. -/
theorem comp_mul (hs : IsSuspensionSquare X S s) {X' S' : C _⦋0⦌}
    {s' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} (hs' : IsSuspensionSquare X' S' s')
    {φ : SSet.HomotopyCategory.mk X' ⟶ SSet.HomotopyCategory.mk X}
    {ψ : SSet.HomotopyCategory.mk S' ⟶ SSet.HomotopyCategory.mk S} (hψ : HasSquareMap s' s φ ψ)
    (θ θ' : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) :
    letI := hs.group Y
    letI := hs'.group Y
    ψ ≫ (θ * θ') = (ψ ≫ θ) * (ψ ≫ θ') := by
  let := hs.group Y
  let := hs'.group Y
  obtain ⟨t⟩ := nullTriangles.nonempty hs.one_zero X Y
  obtain ⟨t'⟩ := nullTriangles.nonempty hs.one_zero X' Y
  obtain ⟨κ, h, h'⟩ := exists_monoidHom_loop_source φ t t'
  have w (θ) : hs'.loopMulEquiv t' (ψ ≫ θ) = κ (hs.loopMulEquiv t θ) := by
    obtain ⟨q, hq, H⟩ := hs.exists_hasSquareMap θ
    obtain ⟨q', hq', H'⟩ := h' hq
    obtain ⟨θ', hθ', -⟩ := hs'.existsUnique hq' (𝟙 _)
    have h₁ := hψ.comp H
    have h₂ := hθ'.comp H'
    rw [Category.comp_id] at h₁ h₂
    rw [Category.id_comp] at h₂
    rw [(hs.loopMulEquiv_eq_loop_iff t hq).2 H, h hq hq' H', hs'.loopMulEquiv_eq_loop_iff t' hq',
      (hs'.existsUnique hq φ).unique h₁ h₂]
    exact hθ'
  apply (hs'.loopMulEquiv t').injective
  rw [w, map_mul, map_mul, map_mul, w, w]

end IsSuspensionSquare

end HigherAlgebra.Pointed
