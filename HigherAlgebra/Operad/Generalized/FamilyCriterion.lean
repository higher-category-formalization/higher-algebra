module

public import HigherAlgebra.Operad.Generalized.Basic
public import HigherAlgebra.Operad.Generalized.Families
public import HigherAlgebra.Operad.InertEdge
public import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.Operad.FinalObjects
import HigherAlgebra.Operad.Generalized.ContractibleZero
import HigherAlgebra.Operad.Generalized.FamilyFibers
import HigherToposTheory.Chapter2.BifibrationStrictFibers

/-!
# Families of ∞-operads and generalized ∞-operads

Let `C` be a quasicategory and `p : O ⟶ C ⊗ N(Fin∗)` a categorical fibration. Then `p` is a
`C`-family of ∞-operads if and only if the following three conditions hold
(`isOperadFamily_iff_isGeneralizedOperad`).

* The projection of `O` to `N(Fin∗)` is a generalized ∞-operad.
* The map `p` preserves inert edges.
* The map from the fiber of `O` over `⟨0⟩` to `C` is a trivial Kan fibration.

In both directions the main step is that the objects of `O` over `⟨0⟩` are final relative to `p`.
This makes them empty products relative to `p`, so the relative limit squares of a generalized
∞-operad and the relative products of a family determine each other. The fiber condition for a
generalized ∞-operad corresponds to gluing objects in the fibers over `C`.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open HigherToposTheory (nerveVertex)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {C O : SSet.{u}} {p : O ⟶ C ⊗ FinitePointed.nerve.{u}}

variable (p) in
/-- The part of `O` over `⟨0⟩` is the base change of `p` along the inclusion of `C ⊗ {⟨0⟩}`. -/
private theorem isPullback_zero : IsPullback
    (nerveFiberι (p ≫ snd C FinitePointed.nerve.{u}) (FinitePointed.obj 0))
    (nerveFiberι (p ≫ snd C FinitePointed.nerve.{u}) (FinitePointed.obj 0) ≫
      p ≫ fst C FinitePointed.nerve.{u}) p
    (lift (𝟙 C) (SSet.const (nerveVertex (FinitePointed.obj.{u} 0)))) :=
  HigherToposTheory.isPullback_bifibrationFiberProj p _

variable [C.Quasicategory]

/-- **Families of ∞-operads and generalized ∞-operads.** A categorical fibration
`p : O ⟶ C ⊗ N(Fin∗)` is a `C`-family of ∞-operads if and only if its projection to `N(Fin∗)` is a
generalized ∞-operad, `p` preserves inert edges, and the map from the fiber over `⟨0⟩` to `C` is a
trivial Kan fibration. -/
theorem isOperadFamily_iff_isGeneralizedOperad (hp : IsCategoricalFibration p) :
    IsOperadFamily p ↔
      (∃ _ : O.Quasicategory, IsGeneralizedOperad (p ≫ snd C FinitePointed.nerve.{u})) ∧
      (∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge (p ≫ snd C FinitePointed.nerve.{u}) e →
        IsInertEdge (snd C FinitePointed.nerve.{u}) (e ≫ p)) ∧
      ∀ n : ℕ, HasLiftingProperty (boundary.{u} n).ι
        (nerveFiberι (p ≫ snd C FinitePointed.nerve.{u}) (FinitePointed.obj 0) ≫
          p ≫ fst C FinitePointed.nerve.{u}) := by
  have : InnerFibration p := IsCategoricalFibration.innerFibration hp
  have hO := quasicategory_of_isCategoricalFibration_prod hp
  have : (C ⊗ FinitePointed.nerve.{u}).Quasicategory :=
    quasicategory_of_innerFibration (snd C FinitePointed.nerve.{u})
  constructor
  · rintro ⟨-, h, hP, hF⟩
    obtain ⟨hq, hm⟩ := (hasFiberwiseInertLifts_iff hp).1 h
    have hP' := (hasInertRelativeProducts_iff_hasInertProducts h hm).1 hP
    have hS := (hasRelativeLimitSquares_iff_of_isOperadMap hm).1 (hP'.hasRelativeLimitSquares hq)
    refine ⟨⟨hO, hq, (hasPullbackFibers_iff hq hS).2 (hF.hasInertSquareExtensions hp h), hS⟩, hm.2,
      hasLiftingProperty_boundary_of_isRelativelyFinal (fun x ↦ ?_) fun c ↦ ?_⟩
    · exact IsRelativelyFinal.of_isPullback (isPullback_zero p)
        (isInertProduct_zero_iff.1 (hP' _ _ (nerveFiber_over x)))
    · obtain ⟨_, hc⟩ := hF c
      obtain ⟨x, hx, rfl⟩ := exists_familyFiber_vertex_iff.1 hc.2.2.exists_over_zero
      obtain ⟨x, rfl⟩ := exists_nerveFiber_vertex hx
      exact ⟨x, rfl⟩
  · rintro ⟨⟨_, hq, hB, hS⟩, hm, h₀⟩
    have hm' : IsOperadMap (p ≫ snd C FinitePointed.nerve.{u}) (snd C FinitePointed.nerve.{u}) p :=
      ⟨rfl, hm⟩
    have h := (hasFiberwiseInertLifts_iff hp).2 ⟨hq, hm'⟩
    have hf (w : O _⦋0⦌) (hw : (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) w =
        ComposableArrows.mk₀ (FinitePointed.obj 0)) : IsRelativelyFinal p w := by
      obtain ⟨w, rfl⟩ := exists_nerveFiber_vertex hw
      exact isRelativelyFinal_of_isPullback_prod
        (fun x M hx ↦ h _ _ _ _ (FinitePointed.isInert_toZero M) x rfl hx) (isPullback_zero p)
        (fun n ↦ h₀ (n + 1)) w
    have hP := ((hasRelativeLimitSquares_iff_of_isOperadMap hm').2 hS).hasInertProducts hq
      fun w hw ↦ isInertProduct_zero_iff.2 (hf w hw)
    refine ⟨hp, h, (hasInertRelativeProducts_iff_hasInertProducts h hm').2 hP, fun c ↦ ?_⟩
    have hE := (hasPullbackFibers_iff hq hS).1 hB
    have := quasicategory_familyFiber p c
    refine ⟨this, isInfinityOperad_of_hasInertGluing h.hasInertLifts_familyFiberMap
      (hP.familyFiberMap h) ?_ (hE.hasInertGluing_familyFiberMap hp h hf)⟩
    -- the fiber over `⟨0⟩` contains an object over `c`
    obtain ⟨f⟩ : Nonempty ((boundary.{u} 0 : SSet.{u}) ⟶
        nerveFiber (p ≫ snd C FinitePointed.nerve.{u}) (FinitePointed.obj 0)) := by
      rw [boundary_zero]
      exact ⟨Subcomplex.isInitialBot.to _⟩
    have := h₀ 0
    have sq : CommSq f (boundary.{u} 0).ι (nerveFiberι _ _ ≫ p ≫ fst C FinitePointed.nerve.{u})
      (SSet.const c) := ⟨boundary.hom_ext₀⟩
    refine exists_familyFiber_vertex_iff.2 ⟨_, nerveFiber_over (SSet.yonedaEquiv sq.lift), ?_⟩
    have h' := congrArg SSet.yonedaEquiv sq.fac_right
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h'

end HigherAlgebra.Operad
