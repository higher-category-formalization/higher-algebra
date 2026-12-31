module

public import HigherAlgebra.Operad.Generalized.Criterion
public import HigherAlgebra.Operad.Generalized.ObjectsOverZero
public import HigherAlgebra.Operad.Generalized.PullbackFibers
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.FinalObjects
import HigherAlgebra.Operad.Generalized.SquareExtensions
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# Generalized ∞-operads with contractible fiber over `⟨0⟩`

A map `q : X ⟶ N(Fin∗)` is an ∞-operad if and only if it is a generalized ∞-operad whose fiber over
`⟨0⟩` is a contractible Kan complex (`isInfinityOperad_iff_isGeneralizedOperad`).

If the fiber over `⟨0⟩` is contractible, then its objects are final relative to `q`. So they are
empty products relative to `q`, and the relative limit squares show that every object is a product
of its components. Any two objects over `⟨0⟩` are equivalent, so the square extension property glues
objects over `⟨n⟩` and `⟨1⟩` to an object over `⟨n + 1⟩`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (IsWeaklyContractible)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X : SSet.{u}} {q : X ⟶ FinitePointed.nerve.{u}}

/-- An object over `⟨0⟩` is the product relative to `p` of the empty family of its components if and
only if it is final relative to `p`. -/
theorem isInertProduct_zero_iff {S : SSet.{u}} {p : X ⟶ S} {w : X _⦋0⦌} :
    IsInertProduct p q (FinitePointed.obj 0) w ↔ IsRelativelyFinal p w := by
  have : IsEmpty (ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity)) := ⟨fun i ↦ i.down.elim0⟩
  rw [← isRelativeProduct_iff_isRelativelyFinal (J := ULift.{u} (Fin 0))
    (f := fun i ↦ i.down.elim0)]
  refine ⟨fun h ↦ ?_, fun h z e he ↦ ?_⟩
  · convert h (fun i ↦ i.down.elim0) (fun i ↦ i.down.elim0) fun i ↦ i.down.elim0 using 1
  · convert h using 1

variable [X.Quasicategory]

/-- If the objects over `⟨0⟩` are final relative to `q` and there is such an object, then the square
extension property allows to glue objects over `⟨n⟩` and `⟨1⟩`. -/
private theorem HasInertSquareExtensions.hasInertGluing (h : HasInertSquareExtensions q)
    (hq : HasInertLifts q) (h₀ : ∀ w : X _⦋0⦌,
      q.app (op ⦋0⦌) w = ComposableArrows.mk₀ (FinitePointed.obj 0) → IsRelativelyFinal q w) :
    HasInertGluing q := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  intro n y y' hy hy'
  obtain ⟨w, d, hd⟩ := hq _ _ _ (FinitePointed.isInert_toZero _) y hy
  obtain ⟨w', e, he⟩ := hq _ _ _ (FinitePointed.isInert_toZero _) y' hy'
  obtain ⟨k, -, hk⟩ := (h₀ w' he.1.target).exists_invStruct (h₀ w hd.1.target)
    (he.1.target.trans hd.1.target.symm)
  obtain ⟨e', ⟨τ⟩⟩ := exists_compStruct e k
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 hk
  obtain ⟨f, hf⟩ := exists_edgeOver e' hy' hd.1.target
  rw [FinitePointed.zero_isZero_obj.isTerminal.hom_ext f (FinitePointed.toZero _)] at hf
  obtain ⟨x, a, b, -, ha, hb, -⟩ := h _ _ _ _ _ _ _ _
    (FinitePointed.isInertPushoutSquare_dropLast n) y y' w d e' hd
    ⟨hf, (isCocartesianEdge_iff_of_compStruct τ he.2).1 (isCocartesianEdge_of_isIso_homMk q k)⟩
  exact ⟨x, a, b, ha, hb⟩

/-- **∞-operads and generalized ∞-operads.** A map `q : X ⟶ N(Fin∗)` is an ∞-operad if and only if
it is a generalized ∞-operad and its fiber over `⟨0⟩` is a contractible Kan complex. -/
theorem isInfinityOperad_iff_isGeneralizedOperad : IsInfinityOperad q ↔ IsGeneralizedOperad q ∧
    (nerveFiber q (FinitePointed.obj 0)).KanComplex ∧
      IsWeaklyContractible (nerveFiber q (FinitePointed.obj 0)) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  constructor
  · intro h
    have h₁ := (hasInertProducts_iff_hasSegalMappingSpaces.2 h.2.1)
    have h₂ := h₁.hasRelativeLimitSquares h.1
    refine ⟨⟨h.1, (hasPullbackFibers_iff h.1 h₂).2 h.hasInertSquareExtensions, h₂⟩, ?_⟩
    refine (kanComplex_and_isWeaklyContractible_iff (pullback.snd q _)).2 fun n ↦
      hasLiftingProperty_boundary_of_isRelativelyFinal (fun x ↦ ?_) (fun s ↦ ?_) n
    · exact IsRelativelyFinal.of_isPullback (IsPullback.of_hasPullback q _)
        (isInertProduct_zero_iff.1 (h₁ _ _ (nerveFiber_over x)))
    · obtain ⟨x, hx⟩ := h.2.2.exists_over_zero
      obtain ⟨x', -⟩ := exists_nerveFiber_vertex hx
      exact ⟨x', SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  · rintro ⟨h, hK⟩
    have h₀ (w : X _⦋0⦌) (hw : q.app (op ⦋0⦌) w = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
        IsRelativelyFinal q w := h.1.isRelativelyFinal hK hw
    refine isInfinityOperad_of_hasInertGluing h.1
      (h.2.2.hasInertProducts h.1 fun w hw ↦ isInertProduct_zero_iff.2 (h₀ w hw)) ?_
      (((hasPullbackFibers_iff h.1 h.2.2).1 h.2.1).hasInertGluing h.1 h₀)
    have := (kanComplex_and_isWeaklyContractible_iff (stdSimplex.isTerminalObj₀.from _)).1 hK 0
    obtain ⟨f⟩ : Nonempty ((boundary.{u} 0 : SSet.{u}) ⟶ nerveFiber q (FinitePointed.obj 0)) := by
      rw [boundary_zero]
      exact ⟨Subcomplex.isInitialBot.to _⟩
    have sq : CommSq f (boundary.{u} 0).ι (stdSimplex.isTerminalObj₀.from _) (𝟙 _) :=
      ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact ⟨_, nerveFiber_over (SSet.yonedaEquiv sq.lift)⟩

end HigherAlgebra.Operad
