module

public import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Fibrations.Pushforwards
import HigherAlgebra.Quasicategory.OvercategoryBaseChange
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter5.PresentableRightLimitSections

/-!
# Maps between the fibers of coCartesian fibrations

A map `φ : X ⟶ Y` of simplicial sets over a map `g : S ⟶ T` induces maps from the fibers of `X` to
the fibers of `Y` (`fiberMapOfEq`). If `φ` is an equivalence of coCartesian fibrations over `S`
followed by a base change, then these maps are equivalences. If `φ` preserves coCartesian edges,
then they are compatible with transport along the edges of `S` and `T`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

/-- The fibers of a coCartesian fibration are quasicategories. -/
theorem quasicategory_fiber {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (s : S _⦋0⦌) : (strictFiber p s).Quasicategory :=
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).1
  quasicategory_strictFiber s

variable {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ T} {φ : X ⟶ Y} {g : S ⟶ T}

/-- The map of fibers induced by a map `φ` of simplicial sets over `g`. -/
noncomputable def fiberMapOfEq (w : φ ≫ q = p ≫ g) {s : S _⦋0⦌} {t : T _⦋0⦌}
    (h : g.app _ s = t) : strictFiber p s ⟶ strictFiber q t :=
  pullback.lift (pullback.fst _ _ ≫ φ) (pullback.snd _ _) (by
    rw [Category.assoc, w, pullback.condition_assoc, SSet.const_comp, h])

/-- The map of fibers is a restriction of `φ`. -/
@[reassoc]
theorem fiberMapOfEq_fst (w : φ ≫ q = p ≫ g) {s : S _⦋0⦌} {t : T _⦋0⦌} (h : g.app _ s = t) :
    fiberMapOfEq w h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ :=
  pullback.lift_fst _ _ _

/-- Base change does not change the fibers. -/
theorem isIso_fiberMapOfEq (pb : IsPullback φ p q g) {s : S _⦋0⦌} {t : T _⦋0⦌}
    (h : g.app _ s = t) : IsIso (fiberMapOfEq pb.w h) := by
  subst h
  have e : fiberMapOfEq pb.w rfl = CartesianSections.fiberMap p pb.w s :=
    pullback.hom_ext ((fiberMapOfEq_fst _ _).trans (CartesianSections.fiberMap_fst p pb.w s).symm)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact e ▸ CartesianSections.isIso_fiberMap p pb s

/-- An equivalence of coCartesian fibrations followed by a base change is an equivalence on the
fibers. -/
theorem categoricalEquivalences_fiberMapOfEq {X' : SSet.{u}} {p' : X' ⟶ S} {f : X' ⟶ X}
    (hf : f ≫ p = p') (hfe : categoricalEquivalences f) (hp : IsCocartesianFibration p)
    (hp' : IsCocartesianFibration p') (pb : IsPullback φ p q g) {ψ : X' ⟶ Y} (hψ : f ≫ φ = ψ)
    (w : ψ ≫ q = p' ≫ g) {s : S _⦋0⦌} {t : T _⦋0⦌} (h : g.app _ s = t) :
    categoricalEquivalences (fiberMapOfEq w h) := by
  have := isIso_fiberMapOfEq pb h
  subst hψ
  have h₁ : fiberMapOfEq w h = baseChangeMap hf _ ≫ fiberMapOfEq pb.w h :=
    pullback.hom_ext (by simp [fiberMapOfEq]) (by simp [fiberMapOfEq])
  have h₂ := categoricalEquivalences_baseChangeMap hf hp'.categoricalFibrations_of_arbitrary_base
    hp.categoricalFibrations_of_arbitrary_base hfe (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  exact h₁ ▸ MorphismProperty.comp_mem _ _ _ h₂ (MorphismProperty.of_isIso _ _)

/-- A map over `g` that preserves coCartesian edges is compatible with transport. -/
theorem areHomotopic_fiberMapOfEq [T.Quasicategory] (hq : IsCocartesianFibration q)
    (w : φ ≫ q = p ≫ g) (hφ : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ φ))
    {s₀ s₁ : S _⦋0⦌} {k : Edge s₀ s₁} {t₀ t₁ : T _⦋0⦌} {e : Edge t₀ t₁}
    (he : g.app _ k.edge = e.edge) {F H} (hF : IsEdgeTransport p k F H)
    {G K} (hG : IsEdgeTransport q e G K) (h₀ : g.app _ s₀ = t₀) (h₁ : g.app _ s₁ = t₁) :
    AreHomotopic (F ≫ fiberMapOfEq w h₁) (fiberMapOfEq w h₀ ≫ G) := by
  exact ((IsPushforward.of_isEdgeTransport_comp hq w hφ he (fiberMapOfEq_fst w h₀)
    (fiberMapOfEq_fst w h₁) hF).areHomotopic_comp hq hG).symm

end HigherAlgebra.Fibrations
