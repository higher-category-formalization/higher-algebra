module

public import HigherAlgebra.Fibrations.LocallyCocartesianFiberwise
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.Fibrations.LocallyCocartesianEdges
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Quasicategory.ProductProjection
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria

/-!
# Fibrations that are equivalent to a product on each fiber

Let `r : X ⟶ Y` be a categorical fibration of quasicategories, and suppose that `X` is equivalent to
`D × Y` over `Y`. Then `r` is a coCartesian fibration. An edge of `X` is coCartesian if and only if
its image in `D` is an equivalence, and the fibers of `r` are equivalent to `D`.

More generally, let `r` be a map over a base `S` that has this property on the fiber over each
vertex of `S`. If `r` preserves coCartesian edges over `S`, then it is a locally coCartesian
fibration (`isLocallyCocartesianFibration_of_fiberwise_prod`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.CartesianIntervalCorrespondence
  (isCocartesianEdge_iff_of_equivalence_over isCocartesianFibration_iff_of_equivalence_over)
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
  (isCocartesianFibration_productSnd isLocallyCocartesianFibration_of_isCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y D : SSet.{u}} {r : X ⟶ Y} {π : X ⟶ D}

private theorem categoricalFibrations_snd (D Y : SSet.{u}) [D.Quasicategory] :
    categoricalFibrations (snd D Y) :=
  categoricalFibrations.of_isPullback
    (.of_is_product' (tensorProductIsBinaryProduct D Y) terminalIsTerminal)
    ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance)

private theorem innerFibration_of_categoricalFibrations (hr : categoricalFibrations r) :
    InnerFibration r :=
  SimplicialMap.IsCategoricalFibration.innerFibration
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations r).2 hr)

private theorem quasicategory_tensor (D Y : SSet.{u}) [D.Quasicategory] [Y.Quasicategory] :
    (D ⊗ Y).Quasicategory :=
  quasicategory_of_innerFibration (snd D Y)

section Product

variable [D.Quasicategory] (hr : categoricalFibrations r)
  (h : categoricalEquivalences (lift π r))

include hr h

/-- A categorical fibration `r : X ⟶ Y` is a coCartesian fibration if `X` is equivalent to a
product `D × Y` over `Y`. -/
private theorem isCocartesianFibration_of_equivalence_prod : IsCocartesianFibration r := by
  have e : lift π r ≫ snd D Y = r := lift_snd _ _
  rw [← e]
  exact (isCocartesianFibration_iff_of_equivalence_over _ _ (categoricalFibrations_snd D Y)
    (e.symm ▸ hr) h).2 (isCocartesianFibration_productSnd D Y)

/-- Let `X` be equivalent to `D × Y` over `Y`. Then an edge of `X` is coCartesian over `Y` if and
only if its image in `D` is an equivalence. -/
theorem isCocartesianEdge_iff_of_equivalence_prod (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge r e ↔ IsEquivalenceEdge (e ≫ π) := by
  have h' : lift π r ≫ snd D Y = r := lift_snd _ _
  have := isCocartesianEdge_iff_of_equivalence_over _ _ (categoricalFibrations_snd D Y)
    (h'.symm ▸ hr) h e
  rw [h', isCocartesianEdge_snd_iff, Category.assoc, lift_fst] at this
  exact this

/-- Let `X` be equivalent to `D × Y` over `Y`. Then each fiber of `X` is equivalent to `D`. -/
private theorem categoricalEquivalences_fiber_of_equivalence_prod [Y.Quasicategory] {F : SSet.{u}}
    {i : F ⟶ X} {f : F ⟶ Δ[0]} {y : (Δ[0] : SSet.{u}) ⟶ Y} (sq : IsPullback i f r y) :
    categoricalEquivalences (i ≫ π) := by
  have := quasicategory_tensor D Y
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  have hr' := (categoricalFibrations_iff_quasicategoryIsofibrations r).1 hr
  have := innerFibration_of_categoricalFibrations hr
  have : X.Quasicategory := quasicategory_of_innerFibration r
  have sq' : IsPullback (lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D ≫ y))
      (stdSimplex.isTerminalObj₀.from D) (snd D Y) y := by
    refine ⟨⟨lift_snd _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst _ _) (fun s ↦ ?_)
      (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m hm _ ↦ ?_⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, s.condition, ← Category.assoc]
        exact congrArg (· ≫ y) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [← hm, Category.assoc, lift_fst, Category.comp_id]
  exact categoricalEquivalences_of_pullbackMap sq.flip sq'.flip hr'
    ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 (categoricalFibrations_snd D Y))
    (Category.comp_id _) ((Category.comp_id _).trans (lift_snd _ _).symm)
    (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) h
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, lift_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, lift_snd, sq.w,
          ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ y) (stdSimplex.isTerminalObj₀.hom_ext _ _))

end Product

section Fiberwise

variable {S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

private theorem categoricalFibrations_baseChangeMap (w : r ≫ q = p) (hr : categoricalFibrations r)
    (s : (Δ[0] : SSet.{u}) ⟶ S) : categoricalFibrations (baseChangeMap w s) :=
  categoricalFibrations.of_isPullback (isPullback_baseChangeMap w s) hr

/-- Let `r : X ⟶ Y` be a categorical fibration over `S` that preserves coCartesian edges, where `X`
is coCartesian over `S`. If the fiber of `X` over each vertex `s` of `S` is equivalent to a product
`D s × Yₛ` over the fiber `Yₛ` of `Y`, then `r` is a locally coCartesian fibration. -/
theorem isLocallyCocartesianFibration_of_fiberwise_prod {D : S _⦋0⦌ → SSet.{u}}
    [∀ s, (D s).Quasicategory] {π : ∀ s, strictFiber p s ⟶ D s} (w : r ≫ q = p)
    (hp : IsCocartesianFibration p)
    (hr : categoricalFibrations r)
    (hpq : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ r))
    (h : ∀ s, categoricalEquivalences (lift (π s) (baseChangeMap w (SSet.const s)))) :
    IsLocallyCocartesianFibration r := by
  have := innerFibration_of_categoricalFibrations hr
  refine isLocallyCocartesianFibration_of_fiberwise w hp hpq fun s ↦ ?_
  obtain ⟨s, rfl⟩ : ∃ t, SSet.const t = s :=
    ⟨SSet.yonedaEquiv s, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  exact isLocallyCocartesianFibration_of_isCocartesianFibration
    (isCocartesianFibration_of_equivalence_prod (categoricalFibrations_baseChangeMap w hr _) (h s))

variable [D.Quasicategory] {s : S _⦋0⦌} {π : strictFiber p s ⟶ D}

/-- In the situation of `isLocallyCocartesianFibration_of_fiberwise_prod`, let an edge of `X` be the
composite of a coCartesian edge over `S` and an edge `d` of a fiber. Then it is locally coCartesian
for `r` if and only if the image of `d` in the factor `D` of the fiber is an equivalence. -/
theorem isLocallyCocartesianEdge_iff_of_fiberwise_prod (w : r ≫ q = p)
    (hr : categoricalFibrations r)
    (hpq : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ r))
    (h : categoricalEquivalences (lift π (baseChangeMap w (SSet.const s))))
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (hσ : IsCocartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (d : (Δ[1] : SSet.{u}) ⟶ strictFiber p s)
    (hd : d ≫ pullback.fst _ _ = stdSimplex.δ (0 : Fin 3) ≫ σ) :
    IsLocallyCocartesianEdge r (stdSimplex.δ (1 : Fin 3) ≫ σ) ↔ IsEquivalenceEdge (d ≫ π) := by
  have := innerFibration_of_categoricalFibrations hr
  have hr' := categoricalFibrations_baseChangeMap w hr (SSet.const s)
  rw [← isLocallyCocartesianEdge_last_iff_long_of_comp w σ hσ (hpq _ hσ), ← hd,
    ← isLocallyCocartesianEdge_baseChangeMap_iff w,
    ← isCocartesianEdge_iff_of_equivalence_prod hr' h]
  exact ⟨isCocartesianEdge_of_isLocallyCocartesianEdge
    (isCocartesianFibration_of_equivalence_prod hr' h),
    fun h ↦ h.isLocallyCocartesianEdge⟩

/-- In the situation of `isLocallyCocartesianFibration_of_fiberwise_prod`, let `Z` be the pullback
of `X` along a section `a` of `Y`. Then the fiber of `Z` over `s` is equivalent to the factor `D` of
the fiber of `X`. -/
theorem categoricalEquivalences_strictFiber_of_fiberwise_prod [InnerFibration q] (w : r ≫ q = p)
    (hr : categoricalFibrations r) {a : S ⟶ Y} (ha : a ≫ q = 𝟙 S) {Z : SSet.{u}} {j : Z ⟶ X}
    {z : Z ⟶ S} (sq : IsPullback j z r a)
    (h : categoricalEquivalences (lift π (baseChangeMap w (SSet.const s))))
    (φ : strictFiber z s ⟶ strictFiber p s)
    (hφ : φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ j) : categoricalEquivalences (φ ≫ π) := by
  have := quasicategory_strictFiber (p := q) s
  have hs : (SSet.const s ≫ a) ≫ q = (𝟙 (Δ[0] : SSet.{u})) ≫ SSet.const s := by
    rw [Category.assoc, ha, Category.comp_id, Category.id_comp]
  refine categoricalEquivalences_fiber_of_equivalence_prod
    (categoricalFibrations_baseChangeMap w hr (SSet.const s)) h
    (y := pullback.lift (SSet.const s ≫ a) (𝟙 _) hs) (f := pullback.snd _ _) ?_
  refine IsPullback.of_right (h₁₂ := pullback.fst p _) (h₂₂ := pullback.fst q _) ?_ ?_
    (isPullback_baseChangeMap w (SSet.const s))
  · rw [hφ, pullback.lift_fst]
    exact (IsPullback.of_hasPullback z (SSet.const s)).paste_horiz sq
  · apply pullback.hom_ext
    · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, hφ, Category.assoc, sq.w,
        Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.condition, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end Fiberwise

end HigherAlgebra.Quasicategory
