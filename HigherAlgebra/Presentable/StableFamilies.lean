module

public import HigherAlgebra.Quasicategory.FiberwiseRightAdjoints
public import HigherAlgebra.Spectra.Fiberwise
import HigherAlgebra.FiniteSpaces.PointedInduction
import HigherAlgebra.Quasicategory.SectionEquivalences
import HigherAlgebra.Spectra.FiberwiseFunctoriality
import HigherAlgebra.Spectra.PointwiseExactness
import HigherAlgebra.Spectra.StabilityEvaluation
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Presentable fibrations with stable fibers

Let `q : E ⟶ S` be a presentable fibration with stable fibers. The evaluation of the spectrum
objects in the fibers of `q` at a zero-sphere is a trivial Kan fibration, because it is an
equivalence on each fiber. We choose a section of it. The values of the section at the pointed
finite spaces are maps from `E` to `E` over `S` that preserve Cartesian edges and have a left
adjoint on each fiber.

Let `p : X ⟶ S` be another presentable fibration. A map over `S` from `E` to the spectrum objects in
the fibers of `p` preserves Cartesian edges and has a left adjoint on each fiber if this holds for
its value at each pointed finite space.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Quasicategory HigherAlgebra.Spectra
open HigherToposTheory.PresentableFibrations (IsPresentableFibration strictFiber)
open LeanFormalizations.Quasicategories (IsStableQuasicategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

variable {E X S : SSet.{u + 1}} {q : E ⟶ S} {p : X ⟶ S}

/-- Let `q` be a presentable fibration with stable fibers. The evaluation functors at a zero-sphere
on the fibers of `fiberwiseSpectra q` are equivalences. -/
theorem categoricalEquivalences_fiberEval (hq : IsPresentableFibration.{u, u + 1} q) {s : S _⦋0⦌}
    (hqs : IsStableQuasicategory (strictFiber q s))
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    SSet.categoricalEquivalences (fiberwiseSpectra.fiberEval q z.1 s) := by
  have := hq.fiberQuasicategory s
  obtain ⟨e, -, he⟩ := fiberwiseSpectra.exists_strictFiber_iso q s
  have h : e.hom ≫ omegaInfinity (strictFiber q s) z = fiberwiseSpectra.fiberEval q z.1 s := he z.1
  rw [← h]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      ((isStableQuasicategory_iff_isCategoricalEquivalence_omegaInfinity _
        (fun _ _ d ↦ exists_limitDiagram_of_finite (hq.fiberPresentable s) d) z).1 hqs))

/-- Let `q` be a presentable fibration with stable fibers. The evaluation of the spectrum objects in
the fibers of `q` at a zero-sphere has the right lifting property for monomorphisms. -/
theorem rlp_monomorphisms_eval [E.Quasicategory] [S.Quasicategory]
    (hq : IsPresentableFibration.{u, u + 1} q) (hqs : ∀ s, IsStableQuasicategory (strictFiber q s))
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (fiberwiseSpectra.eval q z.1) := by
  rw [← SSet.categoricalFibrations_inf_categoricalEquivalences]
  refine ⟨(SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
    (fiberwiseSubdiagrams.isCategoricalFibration_eval hq.isCartesian
      (fiberwiseSpectra.isClosedUnderCartesianSources hq) z.1), ?_⟩
  refine categoricalEquivalences_of_mapOnFibers (fiberwiseSubdiagrams.eval_comp z.1)
    (fiberwiseSpectra.isCartesianFibration_proj hq) hq.isCartesian
    (fun _ he ↦ fiberwiseSpectra.isCartesianEdge_comp_eval hq z.1 he)
    fun s ↦ categoricalEquivalences_fiberEval hq (hqs s) z

/-- Let `q : E ⟶ S` be a presentable fibration with stable fibers. There is a section of the
evaluation at a zero-sphere such that its value at each pointed finite space preserves Cartesian
edges and has a left adjoint on each fiber. -/
theorem exists_section_eval [E.Quasicategory] [S.Quasicategory]
    (hq : IsPresentableFibration.{u, u + 1} q) (hqs : ∀ s, IsStableQuasicategory (strictFiber q s))
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    ∃ t : E ⟶ fiberwiseSpectra q, t ≫ fiberwiseSpectra.eval q z.1 = 𝟙 E ∧
      ∀ x, IsFiberwiseRightAdjoint q q (t ≫ fiberwiseSpectra.eval q x) := by
  have hr := rlp_monomorphisms_eval hq hqs z
  obtain ⟨t, ht⟩ := exists_section_of_trivialKanFibrations (by rwa [SSet.rlp_monomorphisms] at hr)
  have hr' : SSet.categoricalEquivalences (fiberwiseSpectra.eval q z.1) := by
    rw [← SSet.categoricalFibrations_inf_categoricalEquivalences] at hr
    exact hr.2
  have w₀ : fiberwiseSpectra.eval q z.1 ≫ q = fiberwiseSpectra.proj q :=
    fiberwiseSubdiagrams.eval_comp z.1
  have w : t ≫ fiberwiseSpectra.proj q = q := by rw [← w₀, reassoc_of% ht]
  refine ⟨t, ht, fun x ↦ IsFiberwiseRightAdjoint.comp ⟨w, fun e he ↦ ?_, fun s ↦ ?_⟩
    (fiberwiseSpectra.isFiberwiseRightAdjoint_eval hq x)⟩
  · refine isCartesianEdge_of_rlp_monomorphisms hr w₀ ?_
    rwa [Category.assoc, ht, Category.comp_id]
  · have := hq.fiberQuasicategory s
    have := fiberwiseSpectra.quasicategory_strictFiber hq s
    refine ⟨fiberwiseSpectra.fiberEval q z.1 s,
      isQuasicategoryLeftAdjoint_section_of_categoricalEquivalences
        (categoricalEquivalences_fiberEval hq (hqs s) z)
      (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩
    rw [Category.assoc, baseChangeMap_fst, reassoc_of% (baseChangeMap_fst w (SSet.const s)), ht,
      Category.comp_id, Category.id_comp]

/-- Let `q` be a presentable fibration with stable fibers and let `p` be a presentable fibration. A
map over the base from the source of `q` to the spectrum objects in the fibers of `p` preserves
Cartesian edges and has a left adjoint on each fiber if this holds for its value at each pointed
finite space. -/
theorem isFiberwiseRightAdjoint_of_forall_eval [S.Quasicategory]
    (hp : IsPresentableFibration.{u, u + 1} p) (hq : IsPresentableFibration.{u, u + 1} q)
    (hqs : ∀ s, IsStableQuasicategory (strictFiber q s)) {G : E ⟶ fiberwiseSpectra p}
    (hG : ∀ x, IsFiberwiseRightAdjoint q p (G ≫ fiberwiseSpectra.eval p x)) :
    IsFiberwiseRightAdjoint q (fiberwiseSpectra.proj p) G := by
  obtain ⟨z⟩ := HigherAlgebra.FiniteSpaces.nonempty_zeroSphere.{u}
  have w₀ : fiberwiseSpectra.eval p z.1 ≫ p = fiberwiseSpectra.proj p :=
    fiberwiseSubdiagrams.eval_comp z.1
  have w : G ≫ fiberwiseSpectra.proj p = q := by
    rw [← w₀, ← Category.assoc]
    exact (hG z.1).choose
  refine ⟨w, fun e he ↦ ?_, fun s ↦ ?_⟩
  · refine (fiberwiseSubdiagrams.isCartesianEdge_proj_iff hp.isCartesian
      (fiberwiseSpectra.isClosedUnderCartesianSources hp) _).2 fun x ↦ ?_
    rw [Category.assoc]
    exact (hG x).choose_spec.1 e he
  · have := hq.fiberQuasicategory s
    have h (x) : ∃ L, IsQuasicategoryLeftAdjoint L
        (mapOnFibers w s ≫ fiberwiseSpectra.fiberEval p x s) := by
      obtain ⟨w', -, h⟩ := hG x
      have e := mapOnFibers_comp w (fiberwiseSubdiagrams.eval_comp x) w' s
      obtain ⟨L, hL⟩ := h s
      exact ⟨L, e ▸ hL⟩
    exact fiberwiseSpectra.exists_leftAdjoint_of_forall_fiberEval hp s (hq.fiberPresentable s)
      (hqs s) z _ (fun x ↦ preservesFiniteLimits_of_isQuasicategoryLeftAdjoint (h x).choose_spec)
      (h z.1)

end HigherAlgebra.Presentable
