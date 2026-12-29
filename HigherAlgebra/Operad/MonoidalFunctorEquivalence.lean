module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.Data.List.TFAE
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.EssentiallySmall
import HigherAlgebra.Quasicategory.FiberwiseEquivalence
import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.Quasicategory.TransportNaturality
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks

/-!
# Equivalences of monoidal ∞-categories over an ∞-operad

Let `r : O ⟶ N(Fin∗)` be an ∞-operad. Let `p : X ⟶ O` and `q : Y ⟶ O` be coCartesian fibrations
whose composites with `r` are ∞-operads, and let `F : X ⟶ Y` be a map over `O` that preserves
coCartesian edges. We show that `F` is an equivalence if and only if it is an equivalence on the
fibers over `⟨1⟩`, and also if and only if it is an equivalence on the fiber over each object of `O`
over `⟨1⟩` (`IsInfinityOperad.categoricalEquivalences_tfae`).

An equivalence stays an equivalence after base change, so the first condition implies the second,
and the second implies the third. For the converse, let `T` be an object of `O`. It is a direct sum
of objects `T' i` over `⟨1⟩`, and transport identifies the fiber over `T` with the product of the
fibers over the `T' i`. Transport commutes with `F` up to homotopy. So `F` is an equivalence on the
fiber over `T`, and equivalences of coCartesian fibrations are detected on fibers.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration baseChangeMap
  baseChangeMap_fst)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {O X Y : SSet.{u}} [O.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O} {q : Y ⟶ O} {F : X ⟶ Y}

/-- Suppose that `F` is an equivalence on the fiber over each object of `O` over `⟨1⟩`. Then it is
an equivalence on the fiber over every object of `O`. -/
theorem IsInfinityOperad.categoricalEquivalences_baseChangeMap (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hpr : IsInfinityOperad (p ≫ r))
    (hq : IsCocartesianFibration q) (hqr : IsInfinityOperad (q ≫ r)) (w : F ≫ q = p)
    (hF : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F))
    (h : ∀ T : O _⦋0⦌, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      categoricalEquivalences (baseChangeMap w (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O)))
    (T : O _⦋0⦌) :
    categoricalEquivalences (baseChangeMap w (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O)) := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have hX := quasicategory_strictFiber (p := p)
  have hY := quasicategory_strictFiber (p := q)
  obtain ⟨N, hN⟩ : ∃ N : FinitePointed.{u}, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N :=
    ComposableArrows.mk₀_surjective _
  obtain ⟨T', g, hT', hT⟩ := hr.1.exists_isDirectSum hN
  choose G H hG using fun i ↦ exists_isEdgeTransport hp (g i)
  choose G' H' hG' using fun i ↦ exists_isEdgeTransport hq (g i)
  have : (∏ᶜ fun i ↦ strictFiber q (T' i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors inferInstance
  let φ (s : O _⦋0⦌) : strictFiber p s ⟶ strictFiber q s := baseChangeMap w (SSet.const s)
  -- `F` followed by transport is homotopic to transport followed by `F` on the factors
  have key : AreHomotopic (Pi.lift G ≫ Limits.Pi.map fun i ↦ φ (T' i)) (φ T ≫ Pi.lift G') := by
    refine (HigherToposTheory.areHomotopic_pi_iff inferInstance).2 fun i ↦ ?_
    simpa only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π,
      Limits.Pi.lift_comp_π_assoc] using (hG i).areHomotopic_comp_baseChangeMap hq w hF (hG' i)
  refine categoricalEquivalences.of_postcomp (φ T) (Pi.lift G')
    (hr.categoricalEquivalences_lift hq hqr hT fun i ↦ ⟨_, hG' i⟩)
    ((HigherToposTheory.categoricalEquivalences_iff_of_areHomotopic key).1 ?_)
  exact categoricalEquivalences.comp_mem _ _
    (hr.categoricalEquivalences_lift hp hpr hT fun i ↦ ⟨_, hG i⟩)
    (categoricalEquivalences_piMap inferInstance inferInstance _ fun i ↦ h _ (hT' i))

omit [O.Quasicategory] [X.Quasicategory] in
/-- The part of `X` over `M` is a base change of `p` to the part of `O` over `M`. -/
private theorem exists_isPullback_nerveFiber (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
    (M : FinitePointed.{u}) : ∃ p₁ : nerveFiber (p ≫ r) M ⟶ nerveFiber r M,
      IsPullback (nerveFiberι (p ≫ r) M) p₁ p (nerveFiberι r M) := by
  refine ⟨pullback.lift (nerveFiberι (p ≫ r) M ≫ p) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition]), IsPullback.of_bot ?_
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback r _)⟩
  rw [pullback.lift_snd]
  exact IsPullback.of_hasPullback (p ≫ r) _

/-- Let `F` be a map of coCartesian fibrations over the ∞-operad `O` that preserves coCartesian
edges, where the source and the target of `F` are ∞-operads too. The following are equivalent.
* `F` is an equivalence.
* `F` induces an equivalence on the fibers over `⟨1⟩`.
* `F` induces an equivalence on the fiber over each object of `O` over `⟨1⟩`. -/
theorem IsInfinityOperad.categoricalEquivalences_tfae (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hpr : IsInfinityOperad (p ≫ r))
    (hq : IsCocartesianFibration q) (hqr : IsInfinityOperad (q ≫ r)) (w : F ≫ q = p)
    (w' : F ≫ q ≫ r = p ≫ r)
    (hF : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)) :
    [categoricalEquivalences F,
      categoricalEquivalences (baseChangeMap w' (SSet.const (ComposableArrows.mk₀
        (FinitePointed.obj 1)) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})),
      ∀ T : O _⦋0⦌, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        categoricalEquivalences
          (baseChangeMap w (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O))].TFAE := by
  let one : FinitePointed.{u} := FinitePointed.obj 1
  let U : nerveFiber (p ≫ r) one ⟶ nerveFiber (q ≫ r) one := baseChangeMap w' _
  have hU : U ≫ nerveFiberι (q ≫ r) one = nerveFiberι (p ≫ r) one ≫ F := baseChangeMap_fst w' _
  obtain ⟨p₁, sp⟩ := exists_isPullback_nerveFiber r p one
  obtain ⟨q₁, sq⟩ := exists_isPullback_nerveFiber r q one
  have hU' : U ≫ q₁ = p₁ := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, ← sq.w, ← sp.w, reassoc_of% hU, w]
  have ip := hp.quasicategoryIsofibrations
  have iq := hq.quasicategoryIsofibrations
  tfae_have 1 → 2 := fun h ↦ categoricalEquivalences_of_isPullback ip iq w h sp sq hU' hU
  tfae_have 2 → 3 := fun h T hT ↦ by
    obtain ⟨t, ht⟩ := exists_nerveFiber_vertex hT
    have ht' : SSet.const t ≫ nerveFiberι r one = (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O) := by
      rw [SSet.const_comp, ht]
    have h₁ {Z : SSet.{u}} {z : Z ⟶ O} {Z' : SSet.{u}} {j : Z' ⟶ Z} {z' : Z' ⟶ nerveFiber r one}
        (s : IsPullback j z' z (nerveFiberι r one)) : ∃ l : strictFiber z T ⟶ Z',
          l ≫ j = pullback.fst _ _ ∧ IsPullback l (pullback.snd _ _) z' (SSet.const t) := by
      have e : pullback.fst z (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O) ≫ z =
          (pullback.snd _ _ ≫ SSet.const t) ≫ nerveFiberι r one := by
        rw [Category.assoc, ht', pullback.condition]
      refine ⟨s.lift _ _ e, s.lift_fst _ _ e, IsPullback.of_right ?_ (s.lift_snd _ _ e) s⟩
      rw [s.lift_fst, ht']
      exact IsPullback.of_hasPullback _ _
    obtain ⟨l, hl, sl⟩ := h₁ sp
    obtain ⟨m, hm, sm⟩ := h₁ sq
    refine categoricalEquivalences_of_isPullback
      (quasicategory_and_isofibration_of_isPullback sp ip).2
      (quasicategory_and_isofibration_of_isPullback sq iq).2 hU' h sl sm
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, hm, baseChangeMap_fst, Category.assoc, hU, reassoc_of% hl]
    · rw [Category.assoc, sm.w, Category.assoc, hU', sl.w, ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  tfae_have 3 → 1 := fun h ↦ categoricalEquivalences_of_forall_fiber hp hq w hF
    (hr.categoricalEquivalences_baseChangeMap hp hpr hq hqr w hF h)
  tfae_finish

end HigherAlgebra.Operad
