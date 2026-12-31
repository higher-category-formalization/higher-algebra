module

public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.WeakContractibility
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import HigherAlgebra.ModelCategory.SliceBaseChange
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter3.ContravariantKanSliceComparison
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Detecting weak equivalences on vertex fibers

Consider a map of simplicial sets over a Kan complex. Suppose on each side
that all strict vertex fibers compute homotopy fibers in the Kan–Quillen model
structure. Then the map is a weak homotopy equivalence exactly when every
induced map of strict fibers is one. Taking the target to be the base gives
the corresponding test for a single family by weak contractibility of its fibers.

These are the two fiber tests used in HA 2.3.3.16 and 2.3.3.14 respectively.
We use fibrant replacements over the base and compare their strict fibers to
the original ones via the given homotopy pullback squares.
-/

open CategoryTheory Limits SSet HigherToposTheory HomotopicalAlgebra
open LeanFormalizations.Quasicategories (vertexFiberMap vertexFiberMap_comp)
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

attribute [local instance] kanQuillenModelCategory ModelCategory.over

variable {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}

private theorem fibrantOver (p : X ⟶ B) [Fibration p] : IsFibrant (Over.mk p) :=
  (isFibrant_iff_of_isTerminal (Over.homMk p (Category.comp_id _) :
    Over.mk p ⟶ Over.mk (𝟙 B)) Over.mkIdTerminal).2
      ((fibrations_over_iff _ _).2 (show Fibration p from inferInstance))

/-- For Kan fibrations, pullback preserves weak equivalences by the slice Quillen
adjunction. For the converse, apply the pointwise criterion for right fibrations. -/
private theorem fiberTestOfFibrations [Fibration p] [Fibration q] (f : X ⟶ Y)
    (w : f ≫ q = p) :
    WeakEquivalence f ↔ ∀ x : B _⦋0⦌,
      WeakEquivalence (vertexFiberMap p q f w (SSet.const x)) := by
  let g : Over.mk p ⟶ Over.mk q := Over.homMk f w
  constructor
  · intro hf x
    have := fibrantOver p
    have := fibrantOver q
    have : WeakEquivalence g := (weakEquivalences_over_iff _ g).2 hf
    let v : (Δ[0] : SSet.{u}) ⟶ B := SSet.const x
    have hv := (isQuillenAdjunction_mapPullbackAdj v).map_fibrant_weakEquivalence g
    exact (weakEquivalences_over_iff _ _).1 hv
  · intro h
    apply (weakEquivalence_iff _).2
    apply simplicialGeometricWeakEquivalences_of_contravariantHEquivalences g
    refine contravariantHEquivalences_of_rightFibrationPointwiseEquivalence g
      ((isRightFibration_iff_rightFibrations p).mp (isRightFibration_of_fibration inferInstance))
      ((isRightFibration_iff_rightFibrations q).mp (isRightFibration_of_fibration inferInstance)) ?_
    intro v
    have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
    have : (pullback p v).KanComplex := isFibrant_of_fibration (pullback.snd p v)
    have : (pullback q v).KanComplex := isFibrant_of_fibration (pullback.snd q v)
    have hv : WeakEquivalence (vertexFiberMap p q f w v) := by
      have eq : SSet.const (SSet.yonedaEquiv v) = v :=
        (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv.symm_apply_apply v)
      exact eq ▸ h (SSet.yonedaEquiv v)
    apply (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan
      (vertexFiberMap p q f w v)).mp
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
      ((weakEquivalence_iff _).mp hv)

variable [B.KanComplex]

/-- A replacement in the slice induces a weak equivalence of strict fibers
when the original fiber square was a homotopy pullback. -/
private theorem fiberReplacement {E : SSet.{u}} {r : E ⟶ B} [Fibration r] (i : X ⟶ E)
    (hi : i ≫ r = p) [WeakEquivalence i] (v : (Δ[0] : SSet.{u}) ⟶ B)
    (h : IsHomotopyPullback (IsPullback.of_hasPullback p v).toCommSq) :
    WeakEquivalence (vertexFiberMap p r i hi v) := by
  -- Resolve the vertex over B as well. Its new leg is a fibration,
  -- so the two replacements give a fibrant cospan.
  let V := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) v
  have hv : WeakEquivalence V.i := (weakEquivalence_iff _).2 V.hi.2
  let R : FibrantCospanResolution p v :=
    { base := B, left := E, right := V.Z, f := r, g := V.p
      k := 𝟙 B, i := i, j := V.i
      i_f := hi.trans (Category.comp_id _).symm
      j_g := V.fac.trans (Category.comp_id _).symm
      fibrant_base := inferInstance
      fibration_f := inferInstance, fibration_g := (fibration_iff _).2 V.hp
      weakEquivalence_k := inferInstance
      weakEquivalence_i := inferInstance, weakEquivalence_j := hv }
  -- The comparison factors through the strict fiber of r. The second
  -- map is a weak equivalence by right properness.
  let a : pullback r v ⟶ pullback r V.p := pullback.lift (pullback.fst r v)
    (pullback.snd r v ≫ V.i) (by rw [Category.assoc, V.fac, pullback.condition])
  have ha : IsPullback a (pullback.snd r v) (pullback.snd r V.p) V.i := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback r V.p)
    simpa only [a, pullback.lift_fst, V.fac] using IsPullback.of_hasPullback r v
  have : WeakEquivalence a :=
    (isRightProper_iff SSet.{u}).1 KanModelStructure.rightProper ha.flip inferInstance hv
  have he : R.comparison (IsPullback.of_hasPullback p v).toCommSq =
      vertexFiberMap p r i hi v ≫ a := by
    apply pullback.hom_ext
    · refine (R.comparison_fst _).trans ?_
      simp only [a, vertexFiberMap, R, Category.assoc, pullback.lift_fst]
    · refine (R.comparison_snd _).trans ?_
      simp only [a, vertexFiberMap, R, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  have hw := (isHomotopyPullback_iff _ R).mp h
  rw [he, weakEquivalence_postcomp_iff] at hw
  exact hw

private theorem weakEquivalenceAcrossSquare {A C D E : SSet.{u}} {a : A ⟶ C} {b : D ⟶ E}
    {i : A ⟶ D} {j : C ⟶ E} [WeakEquivalence i] [WeakEquivalence j]
    (h : a ≫ j = i ≫ b) : WeakEquivalence a ↔ WeakEquivalence b := by
  rw [← weakEquivalence_postcomp_iff a j, h, weakEquivalence_precomp_iff]

/-- For a map over a Kan base, assume that every strict vertex fiber of each
projection computes the corresponding Kan–Quillen homotopy fiber. Then the map
is a weak homotopy equivalence if and only if all its maps on strict fibers are.
In HA 2.3.3.16 the common base is the nerve of the groupoid of tuples. -/
public theorem geometricWeakEquivalence_iff_vertexFiberMap (f : X ⟶ Y) (w : f ≫ q = p)
    (hp : ∀ x : B _⦋0⦌, IsHomotopyPullback
      (IsPullback.of_hasPullback p (SSet.const x : Δ[0] ⟶ B)).toCommSq)
    (hq : ∀ x : B _⦋0⦌, IsHomotopyPullback
      (IsPullback.of_hasPullback q (SSet.const x : Δ[0] ⟶ B)).toCommSq) :
    simplicialGeometricWeakEquivalences f ↔ ∀ x : B _⦋0⦌,
      simplicialGeometricWeakEquivalences (vertexFiberMap p q f w (SSet.const x)) := by
  let P := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) p
  let Q := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) q
  have : Fibration P.p := (fibration_iff _).2 P.hp
  have : Fibration Q.p := (fibration_iff _).2 Q.hp
  obtain ⟨hi₁, hi₂⟩ := (mem_trivialCofibrations_iff _).mp P.hi
  have : WeakEquivalence Q.i := (weakEquivalence_iff _).2 Q.hi.2
  -- The lift gives a map of fibrant replacements over B.
  let sq : CommSq (f ≫ Q.i) P.i Q.p P.p :=
    ⟨by rw [Category.assoc, Q.fac, P.fac, w]⟩
  have total : WeakEquivalence f ↔ WeakEquivalence sq.lift :=
    weakEquivalenceAcrossSquare sq.fac_left.symm
  refine (weakEquivalence_iff f).symm.trans (total.trans
    ((fiberTestOfFibrations sq.lift sq.fac_right).trans (forall_congr' fun x => ?_)))
  let v : (Δ[0] : SSet.{u}) ⟶ B := SSet.const x
  have := fiberReplacement P.i P.fac v (hp x)
  have := fiberReplacement Q.i Q.fac v (hq x)
  have natural :
      vertexFiberMap p q f w v ≫ vertexFiberMap q Q.p Q.i Q.fac v =
        vertexFiberMap p P.p P.i P.fac v ≫ vertexFiberMap P.p Q.p sq.lift sq.fac_right v := by
    rw [vertexFiberMap_comp, vertexFiberMap_comp]
    congr 1
    exact sq.fac_left.symm
  exact (weakEquivalenceAcrossSquare natural).symm.trans (weakEquivalence_iff _)

/-- For a projection whose strict vertex squares are homotopy pullbacks, the
weak-equivalence test reduces to weak contractibility of all fibers. This is
the single-family case used in HA 2.3.3.14. -/
public theorem geometricWeakEquivalence_iff_weaklyContractible_fibers
    (hp : ∀ x : B _⦋0⦌, IsHomotopyPullback
      (IsPullback.of_hasPullback p (SSet.const x : Δ[0] ⟶ B)).toCommSq) :
    simplicialGeometricWeakEquivalences p ↔
      ∀ x : B _⦋0⦌, IsWeaklyContractible (pullback p (SSet.const x : Δ[0] ⟶ B)) := by
  have hid (x : B _⦋0⦌) : IsHomotopyPullback
      (IsPullback.of_hasPullback (𝟙 B) (SSet.const x : Δ[0] ⟶ B)).toCommSq :=
    isHomotopyPullback_of_isPullback (IsPullback.of_hasPullback (𝟙 B) (SSet.const x : Δ[0] ⟶ B))
      (.inr KanModelStructure.rightProper)
  refine (geometricWeakEquivalence_iff_vertexFiberMap p (Category.comp_id _) hp hid).trans
    (forall_congr' fun x => ?_)
  let v : (Δ[0] : SSet.{u}) ⟶ B := SSet.const x
  let g := vertexFiberMap p (𝟙 B) p (Category.comp_id _) v
  have eq : g ≫ pullback.snd (𝟙 B) v = stdSimplex.isTerminalObj₀.from (pullback p v) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine (weakEquivalence_iff g).symm.trans ?_
  rw [← weakEquivalence_postcomp_iff g (pullback.snd (𝟙 B) v), eq]
  exact weakEquivalence_iff _

end HigherAlgebra.SimplicialSet
