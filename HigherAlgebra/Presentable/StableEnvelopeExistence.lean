module

public import HigherAlgebra.Presentable.FiberwiseSpectraUniversal
public import HigherAlgebra.Presentable.StableEnvelope
public import HigherToposTheory.Chapter1.EquivalenceCore
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import HigherAlgebra.FiniteSpaces.PointedInduction
import HigherAlgebra.Presentable.FiberwiseSpectraEnvelope
import HigherAlgebra.Presentable.StableEnvelopeUniqueness
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Existence and uniqueness of stable envelopes of presentable fibrations

Every presentable fibration `p : X ⟶ S` of ∞-categories has a stable envelope `u` with the following
properties.

* Let `q : E ⟶ S` be a presentable fibration with stable fibers. Composition with `u` is a trivial
  Kan fibration between the cores of the ∞-categories of maps over `S` that preserve Cartesian edges
  and have a left adjoint on each fiber.
* Every stable envelope `v` of `p` factors strictly through `u`, and the first factor is a
  categorical equivalence.

The stable envelope `u` is the evaluation of the spectrum objects in the fibers of `p` at a
zero-sphere.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Quasicategory HigherAlgebra.Spectra
open HigherToposTheory.PresentableFibrations (IsPresentableFibration strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (IsStableQuasicategory
  rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

variable {E X Y S : SSet.{u + 1}} {q : E ⟶ S} {p : X ⟶ S}

/-- Composition with a categorical fibration `v` over `S` is a categorical fibration between the
∞-categories of maps that preserve Cartesian edges and have left adjoints on the fibers. -/
private theorem quasicategoryIsofibrations_rightAdjointsOver [X.Quasicategory] [Y.Quasicategory]
    [S.Quasicategory] (hp : IsPresentableFibration.{u, u + 1} p)
    (hq : IsPresentableFibration.{u, u + 1} q) {r : Y ⟶ S}
    (hr : IsPresentableFibration.{u, u + 1} r) {v : Y ⟶ X} (w : v ≫ p = r)
    (hv : IsCategoricalFibration v)
    {ψ : (rightAdjointsOver q r : SSet.{u + 1}) ⟶ (rightAdjointsOver q p : SSet.{u + 1})}
    (hψ : ψ ≫ mapsOverInclusion q p _ = mapsOverInclusion q r _ ≫ (ihom E).map v) :
    quasicategoryIsofibrations ψ := by
  subst w
  have := hp.innerFibration
  have := hr.innerFibration
  have : InnerFibration (Over.mk p).hom := ‹InnerFibration p›
  have : InnerFibration (Over.mk (v ≫ p)).hom := ‹InnerFibration (v ≫ p)›
  have : (overMappingSpace (Over.mk q) (Over.mk p)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : (overMappingSpace (Over.mk q) (Over.mk (v ≫ p))).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have := isClosedUnderIsomorphisms_isFiberwiseRightAdjoint hr.isCartesian hq.isCartesian
  have := quasicategory_mapsOverSubcomplex q p (IsFiberwiseRightAdjoint q p)
  rw [← SSet.categoricalFibrations_iff_quasicategoryIsofibrations,
    ← SimplicialMap.isCategoricalFibration_iff_categoricalFibrations]
  exact fun {_ _} ↦ isCategoricalFibration_mapsOverSubcomplex hv hψ

/-- Let `q` be a presentable fibration with stable fibers. Composition with the evaluation at a
zero-sphere is a trivial Kan fibration between the cores of the ∞-categories of maps that preserve
Cartesian edges and have left adjoints on the fibers. -/
theorem exists_hasLiftingProperty_equivalenceCore [E.Quasicategory] [X.Quasicategory]
    [S.Quasicategory] (hp : IsPresentableFibration.{u, u + 1} p)
    (hq : IsPresentableFibration.{u, u + 1} q) (hqs : ∀ s, IsStableQuasicategory (strictFiber q s))
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    ∃ ψ : (equivalenceCore (rightAdjointsOver q (fiberwiseSpectra.proj p) : SSet.{u + 1}) :
          SSet.{u + 1}) ⟶ (equivalenceCore (rightAdjointsOver q p : SSet.{u + 1}) : SSet.{u + 1}),
      ψ ≫ (equivalenceCore _).ι ≫ mapsOverInclusion q p _ =
          ((equivalenceCore _).ι ≫ mapsOverInclusion q (fiberwiseSpectra.proj p) _) ≫
            (ihom E).map (fiberwiseSpectra.eval p z.1) ∧
        ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι ψ := by
  obtain ⟨ψ, -, hψ, -, hψe⟩ := exists_categoricalEquivalences_rightAdjointsOver hp hq hqs z
  have hσ := fiberwiseSpectra.isPresentableFibration_proj hp
  have := hp.innerFibration
  have := hσ.innerFibration
  have := quasicategory_of_innerFibration (fiberwiseSpectra.proj p)
  have := quasicategory_mapsOverSubcomplex q p (IsFiberwiseRightAdjoint q p)
  have hψ' : ψ ≫ mapsOverInclusion q p _ = mapsOverInclusion q (fiberwiseSpectra.proj p) _ ≫
      (ihom E).map (fiberwiseSpectra.eval p z.1) := by
    apply uncurry_injective
    rw [uncurry_comp_mapsOverInclusion, hψ, uncurry_natural_right, mapsOverFamily]
  have hf := quasicategoryIsofibrations_rightAdjointsOver hp hq hσ
    (fiberwiseSubdiagrams.eval_comp z.1) (isStableEnvelopeOfFibration_eval hp z).1 hψ'
  refine ⟨equivalenceCoreMap ψ, ?_, fun n ↦
    rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences hf hψe _
      (MorphismProperty.monomorphisms.infer_property _)⟩
  rw [← Category.assoc, equivalenceCoreMap_ι, Category.assoc, hψ', Category.assoc]

/-- Every stable envelope of `p` factors strictly through the evaluation of the spectrum objects in
the fibers of `p` at a zero-sphere, and the first factor is a categorical equivalence. -/
theorem IsStableEnvelopeOfFibration.exists_comp_eval_eq [E.Quasicategory] [X.Quasicategory]
    [S.Quasicategory] (hp : IsPresentableFibration.{u, u + 1} p)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) {v : E ⟶ X}
    (hv : IsStableEnvelopeOfFibration p v) :
    ∃ g : E ⟶ fiberwiseSpectra p, g ≫ fiberwiseSpectra.eval p z.1 = v ∧
      SSet.categoricalEquivalences g := by
  obtain ⟨-, hq, hc, hf⟩ := id hv
  have hv' : IsFiberwiseRightAdjoint (v ≫ p) p v := ⟨rfl, hc, fun s ↦ (hf s).2.2.2.1⟩
  obtain ⟨ψ, τ, hψ, hτψ, -⟩ :=
    exists_categoricalEquivalences_rightAdjointsOver hp hq (fun s ↦ (hf s).2.1) z
  let o : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨b, hb⟩ := exists_whiskerLeft_mapsOverFamily (a := v ≫ p) (p := p)
    (Q := IsFiberwiseRightAdjoint (v ≫ p) p) (T := Δ[0]) (fst _ _ ≫ v)
    (Category.assoc _ _ _) fun t ↦ by simpa using hv'
  have hl {A : SSet.{u + 1}} (k : (Δ[0] : SSet.{u + 1}) ⟶ A) :
      lift (𝟙 E) (SSet.const o) ≫ E ◁ k = lift (𝟙 E) (SSet.const (k.app (op ⦋0⦌) o)) := by
    rw [lift_whiskerLeft, SSet.const_comp]
  let g : E ⟶ fiberwiseSpectra p :=
    lift (𝟙 E) (SSet.const ((b ≫ τ).app (op ⦋0⦌) o)) ≫ mapsOverFamily _ _ _
  have hg : IsFiberwiseRightAdjoint (v ≫ p) (fiberwiseSpectra.proj p) g :=
    prop_mapsOverFamily _
  have hgv : g ≫ fiberwiseSpectra.eval p z.1 = v := by
    rw [Category.assoc, ← hψ, ← hl, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, hτψ, Category.comp_id, hb, lift_fst_assoc, Category.id_comp]
  refine ⟨g, hgv, ?_⟩
  obtain ⟨w, hgc, hga⟩ := hg
  refine categoricalEquivalences_of_mapOnFibers w hq.isCartesian
    (fiberwiseSpectra.isCartesianFibration_proj hp) hgc fun s ↦ ?_
  have := hp.fiberQuasicategory s
  have := hq.fiberQuasicategory s
  have := fiberwiseSpectra.quasicategory_strictFiber hp s
  refine (isStableEnvelope_fiberEval hp z s).categoricalEquivalences_of_comp_eq (hf s) (hga s)
    (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [Category.assoc, baseChangeMap_fst, reassoc_of% (baseChangeMap_fst w (SSet.const s)), hgv]
  exact (pullback.lift_fst _ _ _).symm

/-- **Existence and uniqueness of stable envelopes.** Every presentable fibration `p` has a stable
envelope `u`. For every presentable fibration `q` with stable fibers, composition with `u` is a
trivial Kan fibration between the cores of the ∞-categories of maps over the base that preserve
Cartesian edges and have a left adjoint on each fiber. Every stable envelope of `p` factors strictly
through `u` by a categorical equivalence. -/
theorem exists_isStableEnvelopeOfFibration [X.Quasicategory] [S.Quasicategory]
    (hp : IsPresentableFibration.{u, u + 1} p) :
    ∃ (X' : SSet.{u + 1}) (_ : X'.Quasicategory) (v : X' ⟶ X), IsStableEnvelopeOfFibration p v ∧
      (∀ (E : SSet.{u + 1}) [E.Quasicategory] (q : E ⟶ S), IsPresentableFibration.{u, u + 1} q →
        (∀ s, IsStableQuasicategory (strictFiber q s)) →
          ∃ ψ : (equivalenceCore (rightAdjointsOver q (v ≫ p) : SSet.{u + 1}) : SSet.{u + 1}) ⟶
              (equivalenceCore (rightAdjointsOver q p : SSet.{u + 1}) : SSet.{u + 1}),
            ψ ≫ (equivalenceCore _).ι ≫ mapsOverInclusion q p _ =
                ((equivalenceCore _).ι ≫ mapsOverInclusion q (v ≫ p) _) ≫ (ihom E).map v ∧
              ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι ψ) ∧
      ∀ (E : SSet.{u + 1}) [E.Quasicategory] (w : E ⟶ X), IsStableEnvelopeOfFibration p w →
        ∃ g : E ⟶ X', g ≫ v = w ∧ SSet.categoricalEquivalences g := by
  obtain ⟨z⟩ := HigherAlgebra.FiniteSpaces.nonempty_zeroSphere.{u}
  have := (fiberwiseSpectra.isPresentableFibration_proj hp).innerFibration
  have w : fiberwiseSpectra.eval p z.1 ≫ p = fiberwiseSpectra.proj p :=
    fiberwiseSubdiagrams.eval_comp z.1
  refine ⟨fiberwiseSpectra p, quasicategory_of_innerFibration (fiberwiseSpectra.proj p),
    fiberwiseSpectra.eval p z.1, isStableEnvelopeOfFibration_eval hp z, fun E _ q hq hqs ↦ ?_,
    fun E _ v hv ↦ hv.exists_comp_eval_eq hp z⟩
  rw [w]
  exact exists_hasLiftingProperty_equivalenceCore hp hq hqs z

end HigherAlgebra.Presentable
