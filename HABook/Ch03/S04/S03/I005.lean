module

public import HASpec.Ch03.S04.S03.I005
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherAlgebra.Module.ModuleGeneralizedOperad
import HigherAlgebra.Module.OperadicModuleLimits
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.Generalized.ContractibleZero
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitFamilies
import HigherAlgebra.Quasicategory.RelativeLimitFiber
import HigherToposTheory.Chapter2.BifibrationStrictFibers
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Module
open HigherAlgebra.Module.OperadicModuleTildeAlgebras HigherAlgebra.Operad
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen (IsFlat)
open HigherAlgebra.Quasicategory HigherToposTheory.SimplicialMap
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram IsLimitDiagram)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open Limits MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HABook

-- Only preservation under base change is needed. Compare lifts over the same algebra
-- cone to recover the converse after evaluation.
private theorem limitsOverFixedSource {K M N A B C O : SSet.{u}}
    [A.Quasicategory] [C.Quasicategory] [O.Quasicategory]
    {ψ : M ⟶ B} [InnerFibration ψ] {ψX : N ⟶ A} {i : N ⟶ M} {b : A ⟶ B}
    (sq : IsPullback i ψX ψ b) {q : C ⟶ O} [InnerFibration q] (δ : M ⟶ C)
    {p : K ⟶ N} {p₀ : simplicialLeftCone K ⟶ A}
    (hp : simplicialLeftConeDiagram.app K ≫ p₀ = p ≫ ψX)
    (hex : ∃ g : simplicialLeftCone K ⟶ M, simplicialLeftConeDiagram.app K ≫ g = p ≫ i ∧
      g ≫ ψ = p₀ ≫ b ∧ IsRelativeLimitDiagram q (g ≫ δ))
    (hiff : ∀ g : simplicialLeftCone K ⟶ M, simplicialLeftConeDiagram.app K ≫ g = p ≫ i →
      g ≫ ψ = p₀ ≫ b → (IsRelativeLimitDiagram ψ g ↔ IsRelativeLimitDiagram q (g ≫ δ))) :
    (∃ f : simplicialLeftCone K ⟶ N, simplicialLeftConeDiagram.app K ≫ f = p ∧
      f ≫ ψX = p₀ ∧ IsRelativeLimitDiagram ψX f) ∧
    ∀ f : simplicialLeftCone K ⟶ N, simplicialLeftConeDiagram.app K ≫ f = p →
      f ≫ ψX = p₀ → (IsRelativeLimitDiagram ψX f ↔ IsRelativeLimitDiagram q (f ≫ i ≫ δ)) := by
  let : InnerFibration ψX := ⟨innerFibrations.of_isPullback sq (mem_innerFibrations ψ)⟩
  let : N.Quasicategory := quasicategory_of_innerFibration ψX
  obtain ⟨g, hg, hg₀, hgδ⟩ := hex
  let l := sq.lift g p₀ hg₀
  have li : l ≫ i = g := sq.lift_fst _ _ _
  have lψ : l ≫ ψX = p₀ := sq.lift_snd _ _ _
  have hl : simplicialLeftConeDiagram.app K ≫ l = p := by
    apply sq.hom_ext
    · rw [Category.assoc, li, hg]
    · rw [Category.assoc, lψ, hp]
  have hlim : IsRelativeLimitDiagram ψX l := by
    apply isRelativeLimitDiagram_of_isPullback sq
    rw [li]
    exact (hiff g hg hg₀).2 hgδ
  refine ⟨⟨l, hl, lψ, hlim⟩, ?_⟩
  intro f hf hf₀
  constructor
  · intro h
    have e := areHomotopic_of_isRelativeLimitDiagram ψX hlim h (hl.trans hf.symm)
      (lψ.trans hf₀.symm)
    rw [← li, Category.assoc] at hgδ
    exact isRelativeLimitDiagram_of_areHomotopic q hgδ (e.comp_right (i ≫ δ))
  · intro h
    apply isRelativeLimitDiagram_of_isPullback sq
    apply (hiff (f ≫ i) (by rw [← Category.assoc, hf])
      (by rw [Category.assoc, sq.w, ← Category.assoc, hf₀])).2
    rwa [Category.assoc]

/-- Higher Algebra 3.4.3.5. Over a fixed unary object, evaluation detects relative
limits of modules over a prescribed, possibly varying, cone of algebras. -/
public theorem monoidalModuleRelativeLimits : HASpec.monoidalModuleRelativeLimits.{u} := by
  delta HASpec.monoidalModuleRelativeLimits
  intro inert semiInert isNull ρ isInfinityOperad inertEdge semiInertEdge nullEdge
    isOperadMap isOperadCocartesianFibration isFlatFibration O C _ _ r q s v0 v1 ArrO KO K0O e₀ e₁
    e0Null e1Null O₁ isCoherent isPushforward fiberPreservesInert FunOver mapOver Alg evAlg
    hr hcoh hc MMod πM evM hevM hM AAlg πA evA hevA hA ModTilde pAlg θ hθπ hθev
    φAlg hφπ hφev diagO hdiag hdiag0 hdiag1 δMMod ModOC ψ δ hδq X hX ModX ψX CX δX K p p₀ hp hExists
  have hr' : IsInfinityOperad r := hr
  have hq := hr'.1.isOperadFibration_of_isCocartesianFibration hc.1
  have hflat : IsFlat e₀ := fun σ ↦
    (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap e₀ σ).2 (hcoh.2.2.2 σ)
  let : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  let : InnerFibration (Over.mk q).hom := inferInstanceAs (InnerFibration q)
  let : FunOver.Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let : (Alg : SSet.{u}).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  have hsnd : categoricalFibrations (snd (Alg : SSet.{u}) O) :=
    categoricalFibrations.of_isPullback
      (.of_is_product' (tensorProductIsBinaryProduct (Alg : SSet.{u}) O) terminalIsTerminal)
      ((quasicategory_iff_categoricalFibrations_terminal_from (Alg : SSet.{u})).1 inferInstance)
  let : InnerFibration (snd (Alg : SSet.{u}) O) :=
    IsCategoricalFibration.innerFibration ((isCategoricalFibration_iff_categoricalFibrations _).2 hsnd)
  let : ((Alg : SSet.{u}) ⊗ O).Quasicategory := quasicategory_of_innerFibration (snd (Alg : SSet.{u}) O)
  have hψ := moduleOperadFamily (hevM := hevM) (hevA := hevA) hr' hcoh.1
    ((isCategoricalFibration_iff_categoricalFibrations e₀).1 hcoh.2.2.1) hflat hq
    (isInfinityOperad_iff_isGeneralizedOperad.1 hc.2).1 hM hA θ hθπ hθev φAlg hφπ hφev
    (.of_hasPullback θ φAlg)
  let : InnerFibration ψ := IsCategoricalFibration.innerFibration hψ.2.1.2
  let i : ModX ⟶ ModOC := pullback.fst _ _
  let j : CX ⟶ C := pullback.fst _ _
  let b := lift (𝟙 (Alg : SSet.{u})) (SSet.const X)
  have sq : IsPullback i ψX ψ b := HigherToposTheory.isPullback_bifibrationFiberProj ψ X
  have he : δX ≫ j = i ≫ δ := pullback.lift_fst _ _ _
  have hf (c : simplicialLeftCone K ⟶ CX) : IsLimitDiagram c ↔ IsRelativeLimitDiagram q (c ≫ j) :=
    isLimitDiagram_fiber_iff_isRelativeLimitDiagram hc.1 X (.of_hasPullback q _) c
  have hb : p₀ ≫ b ≫ snd (Alg : SSet.{u}) O = SSet.const X := by
    rw [show b ≫ snd (Alg : SSet.{u}) O = SSet.const X from CartesianMonoidalCategory.lift_snd _ _,
      SSet.comp_const]
  have hp' : simplicialLeftConeDiagram.app K ≫ p₀ ≫ b = (p ≫ i) ≫ ψ := by
    rw [← Category.assoc, hp, Category.assoc, ← sq.w, Category.assoc]
  obtain ⟨c, hc₁, hc₂⟩ := hExists
  have hcj : simplicialLeftConeDiagram.app K ≫ c ≫ j = (p ≫ i) ≫ δ := by
    rw [← Category.assoc, hc₁, Category.assoc, he, Category.assoc]
  have hrel := HigherAlgebra.Module.operadicModuleRelativeLimits (hevM := hevM) (hevA := hevA)
    hr' hc.2 hq hcoh.2.1 hcoh.2.2.1 hflat hM hA θ hθπ hθev _ φAlg (snd (Alg : SSet.{u}) O) hφπ
    diagO hdiag (p ≫ i) (p₀ ≫ b) hp' X hX ((Category.assoc _ _ _).trans hb)
    ⟨c ≫ j, hcj,
      by rw [Category.assoc, show j ≫ q = pullback.snd q (SSet.const X : Δ[0] ⟶ O) ≫
        SSet.const X from pullback.condition, Category.assoc, SSet.comp_const, SSet.comp_const, hb],
      (hf c).1 hc₂⟩
  obtain ⟨hex, hiff⟩ := limitsOverFixedSource sq δ hp hrel.1 hrel.2
  refine ⟨hex, fun f h h₀ ↦ ?_⟩
  refine Iff.trans ?_ (hf (f ≫ δX)).symm
  erw [Category.assoc, he]
  exact hiff f h h₀

end HABook
