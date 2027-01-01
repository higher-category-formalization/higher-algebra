module

public import HASpec.Ch03.S04.S03.I002
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherAlgebra.Module.OperadicModuleLimits
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitFamilies
import HigherAlgebra.Quasicategory.RelativeLimitFiber
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Module
open HigherAlgebra.Module.OperadicModuleTildeAlgebras HigherAlgebra.Operad
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen (IsFlat)
open HigherToposTheory.SimplicialMap
open HigherAlgebra.Quasicategory
open HigherToposTheory (IsLimitDiagram simplicialLeftCone simplicialLeftConeDiagram)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open Limits MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HABook

/-- Restrict a relative limit criterion to a point of the base. Compare arbitrary limiting
cones with the constructed cone inside the fiber before applying evaluation. -/
private theorem fiberLimits {M B C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (ψ : M ⟶ B) [InnerFibration ψ] (b : (Δ[0] : SSet.{u}) ⟶ B)
    (δ : M ⟶ C) (q : C ⟶ O) [InnerFibration q] (p : K ⟶ pullback ψ b) :
    let j := pullback.fst ψ b
    let ℓ := simplicialLeftConeDiagram.app K
    let p₀ := stdSimplex.isTerminalObj₀.from (simplicialLeftCone K) ≫ b
    ((∃ g : simplicialLeftCone K ⟶ M, ℓ ≫ g = p ≫ j ∧ g ≫ ψ = p₀ ∧
        IsRelativeLimitDiagram q (g ≫ δ)) ∧
      ∀ g : simplicialLeftCone K ⟶ M, ℓ ≫ g = p ≫ j → g ≫ ψ = p₀ →
        (IsRelativeLimitDiagram ψ g ↔ IsRelativeLimitDiagram q (g ≫ δ))) →
    (∃ c : simplicialLeftCone K ⟶ pullback ψ b, ℓ ≫ c = p ∧
      IsRelativeLimitDiagram q (c ≫ j ≫ δ)) ∧
    ∀ c : simplicialLeftCone K ⟶ pullback ψ b, ℓ ≫ c = p →
      (IsLimitDiagram c ↔ IsRelativeLimitDiagram q (c ≫ j ≫ δ)) := by
  intro j ℓ p₀ h
  obtain ⟨⟨g, hg, hb, hl⟩, test⟩ := h
  let t := pullback.snd ψ b
  have sq : IsPullback j t ψ b := .of_hasPullback _ _
  let : InnerFibration t := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations ψ))
  let : (pullback ψ b).Quasicategory := quasicategory_of_innerFibration t
  have detect (c : simplicialLeftCone K ⟶ pullback ψ b) (hc : ℓ ≫ c = p)
      (hδ : IsRelativeLimitDiagram q (c ≫ j ≫ δ)) : IsLimitDiagram c := by
    apply (isRelativeLimitDiagram_iff_isLimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ t c).1
    apply isRelativeLimitDiagram_of_isPullback sq
    have hbase : (c ≫ j) ≫ ψ = p₀ := by
      rw [Category.assoc, sq.w, ← Category.assoc]
      exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    apply (test _ (by rw [← Category.assoc, hc]) hbase).2
    rwa [Category.assoc]
  let G : simplicialLeftCone K ⟶ pullback ψ b :=
    pullback.lift g (stdSimplex.isTerminalObj₀.from _) hb
  have hGj : G ≫ j = g := pullback.lift_fst _ _ _
  have hG : ℓ ≫ G = p := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (ℓ ≫ ·) hGj).trans hg)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hGδ : IsRelativeLimitDiagram q (G ≫ j ≫ δ) := by rwa [← Category.assoc, hGj]
  refine ⟨⟨G, hG, hGδ⟩, fun c hc ↦ ⟨fun hlim ↦ ?_, detect c hc⟩⟩
  apply isRelativeLimitDiagram_of_areHomotopic q hGδ
  exact ((detect G hG hGδ).areHomotopic hlim (by
    change HigherToposTheory.AreHomotopic (ℓ ≫ G) (ℓ ≫ c)
    rw [hG, hc]
    exact .refl _)).comp_right (j ≫ δ)

/-- Higher Algebra 3.4.3.2. Limits in the module fiber over a fixed algebra and unary object
are detected by relative limits of the underlying objects, when such a cone exists. -/
public theorem operadicModuleFiberLimits : HASpec.operadicModuleFiberLimits.{u} := by
  delta HASpec.operadicModuleFiberLimits
  intro inert semiInert isNull ρ isInfinityOperad inertEdge semiInertEdge nullEdge
    isOperadMap isOperadFibration isFlatFibration O C _ _ r q s v0 v1 ArrO KO K0O e₀ e₁
    e0Null e1Null O₁ isCoherent isPushforward fiberPreservesInert FunOver mapOver Alg evAlg
    hr hcoh hs hq MMod πM evM hevM hM AAlg πA evA hevA hA ModTilde pAlg θ hθπ hθev
    φAlg hφπ _ diagO hdiag hdiag0 hdiag1 δMMod ModOC ψ δ hδq A X hX
    ModAX CX incCX δAX δAXFib K p hExists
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
  have hθ := categoricalFibrations_nullArrowRestriction (hevM := hevM) (hevA := hevA)
    hr ((isCategoricalFibration_iff_categoricalFibrations _).1 hcoh.2.2.1) hflat
    ((isCategoricalFibration_iff_categoricalFibrations _).1 hq.2) hM hA pAlg θ hθπ hθev
  let : InnerFibration ψ := IsCategoricalFibration.innerFibration
    ((isCategoricalFibration_iff_categoricalFibrations _).2
      (categoricalFibrations.of_isPullback (.of_hasPullback θ φAlg) hθ))
  let b := lift (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (Alg : SSet.{u}))
    (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)
  let j := pullback.fst ψ b
  let ℓ := simplicialLeftConeDiagram.app K
  let t := stdSimplex.isTerminalObj₀.from (simplicialLeftCone K)
  have hp : ℓ ≫ t ≫ b = (p ≫ j) ≫ ψ := by
    rw [Category.assoc p, show j ≫ ψ = pullback.snd ψ b ≫ b from pullback.condition,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hx : (t ≫ b) ≫ snd (Alg : SSet.{u}) O = SSet.const X := by
    rw [Category.assoc, show b ≫ snd _ _ = SSet.const X from lift_snd _ _, SSet.comp_const]
  apply fiberLimits ψ b δ q p
  apply HigherAlgebra.Module.operadicModuleRelativeLimits (hevM := hevM) (hevA := hevA)
    hr hs hq hcoh.2.1 hcoh.2.2.1 hflat hM hA θ hθπ hθev _ φAlg (snd (Alg : SSet.{u}) O) hφπ
    diagO hdiag (p ≫ j) (t ≫ b) hp X hX hx
  obtain ⟨c, hc, hl⟩ := hExists
  refine ⟨c ≫ incCX, ?_, ?_, hl⟩
  · have he : δAXFib ≫ incCX = j ≫ δ := pullback.lift_fst _ _ _
    rw [← Category.assoc, hc, Category.assoc, he]
    exact (Category.assoc p j δ).symm
  · have he : incCX ≫ q = pullback.snd q (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫
        SSet.const X := pullback.condition
    rw [Category.assoc, he, hx, SSet.comp_const, SSet.comp_const]

end HABook
