module

public import HASpec.Ch03.S04.S03.I006
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherAlgebra.Module.OperadicModuleLimits
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitFiber
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.UniversalColimits

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
open HigherAlgebra.Quasicategory
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen (IsFlat)
open HigherToposTheory (IsCocartesianFibration IsLimitDiagram simplicialLeftCone
  simplicialLeftConeDiagram)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap
open Limits MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HABook

-- Apply the relative criterion over the fixed base point, then compare limits in its fiber.
private theorem limitsInModuleFiber {M B C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {ψ : M ⟶ B} [InnerFibration ψ] {q : C ⟶ O} [InnerFibration q]
    (hq : IsCocartesianFibration q) (δ : M ⟶ C) (b : (Δ[0] : SSet.{u}) ⟶ B)
    (x : O _⦋0⦌) (F : pullback ψ b ⟶ pullback q (SSet.const x : Δ[0] ⟶ O))
    (hF : F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ δ)
    (hK : ∀ d : K ⟶ pullback q (SSet.const x : Δ[0] ⟶ O), ∃ c : simplicialLeftCone K ⟶ _,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c)
    (hLift : ∀ (p : K ⟶ M) (p₀ : simplicialLeftCone K ⟶ B),
      simplicialLeftConeDiagram.app K ≫ p₀ = p ≫ ψ →
      p₀ = stdSimplex.isTerminalObj₀.from _ ≫ b →
      (∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c = p ≫ δ ∧
        c ≫ q = SSet.const x ∧ IsRelativeLimitDiagram q c) →
      (∃ g : simplicialLeftCone K ⟶ M, simplicialLeftConeDiagram.app K ≫ g = p ∧
        g ≫ ψ = p₀ ∧ IsRelativeLimitDiagram q (g ≫ δ)) ∧
      ∀ g : simplicialLeftCone K ⟶ M, simplicialLeftConeDiagram.app K ≫ g = p →
        g ≫ ψ = p₀ → (IsRelativeLimitDiagram ψ g ↔ IsRelativeLimitDiagram q (g ≫ δ))) :
    (∀ d : K ⟶ pullback ψ b, ∃ c : simplicialLeftCone K ⟶ pullback ψ b,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c) ∧
    (∀ p : simplicialLeftCone K ⟶ pullback ψ b, IsLimitDiagram p ↔ IsLimitDiagram (p ≫ F)) := by
  let t : simplicialLeftCone K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have eval (c : simplicialLeftCone K ⟶ pullback ψ b) :
      IsLimitDiagram (c ≫ F) ↔ IsRelativeLimitDiagram q (c ≫ pullback.fst _ _ ≫ δ) := by
    refine (isLimitDiagram_fiber_iff_isRelativeLimitDiagram hq x (.of_hasPullback _ _)
      (c ≫ F)).trans ?_
    rw [Category.assoc, hF]
  have over (c : simplicialLeftCone K ⟶ pullback ψ b) :
      (c ≫ pullback.fst _ _) ≫ ψ = t ≫ b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (c ≫ pullback.snd _ _) t]
  have input (d : K ⟶ pullback ψ b) : ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = (d ≫ pullback.fst _ _) ≫ δ ∧
      c ≫ q = SSet.const x ∧ IsRelativeLimitDiagram q c := by
    obtain ⟨c, hc, hl⟩ := hK (d ≫ F)
    refine ⟨c ≫ pullback.fst _ _, ?_, ?_,
      (isLimitDiagram_fiber_iff_isRelativeLimitDiagram hq x (.of_hasPullback _ _) c).1 hl⟩
    · rw [← Category.assoc, hc, Category.assoc, hF, Category.assoc]
    · rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
  have lifts (d : K ⟶ pullback ψ b) :=
    hLift (d ≫ pullback.fst _ _) (t ≫ b) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (simplicialLeftConeDiagram.app K ≫ t)
          (d ≫ pullback.snd _ _)]) rfl (input d)
  have reflect (c : simplicialLeftCone K ⟶ pullback ψ b) (hc : IsLimitDiagram (c ≫ F)) :
      IsLimitDiagram c := by
    apply (isRelativeLimitDiagram_iff_isLimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀
      (pullback.snd _ _) c).1
    apply isRelativeLimitDiagram_of_isPullback (.of_hasPullback _ _)
    apply ((lifts (simplicialLeftConeDiagram.app K ≫ c)).2 _ (Category.assoc _ _ _).symm
      (over c)).2
    rw [Category.assoc]
    exact (eval c).1 hc
  have existsLimit (d : K ⟶ pullback ψ b) : ∃ c : simplicialLeftCone K ⟶ pullback ψ b,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram (c ≫ F) := by
    obtain ⟨g, hg, hb, hl⟩ := (lifts d).1
    refine ⟨pullback.lift g t hb, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _),
      (eval _).2 ?_⟩
    · rw [Category.assoc, pullback.lift_fst, hg]
    · rw [pullback.lift_fst_assoc]
      exact hl
  constructor
  · intro d
    obtain ⟨c, hc, hl⟩ := existsLimit d
    exact ⟨c, hc, reflect c hl⟩
  intro p
  refine ⟨fun hp ↦ ?_, reflect p⟩
  obtain ⟨c, hc, hl⟩ := existsLimit (simplicialLeftConeDiagram.app K ≫ p)
  have : (pullback ψ b).Quasicategory := quasicategory_of_innerFibration (pullback.snd ψ b)
  have : (pullback q (SSet.const x : Δ[0] ⟶ O)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have e := HigherToposTheory.areHomotopic_of_isLimitDiagram_of_areHomotopic_base
    (reflect c hl) hp (hc ▸ .refl _)
  exact (HigherToposTheory.isLimitDiagram_iff_of_areHomotopic (e.comp_right F)).1 hl

/-- Higher Algebra 3.4.3.6. The module fiber over a fixed algebra and unary object admits the
given limits, and evaluation at the identity preserves and reflects them. -/
public theorem monoidalModuleFiberLimits : HASpec.monoidalModuleFiberLimits.{u} := by
  delta HASpec.monoidalModuleFiberLimits
  intro inert semiInert isNull ρ isInfinityOperad inertEdge semiInertEdge nullEdge
    isOperadMap isOperadCocartesianFibration isFlatFibration O C _ _ r q s v0 v1 ArrO KO K0O e₀ e₁
    e0Null e1Null O₁ isCoherent isPushforward fiberPreservesInert FunOver mapOver Alg evAlg
    hr hcoh hq MMod πM evM hevM hM AAlg πA evA hevA hA ModTilde pAlg θ hθπ hθev
    φAlg hφπ _ diagO hdiag hdiag0 hdiag1 δMMod ModOC ψ δ hδq X hX CX K hK A ModAX δAXFib
  have hinert : HasInertLifts r := hr.1
  have hf := hinert.isOperadFibration_of_isCocartesianFibration hq.1
  have hflat : IsFlat e₀ := fun σ ↦
    (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap e₀ σ).2 (hcoh.2.2.2 σ)
  let : InnerFibration q := IsCategoricalFibration.innerFibration hf.2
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
  have hθ := HigherAlgebra.Module.categoricalFibrations_nullArrowRestriction
    (hevM := hevM) (hevA := hevA) hr
    ((isCategoricalFibration_iff_categoricalFibrations _).1 hcoh.2.2.1)
    hflat ((isCategoricalFibration_iff_categoricalFibrations _).1 hf.2) hM hA pAlg θ hθπ hθev
  let : InnerFibration θ :=
    IsCategoricalFibration.innerFibration ((isCategoricalFibration_iff_categoricalFibrations _).2 hθ)
  let : InnerFibration ψ := inferInstanceAs (InnerFibration (pullback.snd θ φAlg))
  refine limitsInModuleFiber hq.1 δ (lift (SSet.const A) (SSet.const X)) X δAXFib
    (pullback.lift_fst _ _ _) hK ?_
  intro p p₀ hp hb hExists
  have hx : p₀ ≫ snd (Alg : SSet.{u}) O = SSet.const X := by
    rw [hb, Category.assoc, lift_snd, SSet.comp_const]
  apply HigherAlgebra.Module.operadicModuleRelativeLimits (hevM := hevM) (hevA := hevA)
    hr hq.2 hf hcoh.2.1 hcoh.2.2.1 hflat hM hA θ hθπ hθev _ φAlg (snd (Alg : SSet.{u}) O)
    hφπ diagO hdiag p p₀ hp X hX hx
  rw [hx]
  exact hExists

end HABook
