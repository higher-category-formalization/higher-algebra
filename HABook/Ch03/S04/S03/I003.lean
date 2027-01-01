module

public import HASpec.Ch03.S04.S03.I003
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherAlgebra.Module.OperadicModuleLimits
import HigherAlgebra.Quasicategory.PointConeLimits
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Quasicategory.RelativeLimitFamilies
import HigherAlgebra.Quasicategory.RelativeLimitFiber
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Quasicategory
open HigherToposTheory HigherToposTheory.SimplicialMap
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open Limits MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HABook

private theorem cartesianOfEquivalence {C O : SSet.{u}} [O.Quasicategory]
    (q : C ⟶ O) [InnerFibration q] {e : (Δ[1] : SSet.{u}) ⟶ C}
    (h : IsEquivalenceEdge e) : IsCartesianEdge q e := by
  have he := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map q
    (Edge.mk' (SSet.yonedaEquiv e))).1 h).1
  rw [Edge.mk'_edge, Equiv.symm_apply_apply] at he
  exact he

-- The strict fiber over x is also the base change along A → A × O at x.
private theorem moduleFiberSquare {M A O : SSet.{u}} (ψ : M ⟶ A ⊗ O) (x : O _⦋0⦌) :
    let j := pullback.fst (ψ ≫ snd A O) (SSet.const x : Δ[0] ⟶ O)
    IsPullback j (j ≫ ψ ≫ fst A O) ψ (lift (𝟙 A) (SSet.const x)) := by
  intro j
  apply IsPullback.mk'
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, lift_snd, SSet.comp_const]
      exact pullback.condition.trans (SSet.comp_const _ _)
  · intro Z u v h _
    exact pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · intro Z u v h
    refine ⟨pullback.lift u (stdSimplex.isTerminalObj₀.from _) ?_, pullback.lift_fst _ _ _, ?_⟩
    · rw [← Category.assoc, h, Category.assoc, lift_snd, SSet.comp_const, SSet.comp_const]
    · rw [← Category.assoc, show pullback.lift _ _ _ ≫ j = u from pullback.lift_fst _ _ _,
        ← Category.assoc, h, Category.assoc, lift_fst, Category.comp_id]

-- Apply the varying-base limit criterion to point cones, keeping the target fixed.
private theorem moduleFiberPointLimits {M A C O : SSet.{u}} [A.Quasicategory] [O.Quasicategory]
    (ψ : M ⟶ A ⊗ O) [InnerFibration ψ] (q : C ⟶ O) [InnerFibration q]
    (δ : M ⟶ C) (hδ : δ ≫ q = ψ ≫ snd A O) (x : O _⦋0⦌)
    (limits : ∀ (p : (Δ[0] : SSet.{u}) ⟶ M) (b : simplicialLeftCone Δ[0] ⟶ A ⊗ O),
      simplicialLeftConeDiagram.app Δ[0] ≫ b = p ≫ ψ →
      b ≫ snd A O = SSet.const x →
      (∃ c : simplicialLeftCone Δ[0] ⟶ C, simplicialLeftConeDiagram.app Δ[0] ≫ c = p ≫ δ ∧
        c ≫ q = b ≫ snd A O ∧ IsRelativeLimitDiagram q c) →
      (∃ g : simplicialLeftCone Δ[0] ⟶ M, simplicialLeftConeDiagram.app Δ[0] ≫ g = p ∧
        g ≫ ψ = b ∧ IsRelativeLimitDiagram q (g ≫ δ)) ∧
      ∀ g : simplicialLeftCone Δ[0] ⟶ M, simplicialLeftConeDiagram.app Δ[0] ≫ g = p →
        g ≫ ψ = b → (IsRelativeLimitDiagram ψ g ↔ IsRelativeLimitDiagram q (g ≫ δ))) :
    let t : (Δ[0] : SSet.{u}) ⟶ O := SSet.const x
    let j := pullback.fst (ψ ≫ snd A O) t
    let φ := j ≫ ψ ≫ fst A O
    ∀ (d : pullback (ψ ≫ snd A O) t ⟶ pullback q t), d ≫ pullback.fst q t = j ≫ δ →
      IsCartesianFibration φ ∧ ∀ f : (Δ[1] : SSet.{u}) ⟶ pullback (ψ ≫ snd A O) t,
        IsCartesianEdge φ f ↔ IsEquivalenceEdge (f ≫ d) := by
  intro t j φ d hd
  have : C.Quasicategory := quasicategory_of_innerFibration q
  let a : A ⟶ A ⊗ O := lift (𝟙 A) (SSet.const x)
  have sq : IsPullback j φ ψ a := moduleFiberSquare ψ x
  have : InnerFibration φ := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations ψ))
  have : InnerFibration (pullback.snd q t) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (.of_hasPullback q t) (mem_innerFibrations q))
  have : (pullback q t).Quasicategory := quasicategory_of_innerFibration (pullback.snd q t)
  have : (pullback (ψ ≫ snd A O) t).Quasicategory := quasicategory_of_innerFibration φ
  let i : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone Δ[0] := simplicialLeftConeDiagram.app (Δ[0] : SSet.{u})
  let J : simplicialLeftCone (Δ[0] : SSet.{u}) ≅ Δ[1] := simplicialJoinStdIso.{u} 0 0
  have hi : i ≫ J.hom = stdSimplex.δ (0 : Fin 2) :=
    (Iso.eq_comp_inv _).1 stdSimplex_δ_zero_joinStdIso_inv.symm
  have cones (y : Δ[0] ⟶ pullback (ψ ≫ snd A O) t) (b : simplicialLeftCone Δ[0] ⟶ A)
      (hy : i ≫ b = y ≫ φ) :
      (∃ g : simplicialLeftCone Δ[0] ⟶ pullback (ψ ≫ snd A O) t, i ≫ g = y ∧
        g ≫ φ = b ∧ IsRelativeLimitDiagram φ g ∧ IsRelativeLimitDiagram q (g ≫ j ≫ δ)) ∧
      ∀ g : simplicialLeftCone Δ[0] ⟶ pullback (ψ ≫ snd A O) t, i ≫ g = y → g ≫ φ = b →
        IsRelativeLimitDiagram q (g ≫ j ≫ δ) → IsRelativeLimitDiagram φ g := by
    have hb : (b ≫ a) ≫ snd A O = SSet.const x := by
      rw [Category.assoc, show a ≫ snd A O = SSet.const x from lift_snd _ _, SSet.comp_const]
    have hp : i ≫ b ≫ a = (y ≫ j) ≫ ψ := by
      rw [← Category.assoc, hy, Category.assoc, ← sq.w, Category.assoc]
    -- The identity at the evaluated target supplies the required relative limit.
    let z := SSet.yonedaEquiv ((y ≫ j) ≫ δ)
    have hz : SSet.const z = (y ≫ j) ≫ δ := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hqz : (SSet.const z : Δ[0] ⟶ C) ≫ q = SSet.const x := by
      rw [hz, Category.assoc, hδ, ← Category.assoc, ← hp, Category.assoc, hb, SSet.comp_const]
    obtain ⟨⟨g, hg, hgb, hgl⟩, test⟩ := limits (y ≫ j) (b ≫ a) hp hb
      ⟨J.hom ≫ SSet.const z, by rw [SSet.comp_const, SSet.comp_const, hz],
        by have hh := congrArg ((stdSimplex.isTerminalObj₀.from (simplicialLeftCone Δ[0])) ≫ ·) hqz
           rw [← Category.assoc, SSet.comp_const, SSet.comp_const] at hh
           rw [hb, SSet.comp_const, hh],
        (isRelativeLimitDiagram_iff_isCartesianEdge _ _).2
          (cartesianOfEquivalence q (UniversalToposSheafMorphisms.isEquivalenceEdge_const z))⟩
    let G := sq.lift g b hgb
    have hGj : G ≫ j = g := sq.lift_fst _ _ _
    have hGφ : G ≫ φ = b := sq.lift_snd _ _ _
    refine ⟨⟨G, sq.hom_ext ?_ ?_, hGφ, ?_, ?_⟩, ?_⟩
    · rw [Category.assoc, hGj, hg]
    · rw [Category.assoc, hGφ, hy]
    · apply isRelativeLimitDiagram_of_isPullback sq
      rw [hGj]
      exact (test g hg hgb).2 hgl
    · rwa [← Category.assoc, hGj]
    · intro w hw hwφ hl
      apply isRelativeLimitDiagram_of_isPullback sq
      apply (test (w ≫ j) (by rw [← Category.assoc, hw])
        (by rw [Category.assoc, sq.w, ← Category.assoc, hwφ])).2
      rwa [Category.assoc]
  refine ⟨⟨‹InnerFibration φ›, fun e y hy ↦ ?_⟩, fun f ↦ ?_⟩
  · obtain ⟨g, hg, hgb, hgl, -⟩ := (cones y (J.hom ≫ e)
      (by rw [← Category.assoc, hi, hy])).1
    refine ⟨J.inv ≫ g, ?_, ?_, (isRelativeLimitDiagram_iff_isCartesianEdge _ _).1 ?_⟩
    · rw [← hi, Category.assoc, J.hom_inv_id_assoc, hg]
    · rw [Category.assoc, hgb, J.inv_hom_id_assoc]
    · change IsRelativeLimitDiagram φ (J.hom ≫ J.inv ≫ g)
      rwa [J.hom_inv_id_assoc]
  · let w := J.hom ≫ f
    obtain ⟨⟨g, hg, hgb, hgl, hl⟩, test⟩ := cones (i ≫ w) (w ≫ φ) (Category.assoc _ _ _).symm
    rw [← isRelativeLimitDiagram_iff_isCartesianEdge, ← isLimitDiagram_iff_isEquivalenceEdge]
    constructor
    · intro hw
      -- Compare with the constructed lift over the same algebra edge and target.
      have h := isRelativeLimitDiagram_of_areHomotopic q hl
        ((areHomotopic_of_isRelativeLimitDiagram φ hgl hw hg hgb).comp_right (j ≫ δ))
      apply (isRelativeLimitDiagram_iff_isLimitDiagram_of_isTerminal
        stdSimplex.isTerminalObj₀ (pullback.snd q t) _).1
      apply isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback q t)
      change IsRelativeLimitDiagram q ((J.hom ≫ f ≫ d) ≫ pullback.fst q t)
      rw [Category.assoc, Category.assoc, hd]
      rw [← Category.assoc J.hom f]
      exact h
    · intro hf
      apply test w rfl rfl
      have he := UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor
        ((isLimitDiagram_iff_isEquivalenceEdge _).1 hf)
        (pullback.fst q t)
      rw [Category.assoc, hd] at he
      rw [show w = J.hom ≫ f from rfl, Category.assoc]
      exact (isRelativeLimitDiagram_iff_isCartesianEdge _ _).2 (cartesianOfEquivalence q he)

open HigherAlgebra.Module HigherAlgebra.Module.OperadicModuleTildeAlgebras HigherAlgebra.Operad
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen (IsFlat)

/-- Higher Algebra 3.4.3.3. Restriction to algebras at a unary object is a Cartesian
fibration, with Cartesian edges detected by equivalences on the underlying objects. -/
public theorem operadicModuleFiberCartesianFibration :
    HASpec.operadicModuleFiberCartesianFibration.{u} := by
  delta HASpec.operadicModuleFiberCartesianFibration
  intro inert semiInert isNull ρ isInfinityOperad inertEdge semiInertEdge nullEdge
    isOperadMap isOperadFibration isFlatFibration O C _ _ r q s v0 v1 ArrO KO K0O e₀ e₁
    e0Null e1Null O₁ isCoherent isPushforward fiberPreservesInert FunOver mapOver Alg evAlg
    hr hcoh hs hq MMod πM evM hevM hM AAlg πA evA hevA hA ModTilde pAlg θ hθπ hθev
    φAlg hφπ _ diagO hdiag hdiag0 hdiag1 δMMod ModOC ψ δ hδq X hX ModX φX CX δX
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
  have hθ := categoricalFibrations_nullArrowRestriction (hevM := hevM) (hevA := hevA) hr
    ((isCategoricalFibration_iff_categoricalFibrations _).1 hcoh.2.2.1) hflat
    ((isCategoricalFibration_iff_categoricalFibrations _).1 hq.2) hM hA pAlg θ hθπ hθev
  have : InnerFibration ψ := IsCategoricalFibration.innerFibration
    ((isCategoricalFibration_iff_categoricalFibrations _).2
      (categoricalFibrations.of_isPullback (.of_hasPullback θ φAlg) hθ))
  refine moduleFiberPointLimits ψ q δ hδq X ?_ δX (pullback.lift_fst _ _ _)
  intro p b hp hb
  exact HigherAlgebra.Module.operadicModuleRelativeLimits (hevM := hevM) (hevA := hevA)
    hr hs hq hcoh.2.1 hcoh.2.2.1 hflat hM hA θ hθπ hθev _ φAlg (snd (Alg : SSet.{u}) O) hφπ
    diagO hdiag p b hp X hX hb

end HABook
