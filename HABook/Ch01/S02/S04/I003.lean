module

public import HASpec.Ch01.S02.S04.I003
import HigherAlgebra.DoldKan.SplitMonomorphisms
import HigherAlgebra.FilteredObjects.DoldKanComplex
import HigherAlgebra.FilteredObjects.LayerBoundary
import HigherAlgebra.FilteredObjects.LayerComplex
import HigherAlgebra.FilteredObjects.SkeletalCellColimits
import HigherAlgebra.Pointed.SquareHomotopies
import HigherAlgebra.Stable.AdditiveHomotopyCategory
import HigherAlgebra.Stable.SuspensionUnit

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open AlgebraicTopology.DoldKan (Γ₀)
open HigherAlgebra.DoldKan HigherAlgebra.FilteredObjects HigherAlgebra.GappedObjects
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.Stable
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Remark 1.2.4.3. The cells are left Kan extensions with pointwise cofibers, so
their values at `[n]` are the latching objects and the summands of `X n`. The layers are suspension
cubes of these summands. One diagram contains all cells, and it shows that the boundary map of the
layers is the last face of `X`. This face is the differential of the Dold–Kan complex up to a
sign. -/
theorem doldKanChainComplexes : HASpec.doldKanChainComplexes.{u} := by
  unfold HASpec.doldKanChainComplexes
  intro vertex Stable N along ob ho C _ hS
  have hS : IsStable C := by
    refine ⟨hS.1, fun f ↦ ?_, fun σ hσ ↦ ?_⟩
    · obtain ⟨⟨σ, h₁, h₂, h₃⟩, τ, h₄, h₅, h₆⟩ := hS.2.1 f
      exact ⟨⟨σ, ⟨h₁, h₂⟩, h₃⟩, τ, ⟨h₄, h₅⟩, h₆⟩
    · exact ⟨fun h ↦ ⟨hσ, (hS.2.2 σ hσ).1 h.2⟩, fun h ↦ ⟨hσ, (hS.2.2 σ hσ).2 h.2⟩⟩
  intro hC LeftKan Class Value Component ConstantOn corners squareOf Δop Aug empty incl degree _ _ X
  have hΓ : (Γ₀ : ChainComplex C.HomotopyCategory ℕ ⥤ SimplicialObject _).IsEquivalence :=
    isEquivalence_gamma_of_hasCokernel fun s _ ↦ hS.hasCokernel_of_isSplitMono s
  refine ⟨⟨Γ₀.objPreimage (ho X), ⟨Γ₀.objObjPreimageIso _⟩⟩, fun K φ ↦ ?_⟩
  intro π IsCokernel Sur sur whole Proper IsLatching
  let sp := (AlgebraicTopology.DoldKan.Γ₀.splitting K).ofIso (Y := homotopySimplicialObject X) φ
  have hπ (n : ℕ) : sp.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) = π n :=
    πSummand_ofIso _ φ _
  have hcok {A B Q : hC} {f : A ⟶ B} {q : B ⟶ Q}
      (h : ∃ w : f ≫ q = 0, Nonempty (IsColimit (CokernelCofork.ofπ q w))) : IsCokernel f q := by
    obtain ⟨w, ⟨h⟩⟩ := h
    refine ⟨w, fun R g hg ↦ ?_⟩
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' h g hg
    exact ⟨l, hl, fun m hm ↦ Cofork.IsColimit.hom_ext h (hm.trans hl.symm)⟩
  refine ⟨fun n ↦ ⟨hS.exists_isLatchingObject X n, fun Λ a ha ↦ ?_⟩, ?_⟩
  · have ha : IsLatchingObject X n Λ a := ha
    refine ⟨ha.exists_comp_eq_id hS sp, hπ n ▸ hcok (ha.exists_isColimit_cokernelCofork hS sp),
      fun σ z q hz hσ h h' ↦ ?_⟩
    have key := ha.existsUnique_iso hS sp (σ := σ) (q := q) ⟨⟨hz, hσ⟩, h, h'⟩
    exact ⟨hcok key.1, hπ n ▸ key.2⟩
  intro Pos Plus j Associated Pos' Plus' j' Associated' next later
  refine ⟨isAssociated_iff_exists hS.1, fun F hF ↦ ?_⟩
  have hF : IsStrictlyAssociated X F := hF
  intro column D Pairs pair corner gapSquare Complex firstRow
  refine ⟨exists_isGappedSequence hS D (hF.isZero hS.1), fun G hG hGD ↦ ?_⟩
  have hG : IsGappedSequence G := hG
  intro layer augUpTo upTo base top apex Z at_ edge right down Low stage low upper squareAt Cell
    Below surTo
  have h₁ (n : ℕ) : IsCofiberSequence (gapSquare G n.zero_le n.le_succ) :=
    hG.isCofiberSequence n.zero_le n.le_succ
  refine ⟨fun n ↦ ⟨exists_isSkeletalCell hS hF n (h₁ n) (ι₀_gapSquare hGD n), fun B hB ↦ ?_⟩, ?_⟩
  · have hB : IsSkeletalCell F n (gapSquare G n.zero_le n.le_succ) B := hB
    intro X'
    obtain ⟨q, hq, -, h⟩ := hB.existsUnique_iso hS hF sp
    exact ⟨hB.smallNerveMap_source_eq hF, hB.isPointwiseLeftKan_source,
      hB.smallNerveMap_target_eq hF, fun a ha ↦ ⟨hB.isIso_smallHom_topArrow hF a ha,
        hB.isZero hF a ha⟩, hB.exists_isLatchingObject hF, ⟨q, hq, hπ n ▸ h⟩,
      hB.isPointwiseLeftKan_inclusionAt hS hF, hB.represents_topArrow_emptyOrdinal⟩
  intro Squares square ZeroCorners Induces s t hs ht susp loop T L powT powL
  have hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1.1, (hs.2 x).1.2, (hs.2 x).2⟩⟩
  have ht : IsLoopSection t :=
    isLoopSection_iff.2 ⟨ht.1, fun x ↦ ⟨(ht.2 x).1.1, (ht.2 x).1.2, (ht.2 x).2⟩⟩
  have hT : (mapHomotopyCategory (suspension s)).IsEquivalence :=
    hS.isEquivalence_mapHomotopyCategory_suspension hs
  obtain ⟨η, hη⟩ := hS.exists_suspensionUnit hs ht
  have hL : (mapHomotopyCategory (loopFunctor t)).IsEquivalence := by
    have := Functor.isEquivalence_of_iso η
    exact Functor.isEquivalence_of_comp_left (mapHomotopyCategory (suspension s))
      (mapHomotopyCategory (loopFunctor t))
  have hat (r : C ⟶ Squares) (Y : C _⦋0⦌) :
      SSet.functionSpaceVertexEquiv _ C (square (r.app _ Y)) = r.app _ Y :=
    Equiv.apply_symm_apply _ _
  have hv (Y : C _⦋0⦌) (a : Fin 2) : vertex (square (s.app _ Y)) a a =
      (evalAtVertex (squareShapeVertex a a) C).app _ (s.app _ Y) :=
    (evalAtVertex_app_functionSpaceVertexEquiv _ _).symm.trans (congrArg _ (hat s Y))
  refine ⟨η, fun x e ↦ ?_, ?_⟩
  · have key := hasSquareMap_id_iff_exists_homotopy (σ := square (s.app _ x))
      (τ := square (t.app _ (susp.app _ x))) (X' := loop.app _ (susp.app _ x))
      (S := susp.app _ x) (φ := e)
    rw [hat, hat] at key
    refine Iff.trans ?_ (key.symm.trans (hη x e))
    refine exists_congr fun N ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [hv x 1]
    rfl
  intro collapse ComplexOf Δn Face face full none vertices position next' Grid Comparison
  have hδ (n : ℕ) (d : mk (layer (n + 1)) ⟶ T.obj (mk (layer n))) :
      Induces (gapSquare G n.le_succ (n + 1).le_succ) (square (s.app _ (layer n))) 0 1
        (y := susp.app _ (layer n)) d ↔
        IsBoundaryMap (layer n) (gapSquare G n.le_succ (n + 1).le_succ) (s.app _ (layer n))
          (S := (suspension s).app _ (layer n)) d := by
    have key := hasSquareMap_iff_exists_homotopy (σ := gapSquare G n.le_succ (n + 1).le_succ)
      (τ := square (s.app _ (layer n))) (X := layer n) (S := layer (n + 1))
      (Y := susp.app _ (layer n)) (θ := d)
    have h₀ : vertex (gapSquare G n.le_succ (n + 1).le_succ) 0 0 = layer n :=
      gapSquare_app G n.le_succ (n + 1).le_succ (0, 0)
    rw [hat] at key
    refine Iff.trans ?_ key.symm
    constructor
    · rintro ⟨M, h, h', h'', e, h₃, he⟩
      exact ⟨M, e, h, h', h₀ ▸ h'', h₃.symm, he⟩
    · rintro ⟨M, e, h, h', h'', h₃, he⟩
      exact ⟨M, h, h', h₀.symm ▸ h'', e, h₃.symm, he⟩
  have hκ (n : ℕ) (κ) : Comparison n κ ↔
      IsLayerComparison s F n (gapSquare G n.zero_le n.le_succ) (π n) κ := by
    constructor
    · rintro ⟨B, H, α, q, g, c, f, h, hB, hH, hq, hg, hc, hf, e⟩
      exact ⟨B, q, g ≫ c.hom, hB, hq, hc, H, α, g, c, f, h, ⟨hH.1, hH.2⟩, hg, rfl, hf, e⟩
    · rintro ⟨B, q, _, hB, hq, hc, H, α, g, c, f, h, hH, hg, rfl, hf, e⟩
      exact ⟨B, H, α, q, g, c, f, h, hB, ⟨hH.1, hH.2⟩, hq, hg, hc, hf, e⟩
  refine ⟨fun n ↦ ?_, fun n κ h ↦ ?_, ?_, fun K' e hK' κ h ↦ ?_⟩
  · simp only [hκ]
    exact hπ n ▸ existsUnique_isLayerComparison hS hs hF sp (ι₀_gapSquare hGD n) (h₁ n)
      (gapSquare_app G n.zero_le n.le_succ (1, 1))
  · exact isIso_of_isLayerComparison hS hs hF sp (hπ n ▸ (hκ n κ).1 h)
  · obtain ⟨K', e, δ, h, h'⟩ := exists_layerComplex hs hG η
    exact ⟨K', e, δ, fun n ↦ (hδ n _).2 (h n), h'⟩
  · obtain ⟨δ, h', he⟩ := hK'
    exact exists_iso_of_isLayerComparison hS hs hF hG hGD φ η (fun n ↦ (hδ n _).1 (h' n))
      (fun n ↦ (hκ n _).1 (h n)) e he

end HABook
