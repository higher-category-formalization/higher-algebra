module

public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter5.IndObjects
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.FunctorialSquares
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Stable.SquareCriterion
import HigherAlgebra.Stable.UniverseLift
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import HigherToposTheory.Chapter5.IndFinitePosetDiagrams
import HigherToposTheory.Chapter5.IndYonedaColimits
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.RepresentableEvaluationFunctors
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts

/-!
# Ind-objects of a stable quasicategory

Let `C` be a small stable quasicategory and `κ` a regular cardinal. The quasicategory of
`κ`-Ind-objects of `C` is stable.

An arrow `f` of Ind-objects is a `κ`-filtered colimit of arrows of `C`. In `C` we choose fiber and
cofiber squares functorially, and we take the colimit of the squares of these arrows. It is a
cofiber sequence, because the Yoneda embedding preserves finite colimits and colimits commute with
colimits. It is a fiber sequence, because the Yoneda embedding preserves limits and filtered
colimits of spaces commute with finite limits. Its top edge or its right edge is homotopic to `f`,
depending on the choice of the squares in `C`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open HigherToposTheory HigherAlgebra.Limits HigherAlgebra.Pointed
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsZero IsPointed IsInitial IsFinal)
open SSet (functionSpaceVertexEquiv)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}

private abbrev Lift (C : SSet.{u}) : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj C

private abbrev Square : SSet.{u + 1} := Δ[1] ⊗ Δ[1]

private instance : (Lift C).Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance

private theorem functionSpaceVertexEquiv_symm_map {A X Y : SSet.{w}} (F : X ⟶ Y)
    (x : ((ihom A).obj X) _⦋0⦌) :
    (functionSpaceVertexEquiv A Y).symm (((ihom A).map F).app (op ⦋0⦌) x) =
      (functionSpaceVertexEquiv A X).symm x ≫ F := by
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv A X).surjective x
  rw [SSet.functionSpaceVertexEquiv_post, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem const_comp_eq {K A X Y : SSet.{w}} (i : K ⟶ A) (x : X _⦋0⦌) (F : X ⟶ Y) :
    (i ≫ SSet.const x) ≫ F = i ≫ SSet.const (F.app (op ⦋0⦌) x) := by
  rw [Category.assoc, SSet.const_comp]

private theorem colimitConeApex_comp {K X Y : SSet.{w}} (q : simplicialRightCone K ⟶ X)
    (F : X ⟶ Y) : colimitConeApex (q ≫ F) = F.app (op ⦋0⦌) (colimitConeApex q) :=
  (congrArg SSet.yonedaEquiv (Category.assoc (simplicialRightConePoint.app K) q F).symm).trans
    (SSet.yonedaEquiv_comp _ F)

private theorem hasCardinalLT_initial (hκ : κ.IsRegular) :
    HasCardinalLT (⊥_ SSet.{u + 1}).N κ := by
  have : IsEmpty (⊥_ SSet.{u + 1}).N := ⟨fun x =>
    ((initialIsInitial.to ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})).app _
      x.simplex).2.elim⟩
  exact hasCardinalLT_of_finite _ κ hκ.aleph0_le

/-- The Yoneda embedding into Ind-objects preserves pushout squares. -/
private theorem isPushoutSquare_yoneda (hκ : κ.IsRegular) {τ : Square.{u} ⟶ Lift C}
    (h : IsPushoutSquare τ) : IsPushoutSquare (τ ≫ indYonedaEmbedding C κ hκ) :=
  (iff_of_eq (congrArg IsColimitDiagram (Category.assoc _ _ _))).1
    (isColimitDiagram_yoneda_indObjects_of_lift hκ (indYonedaEmbedding_ι C κ hκ)
      (K := (Λ[2, 0] : SSet.{u + 1})) (hasCardinalLT_of_finite _ κ hκ.aleph0_le) h)

/-- The values of the image of a limit cone under the Yoneda embedding are limit cones. -/
private theorem isLimitDiagram_yoneda (hκ : κ.IsRegular) {K : SSet.{u + 1}}
    {q : simplicialLeftCone K ⟶ Lift C} (h : IsLimitDiagram q) (x : (Lift C.op) _⦋0⦌) :
    IsLimitDiagram ((q ≫ indYonedaEmbedding C κ hκ) ≫ (indObjects C κ).ι ≫
      evalAtVertex x spaces.{u}) := by
  obtain ⟨y, rfl⟩ : ∃ y : C _⦋0⦌, x = printedYonedaEvaluationVertex y :=
    ⟨SSet.opObjEquiv x.down,
      congrArg ULift.up (Equiv.symm_apply_apply SSet.opObjEquiv x.down).symm⟩
  have e : indYonedaEmbedding C κ hκ ≫ (indObjects C κ).ι ≫
      evalAtVertex (printedYonedaEvaluationVertex y) spaces.{u} =
        printedYonedaEmbedding C ≫ evalAtVertex (printedYonedaEvaluationVertex y) spaces.{u} := by
    rw [← Category.assoc, indYonedaEmbedding_ι]
  exact (iff_of_eq (congrArg IsLimitDiagram ((Category.assoc _ _ _).trans (congrArg (q ≫ ·) e)))).2
    ((isLimitDiagram_iff_of_areHomotopic ((areHomotopic_printedYonedaEmbedding_evalAtVertex
      y).comp_left q)).2 (isLimitDiagram_comp_printedCovariantYonedaRestriction y q h))

omit [C.Quasicategory] in
/-- A cone of Ind-objects is a limit cone if its values are limit cones of spaces. -/
private theorem isLimitDiagram_of_values {K : SSet.{u + 1}}
    {q : simplicialLeftCone K ⟶ (indObjects C κ : SSet.{u + 1})}
    (h : ∀ x, IsLimitDiagram (q ≫ (indObjects C κ).ι ≫ evalAtVertex x spaces.{u})) :
    IsLimitDiagram q :=
  isLimitDiagram_of_fullSubcategory _ _ (isLimitDiagram_functor_of_pointwise _ fun x =>
    (iff_of_eq (congrArg IsLimitDiagram (Category.assoc _ _ _))).2 (h x))

/-- The Yoneda embedding into Ind-objects preserves zero objects. -/
private theorem isZero_yoneda (hκ : κ.IsRegular) {z : (Lift C) _⦋0⦌} (hz : IsZero _ z) :
    IsZero (indObjects C κ : SSet.{u + 1}) ((indYonedaEmbedding C κ hκ).app (op ⦋0⦌) z) := by
  constructor
  · rw [isInitial_iff_isColimitDiagram_empty]
    exact (iff_of_eq (congrArg IsColimitDiagram (const_comp_eq _ _ _))).1
      (isColimitDiagram_yoneda_indObjects_of_lift hκ (indYonedaEmbedding_ι C κ hκ)
        (hasCardinalLT_initial hκ) ((isInitial_iff_isColimitDiagram_empty z).1 hz.1))
  · rw [isFinal_iff_isProductDiagram_emptyProductCone, ← emptyProductCone_comp]
    exact isLimitDiagram_of_values fun x => isLimitDiagram_yoneda hκ
      ((isFinal_iff_isProductDiagram_emptyProductCone z).1 hz.2) x

/-- The quasicategory of Ind-objects of a pointed quasicategory is pointed. -/
theorem isPointed_indObjects (hκ : κ.IsRegular) (hC : IsPointed C) :
    IsPointed (indObjects C κ : SSet.{u + 1}) := by
  obtain ⟨z, hz⟩ := hC
  exact ⟨_, isZero_yoneda hκ (z := ULift.up z)
    ⟨isInitial_ulift_iff.2 hz.1, isFinal_ulift_iff.2 hz.2⟩⟩

private theorem isKappaFiltered_aleph0 {K : SSet.{u + 1}} (h : IsKappaFiltered K κ) :
    IsKappaFiltered K Cardinal.aleph0.{w} := by
  refine ⟨h.1, Cardinal.isRegular_aleph0, fun L hL f => h.2.2 ?_ f⟩
  have := (hasCardinalLT_aleph0_iff _).1 hL
  exact hasCardinalLT_of_finite _ κ h.2.1.aleph0_le

/-- Let `Φ` be a functor from arrows of `C` to squares of `C` that is a section of the restriction
along `e`. If the values of `Φ` are fiber and cofiber sequences, then every arrow of Ind-objects is
the restriction along `e` of a square that is a fiber and a cofiber sequence. -/
private theorem exists_square_indObjects (hκ : κ.IsRegular) (hC : IsPointed C)
    {e : (Δ[1] : SSet.{u + 1}) ⟶ Square} [Mono e]
    {Φ : (ihom (Δ[1] : SSet.{u + 1})).obj (Lift C) ⟶ (ihom Square).obj (Lift C)}
    (hΦ : Φ ≫ (pre e).app (Lift C) = 𝟙 _)
    (h₁ : ∀ x, IsFiberSequence ((functionSpaceVertexEquiv Square (Lift C)).symm
      (Φ.app (op ⦋0⦌) x)))
    (h₂ : ∀ x, IsCofiberSequence ((functionSpaceVertexEquiv Square (Lift C)).symm
      (Φ.app (op ⦋0⦌) x)))
    (f : (Δ[1] : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1})) :
    ∃ σ : Square ⟶ (indObjects C κ : SSet.{u + 1}),
      IsFiberSequence σ ∧ IsCofiberSequence σ ∧ e ≫ σ = f := by
  let I : SSet.{u + 1} := (indObjects C κ : SSet.{u + 1})
  let J : Lift C ⟶ I := indYonedaEmbedding C κ hκ
  have hI := hasSmallKappaFilteredColimits_indObjects C hκ
  -- `f` is the colimit of a diagram `d` of arrows of `C`; let `c` be the colimit of the squares
  obtain ⟨K, _, d, q, hK, hd, hqf, hq⟩ := isSmallFilteredColimitOf_ihom_indYonedaEmbedding C hκ
    ZeroToposDisjointCoproducts.stdSimplexOneIsoNerveFinTwo.symm (functionSpaceVertexEquiv _ I f)
  obtain ⟨c, hc, hcolim⟩ :=
    (hI.diagramCategory Square).exists_colimit hK (d ≫ Φ ≫ (ihom Square).map J)
  have hpt (p : Square.{u} _⦋0⦌) : IsColimitDiagram (c ≫ evalAtVertex p I) :=
    (isColimitDiagram_functorSimplicialSet_iff c fun _ => hI.exists_colimit hK _).1 hcolim p
  let σ := (functionSpaceVertexEquiv Square I).symm (colimitConeApex c)
  let τ (k : K _⦋0⦌) :=
    (functionSpaceVertexEquiv Square (Lift C)).symm (Φ.app (op ⦋0⦌) (d.app _ k))
  have hτ (k : K _⦋0⦌) : (functionSpaceVertexEquiv Square I).symm
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) = τ k ≫ J := by
    rw [hc]
    exact functionSpaceVertexEquiv_symm_map J _
  have hzero : IsZero I (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
    refine isZero_of_isInitial (isPointed_indObjects hκ hC) ?_
    rw [isInitial_iff_isColimitDiagram_empty]
    refine (iff_of_eq (congrArg IsColimitDiagram (const_comp_eq _ _ _))).1
      (isColimitDiagram_comp_of_pointwise
        ((simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u + 1})) Δ[0]).inv ≫
          (SSet.const (squareShapeVertex 0 1) : (Δ[0] : SSet.{u + 1}) ⟶ Square)) c
        (fun x => hpt _) fun k => ?_)
    rw [hτ]
    exact (iff_of_eq (congrArg IsColimitDiagram (const_comp_eq _ _ _))).2
      ((isInitial_iff_isColimitDiagram_empty _).1 (isZero_yoneda hκ (h₁ _).1).1)
  have hpush : IsPushoutSquare σ :=
    isColimitDiagram_comp_of_pointwise _ c (fun x => hpt _) fun k => by
      rw [hτ]
      exact isPushoutSquare_yoneda hκ (h₂ _).2
  have hpull : IsPullbackSquare σ := by
    refine isLimitDiagram_of_values fun x => ?_
    let F := (indObjects C κ).ι ≫ evalAtVertex x spaces.{u}
    have hK' := isKappaFiltered_aleph0.{u, v, u} hK
    have h := hK'.isPullbackSquare_comp_of_pointwise_colimitDiagram (𝟙 Square)
      (c ≫ (ihom Square).map F) (fun p => ?_) fun k => ?_
    · have E : 𝟙 _ ≫ (functionSpaceVertexEquiv Square spaces.{u}).symm
          (colimitConeApex (c ≫ (ihom Square).map F)) = σ ≫ F := by
        rw [Category.id_comp]
        exact (congrArg _ (colimitConeApex_comp c _)).trans (functionSpaceVertexEquiv_symm_map F _)
      exact (iff_of_eq (congrArg IsLimitDiagram ((congrArg (horn22LeftConeIsoSquare.hom ≫ ·)
        E).trans (Category.assoc _ _ _).symm))).1 h
    · have E : (c ≫ (ihom Square).map F) ≫ evalAtVertex p spaces.{u} =
          ((c ≫ evalAtVertex p I) ≫ (indObjects C κ).ι) ≫ evalAtVertex x spaces.{u} :=
        (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (ihom_map_comp_evalAtVertex p F)).trans
          (by simp only [F, Category.assoc]; rfl))
      exact (iff_of_eq (congrArg IsColimitDiagram E)).2 ((isColimitDiagram_functorSpaces_iff _).1
        (isColimitDiagram_indObjects_inclusion hK _ (hpt p)) x)
    · have E : (functionSpaceVertexEquiv Square spaces.{u}).symm
          ((simplicialRightConeDiagram.app K ≫ c ≫ (ihom Square).map F).app (op ⦋0⦌) k) =
            (τ k ≫ J) ≫ F := by
        rw [← hτ]
        exact functionSpaceVertexEquiv_symm_map F _
      rw [Category.id_comp, E]
      exact isLimitDiagram_yoneda hκ (h₁ _).2 x
  -- the restriction of the colimit square is homotopic to `f`
  have hres : AreHomotopic (e ≫ σ) f := by
    let R := (pre e).app I
    have hR : IsColimitDiagram (c ≫ R) :=
      (hI.preserves_diagramRestriction e).preserves_colimit hK c hcolim
    have hb : simplicialRightConeDiagram.app K ≫ c ≫ R = simplicialRightConeDiagram.app K ≫ q := by
      rw [← Category.assoc, hc, hd]
      simp only [Category.assoc, R]
      rw [(pre e).naturality J, reassoc_of% hΦ]
    obtain ⟨i⟩ := nonempty_iso_colimitConeApex hq hR hb.symm
    have E : functionSpaceVertexEquiv _ _ (e ≫ σ) = colimitConeApex (c ≫ R) := by
      rw [← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
      exact (colimitConeApex_comp c R).symm
    exact ⟨eqToIso (congrArg mk E) ≪≫ i.symm ≪≫ eqToIso (congrArg mk hqf)⟩
  obtain ⟨σ', hσ', h⟩ := Quasicategories.exists_areHomotopic_extension e σ hres
  exact ⟨σ', (isFiberSequence_iff_of_areHomotopic h).1 ⟨hzero, hpull⟩,
    (isCofiberSequence_iff_of_areHomotopic h).1 ⟨hzero, hpush⟩, hσ'⟩

/-- The quasicategory of `κ`-Ind-objects of a small stable quasicategory is stable, for every
regular cardinal `κ`. -/
theorem IsStable.indObjects (hC : IsStable C) (hκ : κ.IsRegular) :
    IsStable (HigherToposTheory.indObjects C κ : SSet.{u + 1}) := by
  have hL : IsStable (Lift C) := isStable_ulift_iff.2 hC
  refine isStable_of_exists_square (isPointed_indObjects hκ hC.1) ?_ ?_
  · obtain ⟨Φ, hΦ, h⟩ := exists_functorial_cofiberSequence hL.1 fun f => (hL.2.1 f).2
    have : IsSplitMono (SSet.ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ Square) :=
      ⟨⟨CartesianMonoidalCategory.fst _ _, SSet.ι₀_fst _⟩⟩
    exact exists_square_indObjects hκ hC.1 hΦ (fun x => (hL.2.2 _ (h x).1).2 (h x)) h
  · obtain ⟨Φ, hΦ, h⟩ := exists_functorial_fiberSequence hL.1 fun f => (hL.2.1 f).1
    have : IsSplitMono (CartesianMonoidalCategory.lift
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) :
          (Δ[1] : SSet.{u + 1}) ⟶ Square) :=
      ⟨⟨CartesianMonoidalCategory.snd _ _, CartesianMonoidalCategory.lift_snd _ _⟩⟩
    exact exists_square_indObjects hκ hC.1 hΦ h fun x => (hL.2.2 _ (h x).1).1 (h x)

end HigherAlgebra.Stable
