module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresentableAdjointConverse
import HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter7.FilteredColimitPullbacks
import HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.ToposFilteredColimits

/-!
# Right adjoints formed by pointwise pullbacks and final values

Let `D` and `C` be presentable quasicategories. By the Adjoint Functor Theorem
(HTT Corollary 5.5.2.9), a functor `D ⟶ C` admits a left adjoint precisely when
it preserves small limits and is accessible.

1. Any functor `D ⟶ C` taking every object to a final object of `C` is homotopic
   to a constant functor at a final object, preserves all small limits, and is
   accessible; hence it admits a left adjoint.
2. Given a family of pullback squares `Φ : D ⟶ Fun(Δ¹ × Δ¹, C)` whose `10`, `01`,
   and `11` evaluations admit left adjoints, its `00` evaluation also admits a
   left adjoint. Small limits commute with pullbacks in `C`, and choosing an
   accessible presheaf localization `C ⟶ P(A)` shows that `τ`-filtered colimits
   commute with pullbacks in `C` for sufficiently large regular `τ`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.AdjointPreservationConverse
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.SliceClassification
  (swapFamily swapFamily_swapFamily swapFamily_evaluation)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

private theorem isFinal_functionSpace_of_all_isFinal {D C : SSet.{u}} [C.Quasicategory]
    (F : D ⟶ C) (hF : ∀ d : D _⦋0⦌, IsFinal C (F.app (op ⦋0⦌) d)) :
    IsFinal ((ihom D).obj C) (functionSpaceVertexEquiv D C F) := by
  have he : IsLimitDiagram
      (SSet.const (X := simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}))
        (functionSpaceVertexEquiv D C F)) := by
    apply isLimitDiagram_functor_of_pointwise
    intro d
    rw [SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv]
    have e := isLimitDiagram_iff_isFinal_of_isInitial (K := ⊥_ SSet.{u})
      initialIsInitial (SSet.const (F.app (op ⦋0⦌) d))
    rw [SSet.comp_const, SSet.yonedaEquiv_const] at e
    exact e.mpr (hF d)
  have e := isLimitDiagram_iff_isFinal_of_isInitial (K := ⊥_ SSet.{u})
    initialIsInitial (SSet.const (functionSpaceVertexEquiv D C F))
  rw [SSet.comp_const, SSet.yonedaEquiv_const] at e
  exact e.mp he

private theorem areHomotopic_const_of_all_isFinal {D C : SSet.{u}} [C.Quasicategory]
    (F : D ⟶ C) (hF : ∀ d : D _⦋0⦌, IsFinal C (F.app (op ⦋0⦌) d))
    {t : C _⦋0⦌} (ht : IsFinal C t) :
    AreHomotopic F (SSet.const t) := by
  let : ((ihom D).obj C).Quasicategory := functorSimplicialSet_quasicategory D C
  have h₁ := isFinal_functionSpace_of_all_isFinal F hF
  have h₂ := isFinal_functionSpace_of_all_isFinal (D := D) (SSet.const t) (fun _ => by
    simpa using ht)
  obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 h₁).isTerminal_homotopyCategory
  obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 h₂).isTerminal_homotopyCategory
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨t₁.uniqueUpToIso t₂⟩

/-- A functor between presentable quasicategories sending every object to a final
object admits a left adjoint. -/
theorem exists_leftAdjoint_of_all_isFinal {D C : SSet.{u+1}}
    [D.Quasicategory] [C.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u+1} D)
    (hC : IsPresentableQuasicategory.{u, u+1} C)
    (F : D ⟶ C) (hF : ∀ d : D _⦋0⦌, IsFinal C (F.app (op ⦋0⦌) d)) :
    ∃ L : C ⟶ D, IsQuasicategoryLeftAdjoint L F := by
  apply exists_leftAdjoint_of_isAccessibleFunctor_of_preservesSmallLimits_inAmbient.{u, 0} hD hC
  · obtain ⟨t, ht⟩ := exists_isFinal_of_admitsFiniteColimits_op hC.admitsFiniteLimits
    have hhom := areHomotopic_const_of_all_isFinal F hF ht
    have hcol : HasSmallKappaFilteredColimits.{u+1, u, u} D Cardinal.aleph0.{u} :=
      ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ d => hD.2 d⟩
    refine ⟨Cardinal.aleph0.{u},
      AccessibleFunctorsDefinition.isSmallKappaContinuous_of_areHomotopic hhom.symm
        (AccessibleFunctorsDefinition.isSmallKappaContinuous_const hcol t)⟩
  · intro K _ q _
    exact isLimitDiagram_of_all_isFinal (q ≫ F) (fun v => hF (q.app (op ⦋0⦌) v))

private theorem isColimitDiagram_of_fullyFaithful {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : SimplicialMap.IsFullyFaithful F)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram (q ≫ F)) :
    IsColimitDiagram q := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  apply (isColimitDiagram_iff_isLimitDiagram_opposite q).mpr
  apply isLimitDiagram_of_fullyFaithful (SimplicialMap.isFullyFaithful_op hF)
  have h := (isColimitDiagram_iff_isLimitDiagram_opposite (q ≫ F)).mp hq
  exact (oppositeCoconeDiagram_postcomp q F) ▸ h

private theorem exists_finiteLimitDiagram {K C : SSet.{u}} [K.Finite] [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (d : K ⟶ C) :
    ∃ q : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ q = d ∧
      IsLimitDiagram q := by
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K d
  exact ⟨(simplicialOvercategoryVertexEquiv d c).val,
    (simplicialOvercategoryVertexEquiv d c).property,
    (isInfinityLimit_iff_isLimitDiagram d c).1 hc⟩

private theorem isLimitDiagram_pullback_of_vertices {K C : SSet.{u}} [C.Quasicategory]
    (hClim : AdmitsFiniteColimits C.op)
    (Ψ : simplicialLeftCone K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (hΨ : ∀ x : (simplicialLeftCone K) _⦋0⦌,
      IsPullbackSquare ((functionSpaceVertexEquiv _ C).symm (Ψ.app (op ⦋0⦌) x)))
    (h₁₀ : IsLimitDiagram (Ψ ≫ evalAtVertex (squareShapeVertex 1 0) C))
    (h₀₁ : IsLimitDiagram (Ψ ≫ evalAtVertex (squareShapeVertex 0 1) C))
    (h₁₁ : IsLimitDiagram (Ψ ≫ evalAtVertex (squareShapeVertex 1 1) C)) :
    IsLimitDiagram (Ψ ≫ evalAtVertex (squareShapeVertex 0 0) C) := by
  let S := simplicialLeftCone K
  let : ((ihom S).obj C).Quasicategory := functorSimplicialSet_quasicategory S C
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom S).obj C := swapFamily Ψ
  have hs : IsPullbackSquare s := by
    unfold IsPullbackSquare
    apply isLimitDiagram_functor_of_pointwise
    intro x
    rw [Category.assoc, swapFamily_evaluation]
    exact hΨ x
  have hlim : IsStableUnderFiniteLimits
      (fun X : ((ihom S).obj C).HomotopyCategory =>
        IsLimitDiagram ((functionSpaceVertexEquiv S C).symm (HomotopyCategory.objEquiv X))) := by
    intro L hL r hr hbase
    have h := isLimitDiagram_comp_of_pointwise (K := L) (L := K) (A := S) (𝟙 S) r
      (fun x => (isLimitDiagram_functor_iff r
        (fun _ => exists_finiteLimitDiagram (K := L) hClim _)).mp hr x)
      (fun l => by
        have hl := hbase l
        change IsLimitDiagram ((functionSpaceVertexEquiv S C).symm
          (r.app (op ⦋0⦌) (leftConeBaseVertex l))) at hl
        exact (Category.id_comp ((functionSpaceVertexEquiv S C).symm
          (r.app (op ⦋0⦌) (leftConeBaseVertex l)))).symm ▸ hl)
    exact (Category.id_comp ((functionSpaceVertexEquiv S C).symm
      (r.app (op ⦋0⦌) (simplicialLeftConeVertex L)))) ▸ h
  have hvert (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
      (functionSpaceVertexEquiv S C).symm (s.app (op ⦋0⦌) v) = Ψ ≫ evalAtVertex v C := by
    rw [← swapFamily_evaluation, swapFamily_swapFamily]
  have hres := hlim.prop_of_isPullbackSquare hs
    (by change IsLimitDiagram ((functionSpaceVertexEquiv S C).symm (s.app (op ⦋0⦌) _))
        rw [hvert]; exact h₁₀)
    (by change IsLimitDiagram ((functionSpaceVertexEquiv S C).symm (s.app (op ⦋0⦌) _))
        rw [hvert]; exact h₀₁)
    (by change IsLimitDiagram ((functionSpaceVertexEquiv S C).symm (s.app (op ⦋0⦌) _))
        rw [hvert]; exact h₁₁)
  change IsLimitDiagram ((functionSpaceVertexEquiv S C).symm (s.app (op ⦋0⦌) _)) at hres
  rwa [hvert] at hres

/-- A pointwise pullback of right adjoints between presentable quasicategories
is again a right adjoint. -/
theorem exists_leftAdjoint_of_isPullbackSquare {D C : SSet.{u+1}}
    [D.Quasicategory] [C.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u+1} D)
    (hC : IsPresentableQuasicategory.{u, u+1} C)
    (Φ : D ⟶ (ihom ((Δ[1] : SSet.{u+1}) ⊗ Δ[1])).obj C)
    (hΦ : ∀ d : D _⦋0⦌,
      IsPullbackSquare ((functionSpaceVertexEquiv _ C).symm (Φ.app (op ⦋0⦌) d)))
    (h₁₀ : ∃ L, IsQuasicategoryLeftAdjoint L (Φ ≫ evalAtVertex (squareShapeVertex 1 0) C))
    (h₀₁ : ∃ L, IsQuasicategoryLeftAdjoint L (Φ ≫ evalAtVertex (squareShapeVertex 0 1) C))
    (h₁₁ : ∃ L, IsQuasicategoryLeftAdjoint L (Φ ≫ evalAtVertex (squareShapeVertex 1 1) C)) :
    ∃ L, IsQuasicategoryLeftAdjoint L (Φ ≫ evalAtVertex (squareShapeVertex 0 0) C) := by
  have hF₁₀ := (exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_inAmbient.{u, 0}
    _ hD hC).mp h₁₀
  have hF₀₁ := (exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_inAmbient.{u, 0}
    _ hD hC).mp h₀₁
  have hF₁₁ := (exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_inAmbient.{u, 0}
    _ hD hC).mp h₁₁
  apply exists_leftAdjoint_of_isAccessibleFunctor_of_preservesSmallLimits_inAmbient.{u, 0} hD hC
  · -- Accessibility: embed `C` into presheaves on a small quasicategory `A` via an accessible
    -- localization, where filtered colimits commute with finite limits.
    obtain ⟨A, hA, L, R, hAdj, hR_ff, κR, hκR, hR_cont⟩ :=
      ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, 0} C).mp hC).hasAccessiblePresheafLocalization
    let : A.Quasicategory := hA
    let P := PresheafAmbient.presheaves.{u, 0} A
    let : P.Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
        (functorSimplicialSet_quasicategory _ _)
    obtain ⟨κ₁₀, hκ₁₀⟩ := hF₁₀.1
    obtain ⟨κ₀₁, hκ₀₁⟩ := hF₀₁.1
    obtain ⟨κ₁₁, hκ₁₁⟩ := hF₁₁.1
    let τ : Cardinal.{u} :=
      Order.succ (max (max Cardinal.aleph0.{u} κR) (max κ₁₀ (max κ₀₁ κ₁₁)))
    have hτ : τ.IsRegular := Cardinal.isRegular_succ
      ((le_max_left _ _).trans (le_max_left _ _))
    have hle_ω : Cardinal.aleph0.{u} ≤ τ :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (Order.le_succ _)
    have hle_R : κR ≤ τ :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (Order.le_succ _)
    have hle₁₀ : κ₁₀ ≤ τ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (Order.le_succ _)
    have hle₀₁ : κ₀₁ ≤ τ :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (Order.le_succ _)
    have hle₁₁ : κ₁₁ ≤ τ :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (Order.le_succ _)
    refine ⟨τ, ⟨⟨inferInstance, hτ, fun _ q => hD.2 q⟩, inferInstance, fun {K} _ hK q hq => ?_⟩⟩
    apply isColimitDiagram_of_fullyFaithful hR_ff
    have hK_R : IsKappaFiltered K κR := hK.of_le hκR hle_R
    have hK_ω : IsFiltered K := by
      have h' := (isKappaFiltered_lift_iff.{u+1, u, u+1} K Cardinal.aleph0.{u}).mpr
        (hK.of_le Cardinal.isRegular_aleph0 hle_ω)
      rwa [Cardinal.lift_aleph0] at h'
    obtain ⟨M⟩ := PresheafAmbient.hasLeftExactFilteredColimits_presheaves.{u, 0} A K hK_ω
    have hPlim : AdmitsFiniteColimits P.op :=
      PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, 0} A
    let T := simplicialRightCone K
    let : ((ihom T).obj P).Quasicategory := functorSimplicialSet_quasicategory T P
    let Ψ : T ⟶ (ihom ((Δ[1] : SSet.{u+1}) ⊗ Δ[1])).obj P :=
      q ≫ Φ ≫ (ihom _).map R
    let s : (Δ[1] : SSet.{u+1}) ⊗ Δ[1] ⟶ (ihom T).obj P := swapFamily Ψ
    have hs : IsPullbackSquare s := by
      unfold IsPullbackSquare
      apply isLimitDiagram_functor_of_pointwise
      intro x
      rw [Category.assoc, swapFamily_evaluation]
      have hsq : (functionSpaceVertexEquiv _ P).symm (Ψ.app (op ⦋0⦌) x) =
          (functionSpaceVertexEquiv _ C).symm (Φ.app (op ⦋0⦌) (q.app (op ⦋0⦌) x)) ≫ R := by
        apply (functionSpaceVertexEquiv _ P).injective
        rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
        rfl
      rw [hsq, ← Category.assoc]
      exact hAdj.isLimitDiagram_comp _ (hΦ (q.app (op ⦋0⦌) x))
    have hvertex (v : ((Δ[1] : SSet.{u+1}) ⊗ Δ[1]) _⦋0⦌) :
        (functionSpaceVertexEquiv T P).symm (s.app (op ⦋0⦌) v) =
          (q ≫ Φ ≫ evalAtVertex v C) ≫ R := by
      rw [← swapFamily_evaluation, swapFamily_swapFamily]
      dsimp only [Ψ]
      rw [Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex, Category.assoc,
        Category.assoc]
    have hcol (v : ((Δ[1] : SSet.{u+1}) ⊗ Δ[1]) _⦋0⦌)
        (hv : IsColimitDiagram (q ≫ Φ ≫ evalAtVertex v C)) :
        colimitConeObjects K P (HomotopyCategory.mk (s.app (op ⦋0⦌) v)) := by
      change IsColimitDiagram ((functionSpaceVertexEquiv T P).symm (s.app (op ⦋0⦌) v))
      rw [hvertex v]
      exact hR_cont hK_R _ hv
    have hres := (M.isStableUnderFiniteLimits_colimitConeObjects hPlim).prop_of_isPullbackSquare hs
      (hcol _ ((hκ₁₀.of_le hτ hle₁₀).preserves_colimit hK q hq))
      (hcol _ ((hκ₀₁.of_le hτ hle₀₁).preserves_colimit hK q hq))
      (hcol _ ((hκ₁₁.of_le hτ hle₁₁).preserves_colimit hK q hq))
    change IsColimitDiagram ((functionSpaceVertexEquiv T P).symm (s.app (op ⦋0⦌) _)) at hres
    rw [hvertex] at hres
    exact hres
  · -- Small limits: limits commute with pullbacks in `C`.
    intro K _ q hq
    have h := isLimitDiagram_pullback_of_vertices hC.admitsFiniteLimits
      (Ψ := q ≫ Φ)
      (fun x => hΦ (q.app (op ⦋0⦌) x))
      ((Category.assoc q Φ _).symm ▸ hF₁₀.2 q hq)
      ((Category.assoc q Φ _).symm ▸ hF₀₁.2 q hq)
      ((Category.assoc q Φ _).symm ▸ hF₁₁.2 q hq)
    exact (Category.assoc q Φ _) ▸ h

end HigherAlgebra.Presentable
