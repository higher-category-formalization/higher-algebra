module

public import HigherAlgebra.Pointed.LoopFunctor
public import HigherAlgebra.Pointed.SuspensionPullbacks
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Limits.OppositeSquares
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.SquareInvariance
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.SuspensionLoopAdjunction
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Stability from equivalence of the loop functor

Higher Algebra, Proposition 1.4.2.11(2)–(3) (pp. 142–143). In a pointed quasicategory with
pushouts and pullbacks:
* If a functorial loop functor is fully faithful, then every pullback square is a pushout square
  (`isPushoutSquare_of_isFullyFaithful_loopFunctor`), obtained from Proposition 1.4.2.11(1) by
  passing to the opposite quasicategory.
* If a functorial loop functor is a categorical equivalence, then its left adjoint suspension
  functor is also fully faithful, so pushout squares and pullback squares coincide and the
  quasicategory is stable (`isStableQuasicategory_of_categoricalEquivalences_loopFunctor`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Limits HigherAlgebra.Stable
open HigherToposTheory.AccessibleLocalization (isFullyFaithful_of_categoricalEquivalences)
open LeanFormalizations.Quasicategories (IsPointed IsZero IsStableQuasicategory)
open SSet (Edge opFunctor opObjEquiv mapHomotopyCategory stdSimplex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]

/-- If `C` admits pushouts, then `C.op` admits pullbacks. -/
private theorem admitsPullbacks_op_of_admitsPushouts (hpush : AdmitsPushouts C) :
    AdmitsPullbacks C.op := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  refine RTopPullbacks.admitsPullbacks_of_forall_exists_isPullbackSquare fun {a b c} ac bc ↦ ?_
  obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective b
  obtain ⟨c, rfl⟩ := opObjEquiv.symm.surjective c
  let ca : Edge c a := .mk (SSet.opObjEquiv ac.edge)
    (by simp [SSet.δ_opObjEquiv, ac.tgt_eq]) (by simp [SSet.δ_opObjEquiv, ac.src_eq])
  have hca : opEdge ca = ac := Edge.ext (Equiv.symm_apply_apply _ _)
  let cb : Edge c b := .mk (SSet.opObjEquiv bc.edge)
    (by simp [SSet.δ_opObjEquiv, bc.tgt_eq]) (by simp [SSet.δ_opObjEquiv, bc.src_eq])
  have hcb : opEdge cb = bc := Edge.ext (Equiv.symm_apply_apply _ _)
  -- Glue `ca : c ⟶ a` (top) and `cb : c ⟶ b` (left) into a span `Λ[2, 0] ⟶ C`.
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm ca.edge =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm cb.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, ca.src_eq, cb.src_eq]
  let p₀ : (Λ[2, 0] : SSet.{u}) ⟶ C :=
    horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm ca.edge) (SSet.yonedaEquiv.symm cb.edge) h0
  obtain ⟨q, hq, hcol⟩ := hpush p₀
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := horn20RightConeIsoSquare.inv ≫ q
  have hpo : IsPushoutSquare σ := by
    rw [IsPushoutSquare, Iso.hom_inv_id_assoc]
    exact hcol
  have hpb : IsPullbackSquare (oppositeSquare σ) := (isPullbackSquare_oppositeSquare_iff σ).2 hpo
  have htop : SSet.ι₀ ≫ σ = SSet.yonedaEquiv.symm ca.edge := by
    have hleg : SSet.horn₂₀.ι₀₁.{u} ≫ simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫
        horn20RightConeIsoSquare.hom = SSet.ι₀ := by
      apply (cancel_mono squareIsoNerve.hom).1
      rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
      apply SSet.yonedaEquiv.injective
      apply ComposableArrows.ext₁ <;> rfl
    rw [← hleg, Category.assoc, Category.assoc]
    dsimp only [σ]
    rw [Iso.hom_inv_id_assoc, hq]
    exact horn₂₀.isPushout.inl_desc _ _ _
  have hleft : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ σ =
      SSet.yonedaEquiv.symm cb.edge := by
    have hleg : SSet.horn₂₀.ι₀₂.{u} ≫ simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫
        horn20RightConeIsoSquare.hom = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) := by
      apply (cancel_mono squareIsoNerve.hom).1
      rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
      apply SSet.yonedaEquiv.injective
      apply ComposableArrows.ext₁ <;> rfl
    rw [← hleg, Category.assoc, Category.assoc]
    dsimp only [σ]
    rw [Iso.hom_inv_id_assoc, hq]
    exact horn₂₀.isPushout.inr_desc _ _ _
  have hright_op : SSet.yonedaEquiv.symm ac.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ oppositeSquare σ := by
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ oppositeSquare σ =
        oppositeEdge (SSet.ι₀ ≫ σ) := SSet.yonedaEquiv.injective rfl
    rw [h1, htop, ← hca]
    exact SSet.yonedaEquiv.injective rfl
  have hbot_op : SSet.yonedaEquiv.symm bc.edge =
      lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ oppositeSquare σ := by
    have h1 : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ oppositeSquare σ =
        oppositeEdge (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ σ) :=
      SSet.yonedaEquiv.injective rfl
    rw [h1, hleft, ← hcb]
    exact SSet.yonedaEquiv.injective rfl
  obtain ⟨x, xa, xb, hs⟩ := exists_isSquareWithSides_of_cospan hright_op hbot_op
  exact ⟨x, xa, xb, oppositeSquare σ, hpb, hs⟩

/-- **Higher Algebra, Proposition 1.4.2.11(2).** In a pointed quasicategory with pushouts and
pullbacks, if a functorial loop functor is fully faithful, then every pullback square is a
pushout square. -/
theorem isPushoutSquare_of_isFullyFaithful_loopFunctor (hC : IsPointed C)
    (hpush : AdmitsPushouts C) (hpull : AdmitsPullbacks C)
    {t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (ht : IsLoopSection t)
    (hff : SimplicialMap.IsFullyFaithful (loopFunctor t))
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hσ : IsPullbackSquare σ) : IsPushoutSquare σ := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨z, hz⟩ := hC
  have hCop : IsPointed C.op := ⟨_, (isZero_op_iff z).2 hz⟩
  have hpush_op : AdmitsPushouts C.op := admitsPushouts_op_of_admitsPullbacks hpull
  have hpull_op : AdmitsPullbacks C.op := admitsPullbacks_op_of_admitsPushouts hpush
  have hs_op : IsSuspensionSection (oppositeSection t) := ht.isSuspensionSection_oppositeSection
  have hff_op : SimplicialMap.IsFullyFaithful (suspension (oppositeSection t)) := by
    rw [suspension_oppositeSection]
    exact SimplicialMap.isFullyFaithful_op hff
  have hpo_op : IsPushoutSquare (oppositeSquare σ) := (isPushoutSquare_oppositeSquare_iff σ).2 hσ
  have hpb_op : IsPullbackSquare (oppositeSquare σ) :=
    isPullbackSquare_of_isFullyFaithful_suspension hCop hpush_op hpull_op hs_op hff_op
      (oppositeSquare σ) hpo_op
  exact (isPullbackSquare_oppositeSquare_iff σ).1 hpb_op

/-- **Higher Algebra, Proposition 1.4.2.11(3).** In a pointed quasicategory with pushouts and
pullbacks, if a functorial loop functor is a categorical equivalence, then the quasicategory is
stable. -/
theorem isStableQuasicategory_of_categoricalEquivalences_loopFunctor (hC : IsPointed C)
    (hpush : AdmitsPushouts C) (hpull : AdmitsPullbacks C)
    {t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (ht : IsLoopSection t)
    (heq : SSet.categoricalEquivalences (loopFunctor t)) : IsStableQuasicategory C := by
  have hff_loop : SimplicialMap.IsFullyFaithful (loopFunctor t) :=
    isFullyFaithful_of_categoricalEquivalences heq
  obtain ⟨s, hs⟩ := exists_isSuspensionSection hC (hasCofiber_of_admitsPushouts hC hpush)
  have hadj : IsQuasicategoryLeftAdjoint (suspension s) (loopFunctor t) :=
    isQuasicategoryLeftAdjoint_suspension_loopFunctor hs ht
  have hff_susp : SimplicialMap.IsFullyFaithful (suspension s) := by
    have : (mapHomotopyCategory (loopFunctor t)).IsEquivalence :=
      SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences heq
    let eqv := (mapHomotopyCategory (loopFunctor t)).asEquivalence
    obtain ⟨adj⟩ := hadj.nonempty_adjunction
    have hS_iso : mapHomotopyCategory (suspension s) ≅ eqv.inverse :=
      adj.leftAdjointUniq eqv.symm.toAdjunction
    exact hadj.isFullyFaithful_iff_nonempty_fullyFaithful.2
      ⟨eqv.fullyFaithfulInverse.ofIso hS_iso.symm⟩
  refine isStable_iff_isStableQuasicategory.1
    (isStable_iff_admitsPullbacks_and_admitsPushouts.2 ⟨hC, hpull, hpush, fun σ ↦
      ⟨isPullbackSquare_of_isFullyFaithful_suspension hC hpush hpull hs hff_susp σ,
       isPushoutSquare_of_isFullyFaithful_loopFunctor hC hpush hpull ht hff_loop σ⟩⟩)

end HigherAlgebra.Pointed
