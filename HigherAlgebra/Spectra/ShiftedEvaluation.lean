module

public import HigherAlgebra.Pointed.LoopFunctor
public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Stable.ShiftFunctors
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.ConstantFinal
import HigherAlgebra.Excision.IntrinsicLoops
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Excision.PointwiseLimits
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Limits.FullSubcategory
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.SuspensionEquivalence
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Shifted evaluation functors on spectrum objects

[Higher Algebra, Notation 1.4.2.20](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=146).
For a quasicategory `C` with a final object and pullbacks, the quasicategory of
spectrum objects `Sp(C)` is stable, so suspension and loop sections exist and
determine shifted evaluation functors `Ω∞−n = shift n ≫ Ω∞` that are independent
of the chosen zero-sphere and sections up to homotopy. For nonnegative `n`, the
shifted evaluation functor agrees up to homotopy with evaluation at any
representative of the `n`-fold suspension of the zero-sphere.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Limits
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal IsPointed IsZero
  exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

private noncomputable abbrev P : SSet.{u + 1} := pointedFiniteSpaces.{u}

private abbrev Q : SSet.{u + 1} := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]

private theorem isFinal_finiteSpaces_pt :
    IsFinal (finiteSpaces.{u} : SSet.{u + 1})
      ((toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) := by
  let : (finiteSpaces.{u} : SSet.{u + 1}).Quasicategory := finiteSpaces_quasicategory
  have hval : finiteSpaces.{u}.ι.app (op ⦋0⦌)
      ((toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = spaces.ofKan onePointSpace.{u} := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (toColimitClosure_ι (fun K => K.Finite) onePointSpaceVertex) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    exact h.trans (const_app_zero_vertex (spaces.ofKan onePointSpace.{u}) _)
  exact isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι IsFiniteSpace)
    (hval.symm ▸ isFinal_onePointSpace)

/-- A pointed zero-sphere exists in pointed finite spaces. -/
theorem nonempty_zeroSphere :
    Nonempty {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x} := by
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let pt : S _⦋0⦌ := (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let q : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ S) := fun _ => SSet.const pt
  let leg := simplicialUndercategoryChange (r := q ⟨true⟩) (Sigma.desc q)
    (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) ⟨true⟩)
    (𝟙 S) (by rw [Category.comp_id, Sigma.ι_comp_desc])
  have ht : IsFinal S pt := isFinal_finiteSpaces_pt
  obtain ⟨c, hc⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit S).mp
    admitsFiniteColimits_finiteSpaces _ (Sigma.desc q)
  exact ⟨⟨(leg ≫ finalUndercategoryToPointed ht).app (op ⦋0⦌) c,
    ⟨ht, c, hc, ⟨Iso.refl _⟩⟩⟩⟩

/-- Any two representatives of the pointed zero-sphere are isomorphic in the
homotopy category of pointed finite spaces. -/
theorem nonempty_iso_of_isZeroSphere
    {x y : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hx : IsZeroSphere x) (hy : IsZeroSphere y) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  obtain ⟨ht, c₁, hc₁, ⟨i₁⟩⟩ := hx
  obtain ⟨_, c₂, hc₂, ⟨i₂⟩⟩ := hy
  let pt : S _⦋0⦌ := (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let q : ULift.{u + 1} Bool → ((Δ[0] : SSet.{u + 1}) ⟶ S) := fun _ => SSet.const pt
  let leg := simplicialUndercategoryChange (r := q ⟨true⟩) (Sigma.desc q)
    (Sigma.ι (fun _ : ULift.{u + 1} Bool => (Δ[0] : SSet.{u + 1})) ⟨true⟩)
    (𝟙 S) (by rw [Category.comp_id, Sigma.ι_comp_desc])
  have := quasicategory_simplicialUndercategory (Sigma.desc q)
  obtain ⟨a⟩ := (SimplicialMap.IsHInitial.of_isInitial hc₁).isInitial_homotopyCategory
  obtain ⟨b⟩ := (SimplicialMap.IsHInitial.of_isInitial hc₂).isInitial_homotopyCategory
  exact ⟨i₁ ≪≫ (SSet.mapHomotopyCategory (leg ≫ finalUndercategoryToPointed ht)).mapIso
    (a.uniqueUpToIso b) ≪≫ i₂.symm⟩

/-- Pointed finite spaces admit a functorial suspension section. -/
theorem exists_isSuspensionSection_pointedFiniteSpaces :
    ∃ a : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶
      (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj (pointedFiniteSpaces.{u} : SSet.{u + 1}),
      IsSuspensionSection a := by
  let : P.{u}.Quasicategory := pointedFiniteSpaces_quasicategory
  have hPush : AdmitsPushouts P.{u} :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts P.{u}).mp
      admitsFiniteColimits_pointedFiniteSpaces).2
  exact exists_isSuspensionSection isPointed_pointedFiniteSpaces
    (hasCofiber_of_admitsPushouts isPointed_pointedFiniteSpaces hPush)

private theorem areHomotopic_evalAtVertex_of_iso {A C : SSet.{u + 1}}
    [A.Quasicategory] [C.Quasicategory] {x y : A _⦋0⦌}
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    AreHomotopic (evalAtVertex x C) (evalAtVertex y C) := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have hEdge : AreHomotopic (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ A)
      (SSet.yonedaEquiv.symm e.edge) :=
    areHomotopic_const_of_isIso e (he.symm ▸ (inferInstance : IsIso i.hom))
  have hConst : AreHomotopic (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ A) (SSet.const y) := by
    have h := hEdge.comp_left (SSet.stdSimplex.δ (0 : Fin 2))
    have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.const x =
        (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ A) := SSet.comp_const _ _
    have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ A) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact e.tgt_eq
    rwa [h0, h1] at h
  have hPre := (PresheafToposCotensors.areHomotopic_pre_app hConst C).comp_right
    (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C)
  rw [pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex,
    const_app_zero_vertex, const_app_zero_vertex] at hPre
  exact hPre

private theorem isPointed_spectrumObjects (C : SSet.{u + 1}) [C.Quasicategory]
    (ht : ∃ t, IsFinal C t) :
    IsPointed (spectrumObjects C : SSet.{u + 1}) := by
  let : P.{u}.Quasicategory := pointedFiniteSpaces_quasicategory
  obtain ⟨t, ht⟩ := ht
  obtain ⟨z, _, hz⟩ := isZero_const_reducedExcisive (C := P.{u}) isPointed_pointedFiniteSpaces ht
  exact ⟨z, hz⟩

private theorem admitsPullbacks_spectrumObjects (C : SSet.{u + 1}) [C.Quasicategory]
    (hp : AdmitsPullbacks C) :
    AdmitsPullbacks (spectrumObjects C : SSet.{u + 1}) := by
  intro p
  have : ((ihom P.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨c, hb, hc, _⟩ := exists_pointwiseLimitDiagram
    (p ≫ (spectrumObjects C).ι) (fun _ => hp _)
  obtain ⟨q, hq, hlim, _⟩ := exists_limit_of_closed_intersection _ _
    (fun d hd => range_le_excisiveFunctors_of_pointwiseLimit d
      ((isLimitDiagram_functor_iff d (fun _ => hp _)).mp hd))
    (fun d hd => range_le_reducedFunctors_of_pointwiseLimit d
      ((isLimitDiagram_functor_iff d (fun _ => hp _)).mp hd))
    p ⟨c, hb, hc⟩
  exact ⟨q, hq, hlim⟩

private theorem isStable_spectrumObjects (C : SSet.{u + 1}) [C.Quasicategory]
    (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C) :
    IsStable (spectrumObjects C : SSet.{u + 1}) := by
  let : P.{u}.Quasicategory := pointedFiniteSpaces_quasicategory
  let : (reducedExcisiveFunctors P.{u} C : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors P.{u} C
  let : (spectrumObjects C : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors P.{u} C
  have hPushP : AdmitsPushouts P.{u} :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts P.{u}).mp
      admitsFiniteColimits_pointedFiniteSpaces).2
  have hE : IsPointed (spectrumObjects C : SSet.{u + 1}) := isPointed_spectrumObjects C ht
  have hpE : AdmitsPullbacks (spectrumObjects C : SSet.{u + 1}) :=
    admitsPullbacks_spectrumObjects C hp
  obtain ⟨⟨t₀, htLoop₀⟩, hEq⟩ := loopEquivalence_reducedExcisiveFunctors
    isPointed_pointedFiniteSpaces hPushP ht hp hE hpE
  let t : (spectrumObjects C : SSet.{u + 1}) ⟶ (ihom Q).obj (spectrumObjects C : SSet.{u + 1}) := t₀
  have htLoop : IsLoopSection t := htLoop₀
  have hLoopEq : SSet.categoricalEquivalences (loopFunctor t) := hEq t₀ htLoop₀
  have : (spectrumObjects C : SSet.{u + 1}).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨z, hz⟩ := hE
  have hEop : IsPointed (spectrumObjects C : SSet.{u + 1}).op :=
    ⟨_, (isZero_op_iff z).mpr hz⟩
  have hPushEop : AdmitsPushouts (spectrumObjects C : SSet.{u + 1}).op :=
    admitsPushouts_op_of_admitsPullbacks hpE
  have hStabOp : IsStable (spectrumObjects C : SSet.{u + 1}).op := by
    refine isStable_of_categoricalEquivalences_suspension hEop
      (hasCofiber_of_admitsPushouts hEop hPushEop) htLoop.isSuspensionSection_oppositeSection ?_
    rw [suspension_oppositeSection]
    exact (SSet.categoricalEquivalences_op_iff (loopFunctor t)).mpr hLoopEq
  exact isStable_op_iff.mp hStabOp

private theorem functorPow_succ {X : SSet.{u + 1}} (F : X ⟶ X) (n : ℕ) :
    functorPow F (n + 1) = functorPow F n ≫ F :=
  Function.iterate_succ_apply' (fun G => G ≫ F) n (𝟙 X)

private theorem comp_functorPow_comm {X : SSet.{u + 1}} (F : X ⟶ X) (n : ℕ) :
    F ≫ functorPow F n = functorPow F n ≫ F := by
  induction n with
  | zero =>
    change F ≫ 𝟙 X = 𝟙 X ≫ F
    rw [Category.comp_id, Category.id_comp]
  | succ n ih =>
    rw [functorPow_succ, ← Category.assoc, ih]

private theorem functorPow_comp_ι {C : SSet.{u + 1}}
    {S : P.{u} ⟶ P.{u}}
    {T : (spectrumObjects C : SSet.{u + 1}) ⟶ (spectrumObjects C : SSet.{u + 1})}
    (hT : T ≫ (spectrumObjects C).ι = (spectrumObjects C).ι ≫ (pre S).app C) (n : ℕ) :
    functorPow T n ≫ (spectrumObjects C).ι =
      (spectrumObjects C).ι ≫ (pre (functorPow S n)).app C := by
  induction n with
  | zero =>
    change 𝟙 _ ≫ (spectrumObjects C).ι = (spectrumObjects C).ι ≫ (pre (𝟙 P.{u})).app C
    rw [Category.id_comp, pre_id, NatTrans.id_app, Category.comp_id]
  | succ n ih =>
    rw [functorPow_succ, functorPow_succ, Category.assoc, hT, ← Category.assoc, ih,
      Category.assoc, ← NatTrans.comp_app, ← pre_map, comp_functorPow_comm]

/-- Spectrum objects in a quasicategory with a final object and pullbacks admit
both suspension and loop sections. -/
theorem exists_sections_spectrumObjects (C : SSet.{u + 1}) [C.Quasicategory]
    (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C) :
    let E : SSet.{u + 1} := spectrumObjects C
    ∃ s t : E ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj E,
      IsSuspensionSection s ∧ IsLoopSection t := by
  let : (spectrumObjects C : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors P.{u} C
  have hStab := isStable_spectrumObjects C ht hp
  obtain ⟨s, hs⟩ := exists_isSuspensionSection hStab.1 hStab.hasCofiber
  obtain ⟨t, ht'⟩ := exists_isLoopSection hStab.1 hStab.hasFiber
  exact ⟨s, t, hs, ht'⟩

/-- The shifted evaluation functors `shift n ≫ Ω∞` are independent up to
homotopy of the chosen zero-sphere and suspension and loop sections. -/
theorem areHomotopic_shiftedOmegaInfinity (C : SSet.{u + 1}) [C.Quasicategory]
    (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C)
    (z z' : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    {s s' t t' : (spectrumObjects C : SSet.{u + 1}) ⟶
      (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj (spectrumObjects C : SSet.{u + 1})}
    (hs : IsSuspensionSection s) (hs' : IsSuspensionSection s')
    (htLoop : IsLoopSection t) (htLoop' : IsLoopSection t') (n : ℤ) :
    AreHomotopic (shiftFunctor s t n ≫ omegaInfinity C z)
      (shiftFunctor s' t' n ≫ omegaInfinity C z') := by
  let : P.{u}.Quasicategory := pointedFiniteSpaces_quasicategory
  let : (spectrumObjects C : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors P.{u} C
  have hStab := isStable_spectrumObjects C ht hp
  have hShift : AreHomotopic (shiftFunctor s t n) (shiftFunctor s' t' n) :=
    hStab.areHomotopic_shiftFunctor hs hs' htLoop htLoop' n
  obtain ⟨i⟩ := nonempty_iso_of_isZeroSphere z.2 z'.2
  have hEval : AreHomotopic (omegaInfinity C z) (omegaInfinity C z') :=
    (areHomotopic_evalAtVertex_of_iso (C := C) i).comp_left (spectrumObjects C).ι
  exact (hShift.comp_right (omegaInfinity C z)).trans (hEval.comp_left (shiftFunctor s' t' n))

/-- For natural `n`, the shifted evaluation functor `Ω∞−n` is homotopic to
evaluation at any pointed finite space isomorphic in the homotopy category to
the `n`-fold suspension of the zero-sphere. -/
theorem areHomotopic_shiftedOmegaInfinity_evalAtVertex (C : SSet.{u + 1}) [C.Quasicategory]
    (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    {s t : (spectrumObjects C : SSet.{u + 1}) ⟶
      (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj (spectrumObjects C : SSet.{u + 1})}
    (hs : IsSuspensionSection s) (htLoop : IsLoopSection t)
    {a : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶
      (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj (pointedFiniteSpaces.{u} : SSet.{u + 1})}
    (ha : IsSuspensionSection a) (n : ℕ) (x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hx : Nonempty (HomotopyCategory.mk
      ((functorPow (suspension a) n).app (op ⦋0⦌) z.val) ≅ HomotopyCategory.mk x)) :
    AreHomotopic (shiftFunctor s t (n : ℤ) ≫ omegaInfinity C z)
      ((spectrumObjects C).ι ≫ evalAtVertex x C) := by
  let : P.{u}.Quasicategory := pointedFiniteSpaces_quasicategory
  let : (reducedExcisiveFunctors P.{u} C : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors P.{u} C
  let : (spectrumObjects C : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors P.{u} C
  have hPushP : AdmitsPushouts P.{u} :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts P.{u}).mp
      admitsFiniteColimits_pointedFiniteSpaces).2
  have hE : IsPointed (spectrumObjects C : SSet.{u + 1}) := isPointed_spectrumObjects C ht
  have hpE : AdmitsPullbacks (spectrumObjects C : SSet.{u + 1}) :=
    admitsPullbacks_spectrumObjects C hp
  have hStab := isStable_spectrumObjects C ht hp
  obtain ⟨T₀, hT₀, _⟩ := exists_equivalence_preSuspension isPointed_pointedFiniteSpaces
    hPushP ht hp ha
  let T : (spectrumObjects C : SSet.{u + 1}) ⟶ (spectrumObjects C : SSet.{u + 1}) := T₀
  have hT : T ≫ (spectrumObjects C).ι = (spectrumObjects C).ι ≫ (pre (suspension a)).app C := hT₀
  have hTLoop : AreHomotopic (T ≫ loopFunctor t) (𝟙 (spectrumObjects C : SSet.{u + 1})) :=
    preSuspension_comp_loopFunctor isPointed_pointedFiniteSpaces hE hpE ha hT₀ htLoop
  have hLoopSusp : AreHomotopic (loopFunctor t ≫ suspension s)
      (𝟙 (spectrumObjects C : SSet.{u + 1})) :=
    hStab.areHomotopic_loopFunctor_comp_suspension hs htLoop
  have hSuspT : AreHomotopic (suspension s) T := by
    have h₁ : AreHomotopic T (T ≫ loopFunctor t ≫ suspension s) := by
      have h := hLoopSusp.symm.comp_left T
      rwa [Category.comp_id] at h
    have h₂ : AreHomotopic (T ≫ loopFunctor t ≫ suspension s) (suspension s) := by
      have h := hTLoop.comp_right (suspension s)
      rwa [Category.id_comp, Category.assoc] at h
    exact (h₁.trans h₂).symm
  have hPow : AreHomotopic (shiftFunctor s t (n : ℤ)) (functorPow T n) := by
    have h := areHomotopic_functorZPow hSuspT (AreHomotopic.refl (loopFunctor t)) (n : ℤ)
    simpa only [shiftFunctor, functorZPow, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] using h
  have hPowEval : functorPow T n ≫ omegaInfinity C z =
      (spectrumObjects C).ι ≫
        evalAtVertex ((functorPow (suspension a) n).app (op ⦋0⦌) z.val) C := by
    rw [omegaInfinity, ← Category.assoc, functorPow_comp_ι hT n, Category.assoc,
      pre_app_comp_evalAtVertex]
  obtain ⟨i⟩ := hx
  have hEvalIso : AreHomotopic
      ((spectrumObjects C).ι ≫
        evalAtVertex ((functorPow (suspension a) n).app (op ⦋0⦌) z.val) C)
      ((spectrumObjects C).ι ≫ evalAtVertex x C) :=
    (areHomotopic_evalAtVertex_of_iso (C := C) i).comp_left (spectrumObjects C).ι
  exact (hPow.comp_right (omegaInfinity C z)).trans (hPowEval ▸ hEvalIso)

end HigherAlgebra.Spectra
