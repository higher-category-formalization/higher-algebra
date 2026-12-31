module

public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Stable.ShiftFunctors
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Excision.Evaluation
import HigherAlgebra.Excision.FilteredColimits
import HigherAlgebra.Excision.IntrinsicLoops
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.FiniteSpaces.CompactObjects
import HigherAlgebra.FiniteSpaces.PointedInduction
import HigherAlgebra.FiniteSpaces.Smallness
import HigherAlgebra.Pointed.NerveSuspension
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Spectra.ShiftedEvaluation
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.SuspensionObjects
import HigherAlgebra.Stable.TruncatedObjects
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter2.TruncatedKanComplexes
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.SliceMappingSpaces
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import HigherToposTheory.Chapter7.ToposShape.ProSpaces
import HigherToposTheory.Chapter7.YonedaPathComponents
import LeanFormalizations.Quasicategories.KanFiberEquivalence

/-!
# The sphere spectrum as a compact generator of spectrum objects in spaces

For any pointed zero-sphere `z`, evaluation `Ω∞ : Sp(𝒮) ⟶ 𝒮` admits a left
adjoint `L`. Its value `𝕊 := L(*)` at the one-point space is compact in `Sp(𝒮)`,
corepresents `π₀ ∘ Ω∞` on `hSp(𝒮)`, and detects zero objects in `Sp(𝒮)` via its
shifts.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.FunctorFilteredColimits
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.Spectra HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal IsZero cylinderMappingFiber
  cylinderMappingFiber_kanComplex)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

attribute [local instance] cylinderMappingFiber_kanComplex

private abbrev Q := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]

private theorem admitsPullbacks_spaces : AdmitsPullbacks spaces.{u} :=
  fun p => admitsSmallLimits_spaces.{u} p

/-- `((ihom onePointSpace.obj).obj X)` is isomorphic to `X`. -/
private noncomputable def ihomOnePointIso (X : SSet.{u}) :
    (ihom onePointSpace.{u}.obj).obj X ≅ X := by
  let hterm : Limits.IsTerminal onePointSpace.{u}.obj :=
    Functor.isTerminalConst _ Limits.Types.isTerminalPUnit
  let u : X ⟶ (ihom onePointSpace.{u}.obj).obj X :=
    curry (CartesianMonoidalCategory.snd onePointSpace.{u}.obj X)
  let v : (ihom onePointSpace.{u}.obj).obj X ⟶ X :=
    CartesianMonoidalCategory.lift (hterm.from _) (𝟙 _) ≫
      (ihom.ev onePointSpace.{u}.obj).app X
  refine ⟨v, u, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
    dsimp only [v]
    rw [CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc]
    have h1 : CartesianMonoidalCategory.snd onePointSpace.{u}.obj
          ((ihom onePointSpace.{u}.obj).obj X) ≫
        CartesianMonoidalCategory.lift (hterm.from ((ihom onePointSpace.{u}.obj).obj X))
          (𝟙 ((ihom onePointSpace.{u}.obj).obj X)) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hterm.hom_ext _ _
      · simp
    rw [h1, Category.id_comp]
  · dsimp only [u, v]
    have h : u ≫ CartesianMonoidalCategory.lift (hterm.from _) (𝟙 _) =
        CartesianMonoidalCategory.lift (hterm.from _) (𝟙 _) ≫ (onePointSpace.{u}.obj ◁ u) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hterm.hom_ext _ _
      · simp
    change (u ≫ CartesianMonoidalCategory.lift (hterm.from _) (𝟙 _)) ≫
      (ihom.ev onePointSpace.{u}.obj).app X = 𝟙 X
    rw [h, Category.assoc]
    have hev : (onePointSpace.{u}.obj ◁ u) ≫ (ihom.ev onePointSpace.{u}.obj).app X =
        CartesianMonoidalCategory.snd onePointSpace.{u}.obj X := by
      rw [← uncurry_eq, uncurry_curry]
    rw [hev]
    exact CartesianMonoidalCategory.lift_snd _ _

/-- If `cylinderMappingFiber (*, Y)` is `(-2)`-truncated in `spaces`, then `Y` is final. -/
private theorem isFinal_spaces_of_isHomotopyTruncated_cylinder {Y : spaces.{u} _⦋0⦌}
    (h : IsHomotopyTruncated (-2) (cylinderMappingFiber (spaces.ofKan onePointSpace.{u}) Y)) :
    IsFinal spaces.{u} Y := by
  have hY : spaces.ofKan (spaces.vertexEquiv Y) = Y := spaces.ofKan_vertexEquiv Y
  rw [← hY] at h ⊢
  let A : KanCat.{u} := spaces.vertexEquiv Y
  let : A.obj.KanComplex := A.property
  let : (HigherToposTheory.rightMappingSpace (spaces.ofKan onePointSpace.{u})
      (spaces.ofKan A)).KanComplex := HigherToposTheory.rightMappingSpace_kanComplex _ _
  have hright : IsHomotopyTruncated (-2)
      (HigherToposTheory.rightMappingSpace (spaces.ofKan onePointSpace.{u}) (spaces.ofKan A)) :=
    (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (-2) _ _).2 h
  have hcomp := spacesInternalHomToRightMapping_homotopyInverse onePointSpace.{u} A
  have htrLift : IsHomotopyTruncated (-2)
      ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom onePointSpace.{u}.obj).obj A.obj)) :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hcomp (-2)).2 hright
  have htr : IsHomotopyTruncated (-2) ((ihom onePointSpace.{u}.obj).obj A.obj) :=
    (isHomotopyTruncated_ulift_iff _ (-2)).1 htrLift
  have hA : IsHomotopyTruncated (-2) A.obj :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (ihomOnePointIso A.obj).hom) (-2)).1 htr
  exact (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_spaces_iff (-2) A.obj).2 hA)

/-- Pullback of a final object over a final object along a map from a final object is final. -/
private theorem isFinal_zero_zero_of_isPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    (h10 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h01 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (h11 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) := by
  have hr : IsEquivalenceEdge (SSet.ι₁ ≫ σ) := by
    let e := Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ σ))
    have hsrc_eq : C.δ 1 (SSet.yonedaEquiv (SSet.ι₁ ≫ σ)) =
        σ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← Category.assoc,
        SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    have htgt_eq : C.δ 0 (SSet.yonedaEquiv (SSet.ι₁ ≫ σ)) =
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc,
        SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (hsrc_eq.symm ▸ h01)).isTerminal_homotopyCategory
    obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (htgt_eq.symm ▸ h11)).isTerminal_homotopyCategory
    have heq : SSet.HomotopyCategory.homMk e = (t₁.uniqueUpToIso t₂).hom := t₂.hom_ext _ _
    change IsIso (SSet.HomotopyCategory.homMk e)
    rw [heq]
    infer_instance
  have hl : IsEquivalenceEdge (SSet.ι₀ ≫ σ) := (isPullbackSquare_iff_isEquivalenceEdge_ι₀ σ hr).1 hσ
  let e₀ := Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ σ))
  have hsrc : C.δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ σ)) =
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← Category.assoc,
      SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  have htgt : C.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ σ)) =
      σ.app (op ⦋0⦌) (squareShapeVertex 1 0) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc,
      SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  have : IsIso (SSet.HomotopyCategory.homMk e₀) := hl
  exact isFinal_of_nonempty_iso h10 ⟨eqToIso (congrArg mk htgt).symm ≪≫
    (asIso (SSet.HomotopyCategory.homMk e₀)).symm ≪≫ eqToIso (congrArg mk hsrc)⟩

/-- Evaluation at isomorphic vertices yields homotopic functors. -/
private theorem areHomotopic_evalAtVertex_iso {A C : SSet.{u}} [C.Quasicategory]
    {x y : A _⦋0⦌} (e : mk x ≅ mk y) :
    AreHomotopic (evalAtVertex x C) (evalAtVertex y C) := by
  let ev : A ⟶ (ihom ((ihom A).obj C)).obj C :=
    curry ((β_ ((ihom A).obj C) A).hom ≫ (ihom.ev A).app C)
  have hval (a : A _⦋0⦌) :
      ev.app (op ⦋0⦌) a = functionSpaceVertexEquiv ((ihom A).obj C) C (evalAtVertex a C) := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    have h1 : SSet.yonedaEquiv.symm (ev.app (op ⦋0⦌) a) = SSet.yonedaEquiv.symm a ≫ ev := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h2 : uncurry (SSet.yonedaEquiv.symm (ev.app (op ⦋0⦌) a)) =
        (((ihom A).obj C) ◁ SSet.yonedaEquiv.symm a) ≫ (β_ _ _).hom ≫ (ihom.ev A).app C := by
      rw [h1, uncurry_natural_left, uncurry_curry]
    have h3 : uncurry (SSet.yonedaEquiv.symm
        (functionSpaceVertexEquiv ((ihom A).obj C) C (evalAtVertex a C))) =
        CartesianMonoidalCategory.fst ((ihom A).obj C) (Δ[0] : SSet.{u}) ≫ evalAtVertex a C := by
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [hconst, Category.id_comp] using
        LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint (evalAtVertex a C) Δ[0]
    rw [h2, h3]
    change (((ihom A).obj C) ◁ SSet.yonedaEquiv.symm a) ≫ (β_ _ _).hom ≫ (ihom.ev A).app C =
      CartesianMonoidalCategory.fst ((ihom A).obj C) (Δ[0] : SSet.{u}) ≫
        CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _) ≫ (ihom.ev A).app C
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
        CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
        CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      have ha : SSet.yonedaEquiv.symm a = SSet.const a :=
        SSet.yonedaEquiv.symm_apply_eq.mpr (SSet.yonedaEquiv_const a).symm
      rw [ha, SSet.comp_const]
    · simp
  have h := (mapHomotopyCategory ev).mapIso e
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  refine ⟨eqToIso (congrArg mk (hval x)).symm ≪≫ h ≪≫ eqToIso (congrArg mk (hval y))⟩

/-- A family `m ↦ (shiftFunctor s t m)(x)` is a suspension family. -/
private theorem isSuspensionFamily_shiftFunctor {C : SSet.{u}} [C.Quasicategory]
    (hC : IsStable C) {s t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (hs : IsSuspensionSection s) (ht : IsLoopSection t) (x : C _⦋0⦌) :
    IsSuspensionFamily (fun m : ℤ => (Stable.shiftFunctor s t m).app (op ⦋0⦌) x) := by
  intro m
  have hadd := hC.areHomotopic_shiftFunctor_add hs ht m 1
  have h1 : Stable.shiftFunctor s t 1 = suspension s := by rw [Stable.shiftFunctor, functorZPow_one]
  rw [h1] at hadd
  obtain ⟨e⟩ := AreHomotopic.iso_app_zero hadd x
  let xm := (Stable.shiftFunctor s t m).app (op ⦋0⦌) x
  have hsq := hs.isSuspensionSquare xm
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := (functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) xm)
  have hev (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
      σ.app (op ⦋0⦌) v = (evalAtVertex v C).app (op ⦋0⦌) (s.app (op ⦋0⦌) xm) := by
    have h := evalAtVertex_app_functionSpaceVertexEquiv σ v
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hS : IsSuspension xm ((suspension s).app (op ⦋0⦌) xm) :=
    ⟨σ, ⟨(hev _).symm ▸ hsq.zero_one, hsq.isPushoutSquare⟩,
      (hev _).symm ▸ hsq.one_zero, (hev _).symm ▸ hsq.zero_zero, (hev _).symm ▸ hsq.one_one⟩
  exact IsSuspension.congr hS ⟨Iso.refl _⟩ ⟨e⟩

/-- If every shifted `Ω∞(E[n])` is final in `spaces`, then `E` is a zero object of `Sp(𝒮)`. -/
private theorem isZero_spectrum_of_isFinal_shiftedOmegaInfinity
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    {s t : (spectrumObjects spaces.{u} : SSet.{u + 1}) ⟶
      (ihom Q).obj (spectrumObjects spaces.{u} : SSet.{u + 1})}
    (hs : IsSuspensionSection s) (ht : IsLoopSection t)
    (E : (spectrumObjects spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hFinalOmega : ∀ n : ℤ,
      IsFinal spaces.{u} ((Stable.shiftFunctor s t n ≫ omegaInfinity spaces.{u} z).app (op ⦋0⦌) E)) :
    IsZero (spectrumObjects spaces.{u} : SSet.{u + 1}) E := by
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : P.Quasicategory := pointedFiniteSpaces_quasicategory
  let : (reducedExcisiveFunctors pointedFiniteSpaces.{u} spaces.{u} : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors _ _
  let Sp : SSet.{u + 1} := spectrumObjects spaces.{u}
  let : Sp.Quasicategory := quasicategory_spectrumObjects spaces.{u}
  have htSpaces : ∃ t, IsFinal spaces.{u} t := exists_isFinal_spaces
  have hpSpaces : AdmitsPullbacks spaces.{u} := admitsPullbacks_spaces
  have hSp : IsStable Sp := isStable_spectrumObjects htSpaces hpSpaces
  let ιSp := (spectrumObjects spaces.{u}).ι
  let PropFin : ObjectProperty P.HomotopyCategory := fun X =>
    ∀ n : ℤ, IsFinal spaces.{u}
      ((Stable.shiftFunctor s t n ≫ ιSp ≫
        evalAtVertex (HomotopyCategory.objEquiv X) spaces.{u}).app (op ⦋0⦌) E)
  have hPropIso : PropFin.IsClosedUnderIsomorphisms := ⟨fun {X Y} iso hX => by
    induction X using SSet.HomotopyCategory.rec with | mk x =>
    induction Y using SSet.HomotopyCategory.rec with | mk y =>
    intro n
    have hhom := (areHomotopic_evalAtVertex_iso (C := spaces.{u}) iso).comp_left
      (Stable.shiftFunctor s t n ≫ ιSp)
    exact isFinal_of_nonempty_iso (hX n) (AreHomotopic.iso_app_zero hhom E)⟩
  have hZero : ∀ x, IsZero P x → PropFin (mk x) := by
    intro x hx n
    let En := (Stable.shiftFunctor s t n).app (op ⦋0⦌) E
    have hred : IsReduced ((functionSpaceVertexEquiv P spaces.{u}).symm (ιSp.app (op ⦋0⦌) En)) :=
      (mem_fullSubcategory_obj_zero _ _).mp En.property.2
    have hval := evalAtVertex_app_functionSpaceVertexEquiv
      ((functionSpaceVertexEquiv P spaces.{u}).symm (ιSp.app (op ⦋0⦌) En)) x
    rw [Equiv.apply_symm_apply] at hval
    exact hval ▸ hred x hx.2
  have hSphere : ∀ w, IsZeroSphere w → PropFin (mk w) := by
    intro w hw
    obtain ⟨iso⟩ := nonempty_iso_of_isZeroSphere z.property hw
    exact hPropIso.of_iso iso hFinalOmega
  have hPull : ∀ σ : Q ⟶ P, IsPushoutSquare σ →
      PropFin (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      PropFin (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
      PropFin (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
      PropFin (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
    intro σ hσ h10 h01 h11 n
    let En := (Stable.shiftFunctor s t n).app (op ⦋0⦌) E
    let F := (functionSpaceVertexEquiv P spaces.{u}).symm (ιSp.app (op ⦋0⦌) En)
    have hF : IsExcisive F := (mem_fullSubcategory_obj_zero _ _).mp En.property.1
    have hpb : IsPullbackSquare (σ ≫ F) := hF σ hσ
    have hval (v : Q _⦋0⦌) : (σ ≫ F).app (op ⦋0⦌) v =
        ((Stable.shiftFunctor s t n ≫ ιSp ≫
          evalAtVertex (σ.app (op ⦋0⦌) v) spaces.{u}).app (op ⦋0⦌) E) := by
      change F.app (op ⦋0⦌) (σ.app (op ⦋0⦌) v) = _
      have h := evalAtVertex_app_functionSpaceVertexEquiv F (σ.app (op ⦋0⦌) v)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    change IsFinal spaces.{u} ((Stable.shiftFunctor s t n ≫ ιSp ≫
      evalAtVertex (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) spaces.{u}).app (op ⦋0⦌) E)
    rw [← hval (squareShapeVertex 0 0)]
    have h10' : IsFinal spaces.{u} ((σ ≫ F).app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
      rw [hval]; exact h10 n
    have h01' : IsFinal spaces.{u} ((σ ≫ F).app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
      rw [hval]; exact h01 n
    have h11' : IsFinal spaces.{u} ((σ ≫ F).app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
      rw [hval]; exact h11 n
    exact isFinal_zero_zero_of_isPullbackSquare hpb h10' h01' h11'
  obtain ⟨a, ha⟩ := exists_isSuspensionSection_pointedFiniteSpaces.{u}
  have hPushP : AdmitsPushouts P :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts P).mp
      admitsFiniteColimits_pointedFiniteSpaces).2
  obtain ⟨T₀, hT₀, _⟩ := exists_equivalence_preSuspension isPointed_pointedFiniteSpaces
    hPushP htSpaces hpSpaces ha
  let T : Sp ⟶ Sp := T₀
  have hT : T ≫ ιSp = ιSp ≫ (pre (suspension a)).app spaces.{u} := hT₀
  have hTLoop : AreHomotopic (T ≫ loopFunctor t) (𝟙 Sp) :=
    preSuspension_comp_loopFunctor isPointed_pointedFiniteSpaces hSp.1
      (isStable_iff_admitsPullbacks_and_admitsPushouts.mp hSp).2.1 ha hT₀ ht
  have hLoopSusp : AreHomotopic (loopFunctor t ≫ suspension s) (𝟙 Sp) :=
    hSp.areHomotopic_loopFunctor_comp_suspension hs ht
  have hSuspT : AreHomotopic (suspension s) T := by
    have h1 : AreHomotopic T (T ≫ loopFunctor t ≫ suspension s) := by
      have h := hLoopSusp.symm.comp_left T
      rwa [Category.comp_id] at h
    have h2 : AreHomotopic (T ≫ loopFunctor t ≫ suspension s) (suspension s) := by
      have h := hTLoop.comp_right (suspension s)
      rwa [Category.id_comp, Category.assoc] at h
    exact (h1.trans h2).symm
  have hSusp : ∀ x y sq, IsSuspensionSquare x y sq → PropFin (mk x) → PropFin (mk y) := by
    intro x y sq hsq hx n
    have ha_sq := ha.isSuspensionSquare x
    obtain ⟨iso⟩ := ha_sq.nonempty_iso hsq
    have h1 : AreHomotopic (Stable.shiftFunctor s t (n + 1)) (Stable.shiftFunctor s t n ≫ T) := by
      have hadd := (hSp.areHomotopic_shiftFunctor_add hs ht n 1).symm
      have h1eq : Stable.shiftFunctor s t 1 = suspension s := by
        rw [Stable.shiftFunctor, functorZPow_one]
      rw [h1eq] at hadd
      exact hadd.trans (hSuspT.comp_left (Stable.shiftFunctor s t n))
    have h2 : AreHomotopic
        (Stable.shiftFunctor s t (n + 1) ≫ ιSp ≫ evalAtVertex x spaces.{u})
        (Stable.shiftFunctor s t n ≫ ιSp ≫ evalAtVertex y spaces.{u}) := by
      have hA := h1.comp_right (ιSp ≫ evalAtVertex x spaces.{u})
      have hB : (Stable.shiftFunctor s t n ≫ T) ≫ ιSp ≫ evalAtVertex x spaces.{u} =
          Stable.shiftFunctor s t n ≫ ιSp ≫
            evalAtVertex ((suspension a).app (op ⦋0⦌) x) spaces.{u} := by
        rw [Category.assoc, ← Category.assoc T, hT, Category.assoc,
          pre_app_comp_evalAtVertex]
      rw [hB] at hA
      exact hA.trans ((areHomotopic_evalAtVertex_iso (C := spaces.{u}) iso).comp_left
        (Stable.shiftFunctor s t n ≫ ιSp))
    exact isFinal_of_nonempty_iso (hx (n + 1)) (AreHomotopic.iso_app_zero h2 E)
  have hPush : StableUnderColimitsOfShape PropFin (Λ[2, 0] : SSet.{u + 1}) :=
    stableUnderPushouts_of_pullbackPushout_and_suspension isPointed_pointedFiniteSpaces
      hPushP PropFin hZero hPull hSusp
  have hall : ∀ x : P _⦋0⦌, IsFinal spaces.{u} ((ιSp ≫ evalAtVertex x spaces.{u}).app (op ⦋0⦌) E) := by
    intro x
    have h := @forall_pointedFiniteSpaces_of_pushouts PropFin hPropIso hZero hSphere hPush (mk x) 0
    change IsFinal spaces.{u} ((Stable.shiftFunctor s t 0 ≫ ιSp ≫ evalAtVertex x spaces.{u}).app
      (op ⦋0⦌) E) at h
    simpa only [Stable.shiftFunctor, functorZPow_zero, Category.id_comp] using h
  have hFinFun : IsFinal ((ihom P).obj spaces.{u}) (ιSp.app (op ⦋0⦌) E) :=
    SliceClassification.isFinal_functor_of_pointwise hall
  let Psp : ObjectProperty ((ihom P).obj spaces.{u}).HomotopyCategory := fun X =>
    let F := (functionSpaceVertexEquiv P spaces.{u}).symm (HomotopyCategory.objEquiv X)
    IsExcisive F ∧ IsReduced F
  have hSpEq : spectrumObjects spaces.{u} = fullSubcategory _ Psp := by
    ext d σ
    exact forall_and.symm
  have hff : SimplicialMap.IsFullyFaithful ιSp := by
    change SimplicialMap.IsFullyFaithful (spectrumObjects spaces.{u}).ι
    rw [hSpEq]
    exact isFullyFaithful_fullSubcategory_ι Psp
  obtain ⟨z₀, hz₀⟩ := hSp.1
  exact isZero_of_isFinal hz₀ (isFinal_of_isFullyFaithful hff hFinFun)

/-- For any pointed zero-sphere `z`, evaluation `Ω∞ : Sp(𝒮) ⟶ 𝒮` admits a left
adjoint `L` whose value `𝕊 := L(*)` at the one-point space is compact in `Sp(𝒮)`,
corepresents `π₀ ∘ Ω∞` on `hSp(𝒮)`, and detects zero objects in `Sp(𝒮)` via its
shifts. -/
public theorem exists_sphereSpectrum
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    let Sp : SSet.{u + 1} := spectrumObjects spaces.{u}
    ∃ (L : spaces.{u} ⟶ Sp) (_ : IsQuasicategoryLeftAdjoint L (omegaInfinity spaces.{u} z)),
      let 𝕊 : Sp _⦋0⦌ := L.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
      IsCompactObject.{u + 1, u} 𝕊 ∧
      Nonempty ((mapHomotopyCategory (omegaInfinity spaces.{u} z) ⋙ spacesπ₀).CorepresentableBy
        (mk 𝕊)) ∧
      ∀ (s t : Sp ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj Sp),
        IsSuspensionSection s → IsLoopSection t →
        ∀ E : Sp _⦋0⦌,
          (∀ n : ℤ, Subsingleton (mk 𝕊 ⟶ mk ((Stable.shiftFunctor s t n).app (op ⦋0⦌) E))) →
          IsZero Sp E := by
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : P.Quasicategory := pointedFiniteSpaces_quasicategory
  let : (reducedExcisiveFunctors pointedFiniteSpaces.{u} spaces.{u} : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors _ _
  let Sp : SSet.{u + 1} := spectrumObjects spaces.{u}
  let : Sp.Quasicategory := quasicategory_spectrumObjects spaces.{u}
  have hSpaces := isPresentableQuasicategory_spaces.{u}
  have htSpaces : ∃ t, IsFinal spaces.{u} t := exists_isFinal_spaces
  have hpSpaces : AdmitsPullbacks spaces.{u} := admitsPullbacks_spaces
  have hSp : IsStable Sp := isStable_spectrumObjects htSpaces hpSpaces
  obtain ⟨_, hadj⟩ := presentable_and_exists_leftAdjoint_eval_reducedExcisiveFunctors
    isEssentiallySmallQuasicategory_pointedFiniteSpaces hSpaces
  obtain ⟨L₀, hL₀⟩ := hadj z.val
  let L : spaces.{u} ⟶ Sp := L₀
  let hL' : IsQuasicategoryLeftAdjoint L (omegaInfinity spaces.{u} z) := hL₀
  let pt : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace.{u}
  let 𝕊 : Sp _⦋0⦌ := L.app (op ⦋0⦌) pt
  refine ⟨L, hL', ?_, ?_, ?_⟩
  · -- 1. Compactness of `𝕊 = L(*)`.
    have hptFin : IsFiniteSpace (mk pt) :=
      colimitClosure_app (𝒦 := fun K : SSet.{u + 1} => K.Finite)
        onePointSpaceVertex.{u} (stdSimplex.obj₀Equiv.symm 0)
    have hpt : IsCompactObject.{u + 1, u} pt := isCompactObject_of_isFiniteSpace hptFin
    exact isCompactObject_leftAdjoint_eval_reducedExcisiveFunctors
      hasLeftExactFilteredColimits_spaces hL₀ hpt
  · -- 2. `mk 𝕊` corepresents `mapHomotopyCategory Ω∞ ⋙ spacesπ₀`.
    obtain ⟨adj⟩ := hL'.nonempty_adjunction
    exact ⟨{
      homEquiv {E} := (adj.homEquiv (mk pt) E).trans spacesπ₀CorepresentableBy.homEquiv
      homEquiv_comp {E E'} g f := by
        let f' : (mapHomotopyCategory L).obj (mk pt) ⟶ E := f
        change spacesπ₀CorepresentableBy.homEquiv (adj.homEquiv (mk pt) E' (f' ≫ g)) =
          spacesπ₀.map ((mapHomotopyCategory (omegaInfinity spaces.{u} z)).map g)
            (spacesπ₀CorepresentableBy.homEquiv (adj.homEquiv (mk pt) E f'))
        rw [adj.homEquiv_naturality_right, spacesπ₀CorepresentableBy.homEquiv_comp] }⟩
  · -- 3. Shifts of `𝕊` detect zero objects in `Sp(𝒮)`.
    intro s t hs ht E hE
    refine isZero_spectrum_of_isFinal_shiftedOmegaInfinity z hs ht E fun n => ?_
    let En : Sp _⦋0⦌ := (Stable.shiftFunctor s t n).app (op ⦋0⦌) E
    have hsub (m : ℤ) : Subsingleton (mk ((Stable.shiftFunctor s t m).app (op ⦋0⦌) 𝕊) ⟶ mk En) := by
      have := hSp.isEquivalence_mapHomotopyCategory_shiftFunctor hs ht (-m)
      have h1 := AreHomotopic.iso_app_zero (hSp.areHomotopic_shiftFunctor_add hs ht m (-m)) 𝕊
      rw [add_neg_cancel] at h1
      have h0 : (Stable.shiftFunctor s t 0).app (op ⦋0⦌) 𝕊 = 𝕊 := by
        rw [Stable.shiftFunctor, functorZPow_zero]; rfl
      have h2 := AreHomotopic.iso_app_zero (hSp.areHomotopic_shiftFunctor_add hs ht n (-m)) E
      obtain ⟨e₁⟩ := h1
      obtain ⟨e₂⟩ := h2
      have eqv : (mk ((Stable.shiftFunctor s t m).app (op ⦋0⦌) 𝕊) ⟶ mk En) ≃
          (mk 𝕊 ⟶ mk ((Stable.shiftFunctor s t (n + -m)).app (op ⦋0⦌) E)) :=
        (Functor.FullyFaithful.ofFullyFaithful
          (mapHomotopyCategory (Stable.shiftFunctor s t (-m)))).homEquiv.trans
          ((e₁ ≪≫ eqToIso (congrArg mk h0)).homCongr e₂)
      let := hE (n + -m)
      exact eqv.subsingleton
    have hfam := isSuspensionFamily_shiftFunctor hSp hs ht 𝕊
    have htr1 : IsHomotopyTruncated (-1) (cylinderMappingFiber 𝕊 En) := by
      have h := (hfam.isHomotopyTruncated_iff hSp (y := En) (k := -1) le_rfl).2 (fun m _ => hsub m)
      simpa only [Stable.shiftFunctor, functorZPow_zero, NatTrans.id_app,
        ConcreteCategory.id_apply] using h
    obtain ⟨o, -⟩ := exists_isNullMap hSp 𝕊 En
    have htr2 : IsHomotopyTruncated (-2) (cylinderMappingFiber 𝕊 En) :=
      isHomotopyTruncated_neg_two_iff.mpr
        ((isHomotopyTruncated_neg_one_iff.mp htr1).resolve_left
          (fun hi => (nonempty_isInitial_iff_isEmpty.mp hi).false o))
    obtain ⟨d, hd⟩ := hL'.exists_mappingSpace_equivalence pt En
    have htr2' : IsHomotopyTruncated (-2)
        (cylinderMappingFiber pt ((omegaInfinity spaces.{u} z).app (op ⦋0⦌) En)) :=
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences_of_categoricalEquivalences hd) (-2)).1 htr2
    exact isFinal_spaces_of_isHomotopyTruncated_cylinder htr2'

end HigherAlgebra.Spectra
