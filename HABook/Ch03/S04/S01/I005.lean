module

public import HASpec.Ch03.S04.S01.I005
import HABook.Ch03.S04.S01.I003
import HigherAlgebra.Module.NullArrowEvaluation
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherAlgebra.Module.InertFiberObjects
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import HigherAlgebra.Module.OperadicModuleTildeAlgebras
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration

open CategoryTheory HigherAlgebra HigherAlgebra.Module HigherAlgebra.Operad
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (IsPushforward InertEdgeModTilde
  overMappingSpaceHomEquiv_naturality overMappingSpaceHomEquiv_val_eq_uncurry pushforwardOverIso
  pushforwardOverIso_vertex)
open HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift tensorProductIsBinaryProduct)
open HigherToposTheory (IsEquivalenceEdge overMappingSpace overMappingSpaceHomEquiv overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration isCategoricalFibration_iff_categoricalFibrations)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen (IsFlat)
open scoped Simplicial

universe u

namespace HABook

private theorem isClosedUnderIsomorphisms_moduleSections {O C M : SSet.{u}}
    [O.Quasicategory] [C.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}
    [InnerFibration q] {π : M ⟶ O}
    {ev : pullback π (HigherAlgebra.Module.OperadicModuleTildeAlgebras.e₀ r) ⟶ C}
    {hevM : ev ≫ q = pullback.snd π _ ≫ HigherAlgebra.Module.OperadicModuleTildeAlgebras.e₁ r}
    (hpush : IsPushforward _ _ _ q M π ev hevM) :
    let T := HigherAlgebra.Module.OperadicModuleTildeAlgebras.ModTilde r q π ev
    let S := overMappingSpace (Over.mk (𝟙 O)) (Over.mk (T.ι ≫ π))
    ObjectProperty.IsClosedUnderIsomorphisms (fun F : S.HomotopyCategory ↦
      ∀ e : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r e →
        InertEdgeModTilde r q π ev
          (e ≫ (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left)) := by
  intro T S
  let p := T.ι ≫ π
  let a := HigherAlgebra.Module.OperadicModuleTildeAlgebras.e₀ r
  let b := HigherAlgebra.Module.OperadicModuleTildeAlgebras.e₁ r
  let S' := overMappingSpace (Over.mk (𝟙 O)) (Over.mk π)
  let ι : S ⟶ S' := pullback.lift (pullback.fst ((ihom O).map p) (functionSpaceDiagramPoint (𝟙 O)) ≫
      (ihom O).map T.ι) (pullback.snd _ _) (by
        change _ ≫ (ihom O).map π = pullback.snd ((ihom O).map p) (functionSpaceDiagramPoint (𝟙 O)) ≫
          functionSpaceDiagramPoint (𝟙 O)
        rw [Category.assoc, ← Functor.map_comp, pullback.condition])
  have hιfst : ι ≫ pullback.fst ((ihom O).map π) (functionSpaceDiagramPoint (𝟙 O)) =
      pullback.fst ((ihom O).map p) (functionSpaceDiagramPoint (𝟙 O)) ≫ (ihom O).map T.ι :=
    pullback.lift_fst _ _ _
  let Ψ := ι ≫ (pushforwardOverIso hpush).hom
  have hι (v : S _⦋0⦌) :
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk π) (ι.app _ v)).left =
        (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk p) v).left ≫ T.ι := by
    rw [overMappingSpaceVertexEquiv_left, overMappingSpaceVertexEquiv_left,
      Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_post]
    refine (ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hιfst (op ⦋0⦌)) v).trans ?_
    exact congrArg (((ihom O).map T.ι).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _).symm
  let F (v : S _⦋0⦌) := (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk p) v).left
  let G (v : S _⦋0⦌) := (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk q) (Ψ.app _ v)).left
  have hF (v) : F v ≫ p = 𝟙 O := Over.w (overMappingSpaceVertexEquiv _ _ v)
  have hG (v) : G v ≫ q = b := Over.w (overMappingSpaceVertexEquiv _ _ (Ψ.app _ v))
  have hEval (v : S _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ O)
      (f : (Δ[1] : SSet.{u}) ⟶ _) (hf : f ≫ a = e) :
      f ≫ G v = pullback.lift ((e ≫ F v) ≫ T.ι) f (by
        rw [Category.assoc, Category.assoc, hF v, Category.comp_id, hf]) ≫ ev := by
    change f ≫ (overMappingSpaceVertexEquiv _ _ ((pushforwardOverIso hpush).hom.app _
      (ι.app _ v))).left = _
    rw [pushforwardOverIso_vertex hpush, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hι,
        ← Category.assoc f a, hf, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.comp_id]
  let : InnerFibration (Over.mk q).hom := inferInstanceAs (InnerFibration q)
  let : (Over.mk q).left.Quasicategory := ‹C.Quasicategory›
  let : (overMappingSpace (Over.mk b) (Over.mk q)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let : InnerFibration (q ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹C.Quasicategory›
  refine ⟨fun {x y} i hx e he ↦ ?_⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  change ∀ d : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r d → InertEdgeModTilde r q π ev (d ≫ F x) at hx
  change InertEdgeModTilde r q π ev (e ≫ F y)
  refine ⟨by change IsInertEdge r ((e ≫ F y) ≫ p); rwa [Category.assoc, hF y, Category.comp_id], ?_⟩
  intro f hf hf₁
  have hfe : f ≫ a = e := by
    change f ≫ a = (e ≫ F y) ≫ p at hf
    rwa [Category.assoc, hF y, Category.comp_id] at hf
  have hfx : f ≫ a = (e ≫ F x) ≫ p := by rw [Category.assoc, hF x, Category.comp_id, hfe]
  have h₀ : IsInertEdge (q ≫ r) (f ≫ G x) := by
    rw [hEval x e f hfe]
    exact (hx e he).2 f hfx hf₁
  obtain ⟨H, _, hH⟩ := exists_homotopy_of_iso ((mapHomotopyCategory Ψ).mapIso i)
  have h₁ : IsInertEdge (q ≫ r) (f ≫ G y) := by
    refine ⟨?_, (isCocartesianEdge_comp_iff_of_homotopy (q := q ≫ r) H hH f).1 h₀.2⟩
    have hb (v : S _⦋0⦌) : (f ≫ G v) ≫ q ≫ r = (f ≫ b) ≫ r := by
      rw [← Category.assoc (f ≫ G v) q r, Category.assoc f (G v) q, hG v]
    rw [hb y]
    have hb₀ := h₀.1
    rwa [hb x] at hb₀
  rw [hEval y e f hfe] at h₁
  exact h₁

set_option maxHeartbeats 1000000 in
/-- Higher Algebra 3.4.1.5. The algebras in the operadic module category are equivalent to
arrows of algebras, via the specified evaluation map. -/
public theorem operadicModuleAlgebras : HASpec.operadicModuleAlgebras.{u} := by
  delta HASpec.operadicModuleAlgebras
  intro inert semiInert isNull ρ isInfinityOperad inertEdge semiInertEdge nullEdge
    isOperadMap isOperadFibration isFlatFibration O C _ _ r q s v0 v1 ArrO KO K0O OPointed
    e₀ e₁ e0Null e1Null ePointed O₁ isCoherent isPushforward fiberPreservesInert FunOver mapOver Alg
    evAlg hr hcoh hs hq MMod πM evM hevM hM AAlg πA evA hevA hA ModTilde pAlg θ hθπ hθev
    φAlg hφπ hφev ModOC j πModOC hjπ inertEdgeModTilde FunModOC mapModOC AlgModOC evMOC
    sSec hsSec γO hγO hγ₁ Xdom toPair toMMod toC toFunOver θRawOC
  have hr' : IsInfinityOperad r := hr
  have ha : categoricalFibrations e₀ := (isCategoricalFibration_iff_categoricalFibrations _).1 hcoh.2.2.1
  have hflat : IsFlat e₀ := fun σ ↦
    (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap e₀ σ).2 (hcoh.2.2.2 σ)
  have hqf : categoricalFibrations q := (isCategoricalFibration_iff_categoricalFibrations q).1 hq.2
  let : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  have hθ : categoricalFibrations θ :=
    categoricalFibrations_nullArrowRestriction (hevM := hevM) (hevA := hevA)
      hr' ha hflat hqf hM hA pAlg θ hθπ hθev
  have hN := isCartesianFibration_nullArrows_source hr'
  have hπA : categoricalFibrations πA := categoricalFibrations_of_isPushforward (hev := hevA)
    hN.categoricalFibrations (isFlat_of_isCartesianFibration hN) hqf hA
  let : InnerFibration πA :=
    IsCategoricalFibration.innerFibration ((isCategoricalFibration_iff_categoricalFibrations _).2 hπA)
  let : AAlg.Quasicategory := quasicategory_of_innerFibration πA
  have : ObjectProperty.IsClosedUnderIsomorphisms
      (fun v : AAlg.HomotopyCategory ↦
        fiberPreservesInert (K0O : SSet.{u}) e0Null e1Null AAlg πA evA (HomotopyCategory.objEquiv v)) :=
    isClosedUnderIsomorphisms_fiberPreservesInert (r := r) (q := q) (ev := evA) hN.categoricalFibrations
  have hpAlg : categoricalFibrations (pAlg.ι ≫ πA) :=
    categoricalFibrations.comp_mem _ _ (HigherToposTheory.categoricalFibrations_fullSubcategory_ι _) hπA
  let : InnerFibration (pAlg.ι ≫ πA) :=
    IsCategoricalFibration.innerFibration ((isCategoricalFibration_iff_categoricalFibrations _).2 hpAlg)
  let : (pAlg : SSet.{u}).Quasicategory := quasicategory_of_innerFibration (pAlg.ι ≫ πA)
  have hφAlg : categoricalEquivalences φAlg :=
    categoricalEquivalences_nullArrowAlgebraComparison (r := r) (hev := hevA)
      (trivialKanFibrations_nullArrowEvaluation hr' hcoh.1) hN.categoricalFibrations hA
      φAlg hφπ hφev
  let : InnerFibration (Over.mk q).hom := inferInstanceAs (InnerFibration q)
  let : FunOver.Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let : (Alg : SSet.{u}).Quasicategory := HigherToposTheory.fullSubcategory_quasicategory _
  have hπsnd : categoricalFibrations (snd (Alg : SSet.{u}) O) :=
    categoricalFibrations.of_isPullback
      (.of_is_product' (tensorProductIsBinaryProduct (Alg : SSet.{u}) O) terminalIsTerminal)
      ((quasicategory_iff_categoricalFibrations_terminal_from (Alg : SSet.{u})).1 inferInstance)
  let : ((Alg : SSet.{u}) ⊗ O).Quasicategory :=
    quasicategory_of_innerFibration (snd (Alg : SSet.{u}) O)
  have hπT : categoricalFibrations (ModTilde.ι ≫ πM) := by
    rw [← hθπ]
    exact categoricalFibrations.comp_mem _ _ hθ hpAlg
  have hπOC : categoricalFibrations πModOC :=
    categoricalFibrations.comp_mem _ _ (categoricalFibrations.pullback_snd θ φAlg hθ) hπsnd
  let : InnerFibration (ModTilde.ι ≫ πM) :=
    IsCategoricalFibration.innerFibration ((isCategoricalFibration_iff_categoricalFibrations _).2 hπT)
  let : InnerFibration πModOC :=
    IsCategoricalFibration.innerFibration ((isCategoricalFibration_iff_categoricalFibrations _).2 hπOC)
  let : (ModTilde : SSet.{u}).Quasicategory := quasicategory_of_innerFibration (ModTilde.ι ≫ πM)
  let : ModOC.Quasicategory := quasicategory_of_innerFibration πModOC
  have hθ' : quasicategoryIsofibrations θ := (categoricalFibrations_iff_quasicategoryIsofibrations θ).1 hθ
  have hj : categoricalEquivalences j := by
    change categoricalEquivalences (pullback.fst θ φAlg)
    let sq := (IsPullback.of_hasPullback θ φAlg).flip
    exact HigherToposTheory.categoricalEquivalences_of_pullbackMap sq (IsPullback.id_vert θ) hθ' hθ'
      (r := φAlg) (p := 𝟙 _) (q := 𝟙 _)
      (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])
      hφAlg (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      sq.w.symm (Category.comp_id _).symm
  let πT := ModTilde.ι ≫ πM
  let QT (F : O ⟶ (ModTilde : SSet.{u})) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ O, inertEdge r e → inertEdgeModTilde (e ≫ F)
  let QOC (F : O ⟶ ModOC) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ O, inertEdge r e → inertEdgeModTilde (e ≫ F ≫ j)
  let AlgT := mapsOverSubcomplex (𝟙 O) πT QT
  have : ObjectProperty.IsClosedUnderIsomorphisms
      (fun F : (overMappingSpace (Over.mk (𝟙 O)) (Over.mk πT)).HomotopyCategory ↦
        QT (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left) :=
    isClosedUnderIsomorphisms_moduleSections (hevM := hevM) hM
  obtain ⟨φ, hφ, hφe⟩ :=
    exists_categoricalEquivalences_mapsOverSubcomplex_comp (a := 𝟙 O) (Q := QOC) (Q' := QT)
      hjπ hj hπOC hπT (fun _ _ ↦ Iff.rfl)
  let Φ : (AlgModOC : SSet.{u}) ⟶ (AlgT : SSet.{u}) := φ
  have hΦe : categoricalEquivalences Φ := hφe
  have hΦ : Φ ≫ (AlgT.ι ≫ pullback.fst ((ihom O).map πT) (functionSpaceDiagramPoint (𝟙 O))) =
      (AlgModOC.ι ≫ pullback.fst ((ihom O).map πModOC) (functionSpaceDiagramPoint (𝟙 O))) ≫
        (ihom O).map j := hφ
  obtain ⟨θTilde, hθTilde, hθTildeEquiv⟩ :=
    operadicModuleTildeAlgebras O C r q hr hcoh hs hq MMod πM evM hevM hM sSec hsSec γO hγO
  let θT : (AlgT : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (Alg : SSet.{u}) := θTilde
  have hθTe : categoricalEquivalences θT := hθTildeEquiv
  let evT := (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πT)
    (AlgT : SSet.{u}) AlgT.ι).val
  have hEv : (O ◁ Φ) ≫ evT = evMOC.val ≫ j := by
    calc
      (O ◁ Φ) ≫ evT =
          uncurry (Φ ≫ (AlgT.ι ≫ pullback.fst ((ihom O).map πT) (functionSpaceDiagramPoint (𝟙 O)))) := by
        have hv := overMappingSpaceHomEquiv_naturality (Over.mk (𝟙 O)) (Over.mk πT) Φ AlgT.ι
        rw [← Category.assoc]
        exact hv.symm.trans (overMappingSpaceHomEquiv_val_eq_uncurry (𝟙 O) πT (Φ ≫ AlgT.ι)).symm
      _ = evMOC.val ≫ j := by
        rw [hΦ, uncurry_natural_right]
        exact congrArg (· ≫ j) (overMappingSpaceHomEquiv_val_eq_uncurry (𝟙 O) πModOC AlgModOC.ι)
  let D₁ : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ (AlgModOC : SSet.{u})
  let D₂ : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ (AlgT : SSet.{u})
  let g : D₁ ⟶ D₂ := (Δ[1] : SSet.{u}) ◁ Φ
  let k : O ⊗ D₁ ⟶ O ⊗ D₂ := O ◁ g
  let pairT : O ⊗ D₂ ⟶ O ⊗ (Δ[1] : SSet.{u}) := lift (fst O D₂) (snd O D₂ ≫ fst Δ[1] _)
  let paramT : O ⊗ D₂ ⟶ O ⊗ (AlgT : SSet.{u}) :=
    lift (pairT ≫ γO ≫ e₀) (snd O D₂ ≫ snd Δ[1] _)
  have hEvT : evT ≫ πT = fst O _ :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk πT) _ AlgT.ι).property.trans
      (Category.comp_id _)
  let fromT : O ⊗ D₂ ⟶ pullback πM e₀ :=
    pullback.lift (paramT ≫ evT ≫ ModTilde.ι) (pairT ≫ γO) (by
      rw [Category.assoc, Category.assoc, hEvT]
      dsimp only [paramT]
      rw [CartesianMonoidalCategory.lift_fst, Category.assoc])
  let toFunT : D₂ ⟶ FunOver :=
    (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) D₂).symm
      ⟨fromT ≫ evM, by
        change (fromT ≫ evM) ≫ q = fst O D₂ ≫ 𝟙 O
        rw [Category.assoc, hevM, ← Category.assoc, pullback.lift_snd,
          Category.assoc, hγ₁, Category.comp_id]
        exact CartesianMonoidalCategory.lift_fst _ _⟩
  have hθT : θT ≫ (ihom (Δ[1] : SSet.{u})).map Alg.ι = curry toFunT := hθTilde
  clear_value Φ θT
  refine ⟨Φ ≫ θT, ?_, categoricalEquivalences.comp_mem _ _ hΦe hθTe⟩
  rw [Category.assoc, hθT]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  apply (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) D₁).injective
  apply Subtype.ext
  rw [overMappingSpaceHomEquiv_naturality]
  dsimp only [toFunT]
  rw [Equiv.apply_symm_apply]
  have hOC : (overMappingSpaceHomEquiv (Over.mk (𝟙 O)) (Over.mk q) D₁
      (uncurry θRawOC)).val = toC := by
    dsimp only [θRawOC, toFunOver]
    rw [uncurry_curry, Equiv.apply_symm_apply]
  rw [hOC]
  change k ≫ (fromT ≫ evM) = toC
  rw [← Category.assoc]
  dsimp only [toC]
  congr 1
  have hPair : k ≫ pairT = toPair := by
    dsimp only [k, pairT, toPair, g]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_snd]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    let paramOC : O ⊗ D₁ ⟶ O ⊗ (AlgModOC : SSet.{u}) :=
      lift (toPair ≫ γO ≫ e₀) (snd O D₁ ≫ snd Δ[1] _)
    have hParam : k ≫ paramT = paramOC ≫ (O ◁ Φ) := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [paramT, paramOC]
        rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst,
          ← Category.assoc k pairT, hPair]
      · dsimp only [paramT, paramOC]
        rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_snd,
          ← Category.assoc (lift (toPair ≫ γO ≫ e₀) (snd O D₁ ≫ snd Δ[1] (AlgModOC : SSet.{u}))),
          CartesianMonoidalCategory.lift_snd]
        dsimp only [k, g]
        rw [← Category.assoc (O ◁ (Δ[1] ◁ Φ)), CartesianMonoidalCategory.whiskerLeft_snd,
          Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
        exact (Category.assoc (snd O D₁) (snd Δ[1] (AlgModOC : SSet.{u})) Φ).symm
    change k ≫ paramT ≫ evT ≫ ModTilde.ι = paramOC ≫ evMOC.val ≫ j ≫ ModTilde.ι
    rw [← Category.assoc k paramT, hParam, Category.assoc paramOC, ← Category.assoc (O ◁ Φ), hEv,
      Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, hPair]

end HABook
