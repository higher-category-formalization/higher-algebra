module

public import HigherAlgebra.ColoredOperad.Simplicial.BinaryCorrespondence
public import HigherAlgebra.Fibrations.Pushforwards
public import HigherAlgebra.SimplicialSet.PairToPi
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherAlgebra.Operad.DirectSumSplitting
import HigherAlgebra.Operad.TensorFunctorReindex
import HigherAlgebra.Quasicategory.CocartesianEdgeImages
import HigherAlgebra.Quasicategory.EdgeEndpoints
import HigherToposTheory.Chapter5.PresentableSubcategories
-- We need the private lemma that the projections of a family to its members are coCartesian in each
-- degree.
import all HigherAlgebra.ColoredOperad.Simplicial.InfinityOperad
-- We need the private lemma `nerve_cylinder_hom_ext`.
import all HigherAlgebra.SimplicialCategory.TransformationCylinder

/-!
# Tensor products of simplicial colored operads with evaluations

Let `S` be a fibrant simplicial colored operad whose operadic nerve is a coCartesian fibration over
`N(Fin_*)`. Suppose that each pair of colors `X`, `Y` has a universal operation `(X, Y) → Z`, and
that each pair `Y`, `Z` has an evaluation `(X, Y) → Z`. Then the tensor product with `Y` is a left
adjoint (`exists_leftAdjoint_pairFunctor`). So the tensor product preserves small colimits
separately in each variable (`preservesSmallColimitsSeparately_of_isEvaluation`).

The adjunction is the correspondence of binary operations. To compare its left adjoint with the
tensor product, we compute the pushforwards of the pairs `(X, Y)` along `⟨2⟩ → ⟨1⟩` and along the
two projections.
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.CoherentNerve (baseMap baseObj constSimplex toNerve)
open HigherAlgebra.ColoredOperad.Operators (toSingle vertical)
open HigherAlgebra.FinitePointed (allToOne ρ)
open HigherAlgebra.Fibrations (IsPushforward)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherAlgebra.SimplicialCategory (precompFiberMap
  isCocartesianEdge_toNerve_of_fiberWeakEquivalence)
open scoped Simplicial

universe w v

namespace HigherAlgebra

namespace SimplicialColoredOperad

variable {O : Type v} {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
  {S : SimplicialColoredOperad O Mul}

private theorem edge_app_sideFunctor (Y : O) {A B : (S.binarySubcategory Y).category}
    (m : (A ⟶[SSet.{v}] B) _⦋0⦌) :
    (SSet.yonedaEquiv.symm (nerve.edgeMk (C := FinitePointed.{v})
      (allToOne (FinitePointed.obj.{v} 2))).edge).app (op ⦋1⦌)
        ((stdSimplex.isoNerve 1).inv.app (op ⦋1⦌)
          (ComposableArrows.mk₁ (baseMap (S.sideFunctor Y) m))) =
      ComposableArrows.mk₁ (baseMap ((S.binarySubcategory Y).inclusion ≫ S.forget) m) := by
  obtain ⟨m, hm⟩ := m
  rcases A with X | Z <;> rcases B with X' | Z'
  · exact ComposableArrows.ext₁ rfl rfl
      (.trans hm.1.symm ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · exact ComposableArrows.ext₁ rfl rfl
      (.trans hm.symm ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · exact hm.elim
  · exact ComposableArrows.ext₁ rfl rfl
      (.trans hm.symm ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The correspondence of binary operations lies over the map `⟨2⟩ → ⟨1⟩` in `N(Fin_*)`. -/
private theorem map_inclusion_comp (Y : O) :
    simplicialNerveFunctor.map (S.binarySubcategory Y).inclusion ≫ S.operadicNerveProjection =
      S.sideProjection Y ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (C := FinitePointed.{v})
        (allToOne (FinitePointed.obj.{v} 2))).edge := by
  refine ((simplicialNerveFunctor.map_comp_assoc _ _ _).symm.trans ((CoherentNerve.eq_toNerve_iff
    ((S.binarySubcategory Y).inclusion ≫ S.forget) _).2 fun s ↦ ?_).symm)
  exact (congrArg (fun x ↦ (SSet.yonedaEquiv.symm (nerve.edgeMk (C := FinitePointed.{v})
    (allToOne (FinitePointed.obj.{v} 2))).edge).app (op ⦋1⦌)
      ((stdSimplex.isoNerve 1).inv.app (op ⦋1⦌) x))
        (CoherentNerve.toNerve_app_one (S.sideFunctor Y) s)).trans (edge_app_sideFunctor Y _)

/-- The underlying ∞-category is included as the nerve of the underlying simplicial category. -/
private theorem underlyingFiberIso_hom_fst : S.underlyingFiberIso.hom ≫ pullback.fst _ _ =
    simplicialNerveFunctor.map S.inclusion :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The pairs `(X, Y)` lie over `⟨2⟩`. -/
private theorem pairWith_comp (Y : O) :
    simplicialNerveFunctor.map (S.pairWith Y) ≫ S.operadicNerveProjection =
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{v} 2)) := by
  refine nerve_hom_ext_of_edges fun s ↦ (S.operadicNerveProjection_app_one _).trans ?_
  exact ComposableArrows.ext₁ rfl rfl rfl

variable (S) in
/-- The functor `X ↦ (X, Y)` from the underlying ∞-category to the fiber over `⟨2⟩`. -/
noncomputable def pairFunctor (Y : O) : S.underlyingNerve ⟶
    strictFiber S.operadicNerveProjection (ComposableArrows.mk₀ (FinitePointed.obj.{v} 2)) :=
  pullback.lift (S.underlyingFiberIso.inv ≫ simplicialNerveFunctor.map (S.pairWith Y))
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, pairWith_comp]
      exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)

/-- The inclusion of the source of the correspondence. -/
private theorem sourceInclusion_eq (Y : O) : (S.binaryCorrespondence Y).sourceInclusion =
    S.underlyingFiberIso.inv ≫ simplicialNerveFunctor.map (S.sourceFunctor Y) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((isPullback_sourceFunctor Y).isoIsPullback_hom_fst _ _ (IsPullback.of_hasPullback _ _)))

/-- On the source, the correspondence is given by the pairs `(X, Y)`. -/
private theorem sourceInclusion_comp (Y : O) : (S.binaryCorrespondence Y).sourceInclusion ≫
    simplicialNerveFunctor.map (S.binarySubcategory Y).inclusion =
      S.pairFunctor Y ≫ pullback.fst _ _ := by
  refine .trans ?_ (pullback.lift_fst _ _ _).symm
  refine (congrArg (· ≫ _) (sourceInclusion_eq Y)).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) (simplicialNerveFunctor.map_comp _ _).symm

/-- On the target, the correspondence is given by the colors. -/
private theorem targetInclusion_comp (Y : O) : (S.binaryCorrespondence Y).targetInclusion ≫
    simplicialNerveFunctor.map (S.binarySubcategory Y).inclusion = pullback.fst _ _ := by
  have h : (S.binaryCorrespondence Y).targetInclusion =
      S.underlyingFiberIso.inv ≫ simplicialNerveFunctor.map (S.targetFunctor Y) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((isPullback_targetFunctor Y).isoIsPullback_hom_fst _ _ (IsPullback.of_hasPullback _ _)))
  refine (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (simplicialNerveFunctor.map_comp _ _).symm).trans
    (IsPullback.isoIsPullback_inv_fst _ _ _ _)

/-- A universal operation is a coCartesian edge of the operadic nerve. -/
theorem isCocartesianEdge_binaryEdge_comp (hS : S.IsFibrant) {X Y Z : O}
    {u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌} (hu : IsUniversalBinary u) :
    IsCocartesianEdge S.operadicNerveProjection
      ((binaryEdge u hu.1).val ≫ simplicialNerveFunctor.map (S.binarySubcategory Y).inclusion) := by
  refine isCocartesianEdge_toNerve_of_fiberWeakEquivalence S.forget hS.kanComplex_map
    ((binaryEdge u hu.1).map (S.binarySubcategory Y).inclusion) fun D g ↦ ?_
  have h : coherentNerveEdgeEquiv _ _ ((binaryEdge u hu.1).map (S.binarySubcategory Y).inclusion) =
      u := (coherentNerveEdgeEquiv_naturality _ _).trans
    (congrArg Subtype.val (coherentNerveEdgeEquiv_binaryEdge u hu.1))
  exact h.symm ▸ hu.2 D g

/-- The functor that is associated to the correspondence is the pushforward of the pairs
`(X, Y)` along the map `⟨2⟩ → ⟨1⟩`. -/
theorem isPushforward_associatedLeft (hS : S.IsFibrant) [S.operadicNerve.Quasicategory]
    (hp : IsCocartesianFibration S.operadicNerveProjection) (Y : O)
    (hU : ∀ X, ∃ (Z : O) (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌),
      IsUniversalBinary u) {L} (hL : (S.binaryCorrespondence Y).IsAssociatedLeft L) :
    IsPushforward S.operadicNerveProjection (nerve.edgeMk (C := FinitePointed.{v})
      (allToOne (FinitePointed.obj.{v} 2))) (S.pairFunctor Y) L := by
  obtain ⟨K, hK⟩ := hL
  refine .of_homotopy hp
    (H := K.hom ≫ simplicialNerveFunctor.map (S.binarySubcategory Y).inclusion) ?_ ?_ ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) K.atSource).trans
      (sourceInclusion_comp Y))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) K.atTarget).trans
      ((Category.assoc _ _ _).trans (congrArg (L ≫ ·) (targetInclusion_comp Y))))
  · exact (Category.assoc _ _ _).trans ((congrArg (K.hom ≫ ·) (map_inclusion_comp Y)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) K.over)))
  · intro c
    have := innerFibration_sideProjection hS Y
    have : InnerFibration S.operadicNerveProjection :=
      ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).1
    obtain ⟨Z, u, hu⟩ := hU ((coherentNerveVertexEquiv _) (S.underlyingFiberIso.inv.app _ c)).down
    refine (Category.assoc _ _ _).subst
      (Quasicategory.isCocartesianEdge_comp_of_isCocartesianEdge_comp (p := S.sideProjection Y)
      (simplicialNerveFunctor.map (S.binarySubcategory Y).inclusion)
      (isCocartesianEdge_binaryEdge hS u hu) (hK c) ?_ ?_ (isCocartesianEdge_binaryEdge_comp hS hu))
    · refine SSet.yonedaEquiv.injective ((coherentNerveVertexEquiv _).injective ?_)
      refine (binaryEdge u hu.1).2.1.trans (.symm ?_)
      have h : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge c ≫ K.hom =
          SSet.const (S.underlyingFiberIso.inv.app _ c) ≫
            simplicialNerveFunctor.map (S.sourceFunctor Y) := by
        rw [← SSet.const_comp, Category.assoc, ← sourceInclusion_eq]
        refine .trans ?_ (congrArg (SSet.const c ≫ ·) K.atSource)
        refine (Category.assoc _ _ _).symm.trans (.trans (congrArg (· ≫ K.hom) ?_)
          (Category.assoc _ _ _))
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
          simp [stdSimplex.δ_one_eq_const, SSet.comp_const, IntervalCorrespondence.intervalFace]
      refine (congrArg (coherentNerveVertexEquiv _ ∘ SSet.yonedaEquiv) h).trans ?_
      refine (congrArg (coherentNerveVertexEquiv _) ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg _ (SSet.yonedaEquiv_const _)))).trans ?_
      exact coherentNerveVertexEquiv_naturality (S.sourceFunctor Y) _
    · exact (edge_comp_sideProjection _).trans ((Category.assoc _ _ _).trans (K.edge_over c)).symm

/-- A natural family of coCartesian lifts of `ρ i` with source `(X, Y)` computes the
pushforward of the pairs along `ρ i`. -/
theorem isPushforward_pairFunctor (hS : S.IsFibrant) [S.operadicNerve.Quasicategory]
    (hp : IsCocartesianFibration S.operadicNerveProjection) (Y : O) (i : ULift.{v} (Fin 2))
    {G : EnrichedCat.of SSet.{v} S.Underlying ⟶ S.operators}
    {F : S.underlyingNerve ⟶ S.underlyingNerve}
    (hF : S.underlyingFiberIso.inv ≫ simplicialNerveFunctor.map G = F ≫ pullback.fst _ _)
    (η : ∀ X, ((S.pairWith Y).obj X ⟶[SSet.{v}] G.obj X) _⦋0⦌)
    (hη : ∀ (a b : EnrichedCat.of SSet.{v} S.Underlying) (n : SimplexCategoryᵒᵖ)
      (f : (a ⟶[SSet.{v}] b).obj n),
      CoherentNerve.comp (((S.pairWith Y).map a b).app n f) (constSimplex (η b) n) =
        CoherentNerve.comp (constSimplex (η a) n) ((G.map a b).app n f))
    (hρ : ∀ X, ComposableArrows.mk₁ (baseMap S.forget (η X)) =
      ComposableArrows.mk₁ (ρ (FinitePointed.obj.{v} 2) i))
    (hc : ∀ X, CoherentNerve.IsDegreewiseCocartesian S.forget (η X)) :
    IsPushforward S.operadicNerveProjection (nerve.edgeMk (C := FinitePointed.{v})
      (ρ (FinitePointed.obj.{v} 2) i)) (S.pairFunctor Y) F := by
  obtain ⟨K, h₀, h₁, hK⟩ := SimplicialCategory.exists_cylinder η hη
  have hKp : K ≫ S.operadicNerveProjection = snd _ _ ≫ SSet.yonedaEquiv.symm
      (nerve.edgeMk (C := FinitePointed.{v}) (ρ (FinitePointed.obj.{v} 2) i)).edge := by
    refine SimplicialCategory.nerve_cylinder_hom_ext ?_ ?_ fun X ↦ ?_
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans
        ((pairWith_comp Y).trans ?_))
      exact (Quasicategory.ι₀_snd_edge _ _).symm
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
      rw [← cancel_epi S.underlyingFiberIso.inv, ← Category.assoc, hF, Category.assoc,
        pullback.condition]
      refine ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)).trans
        (.trans ?_ (congrArg (_ ≫ ·) (Quasicategory.ι₁_snd_edge _ _).symm))
      exact (SSet.comp_const _ _).symm
    · obtain ⟨X, rfl⟩ := (coherentNerveVertexEquiv _).symm.surjective X
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hK X))).trans
        (.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.id_comp _))).symm)
      refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((CoherentNerve.toNerve_app_yonedaEquiv S.forget _).trans ?_))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hρ X
  refine .of_homotopy hp (H := S.underlyingFiberIso.inv ▷ Δ[1] ≫ K) ?_ ?_ ?_ ?_
  · refine .trans ?_ (pullback.lift_fst _ _ _).symm
    rw [← h₀]; rfl
  · refine .trans ?_ hF
    rw [← h₁]; rfl
  · rw [Category.assoc, hKp]; rfl
  · intro c
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    obtain ⟨X, hX⟩ := (coherentNerveVertexEquiv _).symm.surjective
      (S.underlyingFiberIso.inv.app _ c)
    rw [← hX, hK]
    refine CoherentNerve.isCocartesianEdge_toNerve hS.kanComplex_map _ ?_
    rw [Equiv.apply_symm_apply]
    exact hc X

/-- The pushforward of the pairs `(X, Y)` along `ρ 0` is given by `X`. -/
theorem isPushforward_pairFunctor_zero (hS : S.IsFibrant) [S.operadicNerve.Quasicategory]
    (hp : IsCocartesianFibration S.operadicNerveProjection) (Y : O) :
    IsPushforward S.operadicNerveProjection (nerve.edgeMk (C := FinitePointed.{v})
      (ρ (FinitePointed.obj.{v} 2) ⟨(0 : Fin 2)⟩)) (S.pairFunctor Y) (𝟙 _) := by
  refine isPushforward_pairFunctor hS hp Y _ (G := S.inclusion) ?_
    (fun X ↦ S.pairProj X.down Y 0 _) (fun a b n f ↦ ?_) (fun _ ↦ rfl)
    fun X ↦ isDegreewiseCocartesian_toSingle (pair X.down Y) ⟨(0 : Fin 2)⟩
  · exact (IsPullback.isoIsPullback_inv_fst _ _ _ _).trans (Category.id_comp _).symm
  · refine (congrArg _ (map_pairProj S _ _ _ _)).trans ((pairWith_comp_pairProj Y 0 f).trans ?_)
    exact congrArg (CoherentNerve.comp · _) (map_pairProj S _ _ _ _).symm

/-- The pushforward of the pairs `(X, Y)` along `ρ 1` is the constant functor `Y`. -/
theorem isPushforward_pairFunctor_one (hS : S.IsFibrant) [S.operadicNerve.Quasicategory]
    (hp : IsCocartesianFibration S.operadicNerveProjection) (Y : O) :
    IsPushforward S.operadicNerveProjection (nerve.edgeMk (C := FinitePointed.{v})
      (ρ (FinitePointed.obj.{v} 2) ⟨(1 : Fin 2)⟩)) (S.pairFunctor Y)
        (SSet.const (S.underlyingFiberIso.hom.app _
          ((coherentNerveVertexEquiv _).symm ⟨Y⟩))) := by
  refine isPushforward_pairFunctor hS hp Y _
    (G := SimplicialCategory.constFunctor _ (Operators.single S Y)) ?_
    (fun X ↦ S.pairProj X.down Y 1 _) (fun a b n f ↦ ?_) (fun _ ↦ rfl)
    fun X ↦ isDegreewiseCocartesian_toSingle (pair X.down Y) ⟨(1 : Fin 2)⟩
  · refine (congrArg (_ ≫ ·) (SimplicialCategory.map_constFunctor _)).trans
      ((SSet.comp_const _ _).trans (.trans ?_ (SSet.const_comp _ _).symm))
    refine congrArg SSet.const ((coherentNerveVertexEquiv _).injective
      ((Equiv.apply_symm_apply _ _).trans ?_))
    refine .trans ?_ ((congrArg (coherentNerveVertexEquiv _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app underlyingFiberIso_hom_fst (op ⦋0⦌)) _)).trans
        (coherentNerveVertexEquiv_naturality S.inclusion _)).symm
    exact congrArg S.inclusion.obj (Equiv.apply_symm_apply _ _).symm
  · refine (congrArg _ (map_pairProj S _ _ _ _)).trans ((pairWith_comp_pairProj Y 1 f).trans ?_)
    refine .trans (congrArg (CoherentNerve.comp _ ·) ?_)
      (congrArg (CoherentNerve.comp · _) (map_pairProj S _ _ _ _).symm)
    exact (Operators.id_app (Operators.single S Y) n PUnit.unit).symm

/-- If each pair `(X, Y)` has a universal operation and each `Z` has an evaluation `(X, Y) → Z`,
then a pushforward of the pairs `(X, Y)` along `⟨2⟩ → ⟨1⟩` is a left adjoint. -/
theorem exists_leftAdjoint_pairFunctor (hS : S.IsFibrant) [S.operadicNerve.Quasicategory]
    (hp : IsCocartesianFibration S.operadicNerveProjection) (Y : O)
    (hU : ∀ X, ∃ (Z : O) (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌),
      IsUniversalBinary u)
    (hE : ∀ Z, ∃ (X : O) (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌),
      IsEvaluation u) :
    ∃ L R, IsQuasicategoryLeftAdjoint L R ∧
      IsPushforward S.operadicNerveProjection (nerve.edgeMk (C := FinitePointed.{v})
        (allToOne (FinitePointed.obj.{v} 2))) (S.pairFunctor Y) L := by
  have hi : InnerFibration S.operadicNerveProjection :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).1
  have hQ : S.underlyingNerve.Quasicategory := Quasicategory.quasicategory_strictFiber _
  have := innerFibration_sideProjection hS Y
  have hL : IsCocartesianFibration (S.sideProjection Y) :=
    isCocartesianFibration_sideProjection Y fun X ↦
      have ⟨Z, u, hu⟩ := hU X
      ⟨Z, _, isCocartesianEdge_binaryEdge hS u hu⟩
  have hR : IsCartesianFibration (S.sideProjection Y) :=
    isCartesianFibration_sideProjection hS Y hE
  obtain ⟨L, hML⟩ := (S.binaryCorrespondence Y).exists_isAssociatedLeft hL
  obtain ⟨R, hMR⟩ := (S.binaryCorrespondence Y).exists_isAssociatedRight hR
  exact ⟨L, R, ⟨⟨S.binaryCorrespondence Y, hQ, hQ, hR, hL⟩, hML, hMR⟩,
    isPushforward_associatedLeft hS hp Y hU hML⟩

/-- If each pair `(X, Y)` has a universal operation and each `Z` has an evaluation `(X, Y) → Z`,
then the tensor product with `Y` preserves small colimits. -/
theorem preservesSmallColimits_sliceLeft (hS : S.IsFibrant)
    (hp : IsCocartesianFibration S.operadicNerveProjection) (Y : O)
    (hU : ∀ X, ∃ (Z : O) (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌),
      IsUniversalBinary u)
    (hE : ∀ Z, ∃ (X : O) (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌),
      IsEvaluation u)
    {G : (∏ᶜ fun _ : ULift.{v} (Fin 2) ↦ S.underlyingNerve) ⟶ S.underlyingNerve}
    (hG : Operad.IsTensorFunctor S.operadicNerveProjection
      (T := ComposableArrows.mk₀ (FinitePointed.obj.{v} 2))
      (U := ComposableArrows.mk₀ (FinitePointed.obj.{v} 1))
      (T' := fun _ : ULift.{v} (Fin 2) ↦ ComposableArrows.mk₀ (FinitePointed.obj.{v} 1))
      (fun i ↦ nerve.edgeMk (ρ (FinitePointed.obj.{v} 2) i))
      (nerve.edgeMk (allToOne (FinitePointed.obj.{v} 2))) G) :
    PresheafAmbient.PreservesSmallColimits.{w, v} (sliceLeft (pairToPi S.underlyingNerve ≫ G)
      (S.underlyingFiberIso.hom.app _ ((coherentNerveVertexEquiv _).symm ⟨Y⟩))) := by
  have := hS.quasicategory_operadicNerve
  have hi : InnerFibration S.operadicNerveProjection :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).1
  have hQ : S.underlyingNerve.Quasicategory := Quasicategory.quasicategory_strictFiber _
  obtain ⟨L, R, hLR, hL⟩ := exists_leftAdjoint_pairFunctor hS hp Y hU hE
  let y := S.underlyingFiberIso.hom.app _ ((coherentNerveVertexEquiv _).symm ⟨Y⟩)
  have h := Operad.areHomotopic_of_isTensorFunctor hp hG
    (L := fun i ↦ lift (𝟙 S.underlyingNerve) (SSet.const y) ≫ pairToPi S.underlyingNerve ≫ Pi.π _ i)
    (forall_pair ?_ ?_) hL
  · rw [show (Pi.lift fun i ↦ lift (𝟙 _) (SSet.const y) ≫ pairToPi S.underlyingNerve ≫ Pi.π _ i) =
      lift (𝟙 S.underlyingNerve) (SSet.const y) ≫ pairToPi S.underlyingNerve from
      Pi.hom_ext _ _ fun i ↦ by rw [Limits.Pi.lift_comp_π, Category.assoc], Category.assoc] at h
    exact fun _ _ q ↦ (preservesSmallColimits_iff_of_areHomotopic.{w, v}
      (C := S.underlyingNerve) h).2
      (fun q ↦ preservesSmallColimits_of_isQuasicategoryLeftAdjoint hLR q) q
  · rw [pairToPi, Limits.Pi.lift_comp_π]
    exact (congrArg (IsPushforward _ _ _) (CartesianMonoidalCategory.lift_fst _ _)).mpr
      (isPushforward_pairFunctor_zero hS hp Y)
  · rw [pairToPi, Limits.Pi.lift_comp_π]
    exact (congrArg (IsPushforward _ _ _) (CartesianMonoidalCategory.lift_snd _ _)).mpr
      (isPushforward_pairFunctor_one hS hp Y)

variable (S) in
/-- Every object of the underlying ∞-category is a color. -/
theorem exists_vertex_eq (y : S.underlyingNerve _⦋0⦌) : ∃ Y : O,
    S.underlyingFiberIso.hom.app _ ((coherentNerveVertexEquiv _).symm ⟨Y⟩) = y := by
  refine ⟨(coherentNerveVertexEquiv _ (S.underlyingFiberIso.inv.app _ y)).down, ?_⟩
  refine (congrArg (S.underlyingFiberIso.hom.app _) (Equiv.symm_apply_apply _ _)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app S.underlyingFiberIso.inv_hom_id _) y

/-- The transposition of `⟨2⟩`. -/
private def swap : FinitePointed.obj.{v} 2 ⟶ FinitePointed.obj.{v} 2 :=
  ⟨Option.map fun i ↦ ⟨(Fin.rev (n := 2) i.down : Fin 2)⟩, rfl⟩

private theorem swap_comp_ρ (i : ULift.{v} (Fin 2)) : swap ≫ ρ (FinitePointed.obj.{v} 2) i =
    ρ (FinitePointed.obj.{v} 2) ⟨(Fin.rev (n := 2) i.down : Fin 2)⟩ := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  cases x with
  | none => rfl
  | some j =>
    exact forall_pair (p := fun j ↦ (swap ≫ ρ (FinitePointed.obj.{v} 2) i).toFun (some j) =
      (ρ _ _).toFun (some j)) (by fin_cases i <;> rfl) (by fin_cases i <;> rfl) j

private theorem swap_comp_allToOne : swap ≫ allToOne (FinitePointed.obj.{v} 2) =
    allToOne (FinitePointed.obj.{v} 2) := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  cases x <;> rfl

/-- If each pair of colors has a universal operation and each pair `Y`, `Z` has an evaluation
`(X, Y) → Z`, then the tensor product preserves small colimits separately in each variable. -/
theorem preservesSmallColimitsSeparately_of_isEvaluation (hS : S.IsFibrant)
    (hp : IsCocartesianFibration S.operadicNerveProjection)
    (hU : ∀ X Y, ∃ (Z : O) (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌),
      IsUniversalBinary u)
    (hE : ∀ Y Z, ∃ (X : O) (u : (S.pairObj X Y ⟶[SSet.{v}] Operators.single S Z) _⦋0⦌),
      IsEvaluation u)
    {G : (∏ᶜ fun _ : ULift.{v} (Fin 2) ↦ S.underlyingNerve) ⟶ S.underlyingNerve}
    (hG : Operad.IsTensorFunctor S.operadicNerveProjection
      (T := ComposableArrows.mk₀ (FinitePointed.obj.{v} 2))
      (U := ComposableArrows.mk₀ (FinitePointed.obj.{v} 1))
      (T' := fun _ : ULift.{v} (Fin 2) ↦ ComposableArrows.mk₀ (FinitePointed.obj.{v} 1))
      (fun i ↦ nerve.edgeMk (ρ (FinitePointed.obj.{v} 2) i))
      (nerve.edgeMk (allToOne (FinitePointed.obj.{v} 2))) G) :
    ColimitPreservingBifunctors.PreservesSmallColimitsSeparately.{w, v}
      (pairToPi S.underlyingNerve ≫ G) := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩ <;> obtain ⟨Y, rfl⟩ := S.exists_vertex_eq y
  · exact preservesSmallColimits_sliceLeft hS hp Y (hU · Y) (hE Y) hG
  · have hG' := hG.reindex hp (fun i ↦ ⟨(Fin.rev (n := 2) i.down : Fin 2)⟩)
      (k := nerve.edgeMk (C := FinitePointed.{v}) swap)
      (fun i ↦ ((nerve.nonempty_compStruct_iff (C := FinitePointed.{v}) _ _ _).2
        (swap_comp_ρ i)).some)
      ((nerve.nonempty_compStruct_iff (C := FinitePointed.{v}) _ _ _).2 swap_comp_allToOne).some
    rw [sliceRight, ← Category.assoc, pairToPi_swap, ← Category.assoc, Category.assoc,
      Category.assoc, ← Category.assoc (pairToPi _)]
    exact fun _ _ q ↦ preservesSmallColimits_sliceLeft hS hp Y (hU · Y) (hE Y) hG' q

end SimplicialColoredOperad

end HigherAlgebra
