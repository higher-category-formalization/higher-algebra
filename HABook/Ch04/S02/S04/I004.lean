module

public import HASpec.Ch04.S02.S04.I004
-- for the comparison of modules with maps that preserve inert morphisms
import all HABook.Ch04.S02.S04.I002
import HigherAlgebra.Adjunction.UniversalArrowUnit
import HigherAlgebra.Module.FreeLeftModules.Equivalences

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HASpec.FreeLeftModules hiding ρ
open HigherAlgebra.Module (IsInertArrow)
open HigherAlgebra.Nerve (valueMap)
open HigherToposTheory (IsCocartesianFibration IsUniversalArrow nerveEdge)
open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open scoped Simplicial

universe u

namespace HABook

variable {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ LM.{u}}

/-- The underlying algebra of a module is an algebra. -/
private theorem isOperadMap_restrictToAlgFun (hq : IsCocartesianFibration q)
    (M : (LMod q : SSet.{u}) _⦋0⦌) :
    isOperadMap (assocIncl ≫ lmMap) (q ≫ lmMap)
      (overMap ((restrictToAlgFun q).app (op ⦋0⦌) M)) := by
  have hM : Module.PreservesInert lmForget (𝟭 LMObj.{u}) ((LMod q).ι.app (op ⦋0⦌) M) :=
    (isOperadMap_iff hq _).1 ((HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 M.property)
  obtain ⟨c, hc, -⟩ := exists_overMappingSpace_precomp (p := q) assocIncl.{u}
    (a := assocIncl) (b := 𝟙 LM.{u}) (Category.comp_id _)
  have h : overMap ((restrictToAlgFun q).app (op ⦋0⦌) M) =
      assocIncl ≫ overMap ((LMod q).ι.app (op ⦋0⦌) M) := by
    rw [← ι_comp_restriction q hc, overMap_eq, overMap_eq]
    exact overMappingSpaceVertexEquiv_left_app hc _
  refine ⟨by rw [← Category.assoc, overMap_over], fun e ⟨⟨N, N', f, hf, hf'⟩, he⟩ ↦ ?_⟩
  obtain ⟨X, Y, φ, rfl⟩ : ∃ (X Y : AssocObj.{u}) (φ : X ⟶ Y), nerveEdge φ = e := by
    let a : ComposableArrows AssocObj.{u} 1 := SSet.yonedaEquiv e
    exact ⟨_, _, a.hom, (congrArg _ (ComposableArrows.mk₁_hom a)).trans
      (Equiv.symm_apply_apply _ e)⟩
  have hi : nerveEdge φ ≫ assocIncl ≫ lmMap = nerveEdge (lmForget.map (assocToLM.map φ)) := by
    rw [← Category.assoc, show nerveEdge φ ≫ assocIncl = _ from nerveEdge_comp_nerveMap _ _]
    exact nerveEdge_comp_nerveMap _ _
  have hb : ComposableArrows.mk₁ (lmForget.map (assocToLM.map φ)) = ComposableArrows.mk₁ f :=
    (SSet.yonedaEquiv (X := FinitePointed.nerve.{u})).symm.injective (hi.symm.trans hf)
  have hX : X.base = N := congrArg (fun a ↦ a.obj 0) hb
  have hY : Y.base = N' := congrArg (fun a ↦ a.obj 1) hb
  subst hX hY
  obtain rfl : lmForget.map (assocToLM.map φ) = f := mk₁_injective hb
  have hφ : IsInertArrow lmForget (assocToLM.map φ) :=
    isInertArrow_toLibrary_iff.2 <|
      (Module.isInertArrow_lmForget_iff _).2 ((Module.isInert_lmForget_map_iff _).1 hf')
  have hv : nerveEdge φ ≫ overMap ((restrictToAlgFun q).app (op ⦋0⦌) M) =
      SSet.yonedaEquiv.symm (valueMap ((LMod q).ι.app (op ⦋0⦌) M) (assocToLM.map φ)).edge := by
    rw [h, Nerve.yonedaEquiv_symm_valueMap, overMap_eq, ← Category.assoc]
    exact congrArg (· ≫ _) (nerveEdge_comp_nerveMap _ _)
  have hv' : (nerveEdge φ ≫ overMap ((restrictToAlgFun q).app (op ⦋0⦌) M)) ≫ q =
      nerveEdge (assocToLM.map φ) := by
    rw [Category.assoc, overMap_over]
    exact nerveEdge_comp_nerveMap _ _
  refine ⟨⟨_, _, _, ?_, hf'⟩, (isCocartesianEdge_iff hq hφ hv').1 ?_⟩
  · rw [← Category.assoc, hv']
    exact nerveEdge_comp_nerveMap _ _
  · rw [hv]
    exact hM _ hφ

/-- The functor from modules to algebras. -/
private theorem exists_toAlgC (hq : IsCocartesianFibration q) :
    ∃ G : (LMod q : SSet.{u}) ⟶ (AlgC q : SSet.{u}), G ≫ (AlgC q).ι = restrictToAlgFun q :=
  ⟨Subcomplex.lift (restrictToAlgFun q) (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _
    fun M ↦ isOperadMap_restrictToAlgFun hq M), Subcomplex.lift_ι _ _⟩

/-- A module that is equivalent to a free module is free. -/
private theorem isFreeLeftModule_of_isIso (hq : isOperadCocartesianFibration lmMap q)
    {M M' : (LMod q : SSet.{u}) _⦋0⦌} {M₀ : (fiberM q) _⦋0⦌}
    {lam : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) M)}
    {lam' : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) M')} (h : IsFreeLeftModule q M M₀ lam)
    {f : Edge M M'} (hf : IsIso (homMk f))
    (τ : Edge.CompStruct lam (f.map (forgetToFiberM q)) lam') : IsFreeLeftModule q M' M₀ lam' := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have := HASpec.FreeLeftModules.quasicategory_fiberM hq.1
  have := quasicategory_funOver (q := q) (𝟙 LM.{u})
  have := quasicategory_funOver (q := q) (nerveMap strictIncl.{u})
  have := quasicategory_funOver (q := q) assocIncl.{u}
  have : (FunOver assocIncl q ⊗ fiberM q).Quasicategory :=
    quasicategory_of_innerFibration (CartesianMonoidalCategory.snd _ _)
  obtain ⟨H⟩ := nonempty_pattern.{u}
  obtain ⟨R⟩ := exists_restrictions q
  have hκ₂ (M : (LMod q : SSet.{u}) _⦋0⦌) :
      (R.res ≫ R.κ₂).app (op ⦋0⦌) ((LMod q).ι.app (op ⦋0⦌) M) =
      (forgetToFiberM q).app (op ⦋0⦌) M :=
    ConcreteCategory.congr_hom (congr_app R.ι_comp_κ₂ (op ⦋0⦌)) M
  have hL (M : (LMod q : SSet.{u}) _⦋0⦌) :
      Module.PreservesInert lmForget (𝟭 LMObj.{u}) ((LMod q).ι.app (op ⦋0⦌) M) :=
    (isOperadMap_iff hq.1 _).1 ((HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 M.property)
  have hf' : IsIso (homMk (f.map (LMod q).ι)) :=
    @Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory (LMod q).ι) _ hf
  have h₁ := (R.isFreeLeftModule_iff_isFree hq H (hL M) (lam' := lam.ofEq rfl (hκ₂ M).symm) rfl).1 h
  exact (R.isFreeLeftModule_iff_isFree hq H (hL M') (lam' := lam'.ofEq rfl (hκ₂ M').symm) rfl).2
    (h₁.of_isIso hf' (homMk_comp_homMk (τ.ofEq rfl
      (ConcreteCategory.congr_hom (congr_app R.ι_comp_κ₂ (op ⦋1⦌)) f.edge).symm rfl)))

/-- The pair of an identity and the arrow of a free module is universal. -/
private theorem isUniversalArrow_of_isFreeLeftModule (hq : isOperadCocartesianFibration lmMap q)
    [(AlgC q : SSet.{u}).Quasicategory] [(LMod q : SSet.{u}).Quasicategory]
    [(fiberM q).Quasicategory] [((AlgC q : SSet.{u}) ⊗ fiberM q).Quasicategory]
    {G : (LMod q : SSet.{u}) ⟶ (AlgC q : SSet.{u})} (hG : G ≫ (AlgC q).ι = restrictToAlgFun q)
    {M : (LMod q : SSet.{u}) _⦋0⦌} {M₀ : (fiberM q) _⦋0⦌}
    {lam : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) M)} (h : IsFreeLeftModule q M M₀ lam) :
    IsUniversalArrow (lift G (forgetToFiberM q)) (G.app (op ⦋0⦌) M, M₀) M
      ((Edge.id (G.app (op ⦋0⦌) M)).tensor lam) := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have := quasicategory_funOver (q := q) assocIncl.{u}
  have : (FunOver assocIncl q ⊗ fiberM q).Quasicategory :=
    quasicategory_of_innerFibration (CartesianMonoidalCategory.snd _ _)
  have hA (M : (LMod q : SSet.{u}) _⦋0⦌) : ∃ (A : (AlgC q : SSet.{u}) _⦋0⦌)
      (M' : (LModOfAlg q A) _⦋0⦌), (lModOfAlgToLMod q A).app (op ⦋0⦌) M' = M :=
    ⟨_, exists_moduleOfAlgebra (A := G.app (op ⦋0⦌) M)
      (ConcreteCategory.congr_hom (congr_app hG (op ⦋0⦌)) M).symm⟩
  obtain ⟨A, M, rfl⟩ := hA M
  intro N
  obtain ⟨B, N, rfl⟩ := hA N
  exact Adjunction.isUniversalArrowAt_lift_of_comp hG
    (@HigherToposTheory.hasSimplicialHomotopyInverse_of_isIso _ _ _
      (HigherToposTheory.isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _))
    (Adjunction.isUniversalArrowAt_lift_iff.2
      ((freeLeftModuleUniversal O q hq A M₀).2 M lam h B N))

/-- Free modules exist for every algebra and every object. -/
private theorem exists_isFreeLeftModule (hq : isOperadCocartesianFibration lmMap q)
    {G : (LMod q : SSet.{u}) ⟶ (AlgC q : SSet.{u})} (hG : G ≫ (AlgC q).ι = restrictToAlgFun q)
    (A : (AlgC q : SSet.{u}) _⦋0⦌) (M₀ : (fiberM q) _⦋0⦌) : ∃ (M : (LMod q : SSet.{u}) _⦋0⦌)
      (lam : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) M)),
      IsFreeLeftModule q M M₀ lam ∧ G.app (op ⦋0⦌) M = A := by
  obtain ⟨M, lam, h⟩ := (freeLeftModuleUniversal O q hq A M₀).1
  refine ⟨_, lam, h, Subtype.ext ?_⟩
  refine (ConcreteCategory.congr_hom (congr_app hG (op ⦋0⦌)) _).trans ?_
  refine (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := restrictToAlgFun q)
    (g := SSet.const ((AlgC q).ι.app (op ⦋0⦌) A))) (op ⦋0⦌)) M).trans ?_
  refine (ConcreteCategory.congr_hom (congr_app (SSet.comp_const _ _) (op ⦋0⦌)) M).trans ?_
  simp [SSet.const]

/-- HA 4.2.4.4. The functor that sends a module to its algebra and its underlying object has a left
adjoint, and the left adjoint is given by free modules. -/
public theorem freeLeftModuleAdjoint : HASpec.freeLeftModuleAdjoint.{u} := by
  intro O _ q hq
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have : (fiberM q).Quasicategory := HASpec.FreeLeftModules.quasicategory_fiberM hq.1
  have := quasicategory_funOver (q := q) (𝟙 LM.{u})
  have := quasicategory_funOver (q := q) assocIncl.{u}
  have h₁ : (AlgC q : SSet.{u}).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_fullSubcategory _
  have h₂ : (LMod q : SSet.{u}).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_fullSubcategory _
  have : ((AlgC q : SSet.{u}) ⊗ fiberM q).Quasicategory :=
    quasicategory_of_innerFibration (CartesianMonoidalCategory.snd _ _)
  obtain ⟨G, hG⟩ := exists_toAlgC hq.1
  have hm : Mono ((AlgC q).ι ▷ fiberM q) := ⟨fun f g h ↦ CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono (AlgC q).ι).1 (by simpa using congrArg (· ≫ fst _ _) h))
    (by simpa using congrArg (· ≫ snd _ _) h)⟩
  have hG' : lift G (forgetToFiberM q) ≫ (AlgC q).ι ▷ fiberM q =
      lift (restrictToAlgFun q) (forgetToFiberM q) := by
    rw [CartesianMonoidalCategory.lift_whiskerRight, hG]
  refine ⟨h₁, h₂, lift G (forgetToFiberM q),
    fun G' ↦ ⟨fun h ↦ (cancel_mono _).1 (h.trans hG'.symm), fun h ↦ h ▸ hG'⟩, ?_⟩
  obtain ⟨F, η, hF, hη, h⟩ := Adjunction.exists_leftAdjoint_unit_of_universalArrows
    (lift G (forgetToFiberM q))
    (fun x M t ↦ IsIso (homMk (t.map (fst _ _))) ∧
      IsFreeLeftModule q M ((snd (AlgC q : SSet.{u}) (fiberM q)).app (op ⦋0⦌) x) (t.map (snd _ _)))
    (fun _ _ _ _ f _ hf τ ⟨h, h'⟩ ↦ ⟨by
      have hf' : IsIso (homMk (f.map G)) :=
        @Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory G) _ hf
      exact homMk_comp_homMk (τ.map (fst _ _)) ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h hf',
      isFreeLeftModule_of_isIso hq h' hf (τ.map (snd _ _))⟩)
    fun x ↦ by
      obtain ⟨A, M₀⟩ := x
      obtain ⟨M, lam, h, rfl⟩ := exists_isFreeLeftModule hq hG A M₀
      refine ⟨M, (Edge.id (G.app (op ⦋0⦌) M)).tensor lam,
        isUniversalArrow_of_isFreeLeftModule hq hG h, ?_, h⟩
      exact (homMk_id (G.app (op ⦋0⦌) M)).symm ▸ IsIso.id _
  exact ⟨F, η, hF, hη, fun A M₀ ↦
    ⟨(HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).2 (h _).1, fun _ ↦ (h _).2⟩⟩

end HABook
