module

public import HASpec.Ch04.S03.S02.I001
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Quasicategory.NerveCommaObject

public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (nerveEdge IsCocartesianEdge)
open scoped Simplicial

universe u

namespace HABook

open HASpec.Bimodules

private theorem pairingSlices :
    (lift (𝟙 LM.{u}) (SSet.const (nerveEquiv.symm objRM_m.{u})) ≫ prMap = lmIncl) ∧
    (lift (SSet.const (nerveEquiv.symm objLM_m.{u})) (𝟙 RM.{u}) ≫ prMap = rmIncl) :=
  ⟨prMap_slice_RM, prMap_slice_LM⟩

/-! ### Inertia of the pairing on native edges -/

private theorem inertPreimage {S T : FinitePointed.{u}} {f : S ⟶ T} (hf : inert f)
    (j : ULift.{u} (Fin T.arity)) :
    ∃ i : ULift.{u} (Fin S.arity), f.toFun (some i) = some j := by
  obtain ⟨x, hx, _⟩ := hf j
  cases x with
  | none => rw [f.map_point] at hx; cases hx
  | some i => exact ⟨i, hx⟩

private theorem prBaseMap_inert {X X' : LMObj.{u}} {Y Y' : RMObj.{u}}
    (α : LMHom X X') (β : RMHom Y Y')
    (hα : inert α.1.1.1) (hβ : inert β.1.1.1)
    (hcα : ∀ i j, α.1.1.1.toFun (some i) = some j → X.isModule i = X'.isModule j)
    (hcβ : ∀ i j, β.1.1.1.toFun (some i) = some j → Y.isModule i = Y'.isModule j) :
    inert (prBaseMap α β) := by
  intro k
  let p := prPair X' Y' k
  obtain ⟨i, hi⟩ := inertPreimage hα (⟨p.1⟩)
  obtain ⟨j, hj⟩ := inertPreimage hβ (⟨p.2⟩)
  have hmem : (i.down, j.down) ∈ prElems X Y := by
    rw [mem_prElems, hcα i _ hi, hcβ j _ hj]
    exact (mem_prElems X' Y' p).1 (prPair_mem X' Y' k)
  let l := prIdx X Y (i.down, j.down) hmem
  have hl : (prBaseMap α β).toFun (some l) = some k := by
    apply (prBaseMap_eq_some_iff α β l k).2
    rw [prPair_prIdx]
    exact ⟨hi, hj⟩
  refine ⟨some l, hl, ?_⟩
  intro a ha
  cases a with
  | none => rw [(prBaseMap α β).map_point] at ha; cases ha
  | some a =>
    obtain ⟨ha₁, ha₂⟩ := (prBaseMap_eq_some_iff α β a k).1 ha
    have hi' := Option.some.inj ((hα ⟨p.1⟩).unique ha₁ hi)
    have hj' := Option.some.inj ((hβ ⟨p.2⟩).unique ha₂ hj)
    apply congrArg some
    have he : prPair X Y a = (i.down, j.down) :=
      Prod.ext (congrArg ULift.down hi') (congrArg ULift.down hj')
    have he' : ∀ (q : Fin X.base.arity × Fin Y.base.arity) (hq : q ∈ prElems X Y),
        q = (i.down, j.down) → prIdx X Y q hq = l := by
      rintro _ _ rfl
      rfl
    exact (prIdx_prPair X Y a).symm.trans (he' _ (prPair_mem X Y a) he)

private theorem lm_color_of_inert {X X' : LMObj.{u}} (α : LMHom X X') (hα : inert α.1.1.1)
    (i : ULift.{u} (Fin X.base.arity)) (j : ULift.{u} (Fin X'.base.arity))
    (hij : α.1.1.1.toFun (some i) = some j) : X.isModule i = X'.isModule j := by
  cases h : X'.isModule j
  · cases h' : X.isModule i
    · rfl
    · exact Bool.noConfusion (h.symm.trans (α.2.1 i j h' hij))
  · obtain ⟨es, m, hm, _, hmod⟩ := α.2.2 j h
    have hmem : m ∈ α.1.1.2 j := by simp [hm]
    have heq := Option.some.inj ((hα j).unique hij ((α.1.2.2 j m).1 hmem))
    simpa only [heq] using hmod

private theorem rm_color_of_inert {Y Y' : RMObj.{u}} (β : RMHom Y Y') (hβ : inert β.1.1.1)
    (i : ULift.{u} (Fin Y.base.arity)) (j : ULift.{u} (Fin Y'.base.arity))
    (hij : β.1.1.1.toFun (some i) = some j) : Y.isModule i = Y'.isModule j := by
  cases h : Y'.isModule j
  · cases h' : Y.isModule i
    · rfl
    · exact Bool.noConfusion (h.symm.trans (β.2.1 i j h' hij))
  · obtain ⟨m, es, hm, hmod, _⟩ := β.2.2 j h
    have hmem : m ∈ β.1.1.2 j := by simp [hm]
    have heq := Option.some.inj ((hβ j).unique hij ((β.1.2.2 j m).1 hmem))
    simpa only [heq] using hmod

private theorem exists_nerveEdge {C : Type u} [SmallCategory C]
    (e : (Δ[1] : SSet.{u}) ⟶ nerve C) : ∃ (a b : C) (f : a ⟶ b), e = nerveEdge f := by
  obtain ⟨a, b, f, hf⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv e)
  exact ⟨a, b, f, SSet.yonedaEquiv.injective (hf.trans (Equiv.apply_symm_apply _ _).symm)⟩

private theorem inert_of_nerveEdge {C : Type u} [SmallCategory C] (F : C ⥤ FinitePointed.{u})
    {a b : C} (f : a ⟶ b) (hf : inertEdge (nerveMap.{u, u} F) (nerveEdge.{u} f)) : inert (F.map f) := by
  obtain ⟨⟨M, N, g, hg, hgi⟩, _⟩ := hf
  have hmap : nerveEdge.{u} f ≫ nerveMap.{u, u} F = nerveEdge.{u} (F.map f) := by
    exact (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ F f))
  rw [hmap] at hg
  have hg' : ComposableArrows.mk₁ (F.map f) = ComposableArrows.mk₁ g :=
    SSet.yonedaEquiv.symm.injective hg
  have hM : F.obj a = M := congrArg (fun t : ComposableArrows FinitePointed 1 ↦ t.obj 0) hg'
  have hN : F.obj b = N := congrArg (fun t : ComposableArrows FinitePointed 1 ↦ t.obj 1) hg'
  subst M N
  rwa [Quasicategory.mk₁_injective hg']

private theorem prMap_nerveEdge {X X' : LMObj.{u}} {Y Y' : RMObj.{u}}
    (α : X ⟶ X') (β : Y ⟶ Y') :
    lift (nerveEdge α) (nerveEdge β) ≫ prMap = nerveEdge (prHom α β) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have hl := SSet.yonedaEquiv_comp (lift (nerveEdge α) (nerveEdge β)) (fst LM RM)
  have hr := SSet.yonedaEquiv_comp (lift (nerveEdge α) (nerveEdge β)) (snd LM RM)
  rw [CartesianMonoidalCategory.lift_fst] at hl
  rw [CartesianMonoidalCategory.lift_snd] at hr
  change nerveBifunctorSimplex prFunctor
    ((fst LM RM).app _ (SSet.yonedaEquiv (lift (nerveEdge α) (nerveEdge β))))
    ((snd LM RM).app _ (SSet.yonedaEquiv (lift (nerveEdge α) (nerveEdge β)))) = _
  rw [← hl, ← hr]
  have eα : SSet.yonedaEquiv (nerveEdge α) = ComposableArrows.mk₁ α :=
    Equiv.apply_symm_apply _ _
  have eβ : SSet.yonedaEquiv (nerveEdge β) = ComposableArrows.mk₁ β :=
    Equiv.apply_symm_apply _ _
  refine (congrArg₂ (nerveBifunctorSimplex prFunctor) eα eβ).trans ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (prHom α β : prObj X Y ⟶ prObj X' Y') = 𝟙 (prObj X Y : BMObj.{u}) ≫ (prHom α β : prObj X Y ⟶ prObj X' Y') ≫ 𝟙 (prObj X' Y' : BMObj.{u})
  simp

private theorem pairing_preserves_inert
    (bmCocartesian : ∀ {X Y : BMObj.{u}} (f : X ⟶ Y), inert (bmForget.map f) →
      IsCocartesianEdge bmMap (nerveEdge f))
    (e₁ : (Δ[1] : SSet.{u}) ⟶ LM.{u}) (e₂ : (Δ[1] : SSet.{u}) ⟶ RM.{u})
    (h₁ : inertEdge lmMap e₁) (h₂ : inertEdge rmMap e₂) :
    inertEdge bmMap (lift e₁ e₂ ≫ prMap) := by
  obtain ⟨X, X', α, rfl⟩ := exists_nerveEdge e₁
  obtain ⟨Y, Y', β, rfl⟩ := exists_nerveEdge e₂
  have hα := inert_of_nerveEdge lmForget α h₁
  have hβ := inert_of_nerveEdge rmForget β h₂
  have h : inert (bmForget.map (prHom α β)) :=
    prBaseMap_inert α β hα hβ (lm_color_of_inert α hα) (rm_color_of_inert β hβ)
  rw [prMap_nerveEdge]
  exact ⟨⟨_, _, _, Quasicategory.nerveEdge_comp_nerveMap bmForget _, h⟩,
    bmCocartesian _ h⟩

end HABook
