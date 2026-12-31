module

public import HASpec.Ch04.S01.S01.I014
import HigherAlgebra.Operad.Associative
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.OperadFibration
import Mathlib.CategoryTheory.IsoCat

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianFibration isCocartesianFibration_iff_exists_isCocartesianEdge
  isCocartesianEdge_iff_hasLift_firstOuterHorn)
open LeanFormalizations.Quasicategories (firstOuterHornInitialEdge firstOuterHornInitialEdge_ι)
open scoped Simplicial

universe u

namespace HABook

/-- CoCartesian lifts descend across a base map that lifts edges and
simplices with a prescribed first edge. -/
private theorem cocartesianFibration_of_orderedLifts {A S C : SSet.{u}}
    {q : A ⟶ S} {p : C ⟶ S} [InnerFibration p]
    (edges : Function.Surjective (fun (e : (Δ[1] : SSet.{u}) ⟶ A) ↦ e ≫ q))
    (simplices : ∀ (n : ℕ) (c : (Δ[0 + n + 2] : SSet.{u}) ⟶ S)
      (g : (Δ[1] : SSet.{u}) ⟶ A),
      g ≫ q = firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫ c →
      ∃ b : (Δ[0 + n + 2] : SSet.{u}) ⟶ A, b ≫ q = c ∧
        firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫ b = g)
    (hp : IsCocartesianFibration (pullback.fst q p)) : IsCocartesianFibration p := by
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge p).2 ⟨inferInstance, ?_⟩
  intro f x hx
  obtain ⟨g, rfl⟩ := edges f
  let source := stdSimplex.δ (1 : Fin 2) ≫ g
  have hsource : source ≫ q = x ≫ p := (Category.assoc _ _ _).trans hx.symm
  let x' := pullback.lift source x hsource
  obtain ⟨e', he₀, heq, he'⟩ :=
    (isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp |>.2 g x'
      (pullback.lift_fst _ _ _)
  let e := e' ≫ pullback.snd q p
  have he : e ≫ p = g ≫ q := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, heq]
  refine ⟨e, by rw [← Category.assoc, he₀, pullback.lift_snd], he, ?_⟩
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn p e).2
  intro n d c sq hed
  let ι := (horn (0 + n + 2) 0).ι
  obtain ⟨b, hb, hb₀⟩ := simplices n c g (by
    rw [← he, ← sq.w, ← Category.assoc, hed, Category.assoc])
  let d' := pullback.lift (ι ≫ b) d (by rw [Category.assoc, hb, sq.w])
  have sq' : CommSq d' ι (pullback.fst q p) b := ⟨pullback.lift_fst _ _ _⟩
  have hd' : firstOuterHornInitialEdge n ≫ d' = e' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, heq]
      exact hb₀
    · rw [Category.assoc, pullback.lift_snd, hed]
  obtain ⟨lift⟩ :=
    ((isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 he' n sq' hd').exists_lift
  refine CommSq.HasLift.mk' ⟨lift.l ≫ pullback.snd q p, ?_, ?_⟩
  · rw [← Category.assoc, lift.fac_left, pullback.lift_snd]
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, lift.fac_right, hb]

section NerveLifts

variable {E B : Type u} [SmallCategory E] [SmallCategory B] (F : E ⥤ B)

/-- A choice of lifts for the consecutive arrows gives a lift of the nerve simplex. -/
private theorem liftNerveChain {n : ℕ} (σ : ComposableArrows B n)
    (obj : Fin (n + 1) → E) (hobj : ∀ i, F.obj (obj i) = σ.obj i)
    (arrows : ∀ i : Fin n, obj i.castSucc ⟶ obj i.succ)
    (harrows : ∀ i : Fin n, F.map (arrows i) =
      eqToHom (hobj i.castSucc) ≫ σ.map' i.val (i.val + 1) ≫ eqToHom (hobj i.succ).symm) :
    ComposableArrows.mkOfObjOfMapSucc obj arrows ⋙ F = σ := by
  refine ComposableArrows.ext hobj fun i hi ↦ ?_
  change F.map ((ComposableArrows.mkOfObjOfMapSucc obj arrows).map' i (i + 1)) = _
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ obj arrows i hi]
  exact harrows ⟨i, hi⟩

/-- The restriction of a chain to its first consecutive arrow. -/
private theorem firstEdge_nerve {n : ℕ} (σ : ComposableArrows E (0 + n + 2)) :
    SSet.yonedaEquiv
      (firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫
        (SSet.yonedaEquiv.symm σ : Δ[0 + n + 2] ⟶ nerve E)) =
      σ.arrow 0 (by omega) := by
  rw [← Category.assoc, firstOuterHornInitialEdge_ι, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  refine (SSet.yonedaEquiv_symm_app_objEquiv_symm (X := nerve E) σ _).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (Category.id_comp _).symm.trans
    (congrArg (fun k ↦ _ ≫ k) (Category.comp_id _).symm)

private theorem exists_nerveMap_lift_edge (hobj : Function.Surjective F.obj)
    (hmap : ∀ X Y : E, Function.Surjective (F.map : (X ⟶ Y) → _))
    (f : (Δ[1] : SSet.{u}) ⟶ nerve B) : ∃ g : (Δ[1] : SSet.{u}) ⟶ nerve E, g ≫ nerveMap F = f := by
  obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  obtain ⟨X, Y, h, rfl⟩ := ComposableArrows.mk₁_surjective σ
  obtain ⟨X', rfl⟩ := hobj X
  obtain ⟨Y', rfl⟩ := hobj Y
  obtain ⟨g, rfl⟩ := hmap X' Y' h
  exact ⟨SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g), by
    exact (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₁ g : (nerve E) _⦋1⦌)
      (nerveMap F)).trans (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ F g))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Lift the first arrow as prescribed and choose lifts of all later arrows. -/
private theorem exists_nerveMap_lift_first (hobj : Function.Bijective F.obj)
    (hmap : ∀ X Y : E, Function.Surjective (F.map : (X ⟶ Y) → _)) (n : ℕ)
    (c : (Δ[0 + n + 2] : SSet.{u}) ⟶ nerve B) (g : (Δ[1] : SSet.{u}) ⟶ nerve E)
    (hg : g ≫ nerveMap F = firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫ c) :
    ∃ b : (Δ[0 + n + 2] : SSet.{u}) ⟶ nerve E, b ≫ nerveMap F = c ∧
      firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫ b = g := by
  classical
  obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.symm.surjective c
  obtain ⟨τ, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective τ
  change ComposableArrows B (0 + n + 2) at σ
  have hfirst : ComposableArrows.mk₁ (F.map f) = σ.arrow 0 (by omega) := by
    have w := (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₁ f : (nerve E) _⦋1⦌)
      (nerveMap F)).trans (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ F f))
    exact SSet.yonedaEquiv.symm.injective
      (w.symm.trans (hg.trans (SSet.yonedaEquiv.symm_apply_eq.mpr (firstEdge_nerve σ).symm).symm))
  let obj (i : Fin (0 + n + 2 + 1)) := (hobj.2 (σ.obj i)).choose
  have h (i) : F.obj (obj i) = σ.obj i := (hobj.2 (σ.obj i)).choose_spec
  have hX : obj 0 = X := hobj.1 ((h 0).trans (Functor.congr_obj hfirst 0).symm)
  have hY : obj 1 = Y := hobj.1 ((h 1).trans (Functor.congr_obj hfirst 1).symm)
  let first : obj (0 : Fin (0 + n + 2)).castSucc ⟶ obj (0 : Fin (0 + n + 2)).succ :=
    eqToHom hX ≫ f ≫ eqToHom hY.symm
  let baseArrow (i : Fin (0 + n + 2)) : F.obj (obj i.castSucc) ⟶ F.obj (obj i.succ) :=
    eqToHom (h i.castSucc) ≫ σ.map' i.val (i.val + 1) ≫ eqToHom (h i.succ).symm
  have hFirst : F.map first = baseArrow 0 := by
    have w := Functor.congr_hom hfirst.symm (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    change σ.map' 0 1 = eqToHom _ ≫ F.map f ≫ eqToHom _ at w
    change F.map first = eqToHom (h 0) ≫ σ.map' 0 1 ≫ eqToHom (h 1).symm
    rw [w]
    simp [first, Functor.map_comp, eqToHom_map, Category.assoc]
  let arrows := Function.update (fun i ↦ (hmap _ _ (baseArrow i)).choose) 0 first
  have harrows (i) : F.map (arrows i) = baseArrow i := by
    by_cases hi : i = 0
    · subst i
      simpa [arrows] using hFirst
    · simpa [arrows, Function.update_of_ne hi] using (hmap _ _ (baseArrow i)).choose_spec
  let b := ComposableArrows.mkOfObjOfMapSucc obj arrows
  refine ⟨SSet.yonedaEquiv.symm b, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_symm_comp (b : (nerve E) _⦋0 + n + 2⦌) (nerveMap F)).trans
      (congrArg SSet.yonedaEquiv.symm (liftNerveChain F σ obj h arrows harrows))
  · apply SSet.yonedaEquiv.injective
    refine (firstEdge_nerve b).trans ?_
    refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    change (ComposableArrows.mkOfObjOfMapSucc obj arrows).arrow 0 (by omega) =
      ComposableArrows.mk₁ f
    rw [ComposableArrows.mkOfObjOfMapSucc_arrow obj arrows 0 (by omega)]
    apply ComposableArrows.ext₁ hX hY
    change arrows 0 = eqToHom hX ≫ f ≫ eqToHom hY.symm
    exact Function.update_self ..

end NerveLifts

end HABook
