module

public import HASpec.Ch04.S07.S03.I002
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsQuasicategoryLeftAdjoint overMappingSpaceHomEquiv relativeNerve
  relativeNerveProjection)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HASpec

namespace BarrBeck

noncomputable section

/-- Evaluate a `d`-simplex of `Fun(D, C)` on a `d`-simplex of `D`. -/
def evalFunObj {C D : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (y : D.obj d) (g : ((ihom D).obj C).obj d) : C.obj d :=
  SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm y) (𝟙 _) ≫ uncurry (SSet.yonedaEquiv.symm g))

theorem evalFunObj_act {C D : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (y : D.obj d) (f : ((ihom C).obj C).obj d) (g : ((ihom D).obj C).obj d) :
    evalFunObj y (actOnFun f g) = actOnObj f (evalFunObj y g) := by
  dsimp only [evalFunObj, actOnFun, actOnObj]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc]
  congr 1

theorem evalFunObj_nat {C D : SSet.{u}} {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
    (y : D.obj d₁) (g : ((ihom D).obj C).obj d₁) :
    C.map θ (evalFunObj y g) = evalFunObj (D.map θ y) (((ihom D).obj C).map θ g) := by
  dsimp only [evalFunObj]
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_map, yonedaEquiv_symm_map, yonedaEquiv_symm_map,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, uncurry_natural_left,
    ← Category.assoc (stdSimplex.map θ.unop), ← Category.assoc (lift _ _)]
  congr 1

/-- Fiberwise evaluation `D ⊗ FFun(X) ⟶ FObj(X)` for every `X ∈ LM⊗`. -/
def evalActionObj (C D : SSet.{u}) (X : LMObj.{u}) :
    D ⊗ (FFun C D).obj X ⟶ (FObj C).obj X where
  app d := ↾fun p ↦
    ⟨fun i ↦ Sum.map id (evalFunObj p.1) (p.2.1 i), fun i ↦ by
      cases h : p.2.1 i <;> simpa [h] using p.2.2 i⟩
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext; funext i
    change Sum.map id (evalFunObj (D.map θ p.1))
        (Sum.map (((ihom C).obj C).map θ) (((ihom D).obj C).map θ) (p.2.1 i)) =
      Sum.map (((ihom C).obj C).map θ) (C.map θ) (Sum.map id (evalFunObj p.1) (p.2.1 i))
    cases h : p.2.1 i with
    | inl f => rfl
    | inr g => simp only [Sum.map_inr, evalFunObj_nat]

theorem evalActionObj_naturality (C D : SSet.{u}) {X Y : LMObj.{u}} (α : X ⟶ Y) :
    (D ◁ (FFun C D).map α) ≫ evalActionObj C D Y =
      evalActionObj C D X ≫ (FObj C).map α := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p
  apply Subtype.ext; funext j
  have hhom : ∀ (u v : ((ihom C).obj C).obj d ⊕ ((ihom D).obj C).obj d),
      Sum.map id (evalFunObj p.1) (actionCombine (@actOnFun C D) u v) =
      actionCombine (@actOnObj C) (Sum.map id (evalFunObj p.1) u)
        (Sum.map id (evalFunObj p.1) v) := by
    intro u v; cases u with
    | inr _ => rfl
    | inl f =>
      cases v with
      | inl g => rfl
      | inr x => exact congrArg Sum.inr (evalFunObj_act p.1 f x)
  change Sum.map id (evalFunObj p.1)
      (((α.1.1.2 j).map p.2.1).foldr (actionCombine (@actOnFun C D)) (Sum.inl (eOne d))) =
    ((α.1.1.2 j).map fun i ↦ Sum.map id (evalFunObj p.1) (p.2.1 i)).foldr
      (actionCombine (@actOnObj C)) (Sum.inl (eOne d))
  induction (α.1.1.2 j) with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.foldr_cons, hhom, ih]

/-- Simplexwise evaluation sending `y ∈ D_d` and `s ∈ ActFun(C, D)_d` to `ActObj(C)_d`. -/
def evalActFunSimplex (C D : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (y : D.obj d) (s : (ActFun C D).obj d) : (ActObj C).obj d where
  base := s.base
  value j :=
    lift (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
      (Nat.le_of_lt_succ j.isLt)) ≫ SSet.yonedaEquiv.symm y) (s.value j) ≫
      evalActionObj C D (s.base.obj j)
  compatible {i j} h := by
    rw [← Category.assoc]
    have h1 : stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
          (show i.val ≤ j.val from h)) ≫
        lift (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
          (Nat.le_of_lt_succ j.isLt)) ≫ SSet.yonedaEquiv.symm y) (s.value j) =
        lift (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
          (Nat.le_of_lt_succ i.isLt)) ≫ SSet.yonedaEquiv.symm y) (s.value i) ≫
        (D ◁ (FFun C D).map (s.base.map (homOfLE h))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerLeft_fst]
        rw [← Category.assoc, ← SSet.stdSimplex.map_comp,
          HigherToposTheory.RelativeNerve.prefixInclusion_comp]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd]
        exact s.compatible h
    rw [h1, Category.assoc, evalActionObj_naturality, ← Category.assoc]

/-- Relative-nerve evaluation `D ⊗ ActFun(C, D) ⟶ ActObj(C)` over `LM⊗`. -/
def evalActFun (C D : SSet.{u}) : D ⊗ ActFun C D ⟶ ActObj C where
  app d := ↾fun p ↦
    evalActFunSimplex C D ((fst D (ActFun C D)).app d p) ((snd D (ActFun C D)).app d p)
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext; intro p
    have hy : (fst D (ActFun C D)).app d₂ ((D ⊗ ActFun C D).map θ p) =
        D.map θ ((fst D (ActFun C D)).app d₁ p) :=
      ConcreteCategory.congr_hom ((fst D (ActFun C D)).naturality θ) p
    have hs : (snd D (ActFun C D)).app d₂ ((D ⊗ ActFun C D).map θ p) =
        (ActFun C D).map θ ((snd D (ActFun C D)).app d₁ p) :=
      ConcreteCategory.congr_hom ((snd D (ActFun C D)).naturality θ) p
    change evalActFunSimplex C D
        ((fst D (ActFun C D)).app d₂ ((D ⊗ ActFun C D).map θ p))
        ((snd D (ActFun C D)).app d₂ ((D ⊗ ActFun C D).map θ p)) =
      (ActObj C).map θ (evalActFunSimplex C D
        ((fst D (ActFun C D)).app d₁ p) ((snd D (ActFun C D)).app d₁ p))
    rw [hy, hs]
    generalize (fst D (ActFun C D)).app d₁ p = y
    generalize (snd D (ActFun C D)).app d₁ p = s
    refine HigherToposTheory.RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    change lift (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
          (Nat.le_of_lt_succ j.isLt)) ≫ SSet.yonedaEquiv.symm (D.map θ y))
        (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixRestriction θ.unop j) ≫
          s.value (θ.unop.toOrderHom j)) ≫
          evalActionObj C D (s.base.obj (θ.unop.toOrderHom j)) =
      stdSimplex.map (HigherToposTheory.RelativeNerve.prefixRestriction θ.unop j) ≫
        lift (stdSimplex.map (HigherToposTheory.RelativeNerve.prefixInclusion
          (Nat.le_of_lt_succ (θ.unop.toOrderHom j).isLt)) ≫
          SSet.yonedaEquiv.symm y) (s.value (θ.unop.toOrderHom j)) ≫
          evalActionObj C D (s.base.obj (θ.unop.toOrderHom j))
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      rw [yonedaEquiv_symm_map, ← Category.assoc, ← Category.assoc, ← SSet.stdSimplex.map_comp,
        ← SSet.stdSimplex.map_comp,
        HigherToposTheory.RelativeNerve.prefixRestriction_comp_inclusion]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]

theorem evalActFun_proj (C D : SSet.{u}) :
    evalActFun C D ≫ ActObjProj C = snd D (ActFun C D) ≫ ActFunProj C D := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p; rfl

/-- The canonical evaluation functor `D ⟶ FunOver (𝟙 LM) (ActObjProj C)` induced by a left
module `Gbar ∈ LMod(Fun(D, C))`. -/
def inducedRaw {C D : SSet.{u}} (Gbar : (LModFun C D : SSet.{u}) _⦋0⦌) :
    D ⟶ FunOver (𝟙 LM.{u}) (ActObjProj C) :=
  let g : LM ⟶ ActFun C D := overMap ((LModFun C D).ι.app (op ⦋0⦌) Gbar)
  have hw : g ≫ ActFunProj C D = 𝟙 LM := overMap_over ((LModFun C D).ι.app (op ⦋0⦌) Gbar)
  (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk (ActObjProj C)) D).symm
    ⟨(β_ LM.{u} D).hom ≫ (D ◁ g) ≫ evalActFun C D, by
      change (β_ LM.{u} D).hom ≫ (D ◁ g) ≫ evalActFun C D ≫ ActObjProj C = fst LM.{u} D ≫ 𝟙 LM.{u}
      rw [evalActFun_proj, ← Category.assoc (D ◁ g), CartesianMonoidalCategory.whiskerLeft_snd,
        Category.assoc, hw, Category.comp_id, Category.comp_id]
      exact CartesianMonoidalCategory.braiding_hom_snd LM.{u} D⟩

/-- A functor `G' : D ⟶ LModObjOfMonad C T` is the canonical induced module functor of
`Gbar ∈ LMod_T(Fun(D, C))` when its composite with the monomorphism
`LModObjOfMonad C T ↪ LModObj C ↪ FunOver (𝟙 LM) (ActObjProj C)` equals `inducedRaw Gbar`. -/
def IsInducedModFunctor {C D : SSet.{u}} {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (Gbar : (LModFunOfMonad C D T) _⦋0⦌) (G' : D ⟶ LModObjOfMonad C T) : Prop :=
  G' ≫ pullback.fst (restrictObj C)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _) ≫ (LModObj C).ι =
    inducedRaw ((pullback.fst (restrictFun C D)
      (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋0⦌) Gbar)

end

end BarrBeck

/-- Higher Algebra, Definition 4.7.3.4 (p. 684). Let `G : D ⟶ C` be a functor between
∞-categories.
1. Every left `T`-module `Gbar ∈ LMod_T(Fun(D, C))` lifting `G` determines a unique functor
   `G' : D ⟶ LMod_T(C)` factoring `inducedRaw Gbar` through `LMod_T(C) ↪ FunOver (𝟙 LM) ActObj`,
   and this functor satisfies `G' ≫ forgetModObj C T = G`.
2. If `G` admits a left adjoint `F : C ⟶ D`, then `G` admits an endomorphism monad `(T, Gbar)`,
   and the monadicity condition `SimplicialMap.IsCategoricalEquivalence G'` is independent of the
   choice of endomorphism monad `(T, Gbar)` of `G`. -/
def monadicFunctor : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C),
    (∀ (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (Gbar : (LModFunOfMonad C D T) _⦋0⦌),
      (forgetFun C D).app (op ⦋0⦌)
        ((pullback.fst (restrictFun C D)
          (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋0⦌) Gbar) =
        SSet.functionSpaceVertexEquiv D C G →
      (∃! G' : D ⟶ LModObjOfMonad C T, IsInducedModFunctor Gbar G') ∧
      ∀ G' : D ⟶ LModObjOfMonad C T,
        IsInducedModFunctor Gbar G' → G' ≫ forgetModObj C T = G) ∧
    ((∃ F : C ⟶ D, IsQuasicategoryLeftAdjoint F G) →
      (∃ (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (Gbar : (LModFunOfMonad C D T) _⦋0⦌),
        IsEndomorphismMonad G
          ((pullback.fst (restrictFun C D)
            (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app
              (op ⦋0⦌) Gbar)) ∧
      (∀ (T₁ T₂ : (AlgEnd C : SSet.{u}) _⦋0⦌)
          (Gbar₁ : (LModFunOfMonad C D T₁) _⦋0⦌) (Gbar₂ : (LModFunOfMonad C D T₂) _⦋0⦌)
          (G₁' : D ⟶ LModObjOfMonad C T₁) (G₂' : D ⟶ LModObjOfMonad C T₂),
        IsEndomorphismMonad G
          ((pullback.fst (restrictFun C D)
            (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T₁) : (Δ[0] : SSet.{u}) ⟶ _)).app
              (op ⦋0⦌) Gbar₁) →
        IsEndomorphismMonad G
          ((pullback.fst (restrictFun C D)
            (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T₂) : (Δ[0] : SSet.{u}) ⟶ _)).app
              (op ⦋0⦌) Gbar₂) →
        IsInducedModFunctor Gbar₁ G₁' →
        IsInducedModFunctor Gbar₂ G₂' →
        (IsCategoricalEquivalence G₁' ↔ IsCategoricalEquivalence G₂')))

end HASpec
