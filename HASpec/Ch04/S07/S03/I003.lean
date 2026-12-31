module

public import HASpec.Ch04.S07.S03.I002
public import HigherToposTheory.Chapter5.AdjunctionUnit

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (isTerminalTensorUnit)
open HigherToposTheory (AdjunctionUnitTransformation)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace HASpec

namespace BarrBeck

noncomputable section

/-- Transport the endpoints of an edge along equalities of vertices. -/
def castEdge {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (e : X.Edge x y)
    (hx : x = x') (hy : y = y') : X.Edge x' y' where
  edge := e.edge
  src_eq := e.src_eq.trans hx
  tgt_eq := e.tgt_eq.trans hy

/-- Push an edge forward along a simplicial map. -/
def mapEdge {X Y : SSet.{u}} (φ : X ⟶ Y) {x y : X _⦋0⦌} (e : X.Edge x y) :
    Y.Edge (φ.app (op ⦋0⦌) x) (φ.app (op ⦋0⦌) y) where
  edge := φ.app (op ⦋1⦌) e.edge
  src_eq := by
    change Y.map (SimplexCategory.δ (1 : Fin 2)).op (φ.app (op ⦋1⦌) e.edge) = φ.app (op ⦋0⦌) x
    exact ((ConcreteCategory.congr_hom
      (φ.naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge).symm).trans
      (congrArg (φ.app (op ⦋0⦌)) (show X.map (SimplexCategory.δ (1 : Fin 2)).op e.edge = x from
        e.src_eq))
  tgt_eq := by
    change Y.map (SimplexCategory.δ (0 : Fin 2)).op (φ.app (op ⦋1⦌) e.edge) = φ.app (op ⦋0⦌) y
    exact ((ConcreteCategory.congr_hom
      (φ.naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge).symm).trans
      (congrArg (φ.app (op ⦋0⦌)) (show X.map (SimplexCategory.δ (0 : Fin 2)).op e.edge = y from
        e.tgt_eq))

/-- Turn a simplicial homotopy `h : A ⊗ Δ[1] ⟶ B` between `f` and `g` into an edge of
`Fun(A, B) = (ihom A).obj B`. -/
def homotopyToEdge {A B : SSet.{u}} (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (f g : A ⟶ B)
    (h0 : SSet.ι₀ ≫ h = f) (h1 : SSet.ι₁ ≫ h = g) :
    ((ihom A).obj B).Edge (SSet.functionSpaceVertexEquiv A B f)
      (SSet.functionSpaceVertexEquiv A B g) :=
  let e0 := isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
  Edge.mk (SSet.yonedaEquiv (curry h))
    (by
      apply SSet.yonedaEquiv.symm.injective
      rw [show SSet.yonedaEquiv.symm (((ihom A).obj B).δ (1 : Fin 2)
            (SSet.yonedaEquiv (curry h))) = stdSimplex.δ (1 : Fin 2) ≫ curry h by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          exact (ConcreteCategory.congr_hom
            ((curry h).naturality (SimplexCategory.δ (1 : Fin 2)).op)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm,
        SSet.functionSpaceVertexEquiv, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.symm_apply_apply, curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom,
        Category.comp_id, curry']
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
      have hι₀ : A ◁ stdSimplex.δ (1 : Fin 2) = (A ◁ e0.inv) ≫ (ρ_ A).hom ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc, Category.assoc,
            SSet.ι₀_fst, Category.comp_id,
            show e0.inv = CartesianMonoidalCategory.toUnit _ from
              isTerminalTensorUnit.hom_ext _ _,
            CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom]
        · simp [SSet.ι₀, stdSimplex.δ_one_eq_const]
      rw [hι₀, Category.assoc, Category.assoc, h0])
    (by
      apply SSet.yonedaEquiv.symm.injective
      rw [show SSet.yonedaEquiv.symm (((ihom A).obj B).δ (0 : Fin 2)
            (SSet.yonedaEquiv (curry h))) = stdSimplex.δ (0 : Fin 2) ≫ curry h by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          exact (ConcreteCategory.congr_hom
            ((curry h).naturality (SimplexCategory.δ (0 : Fin 2)).op)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm,
        SSet.functionSpaceVertexEquiv, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.symm_apply_apply, curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom,
        Category.comp_id, curry']
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
      have hι₁ : A ◁ stdSimplex.δ (0 : Fin 2) = (A ◁ e0.inv) ≫ (ρ_ A).hom ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc, Category.assoc,
            SSet.ι₁_fst, Category.comp_id,
            show e0.inv = CartesianMonoidalCategory.toUnit _ from
              isTerminalTensorUnit.hom_ext _ _,
            CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom]
        · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const]
      rw [hι₁, Category.assoc, Category.assoc, h1])

/-- Equivalence criterion of HA Proposition 4.7.3.3(2) abstracted over the pair `(T', G')` and
edges `eG : G' ⟶ G0`, `act : T' ∘ G' ⟶ G0`. -/
def isEndomorphismUnitEquivalence {C D : SSet.{u}} {G : D ⟶ C} {F : C ⟶ D}
    (u : AdjunctionUnitTransformation F G)
    (T' : ((ihom C).obj C) _⦋0⦌) (G' G0 : ((ihom D).obj C) _⦋0⦌)
    (eGEdge : ((ihom D).obj C).Edge G' G0)
    (actEdge : ((ihom D).obj C).Edge (actOnFun T' G') G0)
    (hG : G0 = SSet.functionSpaceVertexEquiv D C G) : Prop :=
  let t' : C ⟶ C := (SSet.functionSpaceVertexEquiv C C).symm T'
  let g' : D ⟶ C := (SSet.functionSpaceVertexEquiv D C).symm G'
  let uT' : ((ihom C).obj C).Edge (SSet.functionSpaceVertexEquiv C C t')
      (SSet.functionSpaceVertexEquiv C C (F ≫ G ≫ t')) :=
    homotopyToEdge (u.h ≫ t') t' (F ≫ G ≫ t')
      (by rw [← Category.assoc, u.h₀, Category.id_comp])
      (by rw [← Category.assoc, u.h₁, Category.assoc])
  let eG : ((ihom C).obj C).Edge (SSet.functionSpaceVertexEquiv C C (F ≫ g' ≫ t'))
      (SSet.functionSpaceVertexEquiv C C (F ≫ G ≫ t')) :=
    castEdge (mapEdge ((pre F).app C ≫ (ihom C).map t') eGEdge)
      (by
        change ((ihom C).map t').app (op ⦋0⦌) (((pre F).app C).app (op ⦋0⦌) G') = _
        have hG' : G' = SSet.functionSpaceVertexEquiv D C g' :=
          (Equiv.apply_symm_apply _ _).symm
        rw [hG', SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_post,
          Category.assoc])
      (by
        change ((ihom C).map t').app (op ⦋0⦌) (((pre F).app C).app (op ⦋0⦌) G0) = _
        rw [hG, SSet.functionSpaceVertexEquiv_pre, SSet.functionSpaceVertexEquiv_post,
          Category.assoc])
  let aF : ((ihom C).obj C).Edge (SSet.functionSpaceVertexEquiv C C (F ≫ g' ≫ t'))
      (SSet.functionSpaceVertexEquiv C C (F ≫ G)) :=
    castEdge (mapEdge ((pre F).app C) actEdge)
      (by
        have hAct : actOnFun T' G' = SSet.functionSpaceVertexEquiv D C (g' ≫ t') := by
          rw [← pre_actOnFun_vertex T' G']
          have hT' : T' = SSet.functionSpaceVertexEquiv C C t' :=
            (Equiv.apply_symm_apply _ _).symm
          rw [hT', SSet.functionSpaceVertexEquiv_pre]
        rw [hAct, SSet.functionSpaceVertexEquiv_pre])
      (by rw [hG, SSet.functionSpaceVertexEquiv_pre])
  ∃ (f : HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C C t') ⟶
      HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C C (F ≫ g' ≫ t'))),
    f ≫ HomotopyCategory.homMk eG = HomotopyCategory.homMk uT' ∧
    IsIso (f ≫ HomotopyCategory.homMk aF)

end

end BarrBeck

/-- Higher Algebra, Proposition 4.7.3.3 (p. 684). Let `G : D ⟶ C` be a functor between
∞-categories, and assume there exists a functor `F : C ⟶ D` together with a natural
transformation `u : 𝟙 C ⟶ G ∘ F` (in Lean order, `𝟙 C ⟶ F ≫ G`) which is the unit for an
adjunction `F ⊣ G`. Then:
1. There exists an endomorphism monad `(T, Gbar)` for `G`.
2. For any monad `T ∈ Alg(End(C))` and any left `T`-module `Gbar ∈ LMod_T(Fun(D, C))` lifting
   `G`, `Gbar` exhibits `T` as an endomorphism monad of `G` if and only if the composite map
   `T ──(id_T × u)──▶ T ∘ G ∘ F ──(a × id_F)──▶ G ∘ F` (in Lean order,
   `t' ⟶ F ≫ G ≫ t' ≃ F ≫ g' ≫ t' ⟶ F ≫ G`, transporting across the inert equivalence
   `g' ≃ G` of `Gbar` on `ρM`) is an equivalence in `Fun(C, C)`. -/
def existsEndomorphismMonad : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C) (F : C ⟶ D)
    (u : AdjunctionUnitTransformation F G),
    u.IsUnit →
      (∃ (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (Gbar : (LModFunOfMonad C D T) _⦋0⦌),
        IsEndomorphismMonad G
          ((pullback.fst (restrictFun C D)
            (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app
              (op ⦋0⦌) Gbar)) ∧
      (∀ (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (Gbar : (LModFunOfMonad C D T) _⦋0⦌),
        let Gbar' : (LModFun C D : SSet.{u}) _⦋0⦌ :=
          (pullback.fst (restrictFun C D)
            (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app
              (op ⦋0⦌) Gbar
        ∀ hG : (forgetFun C D).app (op ⦋0⦌) Gbar' = SSet.functionSpaceVertexEquiv D C G,
          IsEndomorphismMonad G Gbar' ↔
            isEndomorphismUnitEquivalence u (actionPair Gbar').1 (actionPair Gbar').2
              ((forgetFun C D).app (op ⦋0⦌) Gbar') (inertEdgeM Gbar') (actionEdge Gbar') hG)

end HASpec
