module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.UniversalColimitsClassification
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (ClassifiesCartesianFibration IsCartesianEdge IsCocartesianEdge
  IsCocartesianFibration IsColimitDiagram IsEquivalenceEdge IsLimitDiagram
  IsQuasicategoryLeftAdjoint ambientOppositeCatInfinity catInfinity catInfinityEdgeFunctor
  catInfinityEdgeSource catInfinityEdgeTarget nerveJoinIso simplicialJoinBifunctor
  simplicialLeftCone simplicialRightCone simplicialRightConeDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsFullyFaithful)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HASpec

/-- Higher Algebra, Corollary 4.7.5.3 (p. 705). Let `C• : N(Δ_+) ⟶ Cat_∞` be an augmented
cosimplicial ∞-category, set `C = C^{-1}`, and let `G : C ⟶ C^0` be the evident functor. Assume:
(1) `C` admits geometric realizations (colimits over `N(Δ)^{op}`) of `G`-split simplicial objects,
    and those geometric realizations are preserved by `G`.
(2) For every morphism `α : [m] ⟶ [n]` in `Δ_+`, the square
```
  C^m  --d^0--> C^{m+1}
   |               |
   v               v
  C^n  --d^0--> C^{n+1}
```
is left adjointable (Definition 4.7.4.13).

Then `C• | N(Δ)` admits a totalization `D• : N(Δ_+) ⟶ Cat_∞`, the canonical comparison map
`θ : C ⟶ D^{-1} = lim_{n ∈ Δ} C^n` (induced by a natural transformation `C• ⟶ D•` restricting to
the identity on `N(Δ)`) admits a fully faithful left adjoint, and if `G` is conservative then `θ`
is an equivalence of ∞-categories. -/
def augmentedCosimplicialDescent : Prop :=
  let PreservesBot : MorphismProperty SimplexCategory := fun _ _ f ↦ f.toOrderHom 0 = 0
  letI : PreservesBot.IsMultiplicative :=
    { id_mem := fun _ ↦ rfl
      comp_mem := fun f g hf hg ↦ by
        change g.toOrderHom (f.toOrderHom 0) = 0
        rw [hf, hg] }
  let ΔNegInf := WideSubcategory PreservesBot
  let shiftHom {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
    SimplexCategory.Hom.mk
      { toFun := Fin.cases 0 (fun i ↦ (f.toOrderHom i).succ)
        monotone' := fun a b hab ↦ by
          cases a using Fin.cases with
          | zero => exact Fin.zero_le _
          | succ i =>
            cases b using Fin.cases with
            | zero => exact absurd (Nat.le_zero.1 hab) (Nat.succ_ne_zero _)
            | succ j =>
              exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hab)) }
  let inclDeltaToNegInf : SimplexCategory ⥤ ΔNegInf :=
    { obj := fun m ↦ ⟨⦋m.len + 1⦌⟩
      map := fun f ↦ ⟨shiftHom f, rfl⟩
      map_id := fun _ ↦ by
        ext i
        cases i using Fin.cases <;> rfl
      map_comp := fun _ _ ↦ by
        ext i
        cases i using Fin.cases <;> rfl }
  let NDeltaOp : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)
  let NNegInfOp : SSet.{u} := nerve (AsSmall.{u} ΔNegInfᵒᵖ)
  let inclNegInfOp : NDeltaOp ⟶ NNegInfOp :=
    nerveMap (AsSmall.down ⋙ inclDeltaToNegInf.op ⋙ AsSmall.up)
  let isSplit {D : SSet.{u}} (U : NDeltaOp ⟶ D) : Prop :=
    ∃ U' : NNegInfOp ⟶ D, inclNegInfOp ≫ U' = U
  let NDelta : SSet.{u + 1} := nerve (AsSmall.{u + 1} SimplexCategory)
  let NDeltaPlus : SSet.{u + 1} := nerve (AsSmall.{u + 1} AugmentedSimplexCategory)
  let inclΔ : NDelta ⟶ NDeltaPlus :=
    nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up)
  let joinToAug : Join (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory) ⥤
      AsSmall.{u + 1} AugmentedSimplexCategory :=
    { obj := fun x ↦ match x with
        | .left _ => AsSmall.up.obj WithInitial.star
        | .right m => AsSmall.up.obj (WithInitial.of (AsSmall.down.obj m))
      map := fun {x y} f ↦ match x, y, f with
        | .left _, .left _, _ => 𝟙 _
        | .left _, .right m, _ =>
            AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of (AsSmall.down.obj m)))
        | .right _, .right _, f => AsSmall.up.map (WithInitial.incl.map (AsSmall.down.map f.down))
      map_id := fun x ↦ by cases x <;> rfl
      map_comp := fun {x y z} f g ↦ by
        cases x <;> cases y <;> cases z
        · rfl
        · exact ULift.ext (WithInitial.starInitial.hom_ext _ _)
        · exact PEmpty.elim g
        · exact ULift.ext (WithInitial.starInitial.hom_ext _ _)
        · exact PEmpty.elim f
        · exact PEmpty.elim f
        · exact PEmpty.elim g
        · rfl }
  let augToJoin : AsSmall.{u + 1} AugmentedSimplexCategory ⥤
      Join (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory) :=
    { obj := fun x ↦ match x with
        | ⟨.star⟩ => .left ⟨0⟩
        | ⟨.of m⟩ => .right (AsSmall.up.obj m)
      map := fun {x y} f ↦ match x, y, f with
        | ⟨.star⟩, ⟨.star⟩, _ => ULift.up (𝟙 _)
        | ⟨.star⟩, ⟨.of _⟩, _ => PUnit.unit
        | ⟨.of _⟩, ⟨.star⟩, f => PEmpty.elim (AsSmall.down.map f)
        | ⟨.of _⟩, ⟨.of _⟩, f => ULift.up (AsSmall.up.map (AsSmall.down.map f))
      map_id := fun x ↦ by
        cases x with | up x =>
        cases x <;> rfl
      map_comp := fun {x y z} f g ↦ by
        cases x with | up x =>
        cases y with | up y =>
        cases z with | up z =>
        cases x <;> cases y <;> cases z
        · rfl
        · exact PEmpty.elim (AsSmall.down.map g)
        · exact PEmpty.elim (AsSmall.down.map f)
        · exact PEmpty.elim (AsSmall.down.map f)
        · rfl
        · exact PEmpty.elim (AsSmall.down.map g)
        · rfl
        · rfl }
  let nerveJoinAugIso :
      nerve (Join (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)) ≅ NDeltaPlus :=
    { hom := nerveMap joinToAug
      inv := nerveMap augToJoin
      hom_inv_id := by
        have h : joinToAug ⋙ augToJoin = 𝟭 _ :=
          CategoryTheory.Functor.ext
            (fun x ↦ by
              cases x with
              | left a => cases a with | up a => fin_cases a; rfl
              | right _ => rfl)
            (fun x y f ↦ by
              cases x with
              | left a =>
                cases y with
                | left b =>
                  change (_ : Join.left (ULift.up (0 : Fin 1)) ⟶
                    Join.left (ULift.up (0 : Fin 1))) = _
                  exact ULift.ext (ULift.ext (Subsingleton.elim _ _))
                | right b =>
                  change (_ : Join.left (ULift.up (0 : Fin 1)) ⟶ Join.right b) = _
                  exact Subsingleton.elim _ _
              | right _ =>
                cases y with
                | left _ => exact PEmpty.elim f
                | right _ =>
                  change f = eqToHom rfl ≫ f ≫ eqToHom rfl
                  simp only [eqToHom_refl, Category.id_comp, Category.comp_id])
        exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
          change x ⋙ (joinToAug ⋙ augToJoin) = x
          rw [h]
          rfl)
      inv_hom_id := by
        have h : augToJoin ⋙ joinToAug = 𝟭 _ :=
          CategoryTheory.Functor.ext
            (fun x ↦ by
              obtain ⟨x, rfl⟩ : ∃ a, x = AsSmall.up.obj a := ⟨AsSmall.down.obj x, rfl⟩
              cases x <;> rfl)
            (fun x y f ↦ by
              obtain ⟨x, rfl⟩ : ∃ a, x = AsSmall.up.obj a := ⟨AsSmall.down.obj x, rfl⟩
              obtain ⟨y, rfl⟩ : ∃ b, y = AsSmall.up.obj b := ⟨AsSmall.down.obj y, rfl⟩
              cases x <;> cases y
              · change f = 𝟙 _ ≫ f ≫ 𝟙 _
                exact (Category.id_comp _).symm.trans (Category.comp_id _).symm
              · exact PEmpty.elim (AsSmall.down.map f)
              · exact ULift.ext (WithInitial.starInitial.hom_ext _ _)
              · exact ULift.ext (WithInitial.starInitial.hom_ext _ _))
        exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
          change x ⋙ (augToJoin ⋙ joinToAug) = x
          rw [h]
          rfl) }
  let augIso : simplicialLeftCone NDelta ≅ NDeltaPlus :=
    simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.isoNerve.{u + 1} 0).prod (Iso.refl _)) ≪≫
      (nerveJoinIso (ULift.{u + 1} (Fin 1)) (AsSmall.{u + 1} SimplexCategory)).symm ≪≫
      nerveJoinAugIso
  let uliftSquareIso : (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅
      (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun := fun ⟨(a, b)⟩ ↦ (⟨a.down⟩, ⟨b.down⟩)
          invFun := fun (a, b) ↦ ⟨(⟨a.down⟩, ⟨b.down⟩)⟩
          left_inv := fun ⟨(_, _)⟩ ↦ rfl
          right_inv := fun (_, _) ↦ rfl })
      (fun _ ↦ rfl)
  let opEdgeMap (e : (Δ[1] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1])) :
      (Δ[1] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]).op :=
    (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e
  let topHoriz : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  let botHoriz : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  let leftVert : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u}))
  let rightVert : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u}))
  let isLeftAdjointableSquare (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}) : Prop :=
    let χ : (SSet.uliftFunctor.{u + 1, u}).obj (((Δ[1] : SSet.{u}) ⊗ Δ[1]).op) ⟶
        ambientOppositeCatInfinity.{u} :=
      opFunctor.map uliftSquareIso.hom ≫ opFunctor.map σ ≫ catInfinity.oppositeIso.hom
    ∃ (E : SSet.{u}) (p : E ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]).op),
      ClassifiesCartesianFibration p χ ∧
      let p₀ := pullback.snd p (opEdgeMap topHoriz)
      let p₁ := pullback.snd p (opEdgeMap botHoriz)
      IsCocartesianFibration p₀ ∧ IsCocartesianFibration p₁ ∧
      ∀ (τ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).op ⟶ E) (hτ : τ ≫ p = 𝟙 _),
        IsCartesianEdge p (opEdgeMap leftVert ≫ τ) →
        IsCartesianEdge p (opEdgeMap rightVert ≫ τ) →
        IsCocartesianEdge p₀ (pullback.lift (opEdgeMap topHoriz ≫ τ) (𝟙 _)
          (by rw [Category.assoc, hτ, Category.comp_id, Category.id_comp])) →
        IsCocartesianEdge p₁ (pullback.lift (opEdgeMap botHoriz ≫ τ) (𝟙 _)
          (by rw [Category.assoc, hτ, Category.comp_id, Category.id_comp]))
  let shiftObjAug : AugmentedSimplexCategory → AugmentedSimplexCategory := fun x ↦
    match x with
    | .star => .of ⦋0⦌
    | .of m => .of ⦋m.len + 1⦌
  let d0Aug : (x : AugmentedSimplexCategory) → (x ⟶ shiftObjAug x) := fun x ↦
    match x with
    | .star => WithInitial.starInitial.to (WithInitial.of ⦋0⦌)
    | .of m => WithInitial.incl.map (SimplexCategory.δ (0 : Fin (m.len + 2)))
  let shiftMapAug {x y : AugmentedSimplexCategory} (α : x ⟶ y) :
      shiftObjAug x ⟶ shiftObjAug y :=
    match x, y, α with
    | .star, .star, _ => 𝟙 _
    | .star, .of n, _ => WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0)
    | .of _, .of _, α => WithInitial.incl.map (shiftHom α)
  let mkSquare {x y : AugmentedSimplexCategory} (α : x ⟶ y) :
      ULift.{u + 1} (Fin 2 × Fin 2) ⥤ AugmentedSimplexCategory × Fin 2 :=
    { obj := fun p ↦ match p with
        | ⟨(i, ⟨0, _⟩)⟩ => (x, i)
        | ⟨(i, ⟨_ + 1, _⟩)⟩ => (y, i)
      map := fun {p q} f ↦ match p, q, f with
        | ⟨(_, ⟨0, _⟩)⟩, ⟨(_, ⟨0, _⟩)⟩, f => (𝟙 x, homOfLE f.down.down.1)
        | ⟨(_, ⟨0, _⟩)⟩, ⟨(_, ⟨_ + 1, _⟩)⟩, f => (α, homOfLE f.down.down.1)
        | ⟨(_, ⟨_ + 1, _⟩)⟩, ⟨(_, ⟨0, _⟩)⟩, f =>
            False.elim (Nat.not_succ_le_zero _ f.down.down.2)
        | ⟨(_, ⟨_ + 1, _⟩)⟩, ⟨(_, ⟨_ + 1, _⟩)⟩, f => (𝟙 y, homOfLE f.down.down.1)
      map_id := fun p ↦ by
        rcases p with ⟨⟨i, ⟨j, hj⟩⟩⟩
        cases j <;> rfl
      map_comp := fun {p q r} f g ↦ by
        rcases p with ⟨⟨i₁, ⟨j₁, hj₁⟩⟩⟩
        rcases q with ⟨⟨i₂, ⟨j₂, hj₂⟩⟩⟩
        rcases r with ⟨⟨i₃, ⟨j₃, hj₃⟩⟩⟩
        cases j₁ <;> cases j₂ <;> cases j₃
        · exact Prod.ext (Category.id_comp _).symm rfl
        · exact Prod.ext (Category.id_comp _).symm rfl
        · exact False.elim (Nat.not_succ_le_zero _ g.down.down.2)
        · exact Prod.ext (Category.comp_id _).symm rfl
        · exact False.elim (Nat.not_succ_le_zero _ f.down.down.2)
        · exact False.elim (Nat.not_succ_le_zero _ f.down.down.2)
        · exact False.elim (Nat.not_succ_le_zero _ g.down.down.2)
        · exact Prod.ext (Category.id_comp _).symm rfl }
  let TAug : AugmentedSimplexCategory × Fin 2 ⥤ AugmentedSimplexCategory :=
    { obj := fun p ↦ match p with
        | (x, ⟨0, _⟩) => x
        | (x, ⟨_ + 1, _⟩) => shiftObjAug x
      map := fun {p q} f ↦ match p, q, f with
        | (_, ⟨0, _⟩), (_, ⟨0, _⟩), f => f.1
        | (_, ⟨0, _⟩), (y, ⟨_ + 1, _⟩), f => f.1 ≫ d0Aug y
        | (_, ⟨_ + 1, _⟩), (_, ⟨0, _⟩), f => False.elim (Nat.not_succ_le_zero _ f.2.down.down)
        | (_, ⟨_ + 1, _⟩), (_, ⟨_ + 1, _⟩), f => shiftMapAug f.1
      map_id := fun p ↦ by
        rcases p with ⟨x, ⟨i, hi⟩⟩
        cases i
        · rfl
        · cases x with
          | of m =>
            change WithInitial.incl.map (shiftHom (𝟙 m)) = WithInitial.incl.map (𝟙 _)
            congr 1; ext t; cases t using Fin.cases <;> rfl
          | star => rfl
      map_comp := fun {p q r} f g ↦ by
        rcases p with ⟨x, ⟨i, hi⟩⟩
        rcases q with ⟨y, ⟨j, hj⟩⟩
        rcases r with ⟨z, ⟨l, hl⟩⟩
        cases i <;> cases j <;> cases l
        · rfl
        · exact Category.assoc _ _ _
        · exact False.elim (Nat.not_succ_le_zero _ g.2.down.down)
        · change (f.1 ≫ g.1) ≫ d0Aug z = (f.1 ≫ d0Aug y) ≫ shiftMapAug g.1
          rw [Category.assoc, Category.assoc]
          congr 1
          cases y <;> cases z
          · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
          · exact PEmpty.elim g.1
          · exact WithInitial.starInitial.hom_ext _ _
          · exact WithInitial.starInitial.hom_ext _ _
        · exact False.elim (Nat.not_succ_le_zero _ f.2.down.down)
        · exact False.elim (Nat.not_succ_le_zero _ f.2.down.down)
        · exact False.elim (Nat.not_succ_le_zero _ g.2.down.down)
        · cases x <;> cases y <;> cases z
          · exact congrArg WithInitial.incl.map (by ext t; cases t using Fin.cases <;> rfl)
          · exact PEmpty.elim g.1
          · exact PEmpty.elim f.1
          · exact PEmpty.elim f.1
          · exact congrArg WithInitial.incl.map (by ext t; rfl)
          · exact PEmpty.elim g.1
          · exact (Category.id_comp _).symm
          · rfl }
  let squareOfAug {x y : AugmentedSimplexCategory} (α : x ⟶ y) :
      (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ NDeltaPlus :=
    (SSet.prodStdSimplex.isoNerve 1 1).hom ≫ nerveMap (mkSquare α ⋙ TAug ⋙ AsSmall.up)
  let edgeNeg1To0 : (Δ[1] : SSet.{u + 1}) ⟶ NDeltaPlus :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁
      (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌))))
  let starVert : NDeltaPlus _⦋0⦌ := ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)
  ∀ Cdiag : NDeltaPlus ⟶ catInfinity.{u},
    let GEdge : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} := edgeNeg1To0 ≫ Cdiag
    let C : SSet.{u} := (catInfinityEdgeSource GEdge).1
    let C0 : SSet.{u} := (catInfinityEdgeTarget GEdge).1
    let G : C ⟶ C0 := catInfinityEdgeFunctor GEdge
    (∀ V : NDeltaOp ⟶ C, isSplit (V ≫ G) →
      (∃ Vbar : simplicialRightCone NDeltaOp ⟶ C,
        simplicialRightConeDiagram.app NDeltaOp ≫ Vbar = V ∧ IsColimitDiagram Vbar) ∧
      (∀ Vbar : simplicialRightCone NDeltaOp ⟶ C,
        simplicialRightConeDiagram.app NDeltaOp ≫ Vbar = V →
        IsColimitDiagram Vbar → IsColimitDiagram (Vbar ≫ G))) →
    (∀ (x y : AugmentedSimplexCategory) (α : x ⟶ y),
      isLeftAdjointableSquare (squareOfAug α ≫ Cdiag)) →
    (∃ Ddiag : NDeltaPlus ⟶ catInfinity.{u},
      inclΔ ≫ Ddiag = inclΔ ≫ Cdiag ∧ IsLimitDiagram (augIso.hom ≫ Ddiag)) ∧
    ∀ Ddiag : NDeltaPlus ⟶ catInfinity.{u},
      inclΔ ≫ Ddiag = inclΔ ≫ Cdiag → IsLimitDiagram (augIso.hom ≫ Ddiag) →
      let isComparison (α : NDeltaPlus ⊗ (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) : Prop :=
        lift (𝟙 NDeltaPlus) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ α = Cdiag ∧
        lift (𝟙 NDeltaPlus) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ α = Ddiag ∧
        (inclΔ ▷ (Δ[1] : SSet.{u + 1})) ≫ α = fst NDelta (Δ[1] : SSet.{u + 1}) ≫ inclΔ ≫ Cdiag
      (∃ α : NDeltaPlus ⊗ (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}, isComparison α) ∧
      ∀ α : NDeltaPlus ⊗ (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}, isComparison α →
        let θEdge : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
          lift (SSet.const starVert) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ α
        let θ := catInfinityEdgeFunctor θEdge
        (∃ L, IsQuasicategoryLeftAdjoint L θ ∧ IsFullyFaithful L) ∧
        ((∀ e : (Δ[1] : SSet.{u}) ⟶ C, IsEquivalenceEdge (e ≫ G) → IsEquivalenceEdge e) →
          IsCategoricalEquivalence θ)

end HASpec
