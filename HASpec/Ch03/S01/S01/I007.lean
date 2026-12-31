module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.FibrationClasses
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge simplicialJoin simplicialJoinBifunctor
  simplicialJoinInr simplicialRightCone simplicialRightConeDiagram
  simplicialUndercategoryChange simplicialUndercategoryChange_projection
  simplicialUndercategoryProjection trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HASpec

/-- Higher Algebra, Proposition 3.1.1.7 (p. 319). Let `q : C⊗ ⟶ O⊗` be a fibration of ∞-operads
and let `pbar : K▷ ⟶ C⊗_act` be a diagram. Then `pbar` is a weak operadic `q`-colimit diagram
(Definition 3.1.1.2) if and only if for every `n > 0` and every commutative square from
`K ⋆ ∂Δⁿ ⟶ K ⋆ Δⁿ` to `q_act : C⊗_act ⟶ O⊗_act` whose top map `f₀` restricts to `pbar` on
`K ⋆ {0}` and sends the final vertex `n` of `∂Δⁿ` into `C = C⊗_{⟨1⟩}`, there exists a diagonal
lift `f : K ⋆ Δⁿ ⟶ C⊗_act`. -/
def weakOperadicColimitLifting : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ α : ⦋1⦌ ⟶ n.unop, activeEdge p (SSet.yonedaEquiv.symm (X.map α.op s))}
      map g s hs α := by
        rw [← ConcreteCategory.comp_apply, ← X.map_comp]
        exact hs (α ≫ g.unop) }
  let fiberOne {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
    pullback p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
  let fiberOneToAct {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
      fiberOne p ⟶ (actSub p : SSet.{u}) :=
    let fst₁ : fiberOne p ⟶ X := pullback.fst _ _
    SSet.Subcomplex.lift fst₁ (by
      intro n s hs α
      obtain ⟨t, rfl⟩ := hs
      refine ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, ?_, by ext x; rfl⟩
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
      have hcond : p.app n (fst₁.app n t) =
          (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
            (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n
              ((pullback.snd p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
                (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})).app n t) :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := p)
            (g := (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
              (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}))) n) t
      have hmap : p.app (op ⦋1⦌) (X.map α.op (fst₁.app n t)) =
          FinitePointed.nerve.map α.op (p.app n (fst₁.app n t)) :=
        ConcreteCategory.congr_hom (p.naturality α.op) (fst₁.app n t)
      rw [hmap, hcond]
      change FinitePointed.nerve.map α.op
          (FinitePointed.nerve.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1))) = _
      have hcomp : FinitePointed.nerve.map α.op
          (FinitePointed.nerve.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1))) =
          FinitePointed.nerve.map (α ≫ SimplexCategory.const n.unop ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (FinitePointed.obj 1)) := by
        rw [op_comp, FinitePointed.nerve.map_comp]; rfl
      rw [hcomp]
      have hα : α ≫ SimplexCategory.const n.unop ⦋0⦌ 0 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
        ext k; exact congrArg Fin.val (Fin.eq_zero _)
      rw [hα]
      apply ComposableArrows.ext
      case h => intro i; fin_cases i <;> rfl
      case w =>
        intro i hi
        have hi0 : i = 0 := by dsimp at hi; omega
        subst hi0
        simp only [nerveEdge]
        exact (ComposableArrows.mk₀ (FinitePointed.obj 1)).map_id 0)
  let underOneAct {X K : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (f : K ⟶ (actSub p : SSet.{u})) : SSet.{u} :=
    pullback (fiberOneToAct p) (simplicialUndercategoryProjection f)
  let boundaryVertex (n : ℕ) (hn : 0 < n) (k : Fin (n + 1)) :
      (Δ[0] : SSet.{u}) ⟶ (∂Δ[n] : SSet.{u}) :=
    SSet.const ⟨stdSimplex.obj₀Equiv.symm k, by
      rw [SSet.mem_boundary_iff_notMem_range]
      refine ⟨if k = 0 then ⟨1, by omega⟩ else 0, ?_⟩
      rintro ⟨i, hi⟩
      have h0 : i = 0 := Fin.eq_zero i
      subst h0
      have hk : (stdSimplex.obj₀Equiv.symm k) 0 = k := rfl
      rw [hk] at hi
      split_ifs at hi with h
      · subst h; exact absurd (congrArg Fin.val hi) (by dsimp; omega)
      · exact h hi⟩
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
    isInfinityOperad O r → isInfinityOperad C (q ≫ r) → isOperadFibration (q ≫ r) r q →
    let qAct : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}) :=
      SSet.Subcomplex.lift ((actSub (q ≫ r)).ι ≫ q) (by
        intro n s hs α
        obtain ⟨⟨t, ht⟩, rfl⟩ := hs
        obtain ⟨M, N, f, hf, hact⟩ := ht α
        refine ⟨M, N, f, ?_, hact⟩
        rw [← hf]
        apply SSet.yonedaEquiv.injective
        simp [SSet.yonedaEquiv_comp])
    let IsWeakOperadicColimit {K : SSet.{u}}
        (pbar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})) : Prop :=
      let qOne : fiberOne (q ≫ r) ⟶ fiberOne r :=
        pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])
      have hqOne : qOne ≫ fiberOneToAct r = fiberOneToAct (q ≫ r) ≫ qAct := by
        apply (cancel_mono (actSub r).ι).1
        simp [qOne, qAct, fiberOneToAct]
      let i := simplicialRightConeDiagram.app K
      let p := i ≫ pbar
      let resC : underOneAct (q ≫ r) pbar ⟶ underOneAct (q ≫ r) p :=
        pullback.lift (pullback.fst _ _)
          (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]))
          (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
            pullback.condition])
      let postC : underOneAct (q ≫ r) p ⟶ underOneAct r (p ≫ qAct) :=
        pullback.lift (pullback.fst _ _ ≫ qOne)
          (pullback.snd _ _ ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp))
          (by rw [Category.assoc, Category.assoc, hqOne, simplicialUndercategoryChange_projection,
            ← Category.assoc, pullback.condition, Category.assoc])
      let postCbar : underOneAct (q ≫ r) pbar ⟶ underOneAct r (pbar ≫ qAct) :=
        pullback.lift (pullback.fst _ _ ≫ qOne)
          (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp))
          (by rw [Category.assoc, Category.assoc, hqOne, simplicialUndercategoryChange_projection,
            ← Category.assoc, pullback.condition, Category.assoc])
      let resO : underOneAct r (pbar ≫ qAct) ⟶ underOneAct r (p ≫ qAct) :=
        pullback.lift (pullback.fst _ _)
          (pullback.snd _ _ ≫ simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]))
          (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
            pullback.condition])
      let ψ : underOneAct (q ≫ r) pbar ⟶ pullback postC resO :=
        pullback.lift resC postCbar (by
          apply pullback.hom_ext
          · simp [resC, postC, postCbar, resO]
          · calc (resC ≫ postC) ≫ pullback.snd _ _
                = resC ≫ (postC ≫ pullback.snd _ _) := Category.assoc _ _ _
              _ = resC ≫ (pullback.snd _ _ ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp)) := by
                    rw [pullback.lift_snd]
              _ = (resC ≫ pullback.snd _ _) ≫ simplicialUndercategoryChange p (𝟙 _) qAct (by simp) :=
                    (Category.assoc _ _ _).symm
              _ = (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p])) ≫
                    simplicialUndercategoryChange p (𝟙 _) qAct (by simp) := by
                    rw [pullback.lift_snd]
              _ = pullback.snd _ _ ≫ (simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]) ≫
                    simplicialUndercategoryChange p (𝟙 _) qAct (by simp)) := Category.assoc _ _ _
              _ = pullback.snd _ _ ≫ (simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp) ≫
                    simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p])) := by
                    congr 1
                    apply (HigherToposTheory.simplicialUndercategoryHomEquiv (p ≫ qAct) _).injective
                    apply Subtype.ext
                    let U := HigherToposTheory.simplicialUndercategory pbar
                    have hc1 : (HigherToposTheory.simplicialUndercategoryHomEquiv p U
                        (simplicialUndercategoryChange pbar i (𝟙 _) (by simp [p]))).val =
                        HigherToposTheory.simplicialJoinBifunctor.map (i ×ₘ 𝟙 U) ≫
                          (HigherToposTheory.simplicialUndercategoryHomEquiv pbar U (𝟙 U)).val ≫
                          𝟙 _ := by
                      simpa only [Category.id_comp] using
                        HigherToposTheory.simplicialUndercategoryHomEquiv_change
                          pbar i (𝟙 _) (by simp [p]) (𝟙 U)
                    have hc2 : (HigherToposTheory.simplicialUndercategoryHomEquiv (pbar ≫ qAct) U
                        (simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp))).val =
                        HigherToposTheory.simplicialJoinBifunctor.map (𝟙 _ ×ₘ 𝟙 U) ≫
                          (HigherToposTheory.simplicialUndercategoryHomEquiv pbar U (𝟙 U)).val ≫
                          qAct := by
                      simpa only [Category.id_comp] using
                        HigherToposTheory.simplicialUndercategoryHomEquiv_change
                          pbar (𝟙 _) qAct (by simp) (𝟙 U)
                    simp only [HigherToposTheory.simplicialUndercategoryHomEquiv_change]
                    rw [hc1, hc2]
                    simp only [U, ← Category.assoc, ← Functor.map_comp, prod_comp,
                      Category.id_comp, Category.comp_id]
              _ = (pullback.snd _ _ ≫ simplicialUndercategoryChange pbar (𝟙 _) qAct (by simp)) ≫
                    simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]) :=
                    (Category.assoc _ _ _).symm
              _ = (postCbar ≫ pullback.snd _ _) ≫
                    simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p]) := by
                    rw [pullback.lift_snd]
              _ = postCbar ≫ (pullback.snd _ _ ≫
                    simplicialUndercategoryChange (pbar ≫ qAct) i (𝟙 _) (by simp [p])) := Category.assoc _ _ _
              _ = postCbar ≫ (resO ≫ pullback.snd _ _) := by rw [pullback.lift_snd]
              _ = (postCbar ≫ resO) ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm)
      trivialKanFibrations ψ
    ∀ (K : SSet.{u}) (pbar : simplicialRightCone K ⟶ (actSub (q ≫ r) : SSet.{u})),
      IsWeakOperadicColimit pbar ↔
        ∀ (n : ℕ) (hn : 0 < n)
          (f₀ : simplicialJoin K (∂Δ[n] : SSet.{u}) ⟶ (actSub (q ≫ r) : SSet.{u}))
          (fbar : simplicialJoin K (Δ[n] : SSet.{u}) ⟶ (actSub r : SSet.{u})),
          f₀ ≫ qAct = simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι) ≫ fbar →
          simplicialJoinBifunctor.map (𝟙 K ×ₘ boundaryVertex n hn 0) ≫ f₀ = pbar →
          (boundaryVertex n hn (Fin.last n) ≫ simplicialJoinInr K (∂Δ[n] : SSet.{u}) ≫
            f₀ ≫ (actSub (q ≫ r)).ι ≫ (q ≫ r)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
              ComposableArrows.mk₀ (FinitePointed.obj 1) →
          ∃ f : simplicialJoin K (Δ[n] : SSet.{u}) ⟶ (actSub (q ≫ r) : SSet.{u}),
            simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι) ≫ f = f₀ ∧ f ≫ qAct = fbar

end HASpec
