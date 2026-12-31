module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge MarkedSSet MarkedSSetOver nerveEdge nerveProdComparison
  simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedSSet (sharpMapOver sharpMapOverComp sharpMapOverId
  sharpMapOverUnitEquiv sharpMapOverUnitEquiv_comp sharpMapOverUnitEquiv_id)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 3.2.4.6 (pp. 370–371). Let `p : C ⟶ N(Fin∗)` be an ∞-operad.
The following conditions are equivalent:
(1) `C` lies in the essential image of the localization functor `• ⊙ Comm♮` on `Op_∞`: that is,
    there exist an ∞-operad `q : D ⟶ N(Fin∗)` and a bifunctor of ∞-operads
    `θ : N(Fin∗) ⊗ D ⟶ C` (Definition 2.2.5.3) such that the induced morphism of ∞-preoperads
    `N(Fin∗)♮ ⊙ D♮ ⟶ C♮` (Notation 2.2.5.5) is a weak equivalence in the ∞-operadic model
    structure of Proposition 2.1.4.6.
(2) `C` is a coCartesian ∞-operad (Definition 2.4.3.7): that is, `C` is equivalent as an
    ∞-operad to `E^∐` (Construction 2.4.3.1) for some ∞-category `E`. -/
def cocartesianOperadIffSmashLocalization : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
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
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let smashFunctor : FinitePointed.{u} × FinitePointed.{u} ⥤ FinitePointed.{u} :=
    { obj := fun P ↦ FinitePointed.obj (P.1.arity * P.2.arity)
      map := fun {P Q} fg ↦
        ⟨fun x ↦ x.bind fun k ↦
          let p := finProdFinEquiv.symm k.down
          (fg.1.toFun (some ⟨p.1⟩)).bind fun a ↦
            (fg.2.toFun (some ⟨p.2⟩)).map fun b ↦ ⟨finProdFinEquiv (a.down, b.down)⟩, rfl⟩
      map_id := fun P ↦ Pointed.Hom.ext (funext fun x ↦ by
        cases x with
        | none => rfl
        | some k =>
          change some ⟨finProdFinEquiv (finProdFinEquiv.symm k.down)⟩ = some k
          rw [Equiv.apply_symm_apply])
      map_comp := fun {P Q R} fg₁ fg₂ ↦ Pointed.Hom.ext (funext fun x ↦ by
        cases x with
        | none => rfl
        | some k =>
          change ((fg₂.1.toFun (fg₁.1.toFun (some (ULift.up (finProdFinEquiv.symm k.down).1)))).bind fun a ↦
              (fg₂.2.toFun (fg₁.2.toFun (some (ULift.up (finProdFinEquiv.symm k.down).2)))).map fun b ↦
                ULift.up (finProdFinEquiv (a.down, b.down))) =
            (((fg₁.1.toFun (some (ULift.up (finProdFinEquiv.symm k.down).1))).bind fun a ↦
              (fg₁.2.toFun (some (ULift.up (finProdFinEquiv.symm k.down).2))).map fun b ↦
                ULift.up (finProdFinEquiv (a.down, b.down))).bind fun m ↦
              (fg₂.1.toFun (some (ULift.up (finProdFinEquiv.symm m.down).1))).bind fun a ↦
                (fg₂.2.toFun (some (ULift.up (finProdFinEquiv.symm m.down).2))).map fun b ↦
                  ULift.up (finProdFinEquiv (a.down, b.down)))
          cases h1 : fg₁.1.toFun (some (ULift.up (finProdFinEquiv.symm k.down).1)) with
          | none => simp [fg₂.1.map_point]
          | some a =>
            cases h2 : fg₁.2.toFun (some (ULift.up (finProdFinEquiv.symm k.down).2)) with
            | none => simp [fg₂.2.map_point]
            | some b => simp only [Option.bind_some, Option.map_some, Equiv.symm_apply_apply]) }
  let smashNerve : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
    nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫ nerveMap smashFunctor
  let isPreoperad : ObjectProperty (MarkedSSetOver FinitePointed.nerve.{u}) := fun X ↦
    ∀ e ∈ X.left.marked, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ X.hom.hom = nerveEdge f ∧ inert f
  let POp := isPreoperad.FullSubcategory
  let natural (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) : POp :=
    ⟨MarkedSSetOver.mk (MarkedSSet.ofEdges X {e | inertEdge p e}) p, by
      rintro _ (h | ⟨x, rfl⟩)
      · exact h.1
      · exact ⟨(p.app _ x).obj 0, (p.app _ x).obj 0, 𝟙 _, (SSet.const_comp x p).trans
          ((Equiv.eq_symm_apply _).2 (ComposableArrows.ext₁ rfl rfl
            (((p.app _ x).map_id 0).trans (Category.comp_id _).symm))),
          fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩⟩⟩
  letI : EnrichedOrdinaryCategory SSet.{u} POp :=
    { Hom := fun X Y ↦ sharpMapOver X.obj Y.obj
      id := fun X ↦ sharpMapOverId X.obj
      comp := fun X Y Z ↦ sharpMapOverComp X.obj Y.obj Z.obj
      id_comp := fun X Y ↦ e_id_comp SSet.{u} X.obj Y.obj
      comp_id := fun X Y ↦ e_comp_id SSet.{u} X.obj Y.obj
      assoc := fun W X Y Z ↦ e_assoc SSet.{u} W.obj X.obj Y.obj Z.obj
      homEquiv := fun {X Y} ↦
        isPreoperad.fullyFaithfulι.homEquiv.trans (sharpMapOverUnitEquiv X.obj Y.obj)
      homEquiv_id := fun X ↦ sharpMapOverUnitEquiv_id X.obj
      homEquiv_comp := fun f g ↦ sharpMapOverUnitEquiv_comp f.hom g.hom }
  let isW {X Y : POp} (f : X ⟶ Y) : Prop :=
    ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}), isInfinityOperad O p →
      simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} f (natural O p))
  let Γ : Type u := Σ M : FinitePointed.{u}, ULift.{u} (Fin M.arity)
  letI : SmallCategory Γ :=
    { Hom := fun a b ↦ {α : a.1 ⟶ b.1 // α.toFun (some a.2) = some b.2}
      id := fun a ↦ ⟨𝟙 a.1, rfl⟩
      comp := fun f g ↦ ⟨f.1 ≫ g.1, by
        change g.1.toFun (f.1.toFun (some _)) = _
        rw [f.2, g.2]⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let γForget : Γ ⥤ FinitePointed.{u} :=
    { obj := fun a ↦ a.1
      map := fun f ↦ f.1
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let πΓ : nerve Γ ⟶ FinitePointed.nerve.{u} := nerveMap γForget
  let isCoCartModel (E Y : SSet.{u}) (q : Y ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ e : ∀ (K : SSet.{u}) (k : K ⟶ FinitePointed.nerve.{u}),
        {h : K ⟶ Y // h ≫ q = k} ≃ (pullback k πΓ ⟶ E),
      ∀ {K₁ K₂ : SSet.{u}} (g : K₁ ⟶ K₂) (k : K₂ ⟶ FinitePointed.nerve.{u})
        (h : {h : K₂ ⟶ Y // h ≫ q = k}),
        e K₁ (g ≫ k) ⟨g ≫ h.1, by rw [Category.assoc, h.2]⟩ =
          pullback.lift (pullback.fst (g ≫ k) πΓ ≫ g) (pullback.snd (g ≫ k) πΓ)
            (by rw [Category.assoc, pullback.condition]) ≫ e K₂ k h
  let smashPOp (X Y : POp) : POp :=
    ⟨MarkedSSetOver.mk (X.obj.left ⊗ Y.obj.left) ((X.obj.hom.hom ⊗ₘ Y.obj.hom.hom) ≫ smashNerve), by
      intro e he
      rcases X.property _ he.1 with ⟨M₁, N₁, f₁, hf₁, hi₁⟩
      rcases Y.property _ he.2 with ⟨M₂, N₂, f₂, hf₂, hi₂⟩
      refine ⟨smashFunctor.obj (M₁, M₂), smashFunctor.obj (N₁, N₂),
        smashFunctor.map (X := (M₁, M₂)) (Y := (N₁, N₂)) (f₁, f₂), ?_, ?_⟩
      · let e' : (Δ[1] : SSet.{u}) ⟶ X.obj.left.obj ⊗ Y.obj.left.obj := e
        have hcomp : e' ≫ (X.obj.hom.hom ⊗ₘ Y.obj.hom.hom) =
            lift (nerveEdge f₁) (nerveEdge f₂) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, tensorHom_fst, ← Category.assoc, hf₁, lift_fst]
          · rw [Category.assoc, tensorHom_snd, ← Category.assoc, hf₂, lift_snd]
        change e' ≫ ((X.obj.hom.hom ⊗ₘ Y.obj.hom.hom) ≫ smashNerve) = _
        rw [← Category.assoc, hcomp]
        refine (Equiv.eq_symm_apply SSet.yonedaEquiv).2 ?_
        let x : (nerve FinitePointed.{u} ⊗ nerve FinitePointed.{u}).obj (op ⦋1⦌) :=
          ((ComposableArrows.mk₁ f₁ : nerve FinitePointed.{u} _⦋1⦌),
            (ComposableArrows.mk₁ f₂ : nerve FinitePointed.{u} _⦋1⦌))
        have h1 : SSet.yonedaEquiv (lift (nerveEdge f₁) (nerveEdge f₂)) = x := by
          apply Prod.ext
          · change SSet.yonedaEquiv (lift (nerveEdge f₁) (nerveEdge f₂) ≫ fst _ _) = _
            rw [lift_fst]; exact Equiv.apply_symm_apply _ _
          · change SSet.yonedaEquiv (lift (nerveEdge f₁) (nerveEdge f₂) ≫ snd _ _) = _
            rw [lift_snd]; exact Equiv.apply_symm_apply _ _
        have hmk : (nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app (op ⦋1⦌) x =
            ComposableArrows.mk₁ ((f₁, f₂) : (M₁, M₂) ⟶ (N₁, N₂)) :=
          (HigherToposTheory.nerveProdComparison_app FinitePointed.{u} FinitePointed.{u}
            (op ⦋1⦌) x).trans (ComposableArrows.ext₁ rfl rfl (by simp [x]))
        exact (congrArg (fun p ↦ (nerveMap smashFunctor).app (op ⦋1⦌)
          ((nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app (op ⦋1⦌) p)) h1).trans
          ((congrArg ((nerveMap smashFunctor).app (op ⦋1⦌)) hmk).trans
            (nerveMap_app_mk₁ (F := smashFunctor) ((f₁, f₂) : (M₁, M₂) ⟶ (N₁, N₂))))
      · intro k
        rcases hi₁ ⟨(finProdFinEquiv.symm k.down).1⟩ with ⟨x₁, hx₁, huniq₁⟩
        rcases hi₂ ⟨(finProdFinEquiv.symm k.down).2⟩ with ⟨x₂, hx₂, huniq₂⟩
        cases x₁ with
        | none => exact absurd (f₁.map_point.symm.trans hx₁) (by simp)
        | some a₁ =>
          cases x₂ with
          | none => exact absurd (f₂.map_point.symm.trans hx₂) (by simp)
          | some a₂ =>
            refine ⟨some ⟨finProdFinEquiv (a₁.down, a₂.down)⟩, ?_, ?_⟩
            · change ((f₁.toFun (some ⟨(finProdFinEquiv.symm (finProdFinEquiv (a₁.down, a₂.down))).1⟩)).bind
                fun a ↦ (f₂.toFun (some ⟨(finProdFinEquiv.symm (finProdFinEquiv (a₁.down, a₂.down))).2⟩)).map
                  fun b ↦ ⟨finProdFinEquiv (a.down, b.down)⟩) = some k
              simp only [Equiv.symm_apply_apply, hx₁, hx₂, Option.bind_some, Option.map_some,
                Prod.mk.eta, Equiv.apply_symm_apply]
            · intro y hy
              cases y with
              | none => exact absurd hy (by simp [smashFunctor])
              | some m =>
                dsimp only [smashFunctor, Option.bind_some] at hy
                cases h1 : f₁.toFun (some ⟨(finProdFinEquiv.symm m.down).1⟩) with
                | none => rw [h1] at hy; exact absurd hy (by simp)
                | some b₁ =>
                  rw [h1] at hy
                  cases h2 : f₂.toFun (some ⟨(finProdFinEquiv.symm m.down).2⟩) with
                  | none => rw [h2] at hy; exact absurd hy (by simp)
                  | some b₂ =>
                    rw [h2] at hy
                    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hy
                    have hp : (b₁.down, b₂.down) = finProdFinEquiv.symm k.down :=
                      (Equiv.eq_symm_apply finProdFinEquiv).2 (congrArg ULift.down hy)
                    have hb₁ : b₁ = ⟨(finProdFinEquiv.symm k.down).1⟩ :=
                      ULift.ext (congrArg Prod.fst hp)
                    have hb₂ : b₂ = ⟨(finProdFinEquiv.symm k.down).2⟩ :=
                      ULift.ext (congrArg Prod.snd hp)
                    have ha₁ := huniq₁ (some ⟨(finProdFinEquiv.symm m.down).1⟩)
                      (h1.trans (congrArg some hb₁))
                    have ha₂ := huniq₂ (some ⟨(finProdFinEquiv.symm m.down).2⟩)
                      (h2.trans (congrArg some hb₂))
                    simp only [Option.some.injEq] at ha₁ ha₂
                    congr 1
                    exact ULift.ext ((Equiv.symm_apply_eq finProdFinEquiv).1
                      (Prod.ext (congrArg ULift.down ha₁) (congrArg ULift.down ha₂))) ⟩
  ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}), isInfinityOperad C p →
    (∃ (D : SSet.{u}) (_ : D.Quasicategory) (q : D ⟶ FinitePointed.nerve.{u})
        (θ : smashPOp (natural FinitePointed.nerve.{u} (𝟙 _)) (natural D q) ⟶ natural C p),
        isInfinityOperad D q ∧ isW θ) ↔
      ∃ (E Y : SSet.{u}) (_ : E.Quasicategory) (_ : Y.Quasicategory)
        (q : Y ⟶ FinitePointed.nerve.{u}) (e : C ⟶ Y),
        isCoCartModel E Y q ∧ isOperadMap p q e ∧ IsCategoricalEquivalence e

end HASpec
