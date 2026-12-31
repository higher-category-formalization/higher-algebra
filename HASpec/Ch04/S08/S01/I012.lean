module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresheafAmbient
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration nerveEdge
  printedPresheaves printedYonedaEmbedding)
open HigherToposTheory.ColimitPreservingBifunctors (PreservesSmallColimitsSeparately)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 4.8.1.12 (p. 711).

Let `C⊗ ⟶ N(Fin∗)` be a small symmetric monoidal ∞-category (`C⊗ : SSet.{u}`), with underlying
small ∞-category `C = C⊗_{⟨1⟩}`. Let `P(C)` be the ∞-category of presheaves on `C`
(`printedPresheaves C : SSet.{u + 1}`) and `j : C↑ ⟶ P(C)` the Yoneda embedding
(`printedYonedaEmbedding C`).

Corollary 4.8.1.12 asserts that there exists a symmetric monoidal structure on `P(C)` — i.e., a
symmetric monoidal ∞-category `q : P⊗ ⟶ N(Fin∗)` in `SSet.{u + 1}` equipped with a categorical
equivalence `e : P(C) ⟶ P⊗_{⟨1⟩}` — satisfying:
1. the Yoneda embedding `j` extends to a symmetric monoidal functor `J : (C⊗)↑ ⟶ P⊗` (whose
   underlying functor on fibers over `⟨1⟩` is homotopic to `j ≫ e`);
2. the binary tensor product `⊗ : P⊗_{⟨1⟩} × P⊗_{⟨1⟩} ⟶ P⊗_{⟨1⟩}` preserves all `u`-small colimits
   separately in each variable.

Furthermore, this symmetric monoidal structure is characterized up to symmetric monoidal
equivalence by properties (1) and (2): given any two symmetric monoidal ∞-categories
`(P₁⊗, q₁, e₁)` and `(P₂⊗, q₂, e₂)` on `P(C)` satisfying (1) and (2), there exists a symmetric
monoidal equivalence `F : P₁⊗ ⟶ P₂⊗` whose fiber functor over `⟨1⟩` is compatible with `e₁` and
`e₂` up to homotopy. -/
def presheafSymmetricMonoidal : Prop :=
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
    let cond1 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let cond2 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let cond3 : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    cond1 ∧ cond2 ∧ cond3
  let isSymmetricMonoidal (X : SSet.{u}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X p
  let inert' {M N : FinitePointed.{u + 1}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u + 1} (Fin N.arity),
      ∃! x : Option (ULift.{u + 1} (Fin M.arity)), f.toFun x = some i
  let ρ' (N : FinitePointed.{u + 1}) (i : ULift.{u + 1} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β' (N : FinitePointed.{u + 1}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let isInfinityOperad' (X : SSet.{u + 1}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u + 1}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u + 1}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u + 1}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u + 1}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u + 1}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u + 1}) ⟶
          ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ' N i) : SSet.{u + 1}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ' N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let cond1 : Prop := ∀ (M N : FinitePointed.{u + 1}) (f : M ⟶ N), inert' f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let cond2 : Prop := ∀ (M N : FinitePointed.{u + 1}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ' N i) ∧ cocartesian (e i)) → comparison f x y z e
    let cond3 : Prop := ∀ (N : FinitePointed.{u + 1}) (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ' N i) ∧ cocartesian (e i)
    cond1 ∧ cond2 ∧ cond3
  let isSymmetricMonoidal' (X : SSet.{u + 1}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u + 1}) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad' X p
  let inertEdge' {X : SSet.{u + 1}} (p : X ⟶ FinitePointed.nerve.{u + 1})
      (e : (Δ[1] : SSet.{u + 1}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u + 1}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert' f) ∧
      IsCocartesianEdge p e
  let isSymmetricMonoidalFunctor' {X Y : SSet.{u + 1}} (p : X ⟶ FinitePointed.nerve.{u + 1})
      (q : Y ⟶ FinitePointed.nerve.{u + 1}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧
      (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ X, inertEdge' p e → inertEdge' q (e ≫ F)) ∧
      ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
  let fiber {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (M : FinitePointed.{u}) : SSet.{u} :=
    pullback p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
  let fiber' {X : SSet.{u + 1}} (p : X ⟶ FinitePointed.nerve.{u + 1})
      (M : FinitePointed.{u + 1}) : SSet.{u + 1} :=
    pullback p
      (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u + 1}) ⟶ FinitePointed.nerve.{u + 1})
  let fiberMap' {X Y : SSet.{u + 1}} {p : X ⟶ FinitePointed.nerve.{u + 1}}
      {q : Y ⟶ FinitePointed.nerve.{u + 1}} (F : X ⟶ Y) (hF : F ≫ q = p)
      (M : FinitePointed.{u + 1}) : fiber' p M ⟶ fiber' q M :=
    pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
      (by rw [Category.assoc, hF, pullback.condition])
  let induced' {X : SSet.{u + 1}} (p : X ⟶ FinitePointed.nerve.{u + 1})
      {M N : FinitePointed.{u + 1}} (f : M ⟶ N) (F : fiber' p M ⟶ fiber' p N) : Prop :=
    ∃ H : fiber' p M ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
      ∀ c : (fiber' p M) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isBinaryTensor' {X : SSet.{u + 1}} (p : X ⟶ FinitePointed.nerve.{u + 1})
      (T : fiber' p (FinitePointed.obj 1) ⊗ fiber' p (FinitePointed.obj 1) ⟶
        fiber' p (FinitePointed.obj 1)) : Prop :=
    ∃ (F₀ F₁ : fiber' p (FinitePointed.obj 2) ⟶ fiber' p (FinitePointed.obj 1))
      (L : fiber' p (FinitePointed.obj 2) ⟶ fiber' p (FinitePointed.obj 1)),
      induced' p (ρ' (FinitePointed.obj 2) ⟨0⟩) F₀ ∧
      induced' p (ρ' (FinitePointed.obj 2) ⟨1⟩) F₁ ∧
      induced' p (β' (FinitePointed.obj 2)) L ∧
      AreHomotopic (lift F₀ F₁ ≫ T) L
  let liftFP : FinitePointed.{u} ⥤ FinitePointed.{u + 1} :=
    { obj X := FinitePointed.obj X.arity
      map f :=
        ⟨fun x ↦ (f.toFun (x.map fun i ↦ ⟨i.down⟩)).map fun i ↦ ⟨i.down⟩, by
          change (f.toFun none).map _ = none
          rw [f.map_point]; rfl⟩
      map_id X := Pointed.Hom.ext (funext fun x ↦ by cases x <;> rfl)
      map_comp f g := Pointed.Hom.ext (funext fun x ↦ by
        change Option.map (fun i : ULift.{u} _ ↦ ULift.up.{u + 1} i.down)
            (g.toFun (f.toFun (Option.map (fun i : ULift.{u + 1} _ ↦ ULift.up.{u} i.down) x))) =
          Option.map (fun i : ULift.{u} _ ↦ ULift.up.{u + 1} i.down)
            (g.toFun (Option.map (fun i : ULift.{u + 1} _ ↦ ULift.up.{u} i.down)
              (Option.map (fun i : ULift.{u} _ ↦ ULift.up.{u + 1} i.down)
                (f.toFun (Option.map (fun i : ULift.{u + 1} _ ↦ ULift.up.{u} i.down) x)))))
        cases f.toFun (Option.map (fun i : ULift.{u + 1} _ ↦ ULift.up.{u} i.down) x) <;> rfl) }
  let liftFPNerve :
      (SSet.uliftFunctor.{u + 1, u}).obj FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u + 1} :=
    { app _ := ↾fun x ↦ x.down ⋙ liftFP
      naturality _ _ _ := rfl }
  ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}),
    isSymmetricMonoidal C p →
    let C₁ : SSet.{u} := fiber p (FinitePointed.obj 1)
    let CUp : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C
    let pUp : CUp ⟶ FinitePointed.nerve.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).map p ≫ liftFPNerve
    let liftC₁ : (SSet.uliftFunctor.{u + 1, u}).obj C₁ ⟶ fiber' pUp (FinitePointed.obj 1) :=
      pullback.lift ((SSet.uliftFunctor.{u + 1, u}).map (pullback.fst _ _))
        (stdSimplex.isTerminalObj₀.from _)
        (by
          apply NatTrans.ext
          funext n
          apply ConcreteCategory.hom_ext
          intro x
          have h := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := p)
              (g := SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)))) n) x.down
          change ((pullback.fst p
            (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) ≫ p).app n x.down) ⋙
              liftFP = _
          rw [h]
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
            Pointed.Hom.ext (funext fun y ↦ by cases y <;> rfl)))
    let hasProperties (P : SSet.{u + 1}) (q : P ⟶ FinitePointed.nerve.{u + 1})
        (e : printedPresheaves C₁ ⟶ fiber' q (FinitePointed.obj 1)) : Prop :=
      (∃ (J : CUp ⟶ P) (hJ : J ≫ q = pUp),
        isSymmetricMonoidalFunctor' pUp q J ∧
        AreHomotopic (liftC₁ ≫ fiberMap' J hJ (FinitePointed.obj 1))
          (printedYonedaEmbedding C₁ ≫ e)) ∧
      ∀ T : fiber' q (FinitePointed.obj 1) ⊗ fiber' q (FinitePointed.obj 1) ⟶
          fiber' q (FinitePointed.obj 1),
        isBinaryTensor' q T → PreservesSmallColimitsSeparately.{u, u + 1} T
    (∃ (P : SSet.{u + 1}) (_ : P.Quasicategory) (q : P ⟶ FinitePointed.nerve.{u + 1})
        (e : printedPresheaves C₁ ⟶ fiber' q (FinitePointed.obj 1)),
      isSymmetricMonoidal' P q ∧ categoricalEquivalences e ∧ hasProperties P q e) ∧
    ∀ (P₁ P₂ : SSet.{u + 1}) [P₁.Quasicategory] [P₂.Quasicategory]
      (q₁ : P₁ ⟶ FinitePointed.nerve.{u + 1}) (q₂ : P₂ ⟶ FinitePointed.nerve.{u + 1})
      (e₁ : printedPresheaves C₁ ⟶ fiber' q₁ (FinitePointed.obj 1))
      (e₂ : printedPresheaves C₁ ⟶ fiber' q₂ (FinitePointed.obj 1)),
      isSymmetricMonoidal' P₁ q₁ → isSymmetricMonoidal' P₂ q₂ →
      categoricalEquivalences e₁ → categoricalEquivalences e₂ →
      hasProperties P₁ q₁ e₁ → hasProperties P₂ q₂ e₂ →
      ∃ (F : P₁ ⟶ P₂) (hF : F ≫ q₂ = q₁),
        isSymmetricMonoidalFunctor' q₁ q₂ F ∧ categoricalEquivalences F ∧
        AreHomotopic (e₁ ≫ fiberMap' F hF (FinitePointed.obj 1)) e₂

end HASpec
