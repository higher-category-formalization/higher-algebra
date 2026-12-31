module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Comma.Over.Pullback

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration fullSubcategory
  nerveEdge overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse arrowEndpoint
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.8.2.10 (September 2017, pp. 719–720).

Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category with underlying ∞-category `C`, and let
`A ∈ CAlg(C)` be an idempotent commutative algebra object of `C` (Definition 4.8.2.8). Let
`L : C ⟶ C` be the associated localization functor `C ↦ A₁ ⊗ C`, and let `(LC)⊗ ⊆ X` be the
symmetric monoidal localization of Proposition 4.8.2.7.

The ∞-operad `Mod_A(C)⊗` of `A`-modules in `C` is constructed as in Definition 3.3.3.8 and
Definition 4.5.1.1 via semi-inert and null morphisms in `N(Fin∗)`, with forgetful functor
`G : Mod_A(C)⊗ ⟶ X` given by evaluation at identity morphisms. Then `Mod_A(C)⊗ ⟶ N(Fin∗)` is a
symmetric monoidal ∞-category, and `G` factors through `(LC)⊗ ⊆ X` as an equivalence of symmetric
monoidal ∞-categories `G' : Mod_A(C)⊗ ⟶ (LC)⊗`. -/
def idempotentAlgebraModulesEquivalence : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let semiInert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ j : ULift.{u} (Fin N.arity),
      Subsingleton { x : Option (ULift.{u} (Fin M.arity)) // f.toFun x = some j }
  let null {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ x : Option (ULift.{u} (Fin M.arity)), f.toFun x = none
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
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
    let oneC : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let twoC : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let threeC : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    oneC ∧ twoC ∧ threeC
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let preserves {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X ⟶ Y) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
  let isMonoidal {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ isOperadMap p q F ∧ preserves p q F
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let CAlg {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
      (Fun (𝟙 FinitePointed.nerve.{u}) p).Subcomplex :=
    fullSubcategory (Fun (𝟙 FinitePointed.nerve.{u}) p) fun F ↦
      isOperadMap (𝟙 FinitePointed.nerve.{u}) p (map (HomotopyCategory.objEquiv F))
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let isSum {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)
  let sums {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) (D : X _⦋0⦌ → Prop) : X.Subcomplex :=
    fullSubcategory X fun x ↦ ∃ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌)
      (e : ∀ i, Edge (HomotopyCategory.objEquiv x) (z i)), isSum q z _ e ∧ ∀ i, D (z i)
  let induced {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) {M N : FinitePointed.{u}}
      (f : M ⟶ N) (F : fiber p (ComposableArrows.mk₀ M) ⟶ fiber p (ComposableArrows.mk₀ N)) :
      Prop :=
    ∃ H : fiber p (ComposableArrows.mk₀ M) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p _ ∧ ι₁ ≫ H = F ≫ inc p _ ∧
      H ≫ p = snd _ _ ≫ nerveEdge f ∧
      ∀ c : (fiber p (ComposableArrows.mk₀ M)) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isTensor2 {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (T : fiber p one ⊗ fiber p one ⟶ fiber p one) : Prop :=
    ∃ (F₀ F₁ H : fiber p (ComposableArrows.mk₀ (FinitePointed.obj 2)) ⟶ fiber p one),
      induced p (ρ (FinitePointed.obj 2) ⟨0⟩) F₀ ∧
      induced p (ρ (FinitePointed.obj 2) ⟨1⟩) F₁ ∧
      induced p (β (FinitePointed.obj 2)) H ∧
      AreHomotopic (lift F₀ F₁ ≫ T) H
  -- `K_Comm` and `K^0_Comm` (HA Notation 3.3.2.1, 3.3.3.2)
  let KComm : ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}).Subcomplex :=
    fullSubcategory _ fun e ↦
      ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) FinitePointed.nerve.{u}).symm
          (HomotopyCategory.objEquiv e) = nerveEdge f ∧ semiInert f
  let e0 : (KComm : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    KComm.ι ≫ arrowEndpoint FinitePointed.nerve.{u} 0
  let e1 : (KComm : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    KComm.ι ≫ arrowEndpoint FinitePointed.nerve.{u} 1
  let K0Comm : (KComm : SSet.{u}).Subcomplex :=
    fullSubcategory (KComm : SSet.{u}) fun e ↦
      ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) FinitePointed.nerve.{u}).symm
          (HomotopyCategory.objEquiv e).1 = nerveEdge f ∧ null f
  let idKRaw : FinitePointed.nerve.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u} :=
    curry (snd (Δ[1] : SSet.{u}) FinitePointed.nerve.{u})
  let idK : FinitePointed.nerve.{u} ⟶ (KComm : SSet.{u}) :=
    Subcomplex.lift idKRaw (HigherToposTheory.range_le_fullSubcategory_of_vertices _ idKRaw fun v ↦ by
      let M : FinitePointed.{u} := v.obj 0
      refine ⟨M, M, 𝟙 M, ?_, fun j ↦
        ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩⟩
      have h1 : (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) FinitePointed.nerve.{u}).symm
          (idKRaw.app (op ⦋0⦌) v) = SSet.const v := by
        apply (SSet.functionSpaceVertexEquiv _ _).injective
        rw [Equiv.apply_symm_apply]
        apply SSet.yonedaEquiv.symm.injective
        have hcomp : SSet.yonedaEquiv.symm (idKRaw.app (op ⦋0⦌) v) =
            SSet.yonedaEquiv.symm v ≫ idKRaw := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [hcomp]
        apply MonoidalClosed.uncurry_injective
        rw [uncurry_natural_left, uncurry_curry]
        have hrhs : uncurry (SSet.yonedaEquiv.symm
            (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) FinitePointed.nerve.{u}
              (SSet.const v))) = SSet.const v := by
          have h := HigherToposTheory.overMappingSpace_fiberPoint_vertex
            (Over.mk (SSet.const v : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}))
          dsimp only [Over.mk_left, Over.mk_hom] at h
          rw [← h, Equiv.symm_apply_apply]
          exact LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint _ _
        rw [hrhs]
        change (Δ[1] ◁ SSet.yonedaEquiv.symm v) ≫ snd Δ[1] FinitePointed.nerve.{u} = _
        rw [CartesianMonoidalCategory.whiskerLeft_snd, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const]
      change (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) FinitePointed.nerve.{u}).symm
          (idKRaw.app (op ⦋0⦌) v) = nerveEdge (𝟙 M)
      rw [h1]
      apply SSet.yonedaEquiv.injective
      have hr : SSet.yonedaEquiv (nerveEdge (𝟙 M)) = ComposableArrows.mk₁ (𝟙 M) :=
        Equiv.apply_symm_apply _ _
      rw [hr]
      refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      change v.map (𝟙 0) = 𝟙 M ≫ 𝟙 M ≫ 𝟙 M
      exact (v.map_id 0).trans (by simp only [Category.id_comp]; rfl))
  let P : Over FinitePointed.nerve.{u} ⥤ Over FinitePointed.nerve.{u} :=
    Over.pullback e0 ⋙ Over.map e1
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    isOperadCocartesianFibration (𝟙 FinitePointed.nerve.{u}) p →
    let ModTilde : SSet.{u} :=
      { obj n := Σ σ : (stdSimplex.obj n.unop : SSet.{u}) ⟶ FinitePointed.nerve.{u},
          P.obj (Over.mk σ) ⟶ Over.mk p
        map {m n} α := ↾fun s ↦
          ⟨stdSimplex.map α.unop ≫ s.1,
            P.map (Over.homMk (U := Over.mk (stdSimplex.map α.unop ≫ s.1)) (V := Over.mk s.1)
              (stdSimplex.map α.unop) rfl) ≫ s.2⟩
        map_id n := by
          apply ConcreteCategory.hom_ext
          intro s
          have hσ : stdSimplex.map (𝟙 n.unop) ≫ s.1 = s.1 := by
            simp
          have hO : Over.mk (stdSimplex.map (𝟙 n.unop) ≫ s.1) = Over.mk s.1 :=
            congrArg Over.mk hσ
          refine Sigma.ext hσ ?_
          have hheq : ∀ {A B : Over FinitePointed.nerve.{u}} (h : A = B)
              (f : P.obj A ⟶ Over.mk p) (g : P.obj B ⟶ Over.mk p),
              f = P.map (eqToHom h) ≫ g → HEq f g := fun h f g hfg ↦ by subst h; simpa using hfg
          refine hheq hO _ _ ?_
          change P.map _ ≫ s.2 = P.map (eqToHom hO) ≫ s.2
          congr 1
          apply congrArg P.map
          apply Over.OverMorphism.ext
          have hleft : ∀ {f g : (stdSimplex.obj n.unop : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
              (h : f = g), (eqToHom (congrArg Over.mk h)).left = 𝟙 _ := fun h ↦ by subst h; rfl
          change stdSimplex.map (𝟙 n.unop) = (eqToHom hO).left
          rw [hleft hσ]
          simp
        map_comp {k l m} α β := by
          apply ConcreteCategory.hom_ext
          intro s
          have hσ : stdSimplex.map (β.unop ≫ α.unop) ≫ s.1 =
              stdSimplex.map β.unop ≫ stdSimplex.map α.unop ≫ s.1 := by
            rw [stdSimplex.map_comp, Category.assoc]
          have hO : Over.mk (stdSimplex.map (β.unop ≫ α.unop) ≫ s.1) =
              Over.mk (stdSimplex.map β.unop ≫ stdSimplex.map α.unop ≫ s.1) :=
            congrArg Over.mk hσ
          refine Sigma.ext hσ ?_
          have hheq : ∀ {A B : Over FinitePointed.nerve.{u}} (h : A = B)
              (f : P.obj A ⟶ Over.mk p) (g : P.obj B ⟶ Over.mk p),
              f = P.map (eqToHom h) ≫ g → HEq f g := fun h f g hfg ↦ by subst h; simpa using hfg
          refine hheq hO _ _ ?_
          change P.map _ ≫ s.2 = P.map (eqToHom hO) ≫ P.map _ ≫ P.map _ ≫ s.2
          rw [← Category.assoc, ← Category.assoc, ← P.map_comp, ← P.map_comp]
          congr 1 }
    let modTildeProj : ModTilde ⟶ FinitePointed.nerve.{u} :=
      { app n := ↾fun s ↦ SSet.yonedaEquiv s.1
        naturality {m n} α := by
          apply ConcreteCategory.hom_ext; intro s
          exact (SSet.yonedaEquiv_naturality _ _).symm }
    let hidK0 : idK ≫ e0 = 𝟙 FinitePointed.nerve.{u} := by
      dsimp only [idK, e0]
      rw [← Category.assoc, Subcomplex.lift_ι]
      dsimp only [idKRaw]
      rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
      exact CartesianMonoidalCategory.lift_snd _ _
    let modTildeForget : ModTilde ⟶ X :=
      { app n := ↾fun s ↦
          SSet.yonedaEquiv (pullback.lift (𝟙 (stdSimplex.obj n.unop : SSet.{u})) (s.1 ≫ idK)
            (by rw [Category.id_comp, Category.assoc, hidK0, Category.comp_id]; rfl) ≫ s.2.left)
        naturality {m n} α := by
          apply ConcreteCategory.hom_ext; intro s
          change SSet.yonedaEquiv _ = X.map α (SSet.yonedaEquiv _)
          rw [← Quiver.Hom.op_unop α, SSet.yonedaEquiv_naturality]
          congr 1
          change pullback.lift (𝟙 (stdSimplex.obj n.unop : SSet.{u}))
              ((stdSimplex.map α.unop ≫ s.1) ≫ idK) _ ≫
            ((P.map (Over.homMk (U := Over.mk (stdSimplex.map α.unop ≫ s.1)) (V := Over.mk s.1)
              (stdSimplex.map α.unop) rfl)).left ≫ s.2.left) =
            stdSimplex.map α.unop ≫
            pullback.lift (𝟙 (stdSimplex.obj m.unop : SSet.{u})) (s.1 ≫ idK) _ ≫ s.2.left
          refine (Category.assoc _ _ _).symm.trans ?_
          refine Eq.trans ?_ (Category.assoc _ _ _)
          congr 1
          apply pullback.hom_ext <;> simp [P] }
    let ModA (A : FinitePointed.nerve.{u} ⟶ X) : ModTilde.Subcomplex :=
      { obj n := { s |
          (pullback.lift (pullback.fst s.1 (K0Comm.ι ≫ e0))
              (pullback.snd s.1 (K0Comm.ι ≫ e0) ≫ K0Comm.ι)
              (by rw [Category.assoc]; exact pullback.condition) ≫ s.2.left =
            pullback.snd s.1 (K0Comm.ι ≫ e0) ≫ K0Comm.ι ≫ e1 ≫ A) ∧
          (∀ (v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop)
            (e : (Δ[1] : SSet.{u}) ⟶ pullback (v ≫ s.1) e0),
            inertEdge (𝟙 FinitePointed.nerve.{u}) (e ≫ pullback.snd (v ≫ s.1) e0 ≫ e0) →
            inertEdge (𝟙 FinitePointed.nerve.{u}) (e ≫ pullback.snd (v ≫ s.1) e0 ≫ e1) →
            inertEdge p (e ≫ (P.map (Over.homMk v rfl : Over.mk (v ≫ s.1) ⟶ Over.mk s.1) ≫
              s.2).left)) }
        map {m n} α s hs := by
          constructor
          · change pullback.lift (pullback.fst (stdSimplex.map α.unop ≫ s.1) (K0Comm.ι ≫ e0))
                (pullback.snd (stdSimplex.map α.unop ≫ s.1) (K0Comm.ι ≫ e0) ≫ K0Comm.ι)
                (by rw [Category.assoc]; exact pullback.condition) ≫
              ((P.map (Over.homMk (U := Over.mk (stdSimplex.map α.unop ≫ s.1)) (V := Over.mk s.1)
                (stdSimplex.map α.unop) rfl)).left ≫ s.2.left) =
              pullback.snd (stdSimplex.map α.unop ≫ s.1) (K0Comm.ι ≫ e0) ≫ K0Comm.ι ≫ e1 ≫ A
            have hmap : pullback.lift (pullback.fst (stdSimplex.map α.unop ≫ s.1) (K0Comm.ι ≫ e0))
                  (pullback.snd (stdSimplex.map α.unop ≫ s.1) (K0Comm.ι ≫ e0) ≫ K0Comm.ι)
                  (by rw [Category.assoc]; exact pullback.condition) ≫
                (P.map (Over.homMk (U := Over.mk (stdSimplex.map α.unop ≫ s.1)) (V := Over.mk s.1)
                  (stdSimplex.map α.unop) rfl)).left =
                pullback.lift (pullback.fst (stdSimplex.map α.unop ≫ s.1) (K0Comm.ι ≫ e0) ≫
                    stdSimplex.map α.unop)
                  (pullback.snd (stdSimplex.map α.unop ≫ s.1) (K0Comm.ι ≫ e0))
                  (by rw [Category.assoc]; exact pullback.condition) ≫
                pullback.lift (pullback.fst s.1 (K0Comm.ι ≫ e0))
                  (pullback.snd s.1 (K0Comm.ι ≫ e0) ≫ K0Comm.ι)
                  (by rw [Category.assoc]; exact pullback.condition) := by
              apply pullback.hom_ext <;> simp [P]
            refine (Category.assoc _ _ _).symm.trans ?_
            refine (congrArg (· ≫ s.2.left) hmap).trans ?_
            refine (Category.assoc _ _ _).trans ?_
            refine (congrArg (_ ≫ ·) hs.1).trans ?_
            refine (Category.assoc _ _ _).symm.trans ?_
            exact congrArg (· ≫ K0Comm.ι ≫ e1 ≫ A) (pullback.lift_snd _ _ _)
          · intro v e he0 he1
            have hv := hs.2 (v ≫ stdSimplex.map α.unop)
              (e ≫ pullback.lift (pullback.fst _ _) (pullback.snd _ _)
                (by rw [Category.assoc]; exact pullback.condition))
              (by simpa [Category.assoc] using he0)
              (by simpa [Category.assoc] using he1)
            rw [Category.assoc] at hv
            convert hv using 2
            dsimp only [P, Functor.comp_map, Over.map_map_left, Over.pullback_map_left,
              Over.homMk_left]
            change (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ s.2.left =
              (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ s.2.left
            congr 1
            apply pullback.hom_ext <;> simp }
    let C : SSet.{u} := fiber p one
    ∀ (A : (CAlg p : SSet.{u}) _⦋0⦌) (A₁ : C _⦋0⦌) (T : C ⊗ C ⟶ C),
      IsCocartesianEdge p (nerveEdge (β (FinitePointed.obj 2)) ≫ map A.1) →
      (inc p one).app (op ⦋0⦌) A₁ = (map A.1).app (op ⦋0⦌) one →
      isTensor2 p T →
        let L : C ⟶ C := lift (SSet.const A₁) (𝟙 C) ≫ T
        let images : X _⦋0⦌ → Prop := fun x ↦ ∃ c : C _⦋0⦌, (L ≫ inc p one).app (op ⦋0⦌) c = x
        let LC : X.Subcomplex := sums p images
        let M : SSet.{u} := (ModA (map A.1) : SSet.{u})
        let pM : M ⟶ FinitePointed.nerve.{u} := (ModA (map A.1)).ι ≫ modTildeProj
        let G : M ⟶ X := (ModA (map A.1)).ι ≫ modTildeForget
        (∃ _ : M.Quasicategory, isOperadCocartesianFibration (𝟙 FinitePointed.nerve.{u}) pM) ∧
        ∃ G' : M ⟶ (LC : SSet.{u}),
          G' ≫ LC.ι = G ∧ isMonoidal pM (LC.ι ≫ p) G' ∧ categoricalEquivalences G'

end HASpec
