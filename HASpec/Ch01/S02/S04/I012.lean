module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.CategoryTheory.WithTerminal.Basic

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open CartesianMonoidalCategory (lift snd)
open MonoidalClosed (uncurry)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero opEdgeMap)
open scoped Simplicial

universe v w

/-- Higher Algebra, Corollary 1.2.4.12 (p. 72). Let `C` be a stable quasicategory with a t-structure
which is left complete and right complete and whose heart is equivalent, by `e`, to the nerve of an
abelian category `A`. Let `X` be a semisimplicial object of `C`. Suppose that for every integer `q`
the unnormalized chain complex of `π q X` is an acyclic resolution of the cokernel `A q` of its last
differential. Then `X` has a geometric realization `|X|`, and the homotopy objects of `|X|` are the
objects `A q`, for all integers `q`.

**A correction.** The source states the hypothesis only for `q ≥ 0`. This is a misprint. The
conclusion is about all integers `q`, and the printed proof uses the hypothesis for all of them.
With the printed hypothesis the conclusion is false. Let `C` be the derived category of abelian
groups with its usual t-structure. Let `X 1` be the group of integers in degree `-1`, and let all
other `X n` be zero. Then `π q X` is zero for `q ≥ 0`, so the printed hypothesis holds and `A 0` is
zero. But `|X|` is the suspension of `X 1`, so `π 0 |X|` is the group of integers. Here the
hypothesis is stated for all integers `q`, as in 1.2.4.11.

`K (ho X ⋙ π q)` is the unnormalized chain complex of the semisimplicial object `π q X` of `A`, as
in 1.2.3.8. Its differential `d` is the alternating sum of the maps `face M n i`, and `face M n i`
is induced by the injective map from `[n]` to `[n + 1]` which omits `i`. The printed `θ q` is `d`
from degree `1` to degree `0`. The complex is a resolution of its cokernel exactly when it is exact
in all degrees `n + 1` with `n ≥ 0`.

(1) `IsColimitOf W X` says that `W` is a colimit cone of `X`, as in 1.2.4.11. Its value at `emptyₛ`
is the cone point `|X|`. A colimit cone exists.

(2) Let `W` be a colimit cone. The canonical map from `X 0` to `|X|` is the value `a` of `W`. For
every integer `q` the map `π q a` is zero after `θ q`, and the map from the cokernel of `θ q` to
`π q |X|` which it induces is an isomorphism.

`LeftComplete` is the definition in the text before 1.2.1.18, as in 1.2.4.5. `RightComplete` is its
dual, as in 1.2.1.20. It says that a canonical functor `θ` from `C` to its right completion is an
equivalence. The t-structure, the functors `π q` and the choices `s`, `π₀` and `e` are as in
1.2.4.4. `val`, `ho` and `Value` are the values of a diagram, its functor to the homotopy category,
and its value at a morphism. -/
@[expose] public def HASpec.completeExactColimit : Prop :=
  let vertex {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{max w v}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{max w v}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{max w v}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧ P (mk (s 0)) ∧ mk (s n) = X
  let IsTStructure {C : SSet.{max w v}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (mk (vertex σ 0 0)) ∧ shift Q (-1) (mk (vertex σ 1 1))
  let Squares (C : SSet.{max w v}) : SSet.{max w v} :=
    (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C
  let square {C : SSet.{max w v}} (S : (Squares C) _⦋0⦌) : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C :=
    (SSet.functionSpaceVertexEquiv _ C).symm S
  let SuspensionSection {C : SSet.{max w v}} (s : C ⟶ Squares C) : Prop :=
    s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, IsZero C (vertex (square (s.app _ x)) 1 0) ∧
        CofiberSequence (square (s.app _ x))
  let Represents {C : SSet.{max w v}} {A B : C _⦋0⦌} (a : (Δ[1] : SSet.{max w v}) ⟶ C)
      (f : mk A ⟶ mk B) : Prop :=
    ∃ e : SSet.Edge A B, SSet.yonedaEquiv.symm e.edge = a ∧ homMk e = f
  let Z : Type (max w v) := ULift.{max w v} ℤ
  -- diagrams on the nerve of a small category, and the diagrams in the homotopy category
  let N (J : Type) [SmallCategory J] : SSet.{max w v} := nerve (AsSmall.{max w v} J)
  let along {J K : Type} [SmallCategory J] [SmallCategory K] (G : J ⥤ K) : N J ⟶ N K :=
    nerveMap (AsSmall.down ⋙ G ⋙ AsSmall.up)
  let val {J : Type} [SmallCategory J] {C : SSet.{max w v}} (F : N J ⟶ C) (a : J) : C _⦋0⦌ :=
    F.app _ (nerveEquiv.symm (AsSmall.up.obj a))
  let ho {J : Type} [SmallCategory J] {C : SSet.{max w v}} (F : N J ⟶ C) :
      J ⥤ C.HomotopyCategory :=
    { obj a := mk (val F a)
      map a := homMk ((nerve.edgeMk (AsSmall.up.map a)).map F)
      map_id _ := (congrArg (fun e ↦ homMk (SSet.Edge.map e F)) (nerve.edgeMk_id _)).trans
        ((congrArg homMk (SSet.Edge.map_id _ F)).trans (SSet.HomotopyCategory.homMk_id _))
      map_comp a b := (SSet.HomotopyCategory.homMk_comp_homMk
        ((nerve.nonempty_compStruct_iff _ _ _).2
          (Functor.map_comp AsSmall.up a b).symm |>.some.map F)).symm }
  let Value {J : Type} [SmallCategory J] {C : SSet.{max w v}} (F : N J ⟶ C) {a b : J} (r : a ⟶ b)
      {x y : C _⦋0⦌} (f : mk x ⟶ mk y) : Prop :=
    Represents (SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map r)).edge ≫ F) f
  let LeftKan {J : Type} [SmallCategory J] {C : SSet.{max w v}} (P : ObjectProperty J)
      (F : N J ⟶ C) : Prop :=
    IsPointwiseLeftKan
      (fun x : (N J).HomotopyCategory ↦
        P (AsSmall.down.obj ((SSet.HomotopyCategory.objEquiv x).obj 0))) F
  -- the left completion, as in 1.2.1.17
  let point (n : ℤ) : (nerve Z) _⦋0⦌ := ComposableArrows.mk₀ (⟨n⟩ : Z)
  let arrow (m n : ℤ) (h : m ≤ n) : (Δ[1] : SSet.{max w v}) ⟶ nerve Z :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h)))
  let diagram {K C : SSet.{max w v}} (X : ((ihom K).obj C).HomotopyCategory) : K ⟶ C :=
    (SSet.functionSpaceVertexEquiv K C).symm (SSet.HomotopyCategory.objEquiv X)
  let IsTower {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory) (F : nerve Z ⟶ C) :
      Prop :=
    (∀ n, shift Q (-n) (mk (F.app (op ⦋0⦌) (point n)))) ∧
    ∀ (m n : ℤ) (h : m ≤ n), IsLocalizationMorphism (shift Q (-n)) (arrow m n h ≫ F)
  let completion {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory) :
      ((ihom (nerve Z)).obj C).Subcomplex :=
    fullSubcategory ((ihom (nerve Z)).obj C) fun X ↦ IsTower Q (diagram X)
  let CanonicalCompletion {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory)
      (θ : C ⟶ completion Q) : Prop :=
    ∃ η : SSet.Homotopy (snd (nerve Z) C) (uncurry (θ ≫ (completion Q).ι)), ∀ (n : ℤ) (x : C _⦋0⦌),
      IsLocalizationMorphism (shift Q (-n)) (lift (SSet.const (point n, x)) (𝟙 Δ[1]) ≫ η.h)
  let LeftComplete {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory) : Prop :=
    ∃ θ : C ⟶ completion Q, CanonicalCompletion Q θ ∧ SSet.categoricalEquivalences θ
  -- the right completion, as in 1.2.1.20
  let opposite {C : SSet.{max w v}} (R : ObjectProperty C.HomotopyCategory) :
      ObjectProperty C.op.HomotopyCategory := fun X ↦
    R (mk (SSet.opObjEquiv (SSet.HomotopyCategory.objEquiv X)))
  let IsCotower {C : SSet.{max w v}} (P : ObjectProperty C.HomotopyCategory) (F : nerve Z ⟶ C) :
      Prop :=
    (∀ n, shift P (-n) (mk (F.app (op ⦋0⦌) (point n)))) ∧
    ∀ (m n : ℤ) (h : m ≤ n),
      IsLocalizationMorphism (opposite (shift P (-m))) (opEdgeMap (arrow m n h ≫ F))
  let cocompletion {C : SSet.{max w v}} (P : ObjectProperty C.HomotopyCategory) :
      ((ihom (nerve Z)).obj C).Subcomplex :=
    fullSubcategory ((ihom (nerve Z)).obj C) fun X ↦ IsCotower P (diagram X)
  let CocanonicalCompletion {C : SSet.{max w v}} (P : ObjectProperty C.HomotopyCategory)
      (θ : C ⟶ cocompletion P) : Prop :=
    ∃ η : SSet.Homotopy (uncurry (θ ≫ (cocompletion P).ι)) (snd (nerve Z) C),
      ∀ (n : ℤ) (x : C _⦋0⦌), IsLocalizationMorphism (opposite (shift P (-n)))
        (opEdgeMap (lift (SSet.const (point n, x)) (𝟙 Δ[1]) ≫ η.h))
  let RightComplete {C : SSet.{max w v}} (P : ObjectProperty C.HomotopyCategory) : Prop :=
    ∃ θ : C ⟶ cocompletion P, CocanonicalCompletion P θ ∧ SSet.categoricalEquivalences θ
  -- semisimplicial objects and their unnormalized chain complexes, as in 1.2.3.8
  let Δsop : Type := SemiSimplexCategoryᵒᵖ
  -- colimit cones of semisimplicial objects
  let emptyₛ : (WithInitial SemiSimplexCategory)ᵒᵖ := op WithInitial.star
  let IsColimitOf {C : SSet.{max w v}} (W : N (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ C)
      (X : N Δsop ⟶ C) : Prop :=
    along WithInitial.incl.op ≫ W = X ∧ LeftKan (· ≠ emptyₛ) W
  ∀ (C : SSet.{max w v}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q → ∀ s : C ⟶ Squares C, SuspensionSection s →
        let hC := C.HomotopyCategory
        let T : hC ⥤ hC := mapHomotopyCategory (s ≫ evalAtVertex (squareShapeVertex 1 1) C)
        let below : C.Subcomplex := fullSubcategory C (shift Q 0)
        let above : C.Subcomplex := fullSubcategory C (shift P 0)
        let heart : C.Subcomplex := fullSubcategory C (P ⊓ Q)
        let Pi₀ (π : C ⟶ heart) : Prop :=
          ∃ (τle : C ⟶ below) (τge : C ⟶ above), IsQuasicategoryLeftAdjoint τle below.ι ∧
            IsQuasicategoryLeftAdjoint above.ι τge ∧
              π ≫ heart.ι = (τge ≫ above.ι) ≫ τle ≫ below.ι
        ∀ [HasShift hC ℤ] (_ : shiftFunctor hC (1 : ℤ) ≅ T)
          (A : Type w) [Category.{v} A] [Abelian A] (π₀ : C ⟶ heart)
          (e : (heart : SSet.{max w v}) ⟶ nerve A), Pi₀ π₀ → SSet.categoricalEquivalences e →
          let c : (nerve A).HomotopyCategory ⥤ A :=
            SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj (nerve A))
              (fun x ↦ nerveEquiv x)
              (fun e ↦ nerve.homEquiv (SSet.Edge.ofTruncated e))
              (fun x ↦ nerve.homEquiv_id x) (fun h ↦ nerve.homEquiv_comp h)
          let π (n : ℤ) : hC ⥤ A := shiftFunctor hC (-n) ⋙ mapHomotopyCategory (π₀ ≫ e) ⋙ c
          -- the unnormalized chain complex of a semisimplicial object of `A`
          let face (M : SemiSimplexCategoryᵒᵖ ⥤ A) (n : ℕ) (i : Fin (n + 2)) :
              M.obj (op ⦋n + 1⦌ₛ) ⟶ M.obj (op ⦋n⦌ₛ) :=
            M.map (SemiSimplexCategory.homEquiv.symm i.succAboveOrderEmb).op
          let d (M : SemiSimplexCategoryᵒᵖ ⥤ A) (n : ℕ) :
              M.obj (op ⦋n + 1⦌ₛ) ⟶ M.obj (op ⦋n⦌ₛ) :=
            ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • face M n i
          ∃ hd : ∀ (M : SemiSimplexCategoryᵒᵖ ⥤ A) (n : ℕ), d M (n + 1) ≫ d M n = 0,
          let K (M : SemiSimplexCategoryᵒᵖ ⥤ A) : ChainComplex A ℕ :=
            ChainComplex.of (fun n ↦ M.obj (op ⦋n⦌ₛ)) (d M) (hd M)
          LeftComplete Q → RightComplete P → ∀ X : N Δsop ⟶ C,
            (∀ (q : ℤ) (n : ℕ), (K (ho X ⋙ π q)).ExactAt (n + 1)) →
            (∃ W, IsColimitOf W X) ∧ ∀ W, IsColimitOf W X →
              ∀ a : mk (val X (op ⦋0⦌ₛ)) ⟶ mk (val W emptyₛ),
                Value W (show WithInitial.incl.op.obj (op ⦋0⦌ₛ) ⟶ emptyₛ from
                  (WithInitial.starInitial.to _).op) a →
                ∀ q : ℤ, ∃ h₀ : d (ho X ⋙ π q) 0 ≫ (π q).map a = 0,
                  IsIso (cokernel.desc (d (ho X ⋙ π q) 0) ((π q).map a) h₀)
