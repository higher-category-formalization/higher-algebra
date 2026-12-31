module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.AlgebraicTopology.DoldKan.Normalized
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.CategoryTheory.WithTerminal.Basic

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open CartesianMonoidalCategory (lift snd)
open MonoidalClosed (uncurry)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v w

/-- Higher Algebra, Example 1.2.4.10 (p. 72). Let `C` be a stable quasicategory with a left complete
t-structure whose heart is equivalent, by `e`, to the nerve of an abelian category `A`. Let `X` be a
semisimplicial object of the heart, so every `X n` lies in `C≥0` and in `C≤0`. Then `X` has a
colimit `|X|`, it lies in `C≥0`, and its homotopy objects are the homology objects of the
unnormalized chain complex of `π 0 X`.

**The colimit.** `IsColimitOf W X` says that `W` is a colimit cone of `X`. It is a diagram on the
opposite of `Δs` with an initial object added, it restricts to `X`, and it is a left Kan extension
of `X`. Its value at `emptyₛ` is the cone point, called `colim`. A colimit cone exists, and the
claims hold for every such cone. `LeftComplete` is the definition in the text before 1.2.1.18, as in
1.2.4.5.

**The homology.** `H` is the unnormalized chain complex of the semisimplicial object `π 0 X` of `A`,
as in 1.2.3.8 and 1.2.4.9. For `n < 0` the object `π n |X|` is zero. For `n ≥ 0` there is an
isomorphism `Φ` from `π n |X|` to the homology of `H` in degree `n`.

**The isomorphism.** The source obtains it from 1.2.4.5 and 1.2.4.9. The statement says which one it
is, and that it is unique with this property.
* `L` is a left Kan extension of `X` to a simplicial object `Y`, and `F` and `G` are the filtered
  object of `Y` and its complex, as in 1.2.4.9. Its terms are `D(n)`.
* `Joint L W R` says that `R` is a cone on `L` which restricts to the cone `W` on `X`. It also
  restricts to a cone on `Y` with the same cone point. The diagram `d'` is a cone on the sequence of
  the `D(n)` which is compatible with this cone in the sense of 1.2.4.2. The map `leg` from `D(n)`
  to `|X|` is given by `d'`.
* `ψ` is the isomorphism from `E 1 n 0` to `π 0 (X n)` of 1.2.4.9. It is determined by the family
  `Θ` of 1.2.4.4 and the map from `X n` to `Y n`.
* The map from `D(n)` to the cofiber of `D(n - 1) ⟶ D(n)`, followed by `ψ`, induces a map from
  `π n D(n)` to `π 0 (X n)`. This map goes through the cycles of `H`, by a map `z`. The condition on
  `Φ` says that `z` followed by the projection to homology is the map from `π n D(n)` to `π n |X|`
  followed by `Φ`.

All these choices exist, and the claim holds for all of them. Only one `Φ` is possible, because the
map from `π n D(n)` to `π n |X|` is an epimorphism. A change of `Φ` by a sign is excluded. The shift
isomorphism `eqToHom` only replaces `n + 0` by `n`.

The other notation is that of 1.2.4.4, 1.2.4.5 and 1.2.4.9. -/
@[expose] public def HASpec.semisimplicialHeartColimit : Prop :=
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
  let Classifies {C : SSet.{max w v}} (X : C _⦋0⦌) {S B : C _⦋0⦌}
      (σ τ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) (θ : mk S ⟶ mk B) : Prop :=
    ∃ N : ((Δ[1] : SSet.{max w v}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ N = σ ∧ SSet.ι₁ ≫ N = τ ∧
      lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N = SSet.const X ∧
        Represents (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N) θ
  let Pairs (I : Type (max w v)) [LinearOrder I] : Type (max w v) := {p : I × I // p.1 ≤ p.2}
  let corners {I : Type (max w v)} [LinearOrder I] {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
      SquarePoset.{max w v} →o Pairs I :=
    { toFun p := ⟨(if p.down.2 = 0 then i else j, if p.down.1 = 0 then j else k), by
        dsimp only; split_ifs <;> order⟩
      monotone' := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
        dsimp only at ha hb
        refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs <;> first | order | (exfalso; omega) }
  let gapSquare {I : Type (max w v)} [LinearOrder I] {C : SSet.{max w v}}
      (X : nerve (Pairs I) ⟶ C) {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
      (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C :=
    squareIsoNerve.hom ≫ nerveMap (corners hij hjk).monotone.functor ≫ X
  let ob {I : Type (max w v)} [LinearOrder I] {C : SSet.{max w v}} (X : nerve (Pairs I) ⟶ C)
      (a : Pairs I) : C _⦋0⦌ :=
    X.app _ (nerveEquiv.symm a)
  let map {I : Type (max w v)} [LinearOrder I] {C : SSet.{max w v}} (X : nerve (Pairs I) ⟶ C)
      {a b : Pairs I} (h : a ≤ b) : mk (ob X a) ⟶ mk (ob X b) :=
    homMk ((nerve.edgeMk (homOfLE h)).map X)
  let Complex {I : Type (max w v)} [LinearOrder I] {C : SSet.{max w v}}
      (X : nerve (Pairs I) ⟶ C) : Prop :=
    (∀ i : I, IsZero C (ob X ⟨(i, i), le_rfl⟩)) ∧
      ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k), IsPushoutSquare (gapSquare X hij hjk)
  let Z : Type (max w v) := ULift.{max w v} ℤ
  let pair (i j : ℤ) (h : i ≤ j) : Pairs Z := ⟨(⟨i⟩, ⟨j⟩), h⟩
  let fromBot (n : ℤ) : Pairs (WithBot Z) := ⟨(⊥, ((⟨n⟩ : Z) : WithBot Z)), bot_le⟩
  let column : nerve Z ⟶ nerve (Pairs (WithBot Z)) :=
    nerveMap (Monotone.functor (f := fun n : Z ↦ fromBot n.down) fun _ _ h ↦
      ⟨le_rfl, WithBot.coe_le_coe.2 h⟩)
  let finite (a : Pairs Z) : Pairs (WithBot Z) := ⟨(a.1.1, a.1.2), WithBot.coe_le_coe.2 a.2⟩
  let restrict : nerve (Pairs Z) ⟶ nerve (Pairs (WithBot Z)) :=
    nerveMap (Monotone.functor (f := finite) fun _ _ h ↦
      ⟨WithBot.coe_le_coe.2 h.1, WithBot.coe_le_coe.2 h.2⟩)
  let Extension {C : SSet.{max w v}} (X : nerve Z ⟶ C) (Y : nerve (Pairs (WithBot Z)) ⟶ C) :
      Prop :=
    Complex Y ∧ column ≫ Y = X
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
      map_id a := (congrArg (fun e ↦ homMk (SSet.Edge.map e F)) (nerve.edgeMk_id _)).trans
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
  -- simplicial objects, their colimit cones and their filtered objects, as in 1.2.4.1 and 1.2.4.2
  let Δop : Type := SimplexCategoryᵒᵖ
  let Aug : Type := AugmentedSimplexCategoryᵒᵖ
  let empty : Aug := op WithInitial.star
  let incl : Δop ⥤ Aug := AugmentedSimplexCategory.inclusion.op
  let Pos : ObjectProperty (ℕ × Δop) := fun a ↦ a.2.unop.len ≤ a.1
  let Plus : ObjectProperty (ℕ × Aug) := fun a ↦ augmentedSimplexDegree a.2.unop ≤ a.1
  let j : Pos.FullSubcategory ⥤ Plus.FullSubcategory :=
    Plus.lift (Pos.ι ⋙ (𝟭 ℕ).prod incl) fun a ↦ Int.ofNat_le.2 a.property
  let i : ℕ ⥤ Plus.FullSubcategory :=
    Plus.lift (Functor.prod' (𝟭 ℕ) ((Functor.const ℕ).obj empty)) fun n ↦ (by lia : (-1 : ℤ) ≤ n)
  let Filtered {C : SSet.{max w v}} (X : N Δop ⟶ C) (F : N Plus.FullSubcategory ⟶ C) : Prop :=
    along j ≫ F = along (Pos.ι ⋙ CategoryTheory.Prod.snd _ _) ≫ X ∧
      LeftKan (fun a ↦ 0 ≤ augmentedSimplexDegree a.obj.2.unop) F
  let toZ : N ℕ ⟶ nerve Z :=
    nerveMap (AsSmall.down ⋙ Monotone.functor (f := fun n : ℕ ↦ (⟨n⟩ : Z)) fun _ _ h ↦
      Int.ofNat_le.2 h)
  let ExtendedByZero {C : SSet.{max w v}} (F : N Plus.FullSubcategory ⟶ C) (D : nerve Z ⟶ C) :
      Prop :=
    toZ ≫ D = along i ≫ F ∧
      ∀ n < 0, IsZero C (D.app (op ⦋0⦌) (nerveEquiv.symm (⟨n⟩ : Z)))
  -- the comparison of a cone on `X` with a cone on the filtered object, as in 1.2.4.2
  let PosTop : ObjectProperty (WithTop ℕ × Δop) := fun a ↦ ∀ n : ℕ, a.1 = n → a.2.unop.len ≤ n
  let PlusTop : ObjectProperty (WithTop ℕ × Aug) := fun a ↦
    ∀ n : ℕ, a.1 = n → augmentedSimplexDegree a.2.unop ≤ n
  let coe : ℕ ⥤ WithTop ℕ := Monotone.functor (f := WithTop.some) WithTop.coe_mono
  let finiteStages : Plus.FullSubcategory ⥤ PlusTop.FullSubcategory :=
    PlusTop.lift (Plus.ι ⋙ coe.prod (𝟭 Aug)) fun a n h ↦
      a.property.trans_eq (congrArg Nat.cast (WithTop.coe_injective h))
  let jTop : PosTop.FullSubcategory ⥤ PlusTop.FullSubcategory :=
    PlusTop.lift (PosTop.ι ⋙ (𝟭 (WithTop ℕ)).prod incl) fun a n h ↦
      Int.ofNat_le.2 (a.property n h)
  let iTop : WithTop ℕ ⥤ PlusTop.FullSubcategory :=
    PlusTop.lift (Functor.prod' (𝟭 _) ((Functor.const _).obj empty)) fun _ n _ ↦
      (by lia : (-1 : ℤ) ≤ n)
  let last : Aug ⥤ PlusTop.FullSubcategory :=
    PlusTop.lift (Functor.prod' ((Functor.const _).obj ⊤) (𝟭 Aug)) fun _ _ h ↦
      (WithTop.top_ne_coe h).elim
  let Realizes {C : SSet.{max w v}} (X : N Δop ⟶ C) (F : N Plus.FullSubcategory ⟶ C)
      (V : N Aug ⟶ C) (d : N (WithTop ℕ) ⟶ C) : Prop :=
    ∃ G : N PlusTop.FullSubcategory ⟶ C, along finiteStages ≫ G = F ∧
      along jTop ≫ G = along (PosTop.ι ⋙ CategoryTheory.Prod.snd _ _) ≫ X ∧
      along last ≫ G = V ∧ along iTop ≫ G = d
  -- maps between the diagrams of two simplicial objects
  let Component {J : Type (max w v)} [SmallCategory J] {C : SSet.{max w v}} {F F' : nerve J ⟶ C}
      (α : SSet.Homotopy F F') (a : J) {x y : C _⦋0⦌} (f : mk x ⟶ mk y) : Prop :=
    Represents (lift (SSet.const (nerveEquiv.symm a)) (𝟙 _) ≫ α.h) f
  let layer {C : SSet.{max w v}} (Y : nerve (Pairs (WithBot Z)) ⟶ C) (p : ℕ) :
      C.HomotopyCategory :=
    mk (ob (restrict ≫ Y) (pair (p - 1) p (by lia)))
  let Morphism {C : SSet.{max w v}} {X X' : N Δop ⟶ C} {F F' : N Plus.FullSubcategory ⟶ C}
      {Y Y' : nerve (Pairs (WithBot Z)) ⟶ C} (α : SSet.Homotopy F F') (β : SSet.Homotopy Y Y')
      (τ : ho X ⟶ ho X') (σ : ∀ p : ℕ, layer Y p ⟶ layer Y' p) : Prop :=
    along i ▷ Δ[1] ≫ α.h = (toZ ≫ column) ▷ Δ[1] ≫ β.h ∧
      (∀ m : ℕ, Component α (AsSmall.up.obj (j.obj ⟨(m, op ⦋m⦌), le_refl m⟩)) (τ.app (op ⦋m⦌))) ∧
      ∀ p : ℕ, Component β (finite (pair (p - 1) p (by lia))) (σ p)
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
  -- semisimplicial objects and their unnormalized chain complexes, as in 1.2.3.8
  let Δsop : Type := SemiSimplexCategoryᵒᵖ
  -- the left Kan extension of a semisimplicial object to a simplicial object
  let Allowed : MorphismProperty (SimplexCategory × Fin 2) := fun a _ f ↦ a.2 = 1 → Mono f.1
  have : Allowed.IsMultiplicative :=
    { id_mem _ _ := inferInstanceAs (Mono (𝟙 _))
      comp_mem := by
        rintro ⟨a, i⟩ ⟨b, j⟩ c f g hf hg (rfl : i = 1)
        have hj : j = 1 := le_antisymm (Fin.le_last j) (leOfHom f.2)
        have := hf rfl
        have := hg hj
        exact mono_comp f.1 g.1 }
  let Mixed : Type := WideSubcategory Allowed
  let semi : SemiSimplexCategory ⥤ Mixed :=
    { obj n := ⟨(SemiSimplexCategory.toSimplexCategory.obj n, 1)⟩
      map f := ⟨(SemiSimplexCategory.toSimplexCategory.map f, 𝟙 1), fun _ ↦ inferInstance⟩ }
  let full : SimplexCategory ⥤ Mixed :=
    { obj n := ⟨(n, 0)⟩
      map f := ⟨(f, 𝟙 0), fun h ↦ (Fin.zero_ne_one h).elim⟩ }
  let unit (n : ℕ) : semi.op.obj (op ⦋n⦌ₛ) ⟶ full.op.obj (op ⦋n⦌) :=
    Quiver.Hom.op ⟨(𝟙 ⦋n⦌, homOfLE (Fin.zero_le 1)), fun h ↦ (Fin.zero_ne_one h).elim⟩
  let Free {C : SSet.{max w v}} (X : N Δsop ⟶ C) (L : N Mixedᵒᵖ ⟶ C) : Prop :=
    along semi.op ≫ L = X ∧ LeftKan (fun a ↦ a.unop.obj.2 = 1) L
  -- colimit cones of semisimplicial objects
  let emptyₛ : (WithInitial SemiSimplexCategory)ᵒᵖ := op WithInitial.star
  let IsColimitOf {C : SSet.{max w v}} (W : N (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ C)
      (X : N Δsop ⟶ C) : Prop :=
    along WithInitial.incl.op ≫ W = X ∧ LeftKan (· ≠ emptyₛ) W
  let Joint {C : SSet.{max w v}} (L : N Mixedᵒᵖ ⟶ C) (W : N (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ C)
      (R : N (WithInitial Mixed)ᵒᵖ ⟶ C) : Prop :=
    along WithInitial.incl.op ≫ R = L ∧ along (WithInitial.map semi).op ≫ R = W
  ∀ (C : SSet.{max w v}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q → ∀ s : C ⟶ Squares C, SuspensionSection s →
        have h₁ {p r : ℤ} (h : 1 ≤ r) : p - r ≤ p := by lia
        have h₂ {p r : ℤ} (h : 1 ≤ r) : p - 1 ≤ p + r - 1 := by lia
        have h₃ {p r : ℤ} (h : 1 ≤ r) : p - r ≤ p - 1 ∧ p ≤ p + r - 1 := by lia
        have h₄ {r : ℤ} (h : 1 ≤ r) : 1 ≤ r + 1 := by lia
        have h₅ (p r : ℤ) : p - (r + 1) ≤ p - r ∧ p + r - 1 ≤ p + (r + 1) - 1 := by lia
        have h₆ {p q r p' q' : ℤ} (hp : p' = p - r) (hq : q' = q + r - 1) :
            p' + q' = p + q - 1 := by lia
        have h₇ {n n' : ℤ} (hn : n' = n - 1) : 1 + -n = -n' := by lia
        let hC := C.HomotopyCategory
        let T : hC ⥤ hC := mapHomotopyCategory (s ≫ evalAtVertex (squareShapeVertex 1 1) C)
        let below : C.Subcomplex := fullSubcategory C (shift Q 0)
        let above : C.Subcomplex := fullSubcategory C (shift P 0)
        let heart : C.Subcomplex := fullSubcategory C (P ⊓ Q)
        let Pi₀ (π : C ⟶ heart) : Prop :=
          ∃ (τle : C ⟶ below) (τge : C ⟶ above), IsQuasicategoryLeftAdjoint τle below.ι ∧
            IsQuasicategoryLeftAdjoint above.ι τge ∧
              π ≫ heart.ι = (τge ≫ above.ι) ≫ τle ≫ below.ι
        ∀ [HasShift hC ℤ] (ι : shiftFunctor hC (1 : ℤ) ≅ T)
          (A : Type w) [Category.{v} A] [Abelian A] (π₀ : C ⟶ heart)
          (e : (heart : SSet.{max w v}) ⟶ nerve A), Pi₀ π₀ → SSet.categoricalEquivalences e →
          let c : (nerve A).HomotopyCategory ⥤ A :=
            SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj (nerve A))
              (fun x ↦ nerveEquiv x)
              (fun e ↦ nerve.homEquiv (SSet.Edge.ofTruncated e))
              (fun x ↦ nerve.homEquiv_id x) (fun h ↦ nerve.homEquiv_comp h)
          let π (n : ℤ) : hC ⥤ A := shiftFunctor hC (-n) ⋙ mapHomotopyCategory (π₀ ≫ e) ⋙ c
          let connecting {n n' : ℤ} (hn : n' = n - 1) {x y : C _⦋0⦌} (θ : mk y ⟶ T.obj (mk x)) :
              (π n).obj (mk y) ⟶ (π n').obj (mk x) :=
            (π n).map (θ ≫ ι.inv.app (mk x)) ≫ (mapHomotopyCategory (π₀ ≫ e) ⋙ c).map
              ((shiftFunctorAdd' hC (1 : ℤ) (-n) (-n') (h₇ hn)).inv.app (mk x))
          let Boundary (X : nerve (Pairs Z) ⟶ C) (a b : Pairs Z)
              (θ : mk (ob X b) ⟶ T.obj (mk (ob X a))) : Prop :=
            ∃ (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k), a = pair i j hij ∧ b = pair j k hjk ∧
              Classifies (ob X a) (gapSquare X (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩) hij hjk)
                (square (s.app _ (ob X a))) θ
          let source (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : A :=
            (π (p + q)).obj (mk (ob X (pair (p - r) p (h₁ h))))
          let target (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : A :=
            (π (p + q)).obj (mk (ob X (pair (p - 1) (p + r - 1) (h₂ h))))
          let transition (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) :
              source X r h p q ⟶ target X r h p q :=
            (π (p + q)).map (map X (show pair _ _ _ ≤ pair _ _ _ from h₃ h))
          let E (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : A :=
            image (transition X r h p q)
          let Differential (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) {p q p' q' : ℤ}
              (hp : p' = p - r) (hq : q' = q + r - 1) (d : E X r h p q ⟶ E X r h p' q') : Prop :=
            (∀ θ, Boundary X (pair (p' - r) p' (h₁ h)) (pair (p - r) p (h₁ h)) θ →
              factorThruImage (transition X r h p q) ≫ d =
                connecting (h₆ hp hq) θ ≫ factorThruImage (transition X r h p' q')) ∧
            ∀ θ, Boundary X (pair (p' - 1) (p' + r - 1) (h₂ h))
                (pair (p - 1) (p + r - 1) (h₂ h)) θ →
              d ≫ image.ι (transition X r h p' q') =
                image.ι (transition X r h p q) ≫ connecting (h₆ hp hq) θ
          let next (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) :
              source X (r + 1) (h₄ h) p q ⟶ E X r h p q :=
            (π (p + q)).map (map X (show pair _ _ _ ≤ pair _ _ _ from
              ⟨(h₅ p r).1, le_refl p⟩)) ≫ factorThruImage (transition X r h p q)
          let next' (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) :
              E X r h p q ⟶ target X (r + 1) (h₄ h) p q :=
            image.ι (transition X r h p q) ≫ (π (p + q)).map (map X
              (show pair _ _ _ ≤ pair _ _ _ from
                ⟨le_refl (p - 1), (h₅ p r).2⟩))
          let Canonical (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ)
              (S : ShortComplex A) (u : S.X₂ ≅ E X r h p q)
              (φ : E X (r + 1) (h₄ h) p q ≅ S.homology) : Prop :=
            (∃ z : source X (r + 1) (h₄ h) p q ⟶ S.cycles,
              z ≫ S.iCycles ≫ u.hom = next X r h p q ∧
              z ≫ S.homologyπ = factorThruImage (transition X (r + 1) (h₄ h) p q) ≫ φ.hom) ∧
            ∃ y : S.opcycles ⟶ target X (r + 1) (h₄ h) p q,
              S.pOpcycles ≫ y = u.hom ≫ next' X r h p q ∧
              S.homologyι ≫ y = φ.inv ≫ image.ι (transition X (r + 1) (h₄ h) p q)
          let Associated (X : nerve (Pairs Z) ⟶ C)
              (S : SpectralSequence A (fun r ↦ ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)) 1)
              (u : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S.page r h).X (p, q) ≅ E X r h p q) : Prop :=
            (∀ r h p q p' q' hp hq, Differential X r h hp hq
              ((u r h p q).inv ≫ (S.page r h).d (p, q) (p', q') ≫ (u r h p' q').hom)) ∧
            ∀ r h p q, Canonical X r h p q ((S.page r h).sc (p, q)) (u r h p q)
              ((u (r + 1) (h₄ h) p q).symm ≪≫ (S.iso r (r + 1) (p, q) rfl h).symm)
          -- the diagrams that belong to a simplicial object
          let Data (X : N Δop ⟶ C) (F : N Plus.FullSubcategory ⟶ C)
              (Y : nerve (Pairs (WithBot Z)) ⟶ C) : Prop :=
            Filtered X F ∧ ∃ D, ExtendedByZero F D ∧ Extension D Y
          -- the normalized chain complex of `π q X`
          let normalized (X : N Δop ⟶ C) (q : ℤ) : ChainComplex A ℕ :=
            (AlgebraicTopology.normalizedMooreComplex A).obj (ho X ⋙ π q)
          let first {Y : nerve (Pairs (WithBot Z)) ⟶ C} (p : ℕ) (q : ℤ) :
              (π (p + q)).obj (layer Y p) ⟶ E (restrict ≫ Y) 1 le_rfl p q :=
            factorThruImage (transition (restrict ≫ Y) 1 le_rfl p q)
          let Identification (q : ℤ) (Θ : ∀ X F Y, Data X F Y → ∀ p : ℕ,
              E (restrict ≫ Y) 1 le_rfl p q ≅ (normalized X q).X p) : Prop :=
            (∀ X F Y (h : Data X F Y), ∀ a : mk (val X (op ⦋0⦌)) ⟶ mk (ob Y (fromBot (0 : ℕ))),
              Value F (show j.obj ⟨(0, op ⦋0⦌), le_refl 0⟩ ⟶ i.obj 0 from
                ObjectProperty.homMk (𝟙 0, (WithInitial.starInitial.to _).op)) a →
              (π ((0 : ℕ) + q)).map (a ≫ map Y (show fromBot (0 : ℕ) ≤
                  finite (pair ((0 : ℕ) - 1) (0 : ℕ) (by lia)) from ⟨bot_le, le_rfl⟩)) ≫
                first 0 q ≫ (Θ X F Y h 0).hom ≫
                  (AlgebraicTopology.NormalizedMooreComplex.objX (ho X ⋙ π q) 0).arrow =
                (eqToHom (by simp) : π ((0 : ℕ) + q) ⟶ π q).app _) ∧
            (∀ X F Y (h : Data X F Y), ∀ S u, Associated (restrict ≫ Y) S u → ∀ p : ℕ,
              (S.page 1 le_rfl).d (((p + 1 : ℕ) : ℤ), q) ((p : ℤ), q) ≫
                  (u 1 le_rfl p q).hom ≫ (Θ X F Y h p).hom =
                (u 1 le_rfl (p + 1 : ℕ) q).hom ≫ (Θ X F Y h (p + 1)).hom ≫
                  (normalized X q).d (p + 1) p) ∧
            ∀ X F Y (h : Data X F Y) X' F' Y' (h' : Data X' F' Y') α β τ σ,
              Morphism (X := X) (X' := X') (F := F) (F' := F') (Y := Y) (Y' := Y') α β τ σ →
              ∀ p : ℕ, (π (p + q)).map (σ p) ≫ first p q ≫ (Θ X' F' Y' h' p).hom =
                first p q ≫ (Θ X F Y h p).hom ≫
                  ((AlgebraicTopology.normalizedMooreComplex A).map
                    (Functor.whiskerRight τ (π q))).f p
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
          LeftComplete Q → ∀ X : N Δsop ⟶ C, (∀ n : ℕ, (P ⊓ Q) (mk (val X (op ⦋n⦌ₛ)))) →
            let H : ChainComplex A ℕ := K (ho X ⋙ π 0)
            (∃ W, IsColimitOf W X) ∧ ∀ W, IsColimitOf W X →
              let colim : hC := mk (val W emptyₛ)
              P colim ∧ (∀ n < 0, CategoryTheory.Limits.IsZero ((π n).obj colim)) ∧
              -- the choices in 1.2.4.9 and the comparison of the two colimit cones
              (∃! Θ, Identification 0 Θ) ∧ (∃ L, Free X L) ∧
              ∀ L, Free X L → (∃ F G, Data (along full.op ≫ L) F G) ∧ (∃ R, Joint L W R) ∧
              ∀ F G (hG : Data (along full.op ≫ L) F G) R, Joint L W R →
              (∃ d', Realizes (along full.op ≫ L) F (along (WithInitial.map full).op ≫ R) d') ∧
              ∀ d', Realizes (along full.op ≫ L) F (along (WithInitial.map full).op ≫ R) d' →
              ∀ Θ, Identification 0 Θ →
              -- the identification of the homotopy objects with the homology
              ∀ (n : ℕ) (a : mk (val X (op ⦋n⦌ₛ)) ⟶ mk (val (along full.op ≫ L) (op ⦋n⦌)))
                (leg : mk (ob G (fromBot n)) ⟶ colim), Value L (unit n) a →
                Value d' (show coe.obj n ⟶ ⊤ from homOfLE le_top) leg →
                ∃! ψ : E (restrict ≫ G) 1 le_rfl n 0 ≅ H.X n,
                  ψ.inv ≫ (Θ _ F G hG n).hom =
                    (π 0).map a ≫ (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex
                      (ho (along full.op ≫ L) ⋙ π 0)).f n ∧
                  ∃! Φ : (π n).obj colim ≅ H.homology n,
                    ∃ z : (π (n + 0)).obj (mk (ob G (fromBot n))) ⟶ H.cycles n,
                      z ≫ H.iCycles n =
                        (π (n + 0)).map (map G (show fromBot n ≤
                          finite (pair (n - 1) n (by lia)) from ⟨bot_le, le_rfl⟩)) ≫
                            first n 0 ≫ ψ.hom ∧
                      z ≫ H.homologyπ n = (π (n + 0)).map leg ≫
                        (eqToHom (by simp) : π ((n : ℤ) + 0) ⟶ π n).app _ ≫ Φ.hom
