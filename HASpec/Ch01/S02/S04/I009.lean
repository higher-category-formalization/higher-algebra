module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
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

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open CartesianMonoidalCategory (lift)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v w

/-- Higher Algebra, Variant 1.2.4.9 (p. 72). Let `C` be a stable quasicategory with a t-structure
whose heart is equivalent, by `e`, to the nerve of an abelian category `A`. Let `X` be a
semisimplicial object of `C`, and let `Y` be the simplicial object which is its left Kan extension.
The first page of the spectral sequence of `Y` is given by the unnormalized chain complexes of the
semisimplicial objects `π q X`.

**The left Kan extension.** `Mixed` is the category with the objects `([n], 0)` and `([n], 1)`. Its
morphisms are the pairs `(f, i ≤ j)` of morphisms, where `f` has to be injective if its source is
`([n], 1)`. So the objects `([n], 1)` form the category `Δs`, by the functor `semi`, and the objects
`([n], 0)` form the category `Δ`, by the functor `full`. The morphisms from `([n], 0)` to `([m], 1)`
are all monotone maps from `[n]` to `[m]`, and there are none in the other direction. Hence the
nerve of the opposite of `Mixed` is a quasicategory over the interval, with fibers the nerves of
`Δsᵒᵖ` and `Δᵒᵖ`, which belongs to the inclusion of `Δsᵒᵖ` in `Δᵒᵖ`. In HTT 4.3.3.2 a left Kan
extension along a map is a diagram on such a quasicategory which is a left Kan extension of its
restriction to the first fiber. `Free X L` is this condition. The simplicial object `Y` is the
restriction `along full.op ≫ L` of `L`. The map from `X p` to `Y p` which belongs to the Kan
extension is the value of `L` at the morphism `unit p`. The first clause says that `L` exists for
every `X`.

**The spectral sequence.** `Data Y F G` and `Associated (restrict ≫ G) S u` are the relations of
1.2.4.4. The filtered object of `Y` is `F`, the complex `G` extends it, and `S` is its spectral
sequence, whose objects are identified by `u` with the images `E`. Such `F`, `G`, `S` and `u` exist.
The objects `E 1 p q` are zero for `p < 0`.

**The unnormalized chain complex.** As in 1.2.3.8, `face M n i` is the map induced by the injective
map from `[n]` to `[n + 1]` which omits `i`, and `d M n` is the sum of the `(-1)^i face M n i`. The
square of `d` is zero, so there is a chain complex `K M`. It is used for `M = ho X ⋙ π q`, which is
the semisimplicial object `π q X`.

**The identification.** The printed isomorphisms from `E 1 p q` to `π q (X p)` are the maps `Ψ p`.
The source calls them canonical and refers to the definitions. They are determined here by 1.2.4.4.
There is exactly one family `Θ` of isomorphisms from `E 1 p q` to the normalized chain complex of
`π q Y` with the properties `Identification` of 1.2.4.4, for all simplicial objects at once. The map
from `X p` to `Y p` induces a map from `π q (X p)` to `π q (Y p)`. It is followed by the projection
from the unnormalized to the normalized chain complex whose kernel is the degenerate part. This is
`PInftyToNormalizedMooreComplex` in Mathlib. The first condition on `Ψ` says that the composite is
the inverse of `Ψ p` followed by `Θ p`. So there is only one possible `Ψ`, and a change by signs is
excluded. The second condition says that the `Ψ p` commute with the differentials `d 1` and the
alternating sums of the face maps. The statement says that `Ψ` exists.

The other notation is that of 1.2.4.4. -/
@[expose] public def HASpec.semisimplicialSpectralSequence : Prop :=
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
  ∀ (C : SSet.{max w v}) [C.Quasicategory], Stable C → (∀ X : N Δsop ⟶ C, ∃ L, Free X L) ∧
    ∀ (P Q : ObjectProperty C.HomotopyCategory), IsTStructure P Q →
      ∀ s : C ⟶ Squares C, SuspensionSection s →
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
          (∀ q : ℤ, ∃! Θ, Identification q Θ) ∧
          ∀ (X : N Δsop ⟶ C) (L : N Mixedᵒᵖ ⟶ C), Free X L →
            (∃ F G, Data (along full.op ≫ L) F G) ∧
            ∀ F G (hG : Data (along full.op ≫ L) F G),
              (∃ S u, Associated (restrict ≫ G) S u) ∧
              ∀ S u, Associated (restrict ≫ G) S u →
                (∀ p < 0, ∀ q : ℤ, CategoryTheory.Limits.IsZero ((S.page 1 le_rfl).X (p, q))) ∧
                ∀ q Θ, Identification q Θ →
                  ∃! Ψ : ∀ p : ℕ, (S.page 1 le_rfl).X ((p : ℤ), q) ≅ (K (ho X ⋙ π q)).X p,
                    (∀ (p : ℕ) (a : mk (val X (op ⦋p⦌ₛ)) ⟶ mk (val (along full.op ≫ L) (op ⦋p⦌))),
                      Value L (unit p) a →
                      (Ψ p).inv ≫ (u 1 le_rfl p q).hom ≫ (Θ _ F G hG p).hom =
                        (π q).map a ≫ (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex
                          (ho (along full.op ≫ L) ⋙ π q)).f p) ∧
                    ∀ p : ℕ, (S.page 1 le_rfl).d (((p + 1 : ℕ) : ℤ), q) ((p : ℤ), q) ≫ (Ψ p).hom =
                      (Ψ (p + 1)).hom ≫ (K (ho X ⋙ π q)).d (p + 1) p
