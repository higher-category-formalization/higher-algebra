module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset MonoidalCategory HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial ZeroObject

universe w v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.5.18 (p. 128). Let `A` be a Grothendieck abelian category.
Then the full subcategories `Ndg(Ch(A))≥0` and `D(A)≤0` determine a t-structure on the stable
∞-category `Ndg(Ch(A))`.

In the printed statement on p. 128, `Ndg(A)≤0` is a typographical slip for `D(A)≤0`, as confirmed
by Lurie's proof on pp. 128–129 (which constructs a fiber sequence `M' → M → M''` with
`M' ∈ Ndg(Ch(A))≥0` and `M'' ∈ D(A)≤-1`, and uses fibrancy of `Q ∈ D(A)≤-1` via Remark 1.3.5.17
and Lemma 1.3.5.12) and by Remark 1.3.5.19.

Because strict fibrancy in the injective model structure is not closed under chain homotopy
equivalence inside `Ch(A)` (for instance, a contractible complex of non-injective objects is
equivalent to zero in `Ndg(Ch(A))` without being fibrant), the replete full subcategory of
`Ndg(Ch(A))` determined by `D(A)≤0` is its essential image `dLeZero`: objects isomorphic in
`N.HomotopyCategory` to a fibrant chain complex `Q` with `H_k(Q) ≃ 0` for `k > 0`.

`NerveData ChAll N` is the differential graded nerve `Ndg(Ch(A))` of all integer-graded chain
complexes in `A`. `Stable` lists the conditions of Definition 1.1.1.9, and `IsTStructure` lists the
conditions of Definition 1.2.1.4 written directly on `N`, matching Proposition 1.3.2.19. -/
def dgNerveChainComplexTStructure : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A],
    let trivialCofibrations : MorphismProperty (ChainComplex A ℤ) :=
      fun _ _ i => (∀ k : ℤ, Mono (i.f k)) ∧ QuasiIso i
    let Fibrant : ObjectProperty (ChainComplex A ℤ) :=
      fun Q => trivialCofibrations.rlp (0 : Q ⟶ 0)
    let ChAll : ObjectProperty (ChainComplex A ℤ) := fun _ => True
    let Map (M N : ChainComplex A ℤ) (p : ℤ) : Type v := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
    let d {M N : ChainComplex A ℤ} {p q : ℤ} (h : p = q + 1) (f : Map M N p) : Map M N q :=
      fun k => f k ≫ N.d (k + p) (k + q) -
        p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let comp {M N P : ChainComplex A ℤ} {p q r : ℤ} (h : p + q = r)
        (g : Map N P p) (f : Map M N q) : Map M P r :=
      fun k => f k ≫ g (k + q) ≫ (P.XIsoOfEq (by lia)).hom
    let IsSub {n : ℕ} (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
      a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2
    let Fam (Q : ObjectProperty (ChainComplex A ℤ)) (n : ℕ) : Type (max u v) :=
      Σ M : Fin (n + 1) → Q.FullSubcategory, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)}
        {m : ℤ}, IsSub I a b m → ∀ k : ℤ, (M a).obj.X k ⟶ (M b).obj.X (k + m)
    let Eqn {Q : ObjectProperty (ChainComplex A ℤ)} {n : ℕ} (x : Fam Q n) : Prop :=
      ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : IsSub I a b m) (k : ℤ),
        d (by lia : m = m - 1 + 1) (x.2 I h) k =
          ∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #(I.filter (i.1 < ·)) •
            (x.2 (I.erase i) (by grind : IsSub _ a b (m - 1)) k -
              comp (by
                  grind [card_union_add_card_inter,
                    show I.filter (i.1 ≤ ·) ∪ I.filter (· ≤ i.1) = I by grind,
                    show I.filter (i.1 ≤ ·) ∩ I.filter (· ≤ i.1) = {i.1} by grind] :
                  (#(I.filter (i.1 ≤ ·)) - 2 : ℤ) + (#(I.filter (· ≤ i.1)) - 2) = m - 1)
                (x.2 (I.filter (i.1 ≤ ·)) (by grind : IsSub _ i b _))
                (x.2 (I.filter (· ≤ i.1)) (by grind : IsSub _ a i _)) k)
    let op {Q : ObjectProperty (ChainComplex A ℤ)} {m n : ℕ}
        (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam Q n) : Fam Q m :=
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        open Classical in
        if hα : Set.InjOn α J then
          x.2 (J.image α) (by
            grind [card_image_of_injOn, Set.InjOn, α.monotone h.2.2.1.le, OrderHom.monotone,
              Monotone] : IsSub _ (α a) (α b) q)
        else if hJ : #J = 2 ∧ α a = α b then fun k =>
          eqToHom (by simp only [hJ.2, show q = 0 by grind, add_zero])
        else 0⟩
    let NerveData (Q : ObjectProperty (ChainComplex A ℤ)) (N : SSet.{max u v}) : Type (max u v) :=
      {e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam Q n // Eqn x} //
        ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
          (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1}
    let vertex {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :
        C _⦋0⦌ := σ.app (.op ⦋0⦌) (squareShapeVertex i j)
    let FiberSequence {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
    let CofiberSequence {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
    let Stable (C : SSet.{max u v}) : Prop :=
      IsPointed C ∧
      (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
        ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
      ∀ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
        (FiberSequence σ ↔ CofiberSequence σ)
    let Suspension {C : SSet.{max u v}} (x y : C _⦋0⦌) : Prop :=
      ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
        vertex σ 0 0 = x ∧ vertex σ 1 1 = y
    let shift {C : SSet.{max u v}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
        ObjectProperty C.HomotopyCategory := fun X =>
      ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
        P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
    let IsTStructure {C : SSet.{max u v}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
      P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
      (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
      (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
      ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧
        vertex σ 1 0 = x ∧ P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
        shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
    ∀ (N : SSet.{max u v}) (e : NerveData ChAll N),
      let cx (x : N _⦋0⦌) : ChainComplex A ℤ := ((e.1 0 x).1.1 0).obj
      let geZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧
          ∀ k < 0, Limits.IsZero ((cx x).homology k)
      let dLeZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, Nonempty (SSet.HomotopyCategory.mk x ≅ X) ∧ Fibrant (cx x) ∧
          ∀ k > 0, Limits.IsZero ((cx x).homology k)
      N.Quasicategory ∧ Stable N ∧ IsTStructure geZero dLeZero

end HASpec
