module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory
open scoped Simplicial ZeroObject

universe w v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.5.24 (p. 130). Let `A` be a Grothendieck abelian category with
enough projective objects, and let `L : Ndg(Ch(A)) ⟶ D(A)` be a left adjoint to the inclusion
`j : D(A) ↪ Ndg(Ch(A))`. Then the composite functor `F : D⁻(A) ↪ Ndg(Ch(A)) ⟶ D(A)` is a fully
faithful embedding, whose essential image is `⋃_{n ≥ 0} D(A)≥-n ⊆ D(A)`.

The three ∞-categories are specified by their explicit differential graded nerve data
(`NerveData`, as in Definitions 1.3.2.7 and 1.3.5.8):
* `(NMinus, eMinus)` is `D⁻(A)` (`NerveData ChMinus NMinus`), on right-bounded chain complexes of
  projective objects of `A`;
* `(NAll, eAll)` is `Ndg(Ch(A))` (`NerveData ChAll NAll`), on all chain complexes in `A`;
* `(N, e)` is `D(A)` (`NerveData Fibrant N`), on fibrant chain complexes in `A` for the injective
  model structure of Proposition 1.3.5.3.

`IsInclMinus i` and `IsInclFib j` identify the canonical inclusions `i : D⁻(A) ⟶ Ndg(Ch(A))` and
`j : D(A) ⟶ Ndg(Ch(A))` on nerve data (forgetting the projectivity/boundedness or fibrancy
conditions while preserving complexes and higher maps). `IsQuasicategoryLeftAdjoint L j` states
that `L` is a left adjoint to `j` (HTT Definition 5.2.2.7). For `F := i ≫ L`, the conclusion
asserts `SimplicialMap.IsFullyFaithful F` and that a vertex `y` of `N` lies in the essential image
of `F` (is isomorphic in `N.HomotopyCategory` to `F(x)` for some `x` of `NMinus`) if and only if
there exists `n : ℕ` such that `H_k(y) ≃ 0` for all `k < -n`. -/
def grothendieckDerivedBoundedEmbedding : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A] [EnoughProjectives A],
    let trivialCofibrations : MorphismProperty (ChainComplex A ℤ) :=
      fun _ _ i => (∀ k : ℤ, Mono (i.f k)) ∧ QuasiIso i
    let Fibrant : ObjectProperty (ChainComplex A ℤ) :=
      fun Q => trivialCofibrations.rlp (0 : Q ⟶ 0)
    let ChAll : ObjectProperty (ChainComplex A ℤ) := fun _ => True
    let ChMinus : ObjectProperty (ChainComplex (isProjective A).FullSubcategory ℤ) := fun M =>
      ∀ᶠ n : ℤ in Filter.atBot, IsZero (M.X n)
    let incl := (isProjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)
    let Map {B : Type u} [Category.{v} B] [Preadditive B] (M N : ChainComplex B ℤ) (p : ℤ) :
        Type v := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
    let d {B : Type u} [Category.{v} B] [Preadditive B] {M N : ChainComplex B ℤ} {p q : ℤ}
        (h : p = q + 1) (f : Map M N p) : Map M N q := fun k => f k ≫ N.d (k + p) (k + q) -
      p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let comp {B : Type u} [Category.{v} B] [Preadditive B] {M N P : ChainComplex B ℤ} {p q r : ℤ}
        (h : p + q = r) (g : Map N P p) (f : Map M N q) : Map M P r :=
      fun k => f k ≫ g (k + q) ≫ (P.XIsoOfEq (by lia)).hom
    let IsSub {n : ℕ} (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
      a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2
    let Fam {B : Type u} [Category.{v} B] [Preadditive B] (Q : ObjectProperty (ChainComplex B ℤ))
        (n : ℕ) : Type (max u v) :=
      Σ M : Fin (n + 1) → Q.FullSubcategory, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)}
        {m : ℤ}, IsSub I a b m → ∀ k : ℤ, (M a).obj.X k ⟶ (M b).obj.X (k + m)
    let Eqn {B : Type u} [Category.{v} B] [Preadditive B] {Q : ObjectProperty (ChainComplex B ℤ)}
        {n : ℕ} (x : Fam Q n) : Prop :=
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
    let op {B : Type u} [Category.{v} B] [Preadditive B] {Q : ObjectProperty (ChainComplex B ℤ)}
        {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam Q n) : Fam Q m :=
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        open Classical in
        if hα : Set.InjOn α J then
          x.2 (J.image α) (by
            grind [card_image_of_injOn, Set.InjOn, α.monotone h.2.2.1.le, OrderHom.monotone,
              Monotone] : IsSub _ (α a) (α b) q)
        else if hJ : #J = 2 ∧ α a = α b then fun k =>
          eqToHom (by simp only [hJ.2, show q = 0 by grind, add_zero])
        else 0⟩
    let NerveData {B : Type u} [Category.{v} B] [Preadditive B]
        (Q : ObjectProperty (ChainComplex B ℤ)) (N : SSet.{max u v}) : Type (max u v) :=
      {e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam Q n // Eqn x} //
        ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
          (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1}
    ∀ (NMinus : SSet.{max u v}) (eMinus : NerveData ChMinus NMinus)
      (NAll : SSet.{max u v}) (eAll : NerveData ChAll NAll)
      (N : SSet.{max u v}) (e : NerveData Fibrant N),
      let IsInclMinus (i : NMinus ⟶ NAll) : Prop :=
        ∀ (n : ℕ) (s : NMinus _⦋n⦌), (eAll.1 n (i.app (.op ⦋n⦌) s)).1 =
          ⟨fun k => ⟨incl.obj ((eMinus.1 n s).1.1 k).obj, trivial⟩,
            fun I _ _ _ h k => ((eMinus.1 n s).1.2 I h k).hom⟩
      let IsInclFib (j : N ⟶ NAll) : Prop :=
        ∀ (n : ℕ) (s : N _⦋n⦌), (eAll.1 n (j.app (.op ⦋n⦌) s)).1 =
          ⟨fun k => ⟨((e.1 n s).1.1 k).obj, trivial⟩,
            fun I _ _ _ h k => (e.1 n s).1.2 I h k⟩
      ∀ (i : NMinus ⟶ NAll) (j : N ⟶ NAll) (L : NAll ⟶ N),
        IsInclMinus i → IsInclFib j → IsQuasicategoryLeftAdjoint L j →
          let F : NMinus ⟶ N := i ≫ L
          SimplicialMap.IsFullyFaithful F ∧
          ∀ y : N _⦋0⦌,
            (∃ x : NMinus _⦋0⦌, Nonempty (SSet.HomotopyCategory.mk (F.app (.op ⦋0⦌) x) ≅
              SSet.HomotopyCategory.mk y)) ↔
            ∃ n : ℕ, ∀ k : ℤ, k < -(n : ℤ) → IsZero ((((e.1 0 y).1.1 0).obj).homology k)

end HASpec
