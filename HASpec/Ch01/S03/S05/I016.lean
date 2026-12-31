module

public import HigherToposTheory.Chapter1.FullSubcategory
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory
open scoped Simplicial ZeroObject

universe w v u

namespace HASpec

/-- Higher Algebra, Definition 1.3.5.16 (p. 128). Let `A` be a Grothendieck abelian category. For
each integer `n`:
* `Ndg(Ch(A))≥n` is the full subcategory of `Ndg(Ch(A))` spanned by chain complexes `M` with
  `H_k(M) ≃ 0` for `k < n`;
* `Ndg(Ch(A))≤n` is the full subcategory of `Ndg(Ch(A))` spanned by chain complexes `M` with
  `H_k(M) ≃ 0` for `k > n`;
* `D(A)≥n = Ndg(Ch(A))≥n ∩ D(A)` and `D(A)≤n = Ndg(Ch(A))≤n ∩ D(A)`.

Chain complexes are indexed by all integers with homological differentials `d_k : M.X k ⟶ M.X (k-1)`.
Fibrancy refers to the injective model structure of Proposition 1.3.5.3: a trivial cofibration is a
degreewise monomorphism that is a quasi-isomorphism, and `Fibrant Q` means `0 : Q ⟶ 0` has the
right lifting property against all trivial cofibrations.

`NerveData` is the explicit differential graded nerve description of Construction 1.3.1.6 /
Definition 1.3.2.7: `(NAll, eAll)` is `Ndg(Ch(A))` (`NerveData ChAll NAll`) and `(N, e)` is `D(A)`
(`NerveData Fibrant N`). For each `n : ℤ`, the four full subcategories are formed via
`fullSubcategory`. The statement records that the defining object properties are closed under
isomorphisms in the homotopy category, that all four full subcategories are quasicategories whose
vertices are characterized by the homology vanishing conditions, and that under the canonical
inclusion `j : N ⟶ NAll`, `D(A)≥n` and `D(A)≤n` are the preimages (and their images are the
intersections with the image of `j`) of `Ndg(Ch(A))≥n` and `Ndg(Ch(A))≤n`. -/
def grothendieckDerivedTruncationSubcategories : Prop :=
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
    ∀ (NAll : SSet.{max u v}) (eAll : NerveData ChAll NAll)
      (N : SSet.{max u v}) (e : NerveData Fibrant N),
      let cxAll (x : NAll _⦋0⦌) : ChainComplex A ℤ := ((eAll.1 0 x).1.1 0).obj
      let cx (x : N _⦋0⦌) : ChainComplex A ℤ := ((e.1 0 x).1.1 0).obj
      let gePropAll (n : ℤ) : ObjectProperty NAll.HomotopyCategory := fun X =>
        ∃ x : NAll _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ k < n, IsZero ((cxAll x).homology k)
      let lePropAll (n : ℤ) : ObjectProperty NAll.HomotopyCategory := fun X =>
        ∃ x : NAll _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ k > n, IsZero ((cxAll x).homology k)
      let geProp (n : ℤ) : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ k < n, IsZero ((cx x).homology k)
      let leProp (n : ℤ) : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ k > n, IsZero ((cx x).homology k)
      let chGe (n : ℤ) : NAll.Subcomplex := fullSubcategory NAll (gePropAll n)
      let chLe (n : ℤ) : NAll.Subcomplex := fullSubcategory NAll (lePropAll n)
      let dGe (n : ℤ) : N.Subcomplex := fullSubcategory N (geProp n)
      let dLe (n : ℤ) : N.Subcomplex := fullSubcategory N (leProp n)
      let IsIncl (j : N ⟶ NAll) : Prop :=
        ∀ (m : ℕ) (s : N _⦋m⦌), (eAll.1 m (j.app (.op ⦋m⦌) s)).1 =
          ⟨fun i => ⟨((e.1 m s).1.1 i).obj, trivial⟩, fun I _ _ _ h k => (e.1 m s).1.2 I h k⟩
      ∀ n : ℤ,
        (gePropAll n).IsClosedUnderIsomorphisms ∧ (lePropAll n).IsClosedUnderIsomorphisms ∧
        (geProp n).IsClosedUnderIsomorphisms ∧ (leProp n).IsClosedUnderIsomorphisms ∧
        (chGe n : SSet.{max u v}).Quasicategory ∧ (chLe n : SSet.{max u v}).Quasicategory ∧
        (dGe n : SSet.{max u v}).Quasicategory ∧ (dLe n : SSet.{max u v}).Quasicategory ∧
        (∀ x : NAll _⦋0⦌,
          (x ∈ (chGe n).obj (.op ⦋0⦌) ↔ ∀ k < n, IsZero ((cxAll x).homology k)) ∧
          (x ∈ (chLe n).obj (.op ⦋0⦌) ↔ ∀ k > n, IsZero ((cxAll x).homology k))) ∧
        (∀ x : N _⦋0⦌,
          (x ∈ (dGe n).obj (.op ⦋0⦌) ↔ ∀ k < n, IsZero ((cx x).homology k)) ∧
          (x ∈ (dLe n).obj (.op ⦋0⦌) ↔ ∀ k > n, IsZero ((cx x).homology k))) ∧
        ∀ j : N ⟶ NAll, IsIncl j →
          (chGe n).preimage j = dGe n ∧ (chLe n).preimage j = dLe n ∧
          SSet.Subcomplex.range ((dGe n).ι ≫ j) = chGe n ⊓ SSet.Subcomplex.range j ∧
          SSet.Subcomplex.range ((dLe n).ι ≫ j) = chLe n ⊓ SSet.Subcomplex.range j

end HASpec
