module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory
open scoped Simplicial ZeroObject

universe w v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.5.15 (p. 127). For a Grothendieck abelian category `A`, let
`M'` present the differential graded nerve of all integer-graded chain complexes and let `M`
present that of the complexes fibrant in the injective model structure. Their simplices and operators are specified by the coherent families
of 1.3.5.13. Both nerves are in
`SSet.{max u v}`, and `w` is the smallness universe of the Grothendieck hypothesis.

The canonical map `g` from the ordinary nerve to `M'` sends a string of chain maps to the family
with the same vertices, the degree-zero cycles of the composites on two-element subsets, and
zero on larger subsets. The fully faithful inclusion `j : M ⟶ M'` forgets fibrancy on the vertices
and keeps the mapping data. These maps and a left adjoint `L` to `j` exist. For every such choice,
`g ≫ L` exhibits `M` as the localization of the ordinary nerve at the edges whose chain maps
are quasi-isomorphisms. -/
def grothendieckOrdinaryNerveLocalization : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A],
    let Fibrant : ObjectProperty (ChainComplex A ℤ) :=
      fun M => (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : M ⟶ 0)
    let ChAll : ObjectProperty (ChainComplex A ℤ) := fun _ => True
    let Map (M N : ChainComplex A ℤ) (p : ℤ) : Type v := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
    let d {M N : ChainComplex A ℤ} {p q : ℤ} (h : p = q + 1) (f : Map M N p) : Map M N q :=
      fun k => f k ≫ N.d (k + p) (k + q) -
        p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let comp {M N P : ChainComplex A ℤ} {p q r : ℤ} (h : p + q = r) (g : Map N P p)
        (f : Map M N q) : Map M P r :=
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
    let strict {n : ℕ} (F : ComposableArrows (ChainComplex A ℤ) n) : Fam ChAll n :=
      ⟨fun i => ⟨F.obj i, trivial⟩, fun I {a b} {m} h k =>
        if hI : #I = 2 then
          (F.map (homOfLE h.2.2.1.le)).f k ≫ ((F.obj b).XIsoOfEq (by grind)).hom
        else 0⟩
    ∀ (N : SSet.{max u v}) (e : NerveData Fibrant N)
      (N' : SSet.{max u v}) (e' : NerveData ChAll N'),
      let IsComparison (g : nerve (ChainComplex A ℤ) ⟶ N')
          (j : N ⟶ N') (L : N' ⟶ N) : Prop :=
        (∀ (n : ℕ) (s : ComposableArrows (ChainComplex A ℤ) n),
          (e'.1 n (g.app (.op ⦋n⦌) s)).1 = strict s) ∧
        (∀ (n : ℕ) (s : N _⦋n⦌), (e'.1 n (j.app (.op ⦋n⦌) s)).1 =
          ⟨fun i => ⟨((e.1 n s).1.1 i).obj, trivial⟩,
            fun I _ _ _ h k => (e.1 n s).1.2 I h k⟩) ∧
        SimplicialMap.IsFullyFaithful j ∧ IsQuasicategoryLeftAdjoint L j
      (∃ g j L, IsComparison g j L) ∧
        ∀ g j L, IsComparison g j L →
          IsLocalizationAt
            (fun _ _ a => QuasiIso (ComposableArrows.hom (C := ChainComplex A ℤ) (n := 1) a.edge))
            (g ≫ L)

end HASpec
