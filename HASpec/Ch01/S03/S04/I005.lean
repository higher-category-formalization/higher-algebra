module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory MonoidalClosed
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.4.5. Let `A` be an additive category (`Preadditive` with finite
biproducts), let `Q` define a full subcategory `Ch'(A)` of chain complexes in `A`, and let `W` be
the collection of chain homotopy equivalences in the underlying ordinary category `Q.FullSubcategory`.

For each chain complex `M`, `cyl M` is the tensor product `N_*(Δ¹) ⊗ M_*`, the mapping cylinder of
`𝟙 M`: in degree `n` it is `(M.X n ⊞ M.X n) ⊞ M.X (n - 1)`, with differential `d_M` on the first
two summands and `(m ↦ (0, m) - (m, 0)) - d_M` on the third summand. Assume that for every `M` in
`Q`, some complex isomorphic to `cyl M` also lies in `Q`.

Let `N` with `NerveData Q N` be the differential graded nerve of `Q` (Remark 1.3.2.2) and let
`Inverts` be the universal property of Definition 1.3.4.1. Then:
* The strict inclusion `θ : N(Q.FullSubcategory) ⟶ N` of Remark 1.3.1.9 exists.
* Every such `θ` exhibits `N` as obtained from `N(Q.FullSubcategory)` by inverting `W`, and for
  every ∞-category `D` and functor `q : N(Q.FullSubcategory) ⟶ D` exhibiting `D` as obtained from
  `N(Q.FullSubcategory)` by inverting `W`, there is an equivalence of ∞-categories `θ' : D ⟶ N`
  with `q ≫ θ'` homotopic to `θ`. -/
def dgNerveInvertsHomotopyEquivalences : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]
    (Q : ObjectProperty (ChainComplex A ℤ)),
    have : HasBinaryBiproducts A := hasBinaryBiproducts_of_finite_biproducts A
    let Map (M N : ChainComplex A ℤ) (p : ℤ) : Type v := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
    let d {M N : ChainComplex A ℤ} {p q : ℤ} (h : p = q + 1) (f : Map M N p) : Map M N q :=
      fun k => f k ≫ N.d (k + p) (k + q) -
        p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let comp {M N P : ChainComplex A ℤ} {p q r : ℤ} (h : p + q = r) (g : Map N P p)
        (f : Map M N q) : Map M P r :=
      fun k => f k ≫ g (k + q) ≫ (P.XIsoOfEq (by lia)).hom
    let IsSub {n : ℕ} (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
      a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2
    let Fam (n : ℕ) : Type (max u v) :=
      Σ M : Fin (n + 1) → Q.FullSubcategory, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)}
        {m : ℤ}, IsSub I a b m → ∀ k : ℤ, (M a).obj.X k ⟶ (M b).obj.X (k + m)
    let Eqn {n : ℕ} (x : Fam n) : Prop :=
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
    let op {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam n) : Fam m :=
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        open Classical in
        if hα : Set.InjOn α J then
          x.2 (J.image α) (by
            grind [card_image_of_injOn, Set.InjOn, α.monotone h.2.2.1.le, OrderHom.monotone,
              Monotone] : IsSub _ (α a) (α b) q)
        else if hJ : #J = 2 ∧ α a = α b then fun k =>
          eqToHom (by simp only [hJ.2, show q = 0 by grind, add_zero])
        else 0⟩
    let NerveData (N : SSet.{max u v}) : Type (max u v) :=
      {e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam n // Eqn x} //
        ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
          (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1}
    let strict {n : ℕ} (F : ComposableArrows Q.FullSubcategory n) : Fam n :=
      ⟨F.obj, fun I {a b} {m} h k =>
        if hI : #I = 2 then
          (F.map (homOfLE h.2.2.1.le)).hom.f k ≫ ((F.obj b).obj.XIsoOfEq (by grind)).hom
        else 0⟩
    let cyl (M : ChainComplex A ℤ) : ChainComplex A ℤ :=
      { X := fun n => (M.X n ⊞ M.X n) ⊞ M.X (n - 1)
        d := fun i j =>
          if h : (ComplexShape.down ℤ).Rel i j then
            biprod.desc
              (biprod.desc (M.d i j ≫ biprod.inl ≫ biprod.inl)
                (M.d i j ≫ biprod.inr ≫ biprod.inl))
              ((M.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h; lia : i - 1 = j)).hom ≫
                  (biprod.inr - biprod.inl) ≫ biprod.inl -
                M.d (i - 1) (j - 1) ≫ biprod.inr)
          else 0
        shape := fun i j h => by simp only [h, ↓reduceDIte]
        d_comp_d' := fun i j k hij hjk => by
          simp only [hij, hjk, ↓reduceDIte]
          apply biprod.hom_ext'
          · apply biprod.hom_ext'
            · simp [Category.assoc]
            · simp [Category.assoc]
          · simp [Category.assoc, Preadditive.sub_comp, Preadditive.comp_sub] }
    let Inverts {C D : SSet.{max u v}} (W : Set ((Δ[1] : SSet.{max u v}) ⟶ C))
        (f : C ⟶ D) : Prop :=
      ∀ (E : SSet.{max u v}) [E.Quasicategory],
        SimplicialMap.IsFullyFaithful ((pre f).app E) ∧
        ∀ F : C ⟶ E,
          (SSet.mapHomotopyCategory ((pre f).app E)).essImage
            (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C E F)) ↔
          ∀ w ∈ W, IsEquivalenceEdge (w ≫ F)
    let W : Set ((Δ[1] : SSet.{max u v}) ⟶ nerve Q.FullSubcategory) :=
      {e | ∃ h : HomotopyEquiv _ _,
        h.hom = ((SSet.yonedaEquiv e).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).hom}
    (∀ M : ChainComplex A ℤ, Q M → ∃ C : ChainComplex A ℤ, Q C ∧ Nonempty (C ≅ cyl M)) →
    ∀ (N : SSet.{max u v}) (e : NerveData N),
      let IsStrictInclusion (θ : nerve Q.FullSubcategory ⟶ N) : Prop :=
        ∀ (n : ℕ) (F : ComposableArrows Q.FullSubcategory n),
          (e.1 n (θ.app (.op ⦋n⦌) F)).1 = strict F
      (∃ θ : nerve Q.FullSubcategory ⟶ N, IsStrictInclusion θ) ∧
      ∀ θ : nerve Q.FullSubcategory ⟶ N, IsStrictInclusion θ →
        Inverts W θ ∧
        ∀ (D : SSet.{max u v}) [D.Quasicategory] (q : nerve Q.FullSubcategory ⟶ D),
          Inverts W q →
            ∃ θ' : D ⟶ N, SSet.categoricalEquivalences θ' ∧ AreHomotopic (q ≫ θ') θ

end HASpec
