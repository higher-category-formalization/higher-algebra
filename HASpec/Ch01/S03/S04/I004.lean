module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory MonoidalClosed
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Theorem 1.3.4.4. Let `A` be an abelian category with enough projective objects,
let `ChMinusA` be the ordinary category of right-bounded chain complexes in `A`, and let `W` be the
collection of quasi-isomorphisms in `ChMinusA`. Then there is a canonical equivalence of
∞-categories `ChMinusA[W⁻¹] ≃ D⁻(A)`.

Chain complexes are indexed by all integers and their differentials lower the degree by one. The
derived ∞-category `D = D⁻(A)` is given by `NerveData ChMinusProj D`, the differential graded nerve
of right-bounded chain complexes of projective objects in `A` as in Definition 1.3.2.7.

`Inverts` is the universal property of Definition 1.3.4.1. Let `i₀` be the strict inclusion of
Remark 1.3.1.9 from the nerve of right-bounded complexes of projectives into `D`, and let `inc` be
the nerve of the inclusion of right-bounded complexes of projectives into `ChMinusA`. The statement
asserts:
* `i₀` exists, and there is a functor `L : N(ChMinusA) ⟶ D` exhibiting `D` as obtained from
  `N(ChMinusA)` by inverting `W`, such that `inc ≫ L` is homotopic to `i₀`.
* For every ∞-category `Q` and functor `q : N(ChMinusA) ⟶ Q` exhibiting `Q` as obtained from
  `N(ChMinusA)` by inverting `W`, there is an equivalence of ∞-categories `Φ : Q ⟶ D` with
  `q ≫ Φ` homotopic to `L`. -/
def derivedInvertsQuasiIsomorphisms : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [EnoughProjectives A],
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
    let strict {B : Type u} [Category.{v} B] [Preadditive B]
        {Q : ObjectProperty (ChainComplex B ℤ)} {n : ℕ}
        (F : ComposableArrows Q.FullSubcategory n) : Fam Q n :=
      ⟨F.obj, fun I {a b} {m} h k =>
        if hI : #I = 2 then
          (F.map (homOfLE h.2.2.1.le)).hom.f k ≫ ((F.obj b).obj.XIsoOfEq (by grind)).hom
        else 0⟩
    let Inverts {C D : SSet.{max u v}} (W : Set ((Δ[1] : SSet.{max u v}) ⟶ C))
        (f : C ⟶ D) : Prop :=
      ∀ (E : SSet.{max u v}) [E.Quasicategory],
        SimplicialMap.IsFullyFaithful ((pre f).app E) ∧
        ∀ F : C ⟶ E,
          (SSet.mapHomotopyCategory ((pre f).app E)).essImage
            (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C E F)) ↔
          ∀ w ∈ W, IsEquivalenceEdge (w ≫ F)
    let ChMinusProj : ObjectProperty (ChainComplex (isProjective A).FullSubcategory ℤ) := fun M =>
      ∀ᶠ n : ℤ in Filter.atBot, IsZero (M.X n)
    let ChMinusA : ObjectProperty (ChainComplex A ℤ) := fun M =>
      ∀ᶠ n : ℤ in Filter.atBot, IsZero (M.X n)
    let incl := (isProjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)
    let inclCh : ChMinusProj.FullSubcategory ⥤ ChMinusA.FullSubcategory :=
      { obj := fun M => ⟨incl.obj M.obj, M.property.mono fun k hk =>
          (IsZero.iff_id_eq_zero _).2
            (congrArg (fun f => f.hom) ((IsZero.iff_id_eq_zero _).1 hk))⟩
        map := fun f => ObjectProperty.homMk (incl.map f.hom) }
    let inc : nerve ChMinusProj.FullSubcategory ⟶ nerve ChMinusA.FullSubcategory := nerveMap inclCh
    let W : Set ((Δ[1] : SSet.{max u v}) ⟶ nerve ChMinusA.FullSubcategory) :=
      {e | QuasiIso ((SSet.yonedaEquiv e).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).hom}
    ∀ (D : SSet.{max u v}) (eD : NerveData ChMinusProj D),
      let IsStrictInclusion (i₀ : nerve ChMinusProj.FullSubcategory ⟶ D) : Prop :=
        ∀ (n : ℕ) (F : ComposableArrows ChMinusProj.FullSubcategory n),
          (eD.1 n (i₀.app (.op ⦋n⦌) F)).1 = strict F
      ∃ (i₀ : nerve ChMinusProj.FullSubcategory ⟶ D) (L : nerve ChMinusA.FullSubcategory ⟶ D),
        IsStrictInclusion i₀ ∧ Inverts W L ∧ AreHomotopic (inc ≫ L) i₀ ∧
        ∀ (Q : SSet.{max u v}) [Q.Quasicategory] (q : nerve ChMinusA.FullSubcategory ⟶ Q),
          Inverts W q →
            ∃ Φ : Q ⟶ D, SSet.categoricalEquivalences Φ ∧ AreHomotopic (q ≫ Φ) L

end HASpec
