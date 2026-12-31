module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory MonoidalClosed
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.4.6. Let `A` be an abelian category with enough projective
objects. Let `D = D⁻(A)` be the derived ∞-category (the differential graded nerve of right-bounded
chain complexes of projective objects in `A`, Definition 1.3.2.7) and let `M = N_dg(Ch⁻(A))` be the
differential graded nerve of all right-bounded chain complexes in `A`.

Let `j : D ⟶ M` be the natural inclusion keeping the complexes and the higher-degree maps `f_I`,
and let `W` be the collection of morphisms in `M` whose corresponding chain map is a
quasi-isomorphism. Let `Inverts` be the universal property of Definition 1.3.4.1. Then:
1. The inclusion `j : D ⟶ M` exists and admits a right adjoint `G : M ⟶ D`
   (`IsQuasicategoryLeftAdjoint j G`, HTT Definition 5.2.2.1).
2. For every right adjoint `G` of `j` and every morphism `α` in `M`, `G(α)` is an equivalence in `D`
   if and only if `α` is a quasi-isomorphism of chain complexes.
3. For every right adjoint `G` of `j`, `G` exhibits `D` as obtained from `M` by inverting `W`; in
   particular, for every ∞-category `Q` and functor `q : M ⟶ Q` exhibiting `Q` as obtained from `M`
   by inverting `W`, the composite `j ≫ q` is an equivalence of ∞-categories and there is an
   equivalence `Φ : Q ⟶ D` with `q ≫ Φ` homotopic to `G`. -/
def derivedRightAdjoint : Prop :=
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
    ∀ (D : SSet.{max u v}) (eD : NerveData ChMinusProj D)
      (M : SSet.{max u v}) (eM : NerveData ChMinusA M),
      let IsInclusion (j : D ⟶ M) : Prop :=
        ∀ (n : ℕ) (s : D _⦋n⦌), (eM.1 n (j.app (.op ⦋n⦌) s)).1 =
          ⟨fun i => ⟨incl.obj ((eD.1 n s).1.1 i).obj,
              ((eD.1 n s).1.1 i).property.mono fun k hk =>
                (IsZero.iff_id_eq_zero _).2
                  (congrArg (fun f => f.hom) ((IsZero.iff_id_eq_zero _).1 hk))⟩,
            fun I _ _ _ h k => ((eD.1 n s).1.2 I h k).hom⟩
      let IsQuasiIsoEdge (α : (Δ[1] : SSet.{max u v}) ⟶ M) : Prop :=
        let t : M _⦋1⦌ := SSet.yonedaEquiv α
        let M₀ : ChainComplex A ℤ := ((eM.1 1 t).1.1 0).obj
        let M₁ : ChainComplex A ℤ := ((eM.1 1 t).1.1 1).obj
        ∃ f : M₀ ⟶ M₁,
          (∀ k : ℤ, f.f k ≫ (M₁.XIsoOfEq (add_zero k).symm).hom =
            (eM.1 1 t).1.2 univ (by simp [IsSub, Fin.forall_fin_two] : IsSub univ 0 1 0) k) ∧
          QuasiIso f
      let W : Set ((Δ[1] : SSet.{max u v}) ⟶ M) := {α | IsQuasiIsoEdge α}
      (∃ j : D ⟶ M, IsInclusion j) ∧
      ∀ j : D ⟶ M, IsInclusion j →
        (∃ G : M ⟶ D, IsQuasicategoryLeftAdjoint j G) ∧
        ∀ G : M ⟶ D, IsQuasicategoryLeftAdjoint j G →
          (∀ α : (Δ[1] : SSet.{max u v}) ⟶ M, IsEquivalenceEdge (α ≫ G) ↔ IsQuasiIsoEdge α) ∧
          Inverts W G ∧
          ∀ (Q : SSet.{max u v}) [Q.Quasicategory] (q : M ⟶ Q), Inverts W q →
            SSet.categoricalEquivalences (j ≫ q) ∧
            ∃ Φ : Q ⟶ D, SSet.categoricalEquivalences Φ ∧ AreHomotopic (q ≫ Φ) G

end HASpec
