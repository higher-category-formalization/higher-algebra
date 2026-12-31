module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.ProductPreservingPresheaves
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.3.14 (p. 106). Let `A` be a small abelian category with enough
projective objects, let `Aproj` be its full subcategory of projective objects, and let `A^` be the
category of finite-product-preserving functors `Aprojᵒᵖ ⥤ Type u`. Then there exists an equivalence
of ∞-categories `ψ : D⁻≥0(A^) ⟶ P_Σ(N(Aproj))` whose composition with the inclusion
`N(Aproj) ⟶ D⁻≥0(A^)` is equivalent to the Yoneda embedding `N(Aproj) ⟶ P_Σ(N(Aproj))`.

**Smallness and `A^`.** As fixed in the paragraph before Proposition 1.3.3.13 (p. 105), `A` is a
small abelian category (`SmallCategory A`, i.e., `Category.{u} A` for `A : Type u`), so that both
`A^` (which has objects in `Type (u + 1)` and `u`-small hom sets) and
`P_Σ(N(Aproj)) = productPreservingPresheaves (nerve Aproj)` (HTT Definition 5.5.8.8) live in
`SSet.{u + 1}`. By Proposition 1.3.3.13, `A^` is abelian with enough projective objects, and any
abelian structure on `A^` is unique up to canonical isomorphism.

**The connective derived ∞-category `D⁻≥0(A^)`.** The derived ∞-category of `A^` is Definition
1.3.2.7, with the same `Map`, `d`, `comp`, `IsSub`, `Fam`, `Eqn`, `op`, `NerveData`, and `ChMinus`
as in Theorem 1.3.3.8 and Proposition 1.3.3.12, applied to `A^`. Thus `N : SSet.{u + 1}` equipped
with `NerveData ChMinus N` is the differential graded nerve of right-bounded chain complexes of
projective objects of `A^` (unique up to isomorphism by Definition 1.3.2.7), `geZero` selects the
complexes with zero homology in negative degrees, and `connective = fullSubcategory N geZero` is
`D⁻≥0(A^)`.

**The inclusion `N(Aproj) ⟶ D⁻≥0(A^)`.** Every representable presheaf `yoneda.obj P` on `Aproj`
preserves all limits and hence finite products, defining the Yoneda functor `yA : Aproj ⥤ A^`.
The first clause asserts that `yA.obj P` is projective in `A^` for every `P : Aproj`, giving the
lift `yProj : Aproj ⥤ (isProjective A^).FullSubcategory`. Placing `yProj` in homological degree `0`
(with zero objects in all other degrees, degree-`0` maps for `I = {a < b}`, and zero for larger `I`)
specifies a unique simplicial map `ι : ulift(N(Aproj)) ⟶ D⁻≥0(A^)` (satisfying `DegreeZero ι`).
Here `ulift` lifts `nerve Aproj : SSet.{u}` to `SSet.{u + 1}`, matching the domain of
`productPreservingYoneda (nerve Aproj)`. (In the printed statement on p. 106, `≃` in
`N(Aproj) ≃ D⁻(A^)♡ ⊆ D⁻≥0(A^)` is a typographical slip for `⊆`, since `D⁻(A^)♡ ≃ N(A^)` contains
`N(Aproj)` via Yoneda.)

**The equivalence `ψ`.** For every `ι` with `DegreeZero ι`, there exists a categorical equivalence
`ψ : connective ⟶ productPreservingPresheaves (nerve Aproj)` (`SSet.categoricalEquivalences ψ`)
such that `ι ≫ ψ` is homotopic (`AreHomotopic`, i.e., equivalent in the functor ∞-category) to
`productPreservingYoneda (nerve Aproj)` (HTT Proposition 5.5.8.10 (2)). -/
def connectiveDerivedIndEquivalence : Prop :=
  ∀ (A : Type u) [SmallCategory A] [Abelian A] [EnoughProjectives A],
    let Aproj := (isProjective A).FullSubcategory
    let ProdPreserving : ObjectProperty (Aprojᵒᵖ ⥤ Type u) :=
      fun F => PreservesFiniteProducts F
    let Ahat := ProdPreserving.FullSubcategory
    let yA : Aproj ⥤ Ahat := ProdPreserving.lift yoneda fun _ => inferInstance
    ∃ hProj : ∀ P : Aproj, Projective (yA.obj P),
      let yProj : Aproj ⥤ (isProjective Ahat).FullSubcategory :=
        (isProjective Ahat).lift yA hProj
      ∀ [Abelian Ahat],
        have : (isProjective Ahat).ContainsZero :=
          ⟨_, isZero_zero Ahat, Projective.zero_projective⟩
        let Map {B : Type (u + 1)} [Category.{u} B] [Preadditive B] (M N : ChainComplex B ℤ)
            (p : ℤ) : Type u := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
        let d {B : Type (u + 1)} [Category.{u} B] [Preadditive B] {M N : ChainComplex B ℤ}
            {p q : ℤ} (h : p = q + 1) (f : Map M N p) : Map M N q :=
          fun k => f k ≫ N.d (k + p) (k + q) -
            p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
        let comp {B : Type (u + 1)} [Category.{u} B] [Preadditive B] {M N P : ChainComplex B ℤ}
            {p q r : ℤ} (h : p + q = r) (g : Map N P p) (f : Map M N q) : Map M P r :=
          fun k => f k ≫ g (k + q) ≫ (P.XIsoOfEq (by lia)).hom
        let IsSub {n : ℕ} (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
          a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2
        let Fam {B : Type (u + 1)} [Category.{u} B] [Preadditive B]
            (Q : ObjectProperty (ChainComplex B ℤ)) (n : ℕ) : Type (u + 1) :=
          Σ M : Fin (n + 1) → Q.FullSubcategory, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)}
            {m : ℤ}, IsSub I a b m → ∀ k : ℤ, (M a).obj.X k ⟶ (M b).obj.X (k + m)
        let Eqn {B : Type (u + 1)} [Category.{u} B] [Preadditive B]
            {Q : ObjectProperty (ChainComplex B ℤ)} {n : ℕ} (x : Fam Q n) : Prop :=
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
        let op {B : Type (u + 1)} [Category.{u} B] [Preadditive B]
            {Q : ObjectProperty (ChainComplex B ℤ)} {m n : ℕ}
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
        let NerveData {B : Type (u + 1)} [Category.{u} B] [Preadditive B]
            (Q : ObjectProperty (ChainComplex B ℤ)) (N : SSet.{u + 1}) : Type (u + 1) :=
          {e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam Q n // Eqn x} //
            ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
              (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1}
        let ChMinus : ObjectProperty (ChainComplex (isProjective Ahat).FullSubcategory ℤ) :=
          fun M => ∀ᶠ n : ℤ in Filter.atBot, Limits.IsZero (M.X n)
        let incl := (isProjective Ahat).ι.mapHomologicalComplex (ComplexShape.down ℤ)
        ∀ (N : SSet.{u + 1}) (e : NerveData ChMinus N),
          let cx (x : N _⦋0⦌) : ChainComplex Ahat ℤ := incl.obj ((e.1 0 x).1.1 0).obj
          let geZero : ObjectProperty N.HomotopyCategory := fun X =>
            ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧
              ∀ n < 0, Limits.IsZero ((cx x).homology n)
          let connective : N.Subcomplex := fullSubcategory N geZero
          let inZero {n : ℕ}
              (s : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Aproj)) _⦋n⦌) : Fam ChMinus n :=
            ⟨fun i => ⟨(HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
                (yProj.obj (s.down.obj i)),
                Filter.eventually_atBot.2 ⟨-1, fun _ h =>
                  HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)⟩⟩,
              fun I {a b m} h k => if hm : m = 0 then
                ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).map
                  (yProj.map (s.down.map (homOfLE h.2.2.1.le)))).f k ≫
                  (HomologicalComplex.XIsoOfEq _ (by lia)).hom
                else 0⟩
          let DegreeZero
              (ι : (SSet.uliftFunctor.{u + 1, u}).obj (nerve Aproj) ⟶
                (connective : SSet.{u + 1})) : Prop :=
            ∀ (n : ℕ) (s : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Aproj)) _⦋n⦌),
              (e.1 n (ι.app (.op ⦋n⦌) s).1).1 = inZero s
          (∃! ι, DegreeZero ι) ∧
          ∀ ι, DegreeZero ι →
            ∃ ψ : (connective : SSet.{u + 1}) ⟶
                (productPreservingPresheaves (nerve Aproj) : SSet.{u + 1}),
              SSet.categoricalEquivalences ψ ∧
              AreHomotopic (ι ≫ ψ) (productPreservingYoneda (nerve Aproj))

end HASpec
