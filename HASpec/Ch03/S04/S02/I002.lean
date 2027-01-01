module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter4.RelativeLeftKanExtensionAt

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory trivialKanFibrations)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLeftKanExtensionAt)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 3.4.2.2 (p. 417). Let `p : X ⟶ S` be an inner fibration of simplicial
sets, let `X₀ = fullSubcategory X P` be a full simplicial subset of `X` such that `p₀ = p|_{X₀}`
is a coCartesian fibration, and let `q : Y ⟶ Z` be a categorical fibration.
The printed statement needs the additional hypothesis that inclusion carries every
`p₀`-coCartesian edge to a `p`-coCartesian edge, which supplies the factorization used in the
fiberwise comma comparison. Assume also that `Z` is a quasicategory, as in the relative
left Kan extension results used in the proof.

Let `A ⟶ S` and `B ⟶ S` be simplicial sets over `S` satisfying the universal properties
* `Hom_{(Set_Δ)/S}(K, A) ≅ Hom(X ×_S K, Y)`,
* `Hom_{(Set_Δ)/S}(K, B) ≅ Hom(X₀ ×_S K, Y) ×_{Hom(X₀ ×_S K, Z)} Hom(X ×_S K, Z)`,
and let `φ : A ⟶ B` be the induced restriction map over `S`.

Let `A₀ ⊆ A` be the full simplicial subset spanned by vertices `a` whose fiber map `f : X_s ⟶ Y`
is a `q`-left Kan extension of its restriction to `X₀_s` (HTT Definition 4.3.2.2), and let
`B₀ ⊆ B` be the full simplicial subset spanned by vertices of the form `φ(a)` for `a ∈ A₀`.
Then `φ` restricts to a trivial Kan fibration `φ₀ : A₀ ⟶ B₀`. -/
def relativeLeftKanPushforwardTrivialFibration : Prop :=
  ∀ (X S Y Z : SSet.{u}) [Z.Quasicategory] (p : X ⟶ S) (P : ObjectProperty X.HomotopyCategory)
    (q : Y ⟶ Z),
    let X₀ : X.Subcomplex := fullSubcategory X P
    let p₀ : (X₀ : SSet.{u}) ⟶ S := X₀.ι ≫ p
    InnerFibration p → IsCocartesianFibration p₀ → IsCategoricalFibration q →
      (∀ e, IsCocartesianEdge p₀ e → IsCocartesianEdge p (e ≫ X₀.ι)) →
      let isA (A : SSet.{u}) (πA : A ⟶ S) (evA : pullback πA p ⟶ Y) : Prop :=
        ∀ (K : SSet.{u}) (f : K ⟶ S),
          Function.Bijective
            (fun g : { g : K ⟶ A // g ≫ πA = f } ↦
              pullback.map f p πA p g.1 (𝟙 X) (𝟙 S) (by simpa using g.2.symm) (by simp) ≫ evA)
      let isB (B : SSet.{u}) (πB : B ⟶ S) (evB₀ : pullback πB p₀ ⟶ Y) (evBZ : pullback πB p ⟶ Z)
          (hB : evB₀ ≫ q = pullback.map πB p₀ πB p (𝟙 B) X₀.ι (𝟙 S)
            (by simp) (by simp [p₀]) ≫ evBZ) : Prop :=
        ∀ (K : SSet.{u}) (f : K ⟶ S),
          Function.Bijective
            (fun g : { g : K ⟶ B // g ≫ πB = f } ↦
              (⟨(pullback.map f p₀ πB p₀ g.1 (𝟙 _) (𝟙 S) (by simpa using g.2.symm) (by simp) ≫ evB₀,
                 pullback.map f p πB p g.1 (𝟙 X) (𝟙 S) (by simpa using g.2.symm) (by simp) ≫ evBZ),
                by
                  rw [Category.assoc, hB, ← Category.assoc, ← Category.assoc]
                  congr 1
                  apply pullback.hom_ext <;> simp⟩ :
                { pair : (pullback f p₀ ⟶ Y) × (pullback f p ⟶ Z) //
                    pair.1 ≫ q =
                      pullback.map f p₀ f p (𝟙 K) X₀.ι (𝟙 S) (by simp) (by simp [p₀]) ≫ pair.2 }))
      ∀ (A : SSet.{u}) (πA : A ⟶ S) (evA : pullback πA p ⟶ Y), isA A πA evA →
        ∀ (B : SSet.{u}) (πB : B ⟶ S) (evB₀ : pullback πB p₀ ⟶ Y) (evBZ : pullback πB p ⟶ Z)
          (hB : evB₀ ≫ q = pullback.map πB p₀ πB p (𝟙 B) X₀.ι (𝟙 S)
            (by simp) (by simp [p₀]) ≫ evBZ),
          isB B πB evB₀ evBZ hB →
          ∀ (φ : A ⟶ B) (hφπ : φ ≫ πB = πA),
            pullback.map πA p₀ πB p₀ φ (𝟙 _) (𝟙 S) (by simpa using hφπ.symm) (by simp) ≫ evB₀ =
              pullback.map πA p₀ πA p (𝟙 A) X₀.ι (𝟙 S) (by simp) (by simp [p₀]) ≫ evA →
            pullback.map πA p πB p φ (𝟙 X) (𝟙 S) (by simpa using hφπ.symm) (by simp) ≫ evBZ =
              evA ≫ q →
            let isKanVertex (a : A _⦋0⦌) : Prop :=
              let va : (Δ[0] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm a
              let Xs : SSet.{u} := pullback (va ≫ πA) p
              let fa : Xs ⟶ Y :=
                pullback.map (va ≫ πA) p πA p va (𝟙 X) (𝟙 S) (by simp) (by simp) ≫ evA
              let Ps : ObjectProperty Xs.HomotopyCategory :=
                fun x ↦ P (SSet.HomotopyCategory.mk
                  ((pullback.snd (va ≫ πA) p).app (op ⦋0⦌) (HomotopyCategory.objEquiv x)))
              ∀ x : Xs _⦋0⦌, IsRelativeLeftKanExtensionAt Ps q fa x
            let A₀ : A.Subcomplex :=
              fullSubcategory A fun a ↦ isKanVertex (HomotopyCategory.objEquiv a)
            let B₀ : B.Subcomplex :=
              fullSubcategory B fun b ↦
                ∃ a : A _⦋0⦌, isKanVertex a ∧ φ.app (op ⦋0⦌) a = HomotopyCategory.objEquiv b
            ∃ φ₀ : (A₀ : SSet.{u}) ⟶ (B₀ : SSet.{u}),
              φ₀ ≫ B₀.ι = A₀.ι ≫ φ ∧ trivialKanFibrations φ₀

end HASpec
