module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter4.CoproductColimits
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.InitialObjects

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (AreHomotopic IsLimitDiagram discreteNerveVertex fullSubcategory
  simplicialJoinStdIso simplicialLeftCone simplicialLeftConeFunctor simplicialLeftConePoint)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.1.2.5 (p. 461).

Let `C` be an ∞-category. A monoid object of `C` is a simplicial object `X : N(Δᵒᵖ) ⟶ C` such that
for each `n ≥ 0`, the face maps `{X([n]) ⟶ X({i - 1, i})}_{1 ≤ i ≤ n}` exhibit `X([n])` as a
product `∏_{i=1}^n X({i - 1, i})` in `C`. We let `Mon(C)` denote the full subcategory of
`Fun(N(Δᵒᵖ), C)` spanned by the monoid objects of `C`.

Because the definition prints no theorem, the statement records its basic structural properties:
* For every ∞-category `C`, `Mon(C)` is a quasicategory, and the monoid-object condition is
  invariant under homotopy (equivalence in `Fun(N(Δᵒᵖ), C)`).
* For every monoid object `X` of `C`, `X([0])` is a final object of `C`.
* Conversely, for every final object `t` of `C`, the constant simplicial object at `t` is a
  monoid object of `C`. -/
def monoidObject : Prop :=
  let Δop := (AsSmall.{u} SimplexCategory)ᵒᵖ
  let NΔop : SSet.{u} := nerve Δop
  let obj (n : ℕ) : Δop := op (AsSmall.up.obj ⦋n⦌)
  let edgeIncl (n : ℕ) (i : ULift.{u} (Fin n)) : obj n ⟶ obj 1 :=
    (AsSmall.up.map (SimplexCategory.Hom.mk ⟨fun j ↦ if j = 0 then i.down.castSucc else i.down.succ,
      by
        intro a b h
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact Fin.castSucc_le_succ i.down
        · exact (Nat.not_succ_le_zero 0 h).elim
        · exact le_rfl⟩)).op
  let isProductCone {A : Type u} {C : SSet.{u}} (x : C _⦋0⦌)
      (e : A → ((Δ[1] : SSet.{u}) ⟶ C)) : Prop :=
    ∃ q : simplicialLeftCone (nerve (Discrete A)) ⟶ C,
      simplicialLeftConePoint.app _ ≫ q = SSet.const x ∧
      (∀ a : A, simplicialLeftConeFunctor.map (discreteNerveVertex A a) ≫ q =
        (simplicialJoinStdIso 0 0).hom ≫ e a) ∧
      IsLimitDiagram q
  let isMonoidObject {C : SSet.{u}} (X : NΔop ⟶ C) : Prop :=
    ∀ n : ℕ, isProductCone (X.app (op ⦋0⦌) (ComposableArrows.mk₀ (obj n)))
      (fun i : ULift.{u} (Fin n) ↦ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (edgeIncl n i)) ≫ X)
  let Mon (C : SSet.{u}) : ((ihom NΔop).obj C).Subcomplex :=
    fullSubcategory ((ihom NΔop).obj C) fun X ↦
      isMonoidObject ((functionSpaceVertexEquiv NΔop C).symm (HomotopyCategory.objEquiv X))
  ∀ (C : SSet.{u}) [C.Quasicategory],
    (Mon C : SSet.{u}).Quasicategory ∧
    (∀ X Y : NΔop ⟶ C, AreHomotopic X Y → (isMonoidObject X ↔ isMonoidObject Y)) ∧
    (∀ X : NΔop ⟶ C, isMonoidObject X → IsFinal C (X.app (op ⦋0⦌) (ComposableArrows.mk₀ (obj 0)))) ∧
    (∀ t : C _⦋0⦌, IsFinal C t → isMonoidObject (SSet.const t : NΔop ⟶ C))

end HASpec
