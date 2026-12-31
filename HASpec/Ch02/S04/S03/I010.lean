module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 2.4.3.10 (p. 300). Let `C` be a quasicategory,
regarded as the underlying ∞-category of the coCartesian ∞-operad `C^⨿` of
Construction 2.4.3.1. Then the canonical map `C × N(Fin∗) → C^⨿` of
Example 2.4.3.5 (induced by projecting `(C × N(Fin∗)) ×_{N(Fin∗)} N(Γ*) → C`)
curries to a categorical equivalence `C → CAlg(C^⨿)`.

Here `CAlg(X) = Alg_{N(Fin∗)}(X)` is the full subcategory of sections of
`p : X ⟶ N(Fin∗)` preserving inert edges (Definition 2.1.3.1). -/
def cocartesianCommutativeAlgebras : Prop :=
  let Γ : Type u := Σ X : FinitePointed.{u}, ULift.{u} (Fin X.arity)
  letI : SmallCategory Γ :=
    { Hom := fun A B ↦ {f : A.1 ⟶ B.1 // f.toFun (some A.2) = some B.2}
      id := fun A ↦ ⟨𝟙 A.1, rfl⟩
      comp := fun f g ↦ ⟨f.1 ≫ g.1, by
        change g.1.toFun (f.1.toFun (some _)) = some _
        rw [f.2, g.2]⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let πΓ : Γ ⥤ FinitePointed.{u} := { obj := fun A ↦ A.1, map := fun f ↦ f.1 }
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let Fun {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      SSet.{u} :=
    overMappingSpace (Over.mk s) (Over.mk q)
  let map {P X : SSet.{u}} {s : P ⟶ FinitePointed.nerve.{u}} {q : X ⟶ FinitePointed.nerve.{u}}
      (F : (Fun s q) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk s) (Over.mk q) F).left
  let CAlg {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
      (Fun (𝟙 FinitePointed.nerve.{u}) p).Subcomplex :=
    fullSubcategory (Fun (𝟙 FinitePointed.nerve.{u}) p) fun F ↦
      isOperadMap (𝟙 FinitePointed.nerve.{u}) p (map (HomotopyCategory.objEquiv F))
  ∀ (C : SSet.{u}) [C.Quasicategory] (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u})
    (e : ∀ (K : Over FinitePointed.nerve.{u}),
      (K ⟶ Over.mk p) ≃ (pullback K.hom (nerveMap πΓ) ⟶ C)),
    (∀ {K L : Over FinitePointed.nerve.{u}} (α : K ⟶ L) (g : L ⟶ Over.mk p),
      e K (α ≫ g) =
        pullback.lift (pullback.fst _ _ ≫ α.left) (pullback.snd _ _)
          (by rw [Category.assoc, α.w, pullback.condition]) ≫ e L g) →
    let γ : Over.mk (CartesianMonoidalCategory.snd C FinitePointed.nerve.{u}) ⟶ Over.mk p :=
      (e (Over.mk (CartesianMonoidalCategory.snd C FinitePointed.nerve.{u}))).symm
        (pullback.fst _ _ ≫ CartesianMonoidalCategory.fst C FinitePointed.nerve.{u})
    ∃ Φ : C ⟶ (CAlg p : SSet.{u}),
      Φ ≫ (CAlg p).ι ≫ pullback.fst _ _ =
        curry ((β_ FinitePointed.nerve.{u} C).hom ≫ γ.left) ∧
      IsCategoricalEquivalence Φ

end HASpec
