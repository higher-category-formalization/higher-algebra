module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra MonoidalCategory Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCartesianFibration IsCocartesianEdge
  IsCocartesianFibration IsCombinatorialModelCategory IsLeftProper)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Theorem 4.7.4.10 (p. 696). Let `S` be a simplicial set. There exists a
combinatorial left proper model structure on the category `(Set_Δ^{++})_{/S}` of doubly marked
simplicial sets over `S` (Definition 4.7.4.2), characterized as follows:
(C) A morphism `α : (X, E, E') ⟶ (Y, F, F')` in `(Set_Δ^{++})_{/S}` is a cofibration if and only
    if the underlying map of simplicial sets `X ⟶ Y` is a monomorphism.
(W) A morphism `α : (X, E, E') ⟶ (Y, F, F')` in `(Set_Δ^{++})_{/S}` is a weak equivalence if and
    only if it is a biCartesian equivalence (Definition 4.7.4.5): for every `S`-bifibered object
    `Z` of `(Set_Δ^{++})_{/S}`, precomposition with `α` induces a homotopy equivalence of Kan
    complexes `Map_{(Set_Δ^{++})_{/S}}(Y, Z) ⟶ Map_{(Set_Δ^{++})_{/S}}(X, Z)` (where the
    simplicial mapping space is defined via `K ⊗ (X, E, E') = (K × X, φ⁻¹(E), φ⁻¹(E'))` of
    Remark 4.7.4.3).
(F) A morphism `α` is a fibration if and only if it has the right lifting property with respect to
    every morphism `β` which is both a cofibration and a weak equivalence.

The model structure is uniquely determined by (C) and (W). -/
def biCartesianModelStructure : Prop :=
  let DoublyMarked (S : SSet.{u}) : Type (u + 1) :=
    Σ (X : SSet.{u}) (_ : X ⟶ S),
      {E : Set ((Δ[1] : SSet.{u}) ⟶ X) // ∀ x : X _⦋0⦌, (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ∈ E} ×
      {E' : Set ((Δ[1] : SSet.{u}) ⟶ X) // ∀ x : X _⦋0⦌, (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ∈ E'}
  letI (S : SSet.{u}) : Category.{u} (DoublyMarked S) :=
    { Hom := fun A B ↦
        {f : A.1 ⟶ B.1 //
          f ≫ B.2.1 = A.2.1 ∧
          (∀ e ∈ A.2.2.1.1, e ≫ f ∈ B.2.2.1.1) ∧
          (∀ e ∈ A.2.2.2.1, e ≫ f ∈ B.2.2.2.1)}
      id := fun A ↦ ⟨𝟙 A.1, Category.id_comp _,
        fun _ h ↦ by simpa using h, fun _ h ↦ by simpa using h⟩
      comp := fun f g ↦ ⟨f.1 ≫ g.1, by rw [Category.assoc, g.2.1, f.2.1],
        fun e h ↦ by rw [← Category.assoc]; exact g.2.2.1 _ (f.2.2.1 e h),
        fun e h ↦ by rw [← Category.assoc]; exact g.2.2.2 _ (f.2.2.2 e h)⟩
      id_comp := fun _ ↦ Subtype.ext (Category.id_comp _)
      comp_id := fun _ ↦ Subtype.ext (Category.comp_id _)
      assoc := fun _ _ _ ↦ Subtype.ext (Category.assoc _ _ _) }
  let isBifibered {S : SSet.{u}} (A : DoublyMarked S) : Prop :=
    IsCartesianFibration A.2.1 ∧ IsCocartesianFibration A.2.1 ∧
      A.2.2.1.1 = {e | IsCartesianEdge A.2.1 e} ∧
      A.2.2.2.1 = {e | IsCocartesianEdge A.2.1 e}
  let mapSpace {S : SSet.{u}} (A B : DoublyMarked S) : SSet.{u} :=
    { obj := fun n ↦
        {h : (Δ[n.unop.len] : SSet.{u}) ⊗ A.1 ⟶ B.1 //
          h ≫ B.2.1 = snd _ _ ≫ A.2.1 ∧
          (∀ e : (Δ[1] : SSet.{u}) ⟶ (Δ[n.unop.len] : SSet.{u}) ⊗ A.1,
            e ≫ snd _ _ ∈ A.2.2.1.1 → e ≫ h ∈ B.2.2.1.1) ∧
          (∀ e : (Δ[1] : SSet.{u}) ⟶ (Δ[n.unop.len] : SSet.{u}) ⊗ A.1,
            e ≫ snd _ _ ∈ A.2.2.2.1 → e ≫ h ∈ B.2.2.2.1)}
      map := fun {m n} θ ↦ TypeCat.ofHom fun h ↦
        ⟨(stdSimplex.map θ.unop ▷ A.1) ≫ h.1,
          by rw [Category.assoc, h.2.1, whiskerRight_snd_assoc],
          fun e he ↦ by
            rw [← Category.assoc]
            exact h.2.2.1 _ (by rwa [Category.assoc, whiskerRight_snd]),
          fun e he ↦ by
            rw [← Category.assoc]
            exact h.2.2.2 _ (by rwa [Category.assoc, whiskerRight_snd])⟩
      map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext (by
        change (stdSimplex.map (𝟙 _) ▷ A.1) ≫ h.1 = h.1
        simp)
      map_comp := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext (by
        change (stdSimplex.map (_ ≫ _) ▷ A.1) ≫ h.1 =
          (stdSimplex.map _ ▷ A.1) ≫ (stdSimplex.map _ ▷ A.1) ≫ h.1
        simp [Category.assoc]) }
  let preMap {S : SSet.{u}} {A B : DoublyMarked S} (α : A ⟶ B) (Z : DoublyMarked S) :
      mapSpace B Z ⟶ mapSpace A Z :=
    { app := fun n ↦ TypeCat.ofHom fun h ↦
        ⟨((Δ[n.unop.len] : SSet.{u}) ◁ α.1) ≫ h.1,
          by rw [Category.assoc, h.2.1, whiskerLeft_snd_assoc, α.2.1],
          fun e he ↦ by
            rw [← Category.assoc]
            exact h.2.2.1 _ (by rw [Category.assoc, whiskerLeft_snd, ← Category.assoc]; exact α.2.2.1 _ he),
          fun e he ↦ by
            rw [← Category.assoc]
            exact h.2.2.2 _ (by rw [Category.assoc, whiskerLeft_snd, ← Category.assoc]; exact α.2.2.2 _ he)⟩
      naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext (by
        change ((Δ[_] : SSet.{u}) ◁ α.1) ≫ (stdSimplex.map θ.unop ▷ B.1) ≫ h.1 =
          (stdSimplex.map θ.unop ▷ A.1) ≫ ((Δ[_] : SSet.{u}) ◁ α.1) ≫ h.1
        rw [← Category.assoc, ← Category.assoc, whisker_exchange]) }
  ∀ S : SSet.{u},
    let isC {A B : DoublyMarked S} (α : A ⟶ B) : Prop := Mono α.1
    let isW {A B : DoublyMarked S} (α : A ⟶ B) : Prop :=
      ∀ Z : DoublyMarked S, isBifibered Z → HasSimplicialHomotopyInverse (preMap α Z)
    ∃ M : ModelCategory (DoublyMarked S),
      (letI := M;
        IsCombinatorialModelCategory.{u} (DoublyMarked S) ∧
        IsLeftProper (DoublyMarked S) ∧
        (∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B), Cofibration α ↔ isC α) ∧
        (∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B), WeakEquivalence α ↔ isW α) ∧
        (∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B), Fibration α ↔
          ∀ ⦃X Y : DoublyMarked S⦄ (β : X ⟶ Y), isC β → isW β → HasLiftingProperty β α)) ∧
      ∀ M' : ModelCategory (DoublyMarked S),
        (letI := M';
          (∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B), Cofibration α ↔ isC α) ∧
          (∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B), WeakEquivalence α ↔ isW α)) →
        M' = M

end HASpec
