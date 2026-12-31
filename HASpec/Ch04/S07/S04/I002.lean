module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.MarkedSimplicialSets

@[expose] public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCartesianFibration IsCocartesianEdge
  IsCocartesianFibration MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.7.4.2 (p. 694). For a simplicial set `S`, the category
`(Set_Δ^{++})_{/S}` has:
(a) Objects: triples `(X, E, E')` where `X` is a simplicial set equipped with a map `p : X ⟶ S`
    and `E, E' ⊆ Hom_{Set_Δ}(Δ^1, X)` are sets of edges containing all degenerate edges of `X`.
(b) Morphisms `(X, E, E') ⟶ (Y, F, F')`: maps `f : X ⟶ Y` over `S` carrying `E` into `F` and
    `E'` into `F'`.

An object `(X, E, E')` is `S`-bifibered if `p : X ⟶ S` is a biCartesian fibration, `E` is the
collection of `p`-Cartesian edges, and `E'` is the collection of `p`-coCartesian edges.

This statement constructs `(Set_Δ^{++})_{/S}` together with the two forgetful functors
`π, π' : (Set_Δ^{++})_{/S} ⥤ (Set_Δ^+)_{/S}` of Remark 4.7.4.7, asserts that `π` and `π'` admit
left adjoints `π*, π'*` (marking degenerate edges in the remaining slot), and asserts that a map
`p : X ⟶ S` is a biCartesian fibration if and only if `(X, p)` admits a (necessarily unique)
`S`-bifibered doubly marked structure. -/
def doublyMarkedSimplicialSets : Prop :=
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
  let π (S : SSet.{u}) : DoublyMarked S ⥤ MarkedSSetOver S :=
    { obj := fun A ↦ MarkedSSetOver.mk ⟨A.1, A.2.2.1.1, A.2.2.1.2⟩ A.2.1
      map := fun f ↦ Over.homMk ⟨f.1, fun h ↦ f.2.2.1 _ h⟩ (MarkedSSet.hom_ext f.2.1)
      map_id := fun _ ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext rfl)
      map_comp := fun _ _ ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext rfl) }
  let π' (S : SSet.{u}) : DoublyMarked S ⥤ MarkedSSetOver S :=
    { obj := fun A ↦ MarkedSSetOver.mk ⟨A.1, A.2.2.2.1, A.2.2.2.2⟩ A.2.1
      map := fun f ↦ Over.homMk ⟨f.1, fun h ↦ f.2.2.2 _ h⟩ (MarkedSSet.hom_ext f.2.1)
      map_id := fun _ ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext rfl)
      map_comp := fun _ _ ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext rfl) }
  let isBifibered {S : SSet.{u}} (A : DoublyMarked S) : Prop :=
    IsCartesianFibration A.2.1 ∧ IsCocartesianFibration A.2.1 ∧
      A.2.2.1.1 = {e | IsCartesianEdge A.2.1 e} ∧
      A.2.2.2.1 = {e | IsCocartesianEdge A.2.1 e}
  ∀ S : SSet.{u},
    (π S).IsRightAdjoint ∧ (π' S).IsRightAdjoint ∧
    ∀ (X : SSet.{u}) (p : X ⟶ S),
      ((IsCartesianFibration p ∧ IsCocartesianFibration p) ↔
        ∃ E E', isBifibered (S := S) ⟨X, p, E, E'⟩) ∧
      ∀ E₁ E₁' E₂ E₂',
        isBifibered (S := S) ⟨X, p, E₁, E₁'⟩ →
        isBifibered (S := S) ⟨X, p, E₂, E₂'⟩ →
        E₁ = E₂ ∧ E₁' = E₂'

end HASpec
