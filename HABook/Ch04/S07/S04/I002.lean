module

public import HASpec.Ch04.S07.S04.I002
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCartesianFibration IsCocartesianEdge
  IsCocartesianFibration MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u

namespace HABook

-- Recover the category instance bundled as a parameter of the reviewed forgetful functor.
private abbrev domainCategory {C D : Type (u + 1)} {c : Category.{u} C} {d : Category.{u} D}
    (_ : @Functor C c D d) : Category.{u} C := c

/-- Higher Algebra, Definition 4.7.4.2 and Remark 4.7.4.7. Each forgetful functor has a left
adjoint that adds the degenerate edges in the missing marking. A biCartesian fibration determines
its two bifibered markings by the Cartesian and coCartesian edges respectively. -/
theorem doublyMarkedSimplicialSets : HASpec.doublyMarkedSimplicialSets.{u} := by
  unfold HASpec.doublyMarkedSimplicialSets
  intro DoublyMarked π π' isBifibered S
  let category : Category.{u} (DoublyMarked S) := domainCategory (π S)
  let marking (A : MarkedSSet.{u}) :
      {E : Set ((Δ[1] : SSet.{u}) ⟶ A.obj) // ∀ x : A.obj _⦋0⦌, SSet.const x ∈ E} :=
    ⟨A.marked, A.const_mem⟩
  let πLeft : MarkedSSetOver S ⥤ DoublyMarked S :=
    { obj := fun A ↦ ⟨A.left.obj, A.hom.hom, marking A.left,
        marking (MarkedSSet.flat.obj A.left.obj)⟩
      map := fun f ↦ ⟨f.left.hom, congrArg MarkedSSet.Hom.hom (Over.w f),
        fun _ h ↦ f.left.map_mem h, fun _ h ↦ (MarkedSSet.flat.map f.left.hom).map_mem h⟩
      map_id := fun _ ↦ Subtype.ext rfl
      map_comp := fun _ _ ↦ Subtype.ext rfl }
  let π'Left : MarkedSSetOver S ⥤ DoublyMarked S :=
    { obj := fun A ↦ ⟨A.left.obj, A.hom.hom, marking (MarkedSSet.flat.obj A.left.obj),
        marking A.left⟩
      map := fun f ↦ ⟨f.left.hom, congrArg MarkedSSet.Hom.hom (Over.w f),
        fun _ h ↦ (MarkedSSet.flat.map f.left.hom).map_mem h, fun _ h ↦ f.left.map_mem h⟩
      map_id := fun _ ↦ Subtype.ext rfl
      map_comp := fun _ _ ↦ Subtype.ext rfl }
  refine ⟨⟨πLeft, ⟨Adjunction.mkOfHomEquiv ?_⟩⟩, ⟨π'Left, ⟨Adjunction.mkOfHomEquiv ?_⟩⟩, ?_⟩
  · refine
      { homEquiv := fun A B ↦
          { toFun := fun f ↦
              Over.homMk ⟨f.1, fun h ↦ f.2.2.1 _ h⟩ (MarkedSSet.hom_ext f.2.1)
            invFun := fun f ↦ ⟨f.left.hom, congrArg MarkedSSet.Hom.hom (Over.w f),
              fun _ h ↦ f.left.map_mem h, ?_⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext rfl) }
        homEquiv_naturality_left_symm := fun _ _ ↦ Subtype.ext rfl
        homEquiv_naturality_right := fun _ _ ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext rfl) }
    rintro _ ⟨x, rfl⟩
    rw [SSet.const_comp]
    exact B.2.2.2.2 _
  · refine
      { homEquiv := fun A B ↦
          { toFun := fun f ↦
              Over.homMk ⟨f.1, fun h ↦ f.2.2.2 _ h⟩ (MarkedSSet.hom_ext f.2.1)
            invFun := fun f ↦ ⟨f.left.hom, congrArg MarkedSSet.Hom.hom (Over.w f),
              ?_, fun _ h ↦ f.left.map_mem h⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext rfl) }
        homEquiv_naturality_left_symm := fun _ _ ↦ Subtype.ext rfl
        homEquiv_naturality_right := fun _ _ ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext rfl) }
    rintro _ ⟨x, rfl⟩
    rw [SSet.const_comp]
    exact B.2.2.1.2 _
  · intro X p
    constructor
    · constructor
      · rintro ⟨hp, hp'⟩
        refine ⟨⟨{e | IsCartesianEdge p e}, hp.isCartesianEdge_const⟩,
          ⟨{e | IsCocartesianEdge p e}, ?_⟩, hp, hp', rfl, rfl⟩
        intro x
        exact IsCartesianFibration.isCartesianEdge_const hp' (opObjEquiv.symm x)
      · rintro ⟨E, E', hp, hp', _, _⟩
        exact ⟨hp, hp'⟩
    · rintro E₁ E₁' E₂ E₂' ⟨_, _, h₁, h₁'⟩ ⟨_, _, h₂, h₂'⟩
      exact ⟨Subtype.ext (h₁.trans h₂.symm), Subtype.ext (h₁'.trans h₂'.symm)⟩

end HABook
