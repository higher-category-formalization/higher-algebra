module

public import HASpec.AppB.S00.I019
import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
import HigherAlgebra.MarkedSimplicialSet.SimplexMarking

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory
open HigherToposTheory (exists_classifiesCocartesianFibration)
open scoped Simplicial

universe u w

namespace HABook

/-- Higher Algebra, Definition B.0.19, compared with the library notions. The marked simplicial sets
over a pattern are first compared with `SimplexMarkedOver`, which states the condition on the images
of the marked edges in terms of 1-simplices. -/
theorem categoricalPatterns : HASpec.categoricalPatterns.{u, w} := by
  unfold HASpec.categoricalPatterns
  intro _ _ _ _ _ _ _ _ S MS T A K p hp Obj Mor marked Φ
  refine ⟨?_, fun X _ ↦ ⟨isPatternFibered_iff p X, fun h α ↦ ?_⟩⟩
  · let T₁ : Set (S _⦋1⦌) := {s | SSet.yonedaEquiv.symm s ∈ MS}
    let I : Category.{u} Obj :=
      { Hom := Mor
        id := fun P ↦ ⟨𝟙 P.1.1, fun _ h ↦ h, Category.id_comp _⟩
        comp := fun g h ↦ ⟨g.1 ≫ h.1, fun e he ↦ h.2.1 _ (g.2.1 e he),
          by rw [Category.assoc, h.2.2, g.2.2]⟩ }
    let e : Obj ≃ SimplexMarkedOver T₁ := Equiv.subtypeEquivRight fun P ↦
      and_congr_right fun _ ↦ forall₂_congr fun s _ ↦
        iff_of_eq (congrArg (· ∈ MS) (SSet.yonedaEquiv_symm_comp s P.2.2))
    let Ψ : Obj ⥤ SimplexMarkedOver T₁ := { obj := e, map := fun g ↦ g }
    have : Ψ.Faithful := ⟨fun h ↦ h⟩
    have : Ψ.Full := ⟨fun g ↦ ⟨g, rfl⟩⟩
    have : Ψ.EssSurj := Ψ.essSurj_of_surj e.surjective
    have : Ψ.IsEquivalence := {}
    have h₂ := SimplexMarkedOver.toMarkedOver_isEquivalence T₁ MS fun _ ↦ Iff.rfl
    exact ⟨inferInstanceAs
      (Ψ ⋙ SimplexMarkedOver.toMarkedOver T₁ MS fun _ ↦ Iff.rfl).IsEquivalence,
      (SimplexMarkedOver.toMarkedOver_obj_bijective T₁ MS fun _ ↦ Iff.rfl).comp e.bijective⟩
  · have hq := HasCocartesianMarking.isCocartesianFibration_pullback_snd h (p α) (hp.2.2 α).1
      (hp.2.2 α).2
    exact ⟨hq, exists_classifiesCocartesianFibration hq, fun _ ↦ isClassifiedByLimitDiagram_iff⟩

end HABook
