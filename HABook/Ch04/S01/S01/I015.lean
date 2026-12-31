module

public import HASpec.Ch04.S01.S01.I015
import HigherAlgebra.Operad.TensorFunctorStability
import HigherToposTheory.Chapter5.AdjunctionEquivalences

public section

open CategoryTheory HigherAlgebra.Operad HigherAlgebra.Quasicategory HigherToposTheory Limits
  MonoidalCategory SSet
open HigherToposTheory.PresentableFibrations (strictFiber)
open CartesianMonoidalCategory (fst lift snd)
open scoped Simplicial

universe u

namespace HABook

/-- Having right adjoints after fixing one input depends only on the homotopy class of the tensor
functor. The same right adjoint works after transport. -/
private theorem tensorAdjoints_iff {C : SSet.{u}} [C.Quasicategory]
    {T T' : C ⊗ C ⟶ C} (h : AreHomotopic T T') (insertion : (C _⦋0⦌) → (C ⟶ C ⊗ C)) :
    (∀ c, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint (insertion c ≫ T) G) ↔
      (∀ c, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint (insertion c ≫ T') G) := by
  constructor
  · intro closed c
    obtain ⟨G, hG⟩ := closed c
    exact ⟨G, hG.of_areHomotopic_left (h.comp_left (insertion c))⟩
  · intro closed c
    obtain ⟨G, hG⟩ := closed c
    exact ⟨G, hG.of_areHomotopic_left (h.symm.comp_left (insertion c))⟩

/-- Swapping the inputs exchanges the two insertions, so a homotopy from the swapped tensor
to the original tensor identifies the left and right closedness conditions. -/
private theorem leftClosed_iff_rightClosed {C : SSet.{u}} [C.Quasicategory]
    {T : C ⊗ C ⟶ C} (h : AreHomotopic (lift (snd C C) (fst C C) ≫ T) T) :
    (∀ c : C _⦋0⦌, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint
      (lift (SSet.const c) (𝟙 C) ≫ T) G) ↔
    (∀ c : C _⦋0⦌, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint
      (lift (𝟙 C) (SSet.const c) ≫ T) G) := by
  have swap (c : C _⦋0⦌) :
      lift (𝟙 C) (SSet.const c) ≫ lift (snd C C) (fst C C) =
        lift (SSet.const c) (𝟙 C) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  simpa only [← Category.assoc, swap] using
    tensorAdjoints_iff h (fun c ↦ lift (𝟙 C) (SSet.const c))

/-- Identify the product indexed by the two inputs with the cartesian simplicial tensor. -/
private noncomputable def twoInputProductIso (C : SSet.{u}) :
    (∏ᶜ fun _ : ULift.{u} (Fin 2) ↦ C) ≅ C ⊗ C where
  hom := lift (Pi.π _ ⟨0⟩) (Pi.π _ ⟨1⟩)
  inv := Pi.lift fun i ↦ if i = ⟨0⟩ then fst _ _ else snd _ _
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun ⟨i⟩ ↦ ?_
    fin_cases i <;> simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp

/-- A transport along each of the two projections gives the binary comparison in the reviewed
statement. -/
private theorem isTensorFunctor_two_iff {O X : SSet.{u}} {p : X ⟶ O} {a b : O _⦋0⦌}
    (g : ULift.{u} (Fin 2) → Edge a b) (f : Edge a b)
    (T : strictFiber p b ⊗ strictFiber p b ⟶ strictFiber p b) :
    IsTensorFunctor p g f ((twoInputProductIso (strictFiber p b)).hom ≫ T) ↔
      ∃ (F₀ F₁ L : strictFiber p a ⟶ strictFiber p b),
        (∃ H, IsEdgeTransport p (g ⟨0⟩) F₀ H) ∧
        (∃ H, IsEdgeTransport p (g ⟨1⟩) F₁ H) ∧
        (∃ H, IsEdgeTransport p f L H) ∧
        AreHomotopic (lift F₀ F₁ ≫ T) L := by
  have compare (F : ULift.{u} (Fin 2) → (strictFiber p a ⟶ strictFiber p b)) :
      Pi.lift F ≫ (twoInputProductIso (strictFiber p b)).hom = lift (F ⟨0⟩) (F ⟨1⟩) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [twoInputProductIso]
  constructor
  · rintro ⟨F, L, hF, hL, h⟩
    exact ⟨F ⟨0⟩, F ⟨1⟩, L, hF ⟨0⟩, hF ⟨1⟩, hL, by rwa [← Category.assoc, compare] at h⟩
  · rintro ⟨F₀, F₁, L, h₀, h₁, hL, h⟩
    let F (i : ULift.{u} (Fin 2)) := if i = ⟨0⟩ then F₀ else F₁
    refine ⟨F, L, fun ⟨i⟩ ↦ ?_, hL, ?_⟩
    · fin_cases i
      · simpa [F] using h₀
      · simpa [F] using h₁
    · simpa [← Category.assoc, compare, F] using h

/-- An indexed tensor functor gives a binary tensor functor on the same strict fiber. -/
private theorem exists_binaryTensor {X O : SSet.{u}} {p : X ⟶ O} {a b : O _⦋0⦌}
    {g : ULift.{u} (Fin 2) → Edge a b} {f : Edge a b}
    (h : ∃ G, IsTensorFunctor p g f G) :
    ∃ T : strictFiber p b ⊗ strictFiber p b ⟶ strictFiber p b,
      IsTensorFunctor p g f ((twoInputProductIso (strictFiber p b)).hom ≫ T) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨(twoInputProductIso (strictFiber p b)).inv ≫ G, ?_⟩
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using hG

/-- Homotopy uniqueness of indexed tensor functors restricts to the binary product. -/
private theorem areHomotopic_binaryTensor {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    {r : O ⟶ HigherAlgebra.FinitePointed.nerve.{u}} {p : X ⟶ O} {a b : O _⦋0⦌}
    {g : ULift.{u} (Fin 2) → Edge a b} {f : Edge a b}
    (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) (hpr : IsInfinityOperad (p ≫ r))
    (hsum : IsDirectSum r (N := HigherAlgebra.FinitePointed.obj 2) (fun _ ↦ b) a g)
    {T T' : strictFiber p b ⊗ strictFiber p b ⟶ strictFiber p b}
    (hT : IsTensorFunctor p g f ((twoInputProductIso (strictFiber p b)).hom ≫ T))
    (hT' : IsTensorFunctor p g f ((twoInputProductIso (strictFiber p b)).hom ≫ T')) :
    AreHomotopic T T' := by
  have h := hr.areHomotopic_of_isTensorFunctor hp hpr hsum
    (fun i ↦ Edge.CompStruct.idComp (g i)) (Edge.CompStruct.idComp f) hT hT'
  simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using
    h.comp_left (twoInputProductIso (strictFiber p b)).inv

end HABook
