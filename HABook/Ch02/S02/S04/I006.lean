module

public import HASpec.Ch02.S02.S04.I006
import HABook.Ch02.S02.S04.I005
import HigherAlgebra.Operad.TensorFunctor
import all HigherAlgebra.Operad.SymmetricMonoidal

/-!
# The sum on the active subcategory

[Higher Algebra, Remark 2.2.4.6](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=212).
The tensor is induced by the two inert projections and the active fold in the
symmetric monoidal envelope.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.FinitePointed (ρ)
open HigherToposTheory (AreHomotopic IsCocartesianFibration)
open scoped Simplicial

universe u

namespace HABook

noncomputable section

private abbrev one := FinitePointed.obj.{u} 1
private abbrev two := FinitePointed.obj.{u} 2
private abbrev fold : two.{u} ⟶ one.{u} :=
  ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩

/-- Transporting the two projections across the unary-fiber isomorphism identifies the
indexed product in the tensor-functor theorem with the binary product. -/
private def binaryFiberIso {A D : SSet.{u}} (e : D ≅ A) :
    (∏ᶜ fun _ : ULift.{u} (Fin 2) ↦ D) ≅ A ⊗ A where
  hom := lift (Pi.π _ ⟨0⟩ ≫ e.hom) (Pi.π _ ⟨1⟩ ≫ e.hom)
  inv := Pi.lift fun j ↦ (if j.down = 0 then fst A A else snd A A) ≫ e.inv
  hom_inv_id := by
    apply Pi.hom_ext
    rintro ⟨j⟩
    fin_cases j <;> simp [Category.assoc]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]

private theorem tensorFunctor_iff {Y A : SSet.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}
    (e : nerveFiber q one ≅ A) (G : A ⊗ A ⟶ A) :
    IsTensorFunctor q (fun i ↦ nerve.edgeMk (ρ two i)) (nerve.edgeMk fold)
        ((binaryFiberIso e).hom ≫ G ≫ e.inv) ↔
      ∃ (F : ULift.{u} (Fin 2) → (nerveFiber q two ⟶ nerveFiber q one))
          (L : nerveFiber q two ⟶ nerveFiber q one),
        (∀ i, IsFiberTransport q (ρ two i) (F i)) ∧
          IsFiberTransport q fold L ∧
          AreHomotopic (lift (F ⟨0⟩ ≫ e.hom) (F ⟨1⟩ ≫ e.hom) ≫ G) (L ≫ e.hom) := by
  have hcomp (F : ULift.{u} (Fin 2) → (nerveFiber q two ⟶ nerveFiber q one)) :
      Pi.lift F ≫ (binaryFiberIso e).hom = lift (F ⟨0⟩ ≫ e.hom) (F ⟨1⟩ ≫ e.hom) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [binaryFiberIso]
  constructor
  · rintro ⟨F, L, hF, hL, h⟩
    change ULift.{u} (Fin 2) → (nerveFiber q two ⟶ nerveFiber q one) at F
    change nerveFiber q two ⟶ nerveFiber q one at L
    refine ⟨F, L, fun i ↦ isFiberTransport_iff.mpr (hF i), isFiberTransport_iff.mpr hL, ?_⟩
    have h' : AreHomotopic
        ((Pi.lift F ≫ (binaryFiberIso e).hom ≫ G ≫ e.inv) ≫ e.hom) (L ≫ e.hom) :=
      h.comp_right e.hom
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, hcomp] at h'
    exact h'
  · rintro ⟨F, L, hF, hL, h⟩
    refine ⟨F, L, fun i ↦ isFiberTransport_iff.mp (hF i), isFiberTransport_iff.mp hL, ?_⟩
    have h' : AreHomotopic
        ((lift (F ⟨0⟩ ≫ e.hom) (F ⟨1⟩ ≫ e.hom) ≫ G) ≫ e.inv) ((L ≫ e.hom) ≫ e.inv) :=
      h.comp_right e.inv
    rw [← hcomp, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] at h'
    exact h'

private theorem exists_unique_binaryTensor {Y A : SSet.{u}} [Y.Quasicategory]
    {q : Y ⟶ FinitePointed.nerve.{u}} (hq : IsCocartesianFibration q)
    (hop : IsInfinityOperad (q ≫ 𝟙 _)) (e : nerveFiber q one ≅ A) :
    let isOplus (G : A ⊗ A ⟶ A) := IsTensorFunctor q (fun i ↦ nerve.edgeMk (ρ two i))
      (nerve.edgeMk fold) ((binaryFiberIso e).hom ≫ G ≫ e.inv)
    (∃ G, isOplus G) ∧ (∀ G G', isOplus G → isOplus G' → AreHomotopic G G') := by
  intro isOplus
  obtain ⟨T, hT⟩ : ∃ T : (∏ᶜ fun _ : ULift.{u} (Fin 2) ↦ nerveFiber q one) ⟶
      nerveFiber q one, IsTensorFunctor q (fun i ↦ nerve.edgeMk (ρ two i))
        (nerve.edgeMk fold) T :=
    isInfinityOperad_id.exists_isTensorFunctor hq hop (isDirectSum_id two) (nerve.edgeMk fold)
  refine ⟨⟨(binaryFiberIso e).inv ≫ T ≫ e.hom, ?_⟩, ?_⟩
  · change IsTensorFunctor _ _ _ ((binaryFiberIso e).hom ≫
      ((binaryFiberIso e).inv ≫ T ≫ e.hom) ≫ e.inv)
    rw [← Category.assoc (binaryFiberIso e).hom, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    exact hT
  · intro G G' hG hG'
    have h := isInfinityOperad_id.areHomotopic_of_isTensorFunctor hq hop (isDirectSum_id two)
      (fun i ↦ Edge.CompStruct.idComp (nerve.edgeMk (ρ two i)))
      (Edge.CompStruct.idComp (nerve.edgeMk fold)) hG hG'
    have cancel (f : A ⊗ A ⟶ A) :
        ((binaryFiberIso e).inv ≫ (binaryFiberIso e).hom ≫ f ≫ e.inv) ≫ e.hom = f := by
      rw [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h' : AreHomotopic
        (((binaryFiberIso e).inv ≫ (binaryFiberIso e).hom ≫ G ≫ e.inv) ≫ e.hom)
        (((binaryFiberIso e).inv ≫ (binaryFiberIso e).hom ≫ G' ≫ e.inv) ≫ e.hom) :=
      (h.comp_left (binaryFiberIso e).inv).comp_right e.hom
    rwa [cancel, cancel] at h'

end

end HABook
