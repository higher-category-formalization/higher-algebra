module

public import HASpec.Ch02.S02.S04.I006
import HABook.Ch02.S02.S04.I005
import HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Operad.SmashPattern
import HigherAlgebra.ColoredOperad.SingleColor
import all HigherAlgebra.Operad.SymmetricMonoidal

/-!
# The sum on the active subcategory

[Higher Algebra, Remark 2.2.4.6](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=212).
The tensor is induced by the two inert projections and the active fold in the
symmetric monoidal envelope.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.FinitePointed (ρ)
open HigherAlgebra.Operad.SmashPattern (Decomposition)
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


/-- The ordered block projections used in the operadic colimit statements.
The indexing equivalence is the same one used in their base functor. -/
private abbrev orderedBlockProjection {n : ℕ} (M : Fin n → FinitePointed.{u}) (i : Fin n) :
    FinitePointed.obj (∑ j : Fin n, (M j).arity) ⟶ M i :=
  ⟨fun x ↦ match x with
    | none => none
    | some ⟨k⟩ =>
      let b := finSigmaFinEquiv.symm k
      if h : b.1 = i then some ⟨h ▸ b.2⟩ else none, rfl⟩

private theorem orderedBlockDecomposition {n : ℕ} (M : Fin n → FinitePointed.{u}) :
    Decomposition (fun i : ULift.{u} (Fin n) ↦ orderedBlockProjection M i.down) := by
  let α := ColoredOperad.finBlocks (fun i ↦ (M i).arity)
  let β : (Σ i : Fin n, Fin (M i).arity) ≃ Fin (∑ i, (M i).arity) := finSigmaFinEquiv
  have hα (i : ULift.{u} (Fin n)) (j : ULift.{u} (Fin (M i.down).arity)) :
      (orderedBlockProjection M i.down).toFun (some (α ⟨i, j⟩)) = some j := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    change (if h : (β.symm (β ⟨i, j⟩)).1 = i then
      some (ULift.up (h ▸ (β.symm (β ⟨i, j⟩)).2)) else none) =
        (some (ULift.up j) : Option (ULift.{u} (Fin (M i).arity)))
    rw [Equiv.symm_apply_apply]
    simp
  refine ⟨fun i j ↦ ⟨some (α ⟨i, j⟩), hα i j, ?_⟩, α, fun k ↦ hα k.1 k.2⟩
  rintro (_ | k) hk
  · exact (Option.some_ne_none j hk.symm).elim
  · rcases hσ : α.symm k with ⟨i', j'⟩
    have hk' : k = α ⟨i', j'⟩ := (α.apply_symm_apply k).symm.trans (congrArg α hσ)
    subst k
    obtain ⟨i⟩ := i
    obtain ⟨i'⟩ := i'
    obtain ⟨j'⟩ := j'
    change (if h : (β.symm (β ⟨i', j'⟩)).1 = i then
      some (ULift.up (h ▸ (β.symm (β ⟨i', j'⟩)).2)) else none) = some j at hk
    rw [Equiv.symm_apply_apply] at hk
    split_ifs at hk with h
    change i' = i at h
    subst i'
    obtain rfl := Option.some.inj hk
    rfl

/-- At each tuple of vertices, the specified ordered block projections lift to inert legs
with those exact target vertices. -/
private theorem exists_orderedBlockLifts {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {n : ℕ} (M : Fin n → FinitePointed.{u}) (z : Fin n → X _⦋0⦌)
    (hz : ∀ i, p.app (op ⦋0⦌) (z i) = ComposableArrows.mk₀ (M i)) :
    ∃ (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)),
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj (∑ i, (M i).arity)) ∧
        ∀ i, IsCocartesianLift p (e i) (orderedBlockProjection M i) := by
  obtain ⟨x, e, hx, he⟩ :=
    (orderedBlockDecomposition M).lift hp (fun i ↦ z i.down) (fun i ↦ hz i.down)
  exact ⟨x, fun i ↦ e ⟨i⟩, hx, fun i ↦ he ⟨i⟩⟩

end

end HABook
