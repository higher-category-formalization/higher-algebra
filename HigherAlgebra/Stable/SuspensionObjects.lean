module

public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter6.PullbackObjects
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherToposTheory.Chapter6.EssentialImageClosure

/-!
# Suspensions of objects and shifts of classes of objects

An object `y` is a suspension of `x` if there is a cofiber sequence `x ⟶ 0 ⟶ y`. In a stable
quasicategory this relation determines each of the two objects up to equivalence, and every object
has a suspension and is a suspension. So each object is a term of a family indexed by the integers
in which each term is a suspension of the previous one, and the class `P[n]` of `n`-fold shifts of
the objects of a class `P` can be defined with such families.

Uniqueness is proved for fiber sequences: two fiber sequences whose right edges are isomorphic in
the homotopy category have isomorphic first terms. The statement on the other side follows by
passage to the opposite quasicategory.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

/-- The object `y` is a suspension of `x`: there is a cofiber sequence `x ⟶ 0 ⟶ y`. -/
@[expose] def IsSuspension (x y : C _⦋0⦌) : Prop :=
  ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence σ ∧
    IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = x ∧ σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = y

/-- A family of objects in which each term is a suspension of the previous one. -/
@[expose] def IsSuspensionFamily (s : ℤ → C _⦋0⦌) : Prop :=
  ∀ k, IsSuspension (s k) (s (k + 1))

/-- The class `P[n]` of the objects that are `n`-fold suspensions of an object of `P`. For negative
`n` these are iterated loop objects. -/
@[expose] def shift (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
    ObjectProperty C.HomotopyCategory :=
  fun X ↦ ∃ s : ℤ → C _⦋0⦌, IsSuspensionFamily s ∧ P (mk (s 0)) ∧ mk (s n) = X

/-- Shifts preserve inclusions of classes. -/
theorem shift_mono {P Q : ObjectProperty C.HomotopyCategory} (h : P ≤ Q) (n : ℤ) :
    shift P n ≤ shift Q n :=
  fun _ ⟨s, hs, h₀, hn⟩ ↦ ⟨s, hs, h _ h₀, hn⟩

variable [C.Quasicategory]

/-- Two maps out of a zero object agree in the homotopy category. -/
theorem hom_ext_of_isZero_left {z y : C _⦋0⦌} (hz : IsZero C z) (f g : mk z ⟶ mk y) : f = g := by
  obtain ⟨t⟩ := ((SimplicialMap.isHInitial_iff_isInitial z).2 hz.1).isInitial_homotopyCategory
  exact t.hom_ext f g

/-- Two maps to a zero object agree in the homotopy category. -/
theorem hom_ext_of_isZero_right {x z : C _⦋0⦌} (hz : IsZero C z) (f g : mk x ⟶ mk z) : f = g := by
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal z).2 hz.2).isTerminal_homotopyCategory
  exact t.hom_ext f g

omit [C.Quasicategory] in
/-- Every object has a map to a zero object. -/
theorem nonempty_edge_of_isZero_right {z : C _⦋0⦌} (hz : IsZero C z) (x : C _⦋0⦌) :
    Nonempty (Edge x z) := by
  obtain ⟨e, h₁, h₀⟩ := hz.2.exists_hom x
  exact ⟨Edge.mk e h₁ h₀⟩

omit [C.Quasicategory] in
/-- Every object has a map from a zero object. -/
theorem nonempty_edge_of_isZero_left {z : C _⦋0⦌} (hz : IsZero C z) (x : C _⦋0⦌) :
    Nonempty (Edge z x) := by
  obtain ⟨e, h₁, h₀⟩ := hz.1.exists_hom x
  exact ⟨Edge.mk e h₁ h₀⟩

/-- Two fiber sequences whose right edges are isomorphic in the homotopy category have isomorphic
first terms. -/
theorem nonempty_iso_of_isFiberSequence {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsFiberSequence σ) (hτ : IsFiberSequence τ) {x a b c x' a' b' c' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {xa' : Edge x' a'} {xb' : Edge x' b'} {ac' : Edge a' c'} {bc' : Edge b' c'}
    (h : IsSquareWithSides σ xa xb ac bc) (h' : IsSquareWithSides τ xa' xb' ac' bc')
    (i : mk a ≅ mk a') (j : mk c ≅ mk c') (hij : homMk ac ≫ j.hom = i.hom ≫ homMk ac') :
    Nonempty (mk x ≅ mk x') := by
  have hb : IsZero C b := h.corners.2.2.1 ▸ hσ.1
  have hb' : IsZero C b' := h'.corners.2.2.1 ▸ hτ.1
  obtain ⟨k⟩ := nonempty_iso_of_isZero hb hb'
  have h₁ := (hσ.2.isPullbackObject h).comp_isIso j.hom
  have h₂ := ((hτ.2.isPullbackObject h').isIso_comp i.hom).symm.isIso_comp k.hom
  rw [hom_ext_of_isZero_left hb (k.hom ≫ homMk bc') (homMk bc ≫ j.hom), ← hij] at h₂
  exact h₁.nonempty_iso h₂.symm

private noncomputable abbrev rightEdge : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)

private instance : Mono rightEdge.{u} :=
  (SplitMono.mk (CartesianMonoidalCategory.snd _ _)
    (CartesianMonoidalCategory.lift_snd _ _)).mono

private noncomputable abbrev topEdge : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))

private instance : Mono topEdge.{u} :=
  (SplitMono.mk (CartesianMonoidalCategory.fst _ _)
    (CartesianMonoidalCategory.lift_fst _ _)).mono

private theorem rightEdge_ne (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    rightEdge.app (op ⦋0⦌) x ≠ squareShapeVertex 0 0 := by
  intro h
  have h' := congrArg (fun q => SSet.stdSimplex.asOrderHom q.1 0) h
  exact (show (1 : Fin 2) ≠ 0 by decide) h'

private theorem topEdge_ne (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    topEdge.app (op ⦋0⦌) x ≠ squareShapeVertex 1 1 := by
  intro h
  have h' := congrArg (fun q => SSet.stdSimplex.asOrderHom q.2 0) h
  exact (show (0 : Fin 2) ≠ 1 by decide) h'

/-- The first and the last vertex of a square can be replaced by isomorphic objects without a
change of the vertex at the end of the top edge. -/
theorem exists_areHomotopic_replace_ends (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) {x y : C _⦋0⦌}
    (hx : Nonempty (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ≅ mk x))
    (hy : Nonempty (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ≅ mk y)) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, τ.app (op ⦋0⦌) (squareShapeVertex 0 0) = x ∧
      τ.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ.app (op ⦋0⦌) (squareShapeVertex 1 0) ∧
        τ.app (op ⦋0⦌) (squareShapeVertex 1 1) = y ∧ AreHomotopic σ τ := by
  obtain ⟨τ, h₀, h, e⟩ := exists_areHomotopic_replace_vertex rightEdge rightEdge_ne σ hx
  obtain ⟨ρ, h₁, h', e'⟩ := exists_areHomotopic_replace_vertex topEdge topEdge_ne τ
    ⟨(e.iso_app_zero (squareShapeVertex 1 1)).some.symm ≪≫ hy.some⟩
  have k (i : Fin 2) := congrArg
    (fun f ↦ f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) h'
  exact ⟨ρ, (k 0).trans h₀, (k 1).trans (congrArg
    (fun f ↦ f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h), h₁, e.trans e'⟩

/-- Suspensions in the opposite quasicategory are loop objects. -/
theorem isSuspension_op_iff (hC : IsStable C) {x y : C _⦋0⦌} :
    IsSuspension (C := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) ↔
      IsSuspension x y := by
  constructor
  · rintro ⟨σ, hσ, h, h₀, h₁⟩
    obtain ⟨σ, rfl⟩ := oppositeSquare_surjective σ
    exact ⟨σ, (hC.isFiberSequence_iff_isCofiberSequence σ).1
      ((isCofiberSequence_oppositeSquare_iff σ).1 hσ), (isZero_op_iff _).1 h,
      SSet.opObjEquiv.symm.injective h₁, SSet.opObjEquiv.symm.injective h₀⟩
  · rintro ⟨σ, hσ, h, rfl, rfl⟩
    exact ⟨oppositeSquare σ, (isCofiberSequence_oppositeSquare_iff σ).2
      ((hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ), (isZero_op_iff _).2 h, rfl, rfl⟩

namespace IsSuspension

variable {x x' y y' : C _⦋0⦌}

/-- Isomorphic objects can be replaced in the suspension relation. -/
theorem congr (h : IsSuspension x y) (hx : Nonempty (mk x ≅ mk x'))
    (hy : Nonempty (mk y ≅ mk y')) : IsSuspension x' y' := by
  obtain ⟨σ, hσ, h, rfl, rfl⟩ := h
  obtain ⟨τ, h₀, h', h₁, e⟩ := exists_areHomotopic_replace_ends σ hx hy
  exact ⟨τ, (isCofiberSequence_iff_of_areHomotopic e).1 hσ, h' ▸ h, h₀, h₁⟩

/-- In a stable quasicategory a suspension determines the original object. -/
theorem nonempty_iso_left (hC : IsStable C) (h : IsSuspension x y) (h' : IsSuspension x' y')
    (i : mk y ≅ mk y') : Nonempty (mk x ≅ mk x') := by
  obtain ⟨σ, hσ, z, rfl, rfl⟩ := h
  obtain ⟨τ, hτ, z', rfl, rfl⟩ := h'
  obtain ⟨_, _, _, _, hs⟩ := exists_isSquareWithSides σ
  obtain ⟨_, _, _, _, ht⟩ := exists_isSquareWithSides τ
  exact nonempty_iso_of_isFiberSequence ((hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ)
    ((hC.isFiberSequence_iff_isCofiberSequence τ).2 hτ) hs ht
    (nonempty_iso_of_isZero z z').some i (hom_ext_of_isZero_left z _ _)

/-- In a stable quasicategory two suspensions of an object are isomorphic. -/
theorem nonempty_iso_right (hC : IsStable C) (h : IsSuspension x y) (h' : IsSuspension x' y')
    (i : mk x ≅ mk x') : Nonempty (mk y ≅ mk y') := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  exact nonempty_iso_op_iff.1 (nonempty_iso_left (isStable_op_iff.2 hC)
    ((isSuspension_op_iff hC).2 h) ((isSuspension_op_iff hC).2 h')
    (nonempty_iso_op_iff.2 ⟨i⟩).some)

end IsSuspension

omit [C.Quasicategory] in
/-- Every object of a stable quasicategory has a suspension. -/
theorem IsStable.exists_isSuspension (hC : IsStable C) (x : C _⦋0⦌) : ∃ y, IsSuspension x y := by
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨e⟩ := nonempty_edge_of_isZero_right hz x
  obtain ⟨σ, hσ, h⟩ := hC.hasCofiber (SSet.yonedaEquiv.symm e.edge)
  obtain ⟨a, _, _, _, hs⟩ := exists_isSquareWithSides σ
  have ha : a.edge = e.edge := SSet.yonedaEquiv.symm.injective (hs.left.trans h)
  refine ⟨_, σ, hσ, ?_, ?_, rfl⟩
  · rwa [← a.tgt_eq, ha, e.tgt_eq]
  · rw [← a.src_eq, ha, e.src_eq]

/-- Every object of a stable quasicategory is a suspension. -/
theorem IsStable.exists_isSuspension_left (hC : IsStable C) (y : C _⦋0⦌) :
    ∃ x, IsSuspension x y := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨x, hx⟩ := (isStable_op_iff.2 hC).exists_isSuspension (SSet.opObjEquiv.symm y)
  obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x
  exact ⟨x, (isSuspension_op_iff hC).1 hx⟩

/-- Every object of a stable quasicategory is a given term of a suspension family. -/
theorem IsStable.exists_isSuspensionFamily (hC : IsStable C) (x : C _⦋0⦌) (n : ℤ) :
    ∃ s, IsSuspensionFamily s ∧ s n = x := by
  choose f hf using hC.exists_isSuspension
  choose g hg using hC.exists_isSuspension_left
  let s : ℤ → C _⦋0⦌ := fun k ↦ match k with
    | Int.ofNat k => f^[k] x
    | Int.negSucc k => g^[k + 1] x
  have hs : IsSuspensionFamily s := by
    rintro (k | k)
    · change IsSuspension (f^[k] x) (f^[k + 1] x)
      rw [Function.iterate_succ_apply']
      exact hf _
    · cases k with
      | zero => exact hg x
      | succ k =>
        rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by lia]
        change IsSuspension (g^[k + 1 + 1] x) (g^[k + 1] x)
        rw [Function.iterate_succ_apply']
        exact hg _
  refine ⟨fun k ↦ s (k - n), fun k ↦ ?_, ?_⟩
  · have := hs (k - n)
    rwa [show k - n + 1 = k + 1 - n by lia] at this
  · change s (n - n) = x
    rw [sub_self]
    rfl

/-- If a term of one suspension family is isomorphic to a term of another one, then so are the
terms at equal distances from them. -/
theorem IsSuspensionFamily.nonempty_iso (hC : IsStable C) {s t : ℤ → C _⦋0⦌}
    (hs : IsSuspensionFamily s) (ht : IsSuspensionFamily t) {m n : ℤ}
    (h : Nonempty (mk (s m) ≅ mk (t n))) (k : ℤ) :
    Nonempty (mk (s (m + k)) ≅ mk (t (n + k))) := by
  induction k using Int.induction_on with
  | zero => simpa using h
  | succ i ih =>
    rw [← add_assoc, ← add_assoc]
    exact (hs _).nonempty_iso_right hC (ht _) ih.some
  | pred i ih =>
    have a := hs (m + (-(i : ℤ) - 1))
    have b := ht (n + (-(i : ℤ) - 1))
    rw [show m + (-(i : ℤ) - 1) + 1 = m + -(i : ℤ) by lia] at a
    rw [show n + (-(i : ℤ) - 1) + 1 = n + -(i : ℤ) by lia] at b
    exact a.nonempty_iso_left hC b ih.some

section Shift

variable {P : ObjectProperty C.HomotopyCategory}

/-- A term of a suspension family is in `P[n]` exactly when the term `n` steps before it is in
`P`. -/
theorem IsSuspensionFamily.shift_iff (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    {s : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s) (m n : ℤ) :
    shift P n (mk (s (m + n))) ↔ P (mk (s m)) := by
  constructor
  · rintro ⟨t, ht, h₀, h⟩
    have := ht.nonempty_iso hC hs (m := n) (n := m + n) ⟨eqToIso h⟩ (-n)
    rw [add_neg_cancel, add_neg_cancel_right] at this
    exact hP.of_iso this.some h₀
  · intro h
    refine ⟨fun k ↦ s (m + k), fun k ↦ ?_, by simpa using h, rfl⟩
    change IsSuspension (s (m + k)) (s (m + (k + 1)))
    rw [← add_assoc]
    exact hs _

/-- The shifts of a class closed under isomorphism are closed under isomorphism. -/
theorem isClosedUnderIsomorphisms_shift (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    (n : ℤ) : (shift P n).IsClosedUnderIsomorphisms := by
  constructor
  intro X Y
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
  intro i hx
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x (0 + n)
  obtain ⟨t, ht, rfl⟩ := hC.exists_isSuspensionFamily y (0 + n)
  have := hs.nonempty_iso hC ht ⟨i⟩ (-n)
  rw [add_neg_cancel_right] at this
  exact (ht.shift_iff hC hP 0 n).2 (hP.of_iso this.some ((hs.shift_iff hC hP 0 n).1 hx))

/-- A suspension of `x` is in `P[1]` exactly when `x` is in `P`. -/
theorem IsSuspension.shift_one_iff (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    {x y : C _⦋0⦌} (h : IsSuspension x y) : shift P 1 (mk y) ↔ P (mk x) := by
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x 0
  obtain ⟨i⟩ := h.nonempty_iso_right hC (hs 0) (Iso.refl _)
  have := isClosedUnderIsomorphisms_shift hC hP 1
  exact (ObjectProperty.prop_iff_of_iso _ i).trans (hs.shift_iff hC hP 0 1)

/-- Shifts add up. -/
theorem shift_shift (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms) (m n : ℤ) :
    shift (shift P m) n = shift P (m + n) := by
  ext X
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x (0 + m + n)
  rw [hs.shift_iff hC (isClosedUnderIsomorphisms_shift hC hP m), hs.shift_iff hC hP, add_assoc,
    hs.shift_iff hC hP]

/-- The shift by zero changes nothing. -/
theorem shift_zero (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms) : shift P 0 = P := by
  ext X
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x 0
  exact hs.shift_iff hC hP 0 0

end Shift

end HigherAlgebra.Stable
