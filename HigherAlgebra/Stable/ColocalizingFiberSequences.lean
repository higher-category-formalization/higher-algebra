module

public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherAlgebra.Stable.TruncationPair
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter4.FullSubcategoryFactorization

/-!
# Colocalizing edges from fiber sequences

Let `P` be a class of objects of a stable quasicategory that contains, for each of its objects, a
suspension of this object. Suppose that every object `x` is the middle term of a fiber sequence
`a ⟶ x ⟶ b` such that `a` is in `P` and there is at most one map from each object of `P` to `b` in
the homotopy category. We show that `a ⟶ x` is then a colocalizing edge for `P`. So composition with
it is an equivalence on the mapping spaces out of the objects of `P`, although the assumptions only
concern the homotopy category.

For the proof let `B` be the class of the objects `b` as above, and let `A` be the class of the
objects with at most one map to each object of `B`. Then `A` and `B` are a truncation pair. So the
inclusion of `A` has a right adjoint, and the counit at `x` agrees with `a ⟶ x` up to an
isomorphism.
-/

public section

open CategoryTheory Opposite HigherToposTheory HigherAlgebra.Quasicategory
open HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- In a fiber sequence `a ⟶ x ⟶ b` with `a` in the first class and `b` in the second class of a
truncation pair, the arrow `a ⟶ x` is colocalizing for the first class. -/
theorem IsTruncationPair.isColocalizing {A B : ObjectProperty C.HomotopyCategory}
    (hC : IsStable C) (h : IsTruncationPair A B) {a x b : C _⦋0⦌} {f : Edge a x} {g : Edge x b}
    (hfg : HasFiberSequence f g) (ha : A (mk a)) (hb : B (mk b)) : IsColocalizing A f := by
  obtain ⟨d, e, hd, he⟩ : ∃ (d : C _⦋0⦌) (e : Edge d x), A (mk d) ∧ IsColocalizing A e := by
    obtain ⟨R, hR⟩ := h.exists_isQuasicategoryLeftAdjoint_ι hC
    obtain ⟨ε, hε⟩ := exists_homotopy_isColocalizing hR
    exact ⟨_, _, prop_fullSubcategory (R.app (op ⦋0⦌) x), hε x⟩
  have hf {w : C _⦋0⦌} (hw : A (mk w)) := h.bijective_comp_homMk hC hfg ha hb hw
  obtain ⟨i, hi⟩ := (he.bijective_comp_homMk ha).2 (homMk f)
  obtain ⟨j, hj⟩ := (hf hd).2 (homMk e)
  dsimp only at hi hj
  have : IsIso i := by
    refine ⟨j, (hf ha).1 ?_, (he.bijective_comp_homMk hd).1 ?_⟩ <;> dsimp only
    · rw [Category.assoc, hj, hi, Category.id_comp]
    · rw [Category.assoc, hi, hj, Category.id_comp]
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom i
  have : IsIso (homMk k) := hk ▸ this
  exact (he.comp_iff (hk ▸ hi)).1 (isColocalizing_of_isIso_homMk k)

variable {P : ObjectProperty C.HomotopyCategory}

/-- Suppose that `P` contains a suspension of each of its objects, and that every object is the
middle term of a fiber sequence from an object of `P` to an object with at most one map from each
object of `P`. Then these last objects are the second class of a truncation pair. -/
theorem isTruncationPair_of_forall_exists_hasFiberSequence (hC : IsStable C)
    (hP : ∀ x : C _⦋0⦌, P (mk x) → ∃ y, P (mk y) ∧ IsSuspension x y)
    (h : ∀ x : C _⦋0⦌, ∃ (a b : C _⦋0⦌) (f : Edge a x) (g : Edge x b), HasFiberSequence f g ∧
      P (mk a) ∧ ∀ z : C _⦋0⦌, P (mk z) → Subsingleton (mk z ⟶ mk b)) :
    IsTruncationPair
      (fun x ↦ ∀ b : C _⦋0⦌, (∀ z : C _⦋0⦌, P (mk z) → Subsingleton (mk z ⟶ mk b)) →
        Subsingleton (x ⟶ mk b))
      (fun x ↦ ∀ z : C _⦋0⦌, P (mk z) → Subsingleton (mk z ⟶ x)) := by
  have loops {x y : C _⦋0⦌} (hs : IsSuspension x y)
      (hy : ∀ z : C _⦋0⦌, P (mk z) → Subsingleton (mk z ⟶ mk y)) (z : C _⦋0⦌) (hz : P (mk z)) :
      Subsingleton (mk z ⟶ mk x) := by
    obtain ⟨w, hw, hzw⟩ := hP z hz
    exact hzw.subsingleton_hom_left hC hs (hy w hw)
  refine .intro ⟨fun i hx b hb ↦ ?_⟩ ⟨fun i hx z hz ↦ ?_⟩ (fun {x y} hs hx b hb ↦ ?_) loops
    (fun hx hy ↦ hx _ hy) fun x ↦ ?_
  · have := hx b hb
    exact (Iso.homCongr i.symm (Iso.refl _)).subsingleton
  · have := hx z hz
    exact (Iso.homCongr (Iso.refl _) i.symm).subsingleton
  · obtain ⟨c, hc⟩ := hC.exists_isSuspension_left b
    exact (hs.subsingleton_hom_iff hC hc).2 (hx c (loops hc hb))
  · obtain ⟨a, b, f, g, hfg, ha, hb⟩ := h x
    exact ⟨a, b, f, g, hfg, fun b hb ↦ hb a ha, hb⟩

/-- Suppose that `P` contains a suspension of each of its objects, and that every object is the
middle term of a fiber sequence from an object of `P` to an object with at most one map from each
object of `P`. Then the first arrow of each such fiber sequence is colocalizing for `P`. -/
theorem isColocalizing_of_hasFiberSequence (hC : IsStable C)
    (hP : ∀ x : C _⦋0⦌, P (mk x) → ∃ y, P (mk y) ∧ IsSuspension x y)
    (h : ∀ x : C _⦋0⦌, ∃ (a b : C _⦋0⦌) (f : Edge a x) (g : Edge x b), HasFiberSequence f g ∧
      P (mk a) ∧ ∀ z : C _⦋0⦌, P (mk z) → Subsingleton (mk z ⟶ mk b))
    {a x b : C _⦋0⦌} {f : Edge a x} {g : Edge x b} (hfg : HasFiberSequence f g) (ha : P (mk a))
    (hb : ∀ z : C _⦋0⦌, P (mk z) → Subsingleton (mk z ⟶ mk b)) : IsColocalizing P f :=
  fun z hz ↦ (isTruncationPair_of_forall_exists_hasFiberSequence hC hP h).isColocalizing hC hfg
    (fun _ hb ↦ hb a ha) hb z fun _ hb ↦ hb z hz

end HigherAlgebra.Stable
