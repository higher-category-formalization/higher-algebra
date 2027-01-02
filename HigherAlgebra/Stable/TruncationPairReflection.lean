module

public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.FullSubcategory
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
# The reflection of a truncation pair

Let `(P, B)` be a truncation pair in a stable ∞-category `C`. The full subcategory on `B` is
reflective. We show that `P` consists of the objects whose reflection is a final object, so `P` is
the kernel of the reflection.
-/

public section

open CategoryTheory HigherToposTheory Opposite
open HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsFinal IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- Let `(P, B)` be a truncation pair in a stable ∞-category. An object is in `P` if and only if its
reflection in the full subcategory on `B` is a final object there. -/
theorem IsTruncationPair.left_iff_isFinal_reflection {C : SSet.{u}}
    [C.Quasicategory] (hC : IsStable C) {P B : ObjectProperty C.HomotopyCategory}
    (h : IsTruncationPair P B) {L : C ⟶ (fullSubcategory C B : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι) (x : C _⦋0⦌) :
    P (mk x) ↔ IsFinal (fullSubcategory C B : SSet.{u}) (L.app (op ⦋0⦌) x) := by
  have : (fullSubcategory C B : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  obtain ⟨z, hz⟩ := hC.1
  have hzB : B (mk z) := (h.right_iff hC).2 fun a _ ↦
    ⟨fun _ _ ↦ (isZero_homotopyCategory hz).eq_of_tgt _ _⟩
  let z' : (fullSubcategory C B : SSet.{u}) _⦋0⦌ := ⟨z, (mem_fullSubcategory_obj_zero _ _).2 hzB⟩
  have hz' : IsZero (fullSubcategory C B : SSet.{u}) z' := isZero_of_isZero_fullSubcategory_ι hz
  have hz'' := isZero_homotopyCategory hz'
  constructor
  · intro hx
    have hs : Subsingleton (mk x ⟶ (SSet.mapHomotopyCategory (fullSubcategory C B).ι).obj
        (mk (L.app (op ⦋0⦌) x))) :=
      h.subsingleton_hom hx ((mem_fullSubcategory_obj_zero _ _).1 (L.app (op ⦋0⦌) x).2)
    have hs' : Subsingleton (mk (L.app (op ⦋0⦌) x) ⟶ mk (L.app (op ⦋0⦌) x)) :=
      (adj.homEquiv (mk x) (mk (L.app (op ⦋0⦌) x))).injective.subsingleton
    refine (isZero_of_nonempty_iso hz' ⟨?_⟩).2
    exact { hom := hz''.to_ _, inv := hz''.from_ _, hom_inv_id := hz''.eq_of_src _ _,
            inv_hom_id := hs'.elim _ _ }
  · intro hx
    refine (h.left_iff hC).2 fun b hb ↦ ?_
    let b' : (fullSubcategory C B : SSet.{u}) _⦋0⦌ :=
      ⟨b, (mem_fullSubcategory_obj_zero _ _).2 hb⟩
    have hx' := isZero_homotopyCategory (isZero_of_isFinal hz' hx)
    have hs : Subsingleton ((SSet.mapHomotopyCategory L).obj (mk x) ⟶ mk b') :=
      ⟨fun _ _ ↦ hx'.eq_of_src _ _⟩
    exact (adj.homEquiv (mk x) (mk b')).symm.injective.subsingleton

end HigherAlgebra.Stable
