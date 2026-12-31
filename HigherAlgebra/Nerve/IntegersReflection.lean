module

public import HigherAlgebra.Nerve.Integers
public import LeanFormalizations.Quasicategories.CartesianEdges
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# The reflection of the integers

The function `n ↦ -n` reverses the order of the integers. It gives an isomorphism
`intReflection` from the opposite of the nerve of the integers to this nerve. We describe it on
vertices and on the edges `m ≤ n`.
-/

public section

open CategoryTheory Opposite
open LeanFormalizations.Quasicategories (opEdgeMap)
open SSet (Edge opFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

/-- The function `n ↦ -n` on the vertices of the opposite of the nerve of the integers. -/
private def reflectedLevel : { f : intNerve.{u}.op _⦋0⦌ → ULift.{u} ℤ //
    ∀ e : intNerve.{u}.op _⦋1⦌, f (intNerve.{u}.op.δ 1 e) ≤ f (intNerve.{u}.op.δ 0 e) } :=
  ⟨fun k ↦ ULift.up (-level (SSet.opObjEquiv k)), fun e ↦ ULift.up_le.2 (neg_le_neg
    (level_le (.mk (SSet.opObjEquiv e) (SSet.δ_opObjEquiv _ _ _) (SSet.δ_opObjEquiv _ _ _))))⟩

/-- The map from the opposite of the nerve of the integers to the nerve that sends `n` to `-n`. -/
private noncomputable def reflection : intNerve.{u}.op ⟶ intNerve :=
  (HigherToposTheory.nervePosetHomEquiv _ _).symm reflectedLevel

private theorem level_reflection (k : intNerve.{u}.op _⦋0⦌) :
    level (reflection.app (op ⦋0⦌) k) = -level (SSet.opObjEquiv k) :=
  congrArg (fun f ↦ ULift.down (f.1 k))
    ((HigherToposTheory.nervePosetHomEquiv _ _).apply_symm_apply reflectedLevel.{u})

private noncomputable abbrev reflectionInv : intNerve.{u} ⟶ intNerve.{u}.op :=
  (SSet.opFunctorCompOpFunctorIso.app intNerve).inv ≫ opFunctor.map reflection

private theorem reflectionInv_comp_reflection : reflectionInv.{u} ≫ reflection = 𝟙 _ :=
  intNerve_hom_ext fun x ↦ by
    refine (level_reflection _).trans ((congrArg Neg.neg (level_reflection _)).trans ?_)
    exact neg_neg (level x)

private theorem mono_reflection : Mono reflection.{u} := by
  have : opFunctor.{u}.Faithful := SSet.opEquivalence.fullyFaithfulFunctor.faithful
  have : Mono reflectionInv.{u} := (SplitMono.mk _ reflectionInv_comp_reflection).mono
  have e : opFunctor.map reflection.{u} =
      (SSet.opFunctorCompOpFunctorIso.app intNerve).hom ≫ reflectionInv := by
    rw [Iso.hom_inv_id_assoc]
  exact opFunctor.mono_of_mono_map (e ▸ inferInstance)

/-- The isomorphism from the opposite of the nerve of the integers to the nerve that sends `n` to
`-n`. -/
noncomputable def intReflection : intNerve.{u}.op ≅ intNerve where
  hom := reflection
  inv := reflectionInv
  hom_inv_id := by
    have := mono_reflection
    rw [← cancel_mono reflection, Category.assoc, reflectionInv_comp_reflection, Category.comp_id,
      Category.id_comp]
  inv_hom_id := reflectionInv_comp_reflection

/-- The isomorphism `intReflection` sends the integer `n` to `-n`. -/
theorem intReflection_hom_app (n : ℤ) :
    intReflection.{u}.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (intVertex n)) = intVertex (-n) :=
  intVertex_ext (level_reflection _)

/-- The inverse of `intReflection` sends the integer `n` to `-n`. -/
theorem intReflection_inv_app (n : ℤ) :
    intReflection.{u}.inv.app (op ⦋0⦌) (intVertex n) = SSet.opObjEquiv.symm (intVertex (-n)) :=
  congrArg SSet.opObjEquiv.symm (intVertex_ext (level_reflection _))

/-- The inverse of `intReflection` sends the edge `m ≤ n` to the reversed edge `-n ≤ -m`. -/
theorem intArrow_comp_intReflection_inv {m n : ℤ} (h : m ≤ n) :
    intArrow m n h ≫ intReflection.{u}.inv = opEdgeMap (intArrow (-n) (-m) (neg_le_neg h)) := by
  rw [Iso.comp_inv_eq]
  refine intNerve_hom_ext fun x ↦ ?_
  refine Eq.trans ?_ (level_reflection _).symm
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  · exact (neg_neg m).symm
  · exact (neg_neg n).symm

end HigherAlgebra.Nerve
