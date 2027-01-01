module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Localization
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import HigherAlgebra.GrothendieckAbelian.InjectiveModelStructure
import HigherAlgebra.Homology.HomotopyLifting
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.KInjectivePrecomposition

/-!
# Quasi-isomorphisms and fibrant complexes in the homotopy category

Let `A` be a Grothendieck abelian category. A chain complex `Q` is fibrant in the injective model
structure if `Q ⟶ 0` has the right lifting property for all monomorphisms that are
quasi-isomorphisms. We show that a chain map `f : X ⟶ Y` is a quasi-isomorphism if and only if
composition with `f` is a bijection on homotopy classes of chain maps to every fibrant complex.

Fibrant complexes are K-injective, so a quasi-isomorphism has this property. For the converse, both
`X` and `Y` have a quasi-isomorphism to a fibrant complex. Up to homotopy `f` extends to a map
between these two complexes. This map has the same property, so it is a homotopy equivalence. Hence
`f` is a quasi-isomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra HigherAlgebra.Homology
open scoped ZeroObject

universe w v u

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- Every chain complex in a Grothendieck abelian category has a monomorphic quasi-isomorphism to a
complex that is fibrant in the injective model structure. -/
theorem exists_quasiIso_rlp (X : ChainComplex A ℤ) :
    ∃ (Q : ChainComplex A ℤ) (f : X ⟶ Q), Mono f ∧ QuasiIso f ∧
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : Q ⟶ 0) := by
  obtain ⟨_, hcof, hweq, hfib, -, -⟩ :=
    exists_injectiveModelStructure.{w} A (c := .down ℤ) (fun n => ⟨n + 1, by simp⟩)
  let d := MorphismProperty.factorizationData
    (trivialCofibrations (ChainComplex A ℤ)) (fibrations (ChainComplex A ℤ)) (0 : X ⟶ 0)
  exact ⟨d.Z, d.i, hcof.le _ d.hi.1, hweq.le _ d.hi.2,
    (isZero_zero _).eq_of_tgt d.p 0 ▸ hfib.le _ d.hp⟩

/-- Let `P` be the property of being fibrant in the injective model structure, for objects of the
homotopy category of chain complexes. A chain map is a quasi-isomorphism if and only if its homotopy
class is local for `P`. -/
theorem isLocal_quotient_map_iff_quasiIso
    {P : ObjectProperty (HomotopyCategory A (.down ℤ))}
    (hP : ∀ Q : ChainComplex A ℤ, P ((HomotopyCategory.quotient A _).obj Q) ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : Q ⟶ 0)) {X Y : ChainComplex A ℤ} (f : X ⟶ Y) :
    P.isLocal ((HomotopyCategory.quotient A _).map f) ↔ QuasiIso f := by
  have key {X Y : ChainComplex A ℤ} (f : X ⟶ Y) (hf : QuasiIso f) :
      P.isLocal ((HomotopyCategory.quotient A _).map f) := by
    intro Z hZ
    obtain ⟨Q, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
    have := isKInjective_cochainComplex_of_rlp ((hP Q).1 hZ)
    exact bijective_quotient_map_comp_of_isKInjective f
  refine ⟨fun hf => ?_, key f⟩
  obtain ⟨X', i, -, hi, hX'⟩ := exists_quasiIso_rlp.{w} X
  obtain ⟨Y', j, -, hj, hY'⟩ := exists_quasiIso_rlp.{w} Y
  have := isKInjective_cochainComplex_of_rlp hY'
  obtain ⟨g, ⟨h⟩⟩ := exists_homotopy_comp_of_isKInjective i (f ≫ j)
  have hq : (HomotopyCategory.quotient A _).map i ≫ (HomotopyCategory.quotient A _).map g =
      (HomotopyCategory.quotient A _).map f ≫ (HomotopyCategory.quotient A _).map j := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact HomotopyCategory.eq_of_homotopy _ _ h
  have hg : IsIso ((HomotopyCategory.quotient A _).map g) := by
    refine (P.isLocal_iff_isIso _ ((hP _).2 hX') ((hP _).2 hY')).1 ?_
    exact P.isLocal.of_precomp _ _ (key i hi) (hq ▸ P.isLocal.comp_mem _ _ hf (key j hj))
  have hg' : QuasiIso g := (HomotopyCategory.quotient_map_mem_quasiIso_iff g).1 fun _ =>
    inferInstance
  have : QuasiIso (f ≫ j) := (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 (by
    rw [Functor.map_comp, ← hq, ← Functor.map_comp]
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
      (inferInstanceAs (QuasiIso (i ≫ g))))
  exact quasiIso_of_comp_right f j

end HigherAlgebra.GrothendieckAbelian
