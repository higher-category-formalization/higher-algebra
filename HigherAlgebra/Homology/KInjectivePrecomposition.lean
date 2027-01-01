module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import HigherAlgebra.Homology.CochainRegrading
import HigherAlgebra.Homology.HomComplexQuasiIso
import HigherAlgebra.Homology.HomotopyLifting

/-!
# Homotopy classes of chain maps to a K-injective complex

Let `Q` be a chain complex, indexed by the integers, that is K-injective after regrading. A
quasi-isomorphism `f : X ⟶ Y` induces a bijection from the homotopy classes of chain maps `Y ⟶ Q`
to the homotopy classes of chain maps `X ⟶ Q`. Surjectivity says that chain maps extend along `f`
up to homotopy. For injectivity we use cochains: if the difference of two chain maps becomes a
coboundary after composition with `f`, then it is a coboundary.
-/

public section

open CategoryTheory CochainComplex.HomComplex

namespace HigherAlgebra.Homology

variable {A : Type*} [Category* A] [Abelian A]

/-- Composition with a quasi-isomorphism `f : X ⟶ Y` is a bijection on homotopy classes of chain
maps to a complex that is K-injective after regrading. -/
theorem bijective_quotient_map_comp_of_isKInjective {X Y Q : ChainComplex A ℤ} (f : X ⟶ Y)
    [QuasiIso f] [((ChainComplex.cochainComplexEquivalence A).functor.obj Q).IsKInjective] :
    Function.Bijective fun g : (HomotopyCategory.quotient A (.down ℤ)).obj Y ⟶
      (HomotopyCategory.quotient A _).obj Q => (HomotopyCategory.quotient A _).map f ≫ g := by
  constructor
  · intro g g' h
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient A _).map_surjective g
    obtain ⟨g', rfl⟩ := (HomotopyCategory.quotient A _).map_surjective g'
    dsimp only at h
    rw [← Functor.map_comp, ← Functor.map_comp] at h
    obtain ⟨y, hy⟩ := (nonempty_homotopy_iff_exists_cochain _ _).1
      ⟨HomotopyCategory.homotopyOfEq _ _ h⟩
    obtain ⟨z, hz⟩ := exists_δ_eq_of_precomp
      ((ChainComplex.cochainComplexEquivalence A).functor.map f) (m := -1) (n := 0) (n' := 1)
      (by simp) (by simp)
      (Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map g) -
        Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map g')) (by simp) y
      (by simpa [Cochain.ofHom_comp, Cochain.comp_sub, sub_eq_iff_eq_add] using
        (eq_sub_of_add_eq hy.symm))
    exact HomotopyCategory.eq_of_homotopy _ _ ((nonempty_homotopy_iff_exists_cochain _ _).2
      ⟨z, by rw [hz, sub_add_cancel]⟩).some
  · intro g
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient A _).map_surjective g
    obtain ⟨g', ⟨h⟩⟩ := exists_homotopy_comp_of_isKInjective f g
    exact ⟨(HomotopyCategory.quotient A _).map g',
      ((HomotopyCategory.quotient A _).map_comp _ _).symm.trans
        (HomotopyCategory.eq_of_homotopy _ _ h)⟩

end HigherAlgebra.Homology
