module

public import HASpec.Ch03.S01.S02.I004
import HigherAlgebra.Fibrations.HornExtensions
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

public section

open SSet HigherAlgebra.Fibrations
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)

universe u

namespace HABook

/-- Higher Algebra, Lemma 3.1.2.4. The coCartesian edges give a retraction of `C` onto its part over
the face without the vertex 1, and the extension is built from this retraction. -/
theorem horn32Extension : HASpec.horn32Extension.{u} := by
  intro C p _ h
  obtain ⟨C', hC', i, p', P, hi⟩ := exists_quasicategory_horn_extension p fun x hx ↦ by
    obtain ⟨f, hf, hf', hfc⟩ := h x (stdSimplex.obj₀Equiv.injective
      (hx.trans (Equiv.apply_symm_apply _ _).symm))
    exact ⟨f, hf, (congrArg _ hf').trans (Equiv.apply_symm_apply _ _), hfc⟩
  exact ⟨C', hC', i, p', P, IsCategoricalEquivalence.of_categoricalEquivalences i hi⟩

end HABook
