module

public import HigherAlgebra.DoldKan.Normalization

/-!
# Normalizations and additive functors

Let `L` be a normalization of a simplicial object `X`, and let `G` be an additive functor. Then the
image of `L` under `G` is a normalization of the simplicial object `X ⋙ G`, and the inclusion of the
image is the image of the inclusion.
-/

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial

namespace HigherAlgebra.DoldKan.Normalization

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  {X : SimplicialObject C} {L : ChainComplex C ℕ}

/-- An additive functor sends a normalization of `X` to a normalization of `X ⋙ G`. -/
theorem exists_map_functor (s : Normalization X L) (G : C ⥤ D) [G.Additive] :
    ∃ t : Normalization (((SimplicialObject.whiskering C D).obj G).obj X)
      ((G.mapHomologicalComplex _).obj L), ∀ n, t.i.f n = G.map (s.i.f n) := by
  refine (exists_i_f_eq_iff _).2 ⟨?_, fun n ↦ ⟨?_, fun Z φ ↦ ⟨?_, fun h ↦ ?_⟩⟩, fun n ↦ ?_⟩
  · have := s.isIso_i_f_zero
    exact G.map_isIso _
  · exact ((SplitMono.mk (s.r.f (n + 1)) (s.i_f_r_f _)).map G).mono
  · rintro ⟨g, rfl⟩ i
    have h := congrArg G.map (s.i_f_δ_succ n i)
    rw [G.map_comp, G.map_zero] at h
    exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) h).trans Limits.comp_zero)
  · refine ⟨φ ≫ G.map (s.r.f (n + 1)), ?_⟩
    rw [Category.assoc, ← G.map_comp, s.r_f_i_f, ← map_PInfty_f]
    exact (comp_PInfty_f_eq_self_iff φ).2 h
  · have h := congrArg G.map (s.d_i_f n)
    rwa [G.map_comp, G.map_comp] at h

end HigherAlgebra.DoldKan.Normalization
