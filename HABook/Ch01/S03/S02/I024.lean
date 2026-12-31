module

public import HASpec.Ch01.S03.S02.I024
import HigherAlgebra.DGCategory.ChainComplexesSimplicial
import HigherAlgebra.DoldKan.EnrichedFunctorEquivalence
import Mathlib.CategoryTheory.Idempotents.Biproducts

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DoldKan
open HigherAlgebra.DGCategory HigherAlgebra.Homology

universe v u

namespace HABook

/-- Higher Algebra, Remark 1.3.2.24. For every additive category the Dold–Kan functor induces a
fully faithful functor of homotopy coherent nerves. -/
theorem doldKanFullyFaithful : HASpec.doldKanFullyFaithful.{v, u} := by
  intro A _ _ _
  refine ⟨⟨Idempotents.Karoubi A, inferInstance, inferInstance,
    Idempotents.Karoubi.karoubi_hasFiniteBiproducts, Idempotents.toKaroubi A, inferInstance,
    inferInstance, inferInstance, inferInstance⟩, ?_⟩
  intro Map d comp ChGeZero res DK proj front back U top IsTrunc T i hi IsSimplicial
  have hi' M N : IsTruncation ((fullChainComplexDGCategory (nonnegative A)).Map M N) (T M N)
      (i M N) :=
    ⟨fun n x => ((hi M N).1 n x).trans (MappingComplex.moduleComplex_d_apply (by simp) _).symm,
      (hi M N).2.1, (hi M N).2.2.1, fun y => ((hi M N).2.2.2 y).trans
        (Eq.congr_left (MappingComplex.moduleComplex_d_apply (by simp) y)).symm⟩
  have hS (S : SimplicialCategory ChGeZero.FullSubcategory) θ :
      IsSimplicial S θ ↔ @IsChainSimplicial A _ _ (nonnegative A) T S i θ :=
    let _ : SimplicialCategory (nonnegative A).FullSubcategory := S
    ⟨fun h => ⟨fun M N f z => funext (h.1 M N f z), h.2⟩,
      fun h => ⟨fun M N f z => congrFun (h.vertex M N f z), h.comp⟩⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨S, θ, h⟩ := exists_simplicialCategory_chainComplexes hi'
    exact ⟨S, θ, (hS S θ).2 h⟩
  intro S θ h IsDK
  let _ : SimplicialCategory (nonnegative A).FullSubcategory := S
  have h' := (hS S θ).1 h
  have key φ : IsDK φ ↔ φ = fun M N => (enrichedFunctor (h'.model hi')).map M N := by
    exact doldKanFormula_iff hi' h' φ
  refine ⟨⟨_, (key _).2 rfl, fun φ => (key φ).1⟩, fun φ hφ => ?_⟩
  obtain rfl := (key φ).1 hφ
  let F := enrichedFunctor (h'.model hi')
  refine ⟨F.map_id, F.map_comp, ?_, ?_, inferInstance, ?_, ?_⟩
  · exact fun M N f => eHomEquiv_enrichedFunctor_chainModel hi' h' f
  · have := kanComplex_nonnegative_hom (h'.model hi')
    exact inferInstanceAs (SimplicialNerve (nonnegative A).FullSubcategory).Quasicategory
  · exact enrichedFunctor_map_mem_weakEquivalences _
  · exact isFullyFaithful_simplicialNerve_enrichedFunctor _

end HABook
