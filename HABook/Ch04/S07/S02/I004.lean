module

public import HASpec.Ch04.S07.S02.I004
import HigherAlgebra.Limits.SplitSimplicialColimits
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.UniversalColimits

open CategoryTheory SSet HigherToposTheory HASpec.BarrBeck

universe u

namespace HABook

-- Adapted from the ordinary client for Hub #6364.
/-- Change from the marked last point to the marked first point. -/
private noncomputable def changeEndpoint : EndpointSimplexCategory ⥤ NegInfSimplexCategory where
  obj a := ⟨a.size⟩
  map {a b} f := ⟨⟨fun i ↦ (f.val i.rev).rev, fun i j hij ↦ by
    rw [Fin.rev_le_rev]
    exact f.val.monotone (by rwa [Fin.rev_le_rev])⟩, by
      change (f.val (0 : Fin (a.size + 1)).rev).rev = 0
      rw [Fin.rev_zero, f.property, Fin.rev_last]⟩
  map_id a := by
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    exact Fin.rev_rev i
  map_comp {a b c} f g := by
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    change (g.val (f.val i.rev)).rev = (g.val (f.val i.rev).rev.rev).rev
    rw [Fin.rev_rev]

private theorem reversedInclusion :
    SimplexCategory.rev ⋙ EndpointSimplexCategory.ordinaryInclusion ⋙ changeEndpoint =
      NegInfSimplexCategory.inclusion := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro a b f
  change changeEndpoint.map (EndpointSimplexCategory.ordinaryInclusion.map
    (SimplexCategory.rev.map f)) = NegInfSimplexCategory.inclusion.map f
  apply Subtype.ext
  apply OrderHom.ext
  funext i
  change Fin (a.len + 1 + 1) at i
  induction i using Fin.cases with
  | zero => exact ((changeEndpoint.map
      (EndpointSimplexCategory.ordinaryInclusion.map (SimplexCategory.rev.map f))).property)
  | succ j =>
    change ((EndpointSimplexCategory.extendLast
      (Fin.castSuccOrderEmb.toOrderHom.comp (SimplexCategory.rev.map f).toOrderHom)).val
        j.succ.rev).rev = (f.toOrderHom j).succ
    rw [Fin.rev_succ, EndpointSimplexCategory.extendLast_castSucc]
    change ((SimplexCategory.rev.map f).toOrderHom j.rev).castSucc.rev = _
    rw [Fin.rev_castSucc, SimplexCategory.rev_map_apply, Fin.rev_rev, Fin.rev_rev]

/-- HA 4.7.2.4. Postcomposition preserves the splitting and every colimit
of the original diagram, by comparison with the cone from HTT 6.1.3.16. -/
public theorem splitSimplicialRealizations : HASpec.splitSimplicialRealizations.{u} := by
  intro C D _ _ F V h
  obtain ⟨W, rfl⟩ := h
  obtain ⟨c, hc, hcol, hpres⟩ :=
    HigherAlgebra.Limits.exists_absoluteColimit_of_reversedEndpointExtension
      NegInfSimplexCategory.inclusion changeEndpoint reversedInclusion W
  refine ⟨⟨W ≫ F, (Category.assoc _ _ _).symm⟩, ⟨c, hc, hcol⟩, ?_⟩
  intro q hq hlim
  have e := areHomotopic_of_isColimitDiagram_same_base hlim hcol (hq.trans hc.symm)
  exact (isColimitDiagram_iff_of_areHomotopic (e.comp_right F)).2 (hpres D F)

end HABook
