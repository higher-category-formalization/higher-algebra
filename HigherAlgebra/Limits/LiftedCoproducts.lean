module

public import HigherToposTheory.Chapter4.KappaSmallColimits
public import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape
import HigherToposTheory.Chapter7.SmallProObjects

/-!
# Testing colimit preservation out of a universe lift

For a functor defined on the universe lift of a quasicategory, the coproduct
test in HTT 4.4.2.7 can be performed on coproduct cones in the original
category. This keeps the same cardinal bound even when the target, such as
the category of large spectra, lies in the next universe.
-/

open CategoryTheory SSet HigherToposTheory HigherToposTheory.IndAmbient
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits isKappaSmall_ulift_iff)

universe u

namespace HigherAlgebra.Limits

/-- Let `C` admit κ-small colimits. A pushout-preserving functor from the
universe lift of `C` preserves κ-small colimits iff it takes the lifts of
κ-small coproduct diagrams of `C` to colimit diagrams. -/
public theorem preservesKappaSmallColimits_iff_preservesLiftedCoproducts
    {C : SSet.{u}} {D : SSet.{u + 1}} [D.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsKappaClosed C κ) {F : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D}
    (hp : PreservesPushouts F) :
    PreservesKappaSmallColimits F κ ↔
      ∀ (I : Type u), HasCardinalLT I κ →
        ∀ q : simplicialRightCone (nerve (Discrete I)) ⟶ C,
          IsCoproductDiagram q → IsColimitDiagram (liftCone.{u, u + 1} q ≫ F) := by
  let : C.Quasicategory := hC.quasicategory
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory := hC.uliftFunctor.quasicategory
  constructor
  · intro hf I hI q hq
    exact (preservesKappaSmallColimits_iff_isColimitDiagram F κ).1 hf
      ((isKappaSmall_ulift_iff _ κ).2 (hasCardinalLT_discreteNerve_nonDegenerate hI))
      _ ((isColimitDiagram_liftCone_iff q).2 hq)
  · intro h
    refine (preservesKappaSmallColimits_iff_preservesPushouts_and_preservesKappaSmallCoproducts
      hC.uliftFunctor F).2 ⟨hp, ?_⟩
    intro A hA c hc
    -- Shrink only the index. The entire reindexed cone then descends.
    let : Small.{u} A := hA.small
    let e := equivShrink.{u} A
    let j := FiniteAlexandrovSheafShape.uliftNerveIso
      (Discrete.equivalence e).inverse (Discrete.equivalence e).functor
      (Discrete.functor_ext fun i => Discrete.ext (e.apply_symm_apply i))
      (Discrete.functor_ext fun a => Discrete.ext (e.symm_apply_apply a))
    let q := descendCone.{u, u + 1} (simplicialRightConeFunctor.map j.hom ≫ c)
    have hq : liftCone.{u, u + 1} q = simplicialRightConeFunctor.map j.hom ≫ c :=
      liftCone_descendCone _
    have hcol : IsColimitDiagram q := (isColimitDiagram_liftCone_iff.{u, u + 1} q).1
      (hq.symm ▸ (isColimitDiagram_restrict_iff (isCofinal_of_isIso j.hom) c).1 hc)
    have hF := h _ ((hasCardinalLT_iff_of_equiv e κ).1 hA) q hcol
    erw [hq, Category.assoc] at hF
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso j.hom) (c ≫ F)).2 hF

end HigherAlgebra.Limits
