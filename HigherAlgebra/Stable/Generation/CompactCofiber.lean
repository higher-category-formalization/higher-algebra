module

public import HigherAlgebra.Stable.FiberSequences
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.CompactPushouts
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers

/-!
# Compactness of cofibers

A zero object is the colimit of the empty diagram. The cofiber of a map
between κ-compact objects is therefore a pushout of three κ-compact objects.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsZero IsKappaSmall)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable.Generation

variable {C : SSet.{u + 1}} [C.Quasicategory] (hc : IsPresentableQuasicategory.{u, u + 1} C)
    (st : IsStable C) {κ : Cardinal.{u}} (hκ : κ.IsRegular)

include hc hκ in
private theorem compactZero {z : C _⦋0⦌} (hz : IsZero C z) :
    IsKappaCompactObject.{u + 1, u, u} κ z := by
  let K : SSet.{u + 1} := (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
  have hi : Limits.IsInitial K := Subcomplex.isInitialBot
  have small : IsKappaSmall K κ := hasCardinalLT_of_finite _ _ hκ.aleph0_le
  have col : IsColimitDiagram (SSet.const z : simplicialRightCone K ⟶ C) := by
    apply (isColimitDiagram_iff_isInitial_of_isInitial hi _).mpr
    erw [SSet.comp_const, SSet.yonedaEquiv_const]
    exact hz.1
  have filtered : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ :=
    ⟨inferInstance, hκ, fun _ d ↦ hc.2 d⟩
  have h := IsKappaCompactObject.of_isColimitDiagram_isKappaSmall.{u, u + 1, u}
    filtered small _ col (fun k ↦ k.2.elim)
  change IsKappaCompactObject.{u + 1, u, u} κ
    (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ SSet.const z)) at h
  rwa [SSet.comp_const, SSet.yonedaEquiv_const] at h

include hc st hκ in
/-- If the first two terms of a fiber sequence are κ-compact, so is the third. -/
public theorem compactCofiber {a x b : C _⦋0⦌} {f : Edge a x} {g : Edge x b}
    (h : HasFiberSequence f g) (ha : IsKappaCompactObject.{u + 1, u, u} κ a)
    (hx : IsKappaCompactObject.{u + 1, u, u} κ x) :
    IsKappaCompactObject.{u + 1, u, u} κ b := by
  obtain ⟨σ, _, _, _, hf, hs⟩ := h
  have hq := (st.isFiberSequence_iff_isCofiberSequence σ).mp hf
  have filtered : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ :=
    ⟨inferInstance, hκ, fun _ d ↦ hc.2 d⟩
  have base (k : (Λ[2, 0] : SSet.{u + 1}) _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} κ ((simplicialJoinInl _ Δ[0] ≫
        horn20RightConeIsoSquare.hom ≫ σ).app (op ⦋0⦌) k) := by
    rw [← Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply]
    rcases LocalMorphismClasses.horn20_base_vertex_cases k with e | e | e
    · rwa [e, hs.corners.1]
    · rwa [e, hs.corners.2.1]
    · rw [e]
      exact compactZero hc hκ hf.1
  have hb := IsColimitDiagram.isKappaCompactObject_pushout filtered hq.2 base
  erw [SSet.yonedaEquiv_comp, NatTrans.comp_app, ConcreteCategory.comp_apply] at hb
  rw [← hs.corners.2.2.2, ← LocalMorphismClasses.horn20RightConeIsoSquare_vertex]
  exact hb

end HigherAlgebra.Stable.Generation
