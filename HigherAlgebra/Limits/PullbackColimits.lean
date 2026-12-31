module

public import HigherToposTheory.Chapter5.HomotopyPullbackColimits

/-!
# Colimits of individual diagrams in homotopy pullbacks

In a tower, a transition functor may preserve the colimit of the diagram at hand
without preserving every colimit of that shape. We use the square of undercategories
at the given diagram to keep the hypotheses local.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

/-- The argument of HTT Lemma 5.4.5.5 (`IsJoyalHomotopyCartesian.colimits`) for a single
diagram. If the two projections of `f` have colimits and the maps to the base preserve
those colimits, then `f` has a colimit and the projections jointly detect its colimit cones. -/
theorem colimitDiagrams_homotopyPullback
    {P X B Y : SSet.{u}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q) {K : SSet.{u}} (f : K ⟶ P)
    (hX : ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = f ≫ a ∧ IsColimitDiagram c)
    (hB : ∃ c : simplicialRightCone K ⟶ B,
      simplicialRightConeDiagram.app K ≫ c = f ≫ b ∧ IsColimitDiagram c)
    (hp : ∀ c : simplicialRightCone K ⟶ X, simplicialRightConeDiagram.app K ≫ c = f ≫ a →
      IsColimitDiagram c → IsColimitDiagram (c ≫ p))
    (hq : ∀ c : simplicialRightCone K ⟶ B, simplicialRightConeDiagram.app K ≫ c = f ≫ b →
      IsColimitDiagram c → IsColimitDiagram (c ≫ q)) :
    (∃ c : simplicialRightCone K ⟶ P,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c) ∧
    (∀ c : simplicialRightCone K ⟶ P, simplicialRightConeDiagram.app K ≫ c = f →
      (IsColimitDiagram c ↔ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b))) := by
  have initial {C : SSet.{u}} (g : K ⟶ C) :
      (∃ c : simplicialRightCone K ⟶ C,
        simplicialRightConeDiagram.app K ≫ c = g ∧ IsColimitDiagram c) ↔
        ∃ v, IsInitial (simplicialUndercategory g) v := by
    constructor
    · rintro ⟨c, rfl, hc⟩
      exact ⟨_, hc⟩
    · rintro ⟨v, hv⟩
      exact ⟨_, (simplicialUndercategoryVertexEquiv g v).property,
        (isInfinityColimit_iff_isColimitDiagram g v).1 hv⟩
  let := quasicategory_simplicialUndercategory f
  let := quasicategory_simplicialUndercategory (f ≫ a)
  let := quasicategory_simplicialUndercategory (f ≫ b)
  let := quasicategory_simplicialUndercategory ((f ≫ a) ≫ p)
  have preserves {C : SSet.{u}} (g : K ⟶ C) (r : C ⟶ Y) {d : K ⟶ Y} (e : g ≫ r = d)
      (hr : ∀ c : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ c = g →
        IsColimitDiagram c → IsColimitDiagram (c ≫ r)) :
      PreservesInitialObjects (simplicialUndercategoryPostcompTo g r e) := by
    intro v hv
    apply (isInfinityColimit_iff_isColimitDiagram _ _).2
    rw [simplicialUndercategoryVertexEquiv_postcompTo]
    exact hr _ (simplicialUndercategoryVertexEquiv g v).property
      ((isInfinityColimit_iff_isColimitDiagram g v).1 hv)
  have hp' := preserves (f ≫ a) p rfl hp
  rw [simplicialUndercategoryPostcompTo_rfl] at hp'
  obtain ⟨detect, existsInitial⟩ := (sq.undercategory f).initialObjects
    ((initial _).1 hX) ((initial _).1 hB) hp' (preserves (f ≫ b) q _ hq)
  refine ⟨(initial f).2 existsInitial, fun c hc ↦ ?_⟩
  let v := (simplicialUndercategoryVertexEquiv f).symm ⟨c, hc⟩
  have h := detect v
  change IsInfinityColimit f v ↔
    IsInfinityColimit (f ≫ a) ((simplicialUndercategoryPostcomp f a).app (op ⦋0⦌) v) ∧
    IsInfinityColimit (f ≫ b) ((simplicialUndercategoryPostcomp f b).app (op ⦋0⦌) v) at h
  simpa only [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp,
    v, Equiv.apply_symm_apply] using h

end HigherAlgebra.Limits
