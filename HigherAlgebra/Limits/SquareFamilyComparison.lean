module

public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.UndercategoryLeftFibration

/-!
# Comparison maps for simplicial families of squares

Given a family of squares in C, take the limit of its cospan in Fun(T, C).
An edge to this limit in the overcategory gives a coherent comparison. Evaluation
at each parameter carries that edge to a map of cones on the evaluated cospan.
The dual construction uses cocones and starts at the chosen colimit.

In HA 1.4.2.12–15 this keeps the prescribed cospans or spans of the images of
suspension squares, including the maps between them.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {T C : SSet.{u}}

private theorem fixedBase {B Q : SSet.{u}} (i : B ⟶ Q)
    (s : T ⟶ (ihom Q).obj C) (ρ : Q ⟶ (ihom T).obj C)
    (h : i ≫ ρ = i ≫ swapFamily s) :
    i ▷ T ≫ uncurry (swapFamily ρ) = i ▷ T ≫ uncurry s := by
  have he : swapFamily ρ ≫ (pre i).app C = s ≫ (pre i).app C := by
    apply_fun swapFamily at h
    rwa [← swapFamily_swapFamily ρ, comp_swapFamily, comp_swapFamily,
      swapFamily_swapFamily, swapFamily_swapFamily] at h
  rw [← uncurry_pre_app, ← uncurry_pre_app, he]

private theorem evaluateCone {K X : SSet.{u}} (p : K ⟶ X)
    (c l : (simplicialOvercategory p) _⦋0⦌) (e : Edge c l) (f : X ⟶ C) :
    ∃ x y : (simplicialOvercategory (p ≫ f)) _⦋0⦌,
      (simplicialOvercategoryVertexEquiv (p ≫ f) x).val =
        (simplicialOvercategoryVertexEquiv p c).val ≫ f ∧
      (simplicialOvercategoryVertexEquiv (p ≫ f) y).val =
        (simplicialOvercategoryVertexEquiv p l).val ≫ f ∧
      ∃ d : Edge x y, SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm (e.map (simplicialOvercategoryProjection p)).edge ≫ f) =
        (d.map (simplicialOvercategoryProjection (p ≫ f))).edge := by
  refine ⟨_, _, simplicialOvercategoryVertexEquiv_postcomp p f c,
    simplicialOvercategoryVertexEquiv_postcomp p f l,
    e.map (simplicialOvercategoryPostcomp p f), ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom
    (congr_app (simplicialOvercategoryPostcomp_projection p f).symm (op ⦋1⦌)) e.edge

/-- Choose pullbacks coherently for a family of squares while retaining the
entire family of cospans. At each parameter the comparison arrow is projected
from a map from the original cone to the chosen limit. -/
theorem exists_pullbackFamily_comparison [C.Quasicategory]
    (s : T ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (h : ∀ t : T _⦋0⦌,
      let σ := (functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) t)
      ∃ q : simplicialLeftCone Λ[2, 2] ⟶ C,
        simplicialLeftConeDiagram.app Λ[2, 2] ≫ q =
          simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.hom ≫ σ ∧ IsLimitDiagram q) :
    let base := simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.{u}.hom
    ∃ (r : T ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
      (η : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C),
      base ▷ T ≫ uncurry r = base ▷ T ≫ uncurry s ∧
      ∀ t : T _⦋0⦌,
        let σ := (functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) t)
        let ρ := (functionSpaceVertexEquiv _ C).symm (r.app (op ⦋0⦌) t)
        let a := (functionSpaceVertexEquiv _ C).symm (η.app (op ⦋0⦌) t)
        let q := horn22LeftConeIsoSquare.hom ≫ σ
        let p := simplicialJoinInr Δ[0] _ ≫ q
        let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
        IsPullbackSquare ρ ∧ ∃ l, IsInfinityLimit p l ∧
          horn22LeftConeIsoSquare.hom ≫ ρ = (simplicialOvercategoryVertexEquiv p l).val ∧
          ∃ e : Edge c l,
            SSet.yonedaEquiv a = (e.map (simplicialOvercategoryProjection p)).edge := by
  intro base
  let q := horn22LeftConeIsoSquare.hom ≫ swapFamily s
  let p := simplicialJoinInr Δ[0] _ ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have pt (t : T _⦋0⦌) : ∃ d : simplicialLeftCone Λ[2, 2] ⟶ C,
      simplicialLeftConeDiagram.app Λ[2, 2] ≫ d = p ≫ evalAtVertex t C ∧ IsLimitDiagram d := by
    simpa only [p, q, Category.assoc, swapFamily_evaluation] using h t
  obtain ⟨d, hd, hlim, point⟩ := exists_pointwiseLimitDiagram p pt
  let l := (simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩
  have hl : IsInfinityLimit p l := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    simpa only [l, Equiv.apply_symm_apply] using hlim
  obtain ⟨e, hs, ht⟩ := LeanFormalizations.Quasicategories.IsFinal.exists_hom hl c
  let E : Edge c l := Edge.mk e hs ht
  let ρ := horn22LeftConeIsoSquare.inv ≫ d
  have hρ : horn22LeftConeIsoSquare.hom ≫ ρ = d := Iso.hom_inv_id_assoc _ _
  let a := SSet.yonedaEquiv.symm (E.map (simplicialOvercategoryProjection p)).edge
  refine ⟨swapFamily ρ, swapFamily a, fixedBase base s ρ ?_, ?_⟩
  · dsimp only [base]
    rw [Category.assoc, hρ, Category.assoc]
    exact hd
  · intro t
    have ev := evaluateCone p c l E (evalAtVertex t C)
    have hp : p ≫ evalAtVertex t C =
        simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.hom ≫
          swapFamily s ≫ evalAtVertex t C := by
      simp only [p, q, Category.assoc]
    rw [hp] at ev
    simp only [c, l, Equiv.apply_symm_apply, q, Category.assoc] at ev
    obtain ⟨x, y, hx, hy, he⟩ := ev
    rw [← swapFamily_evaluation s t, ← swapFamily_evaluation (swapFamily ρ) t,
      ← swapFamily_evaluation (swapFamily a) t, swapFamily_swapFamily, swapFamily_swapFamily]
    have hx' := congrArg (simplicialOvercategoryVertexEquiv _).symm
      (Subtype.ext hx : simplicialOvercategoryVertexEquiv _ x = ⟨_, rfl⟩)
    rw [Equiv.symm_apply_apply] at hx'
    subst x
    refine ⟨?_, y, ?_, ?_, ?_⟩
    · rw [IsPullbackSquare, ← Category.assoc, hρ]
      exact point t
    · rw [isInfinityLimit_iff_isLimitDiagram, hy]
      exact point t
    · rw [hy, ← Category.assoc, hρ]
    · exact he

private theorem evaluateCocone {K X : SSet.{u}} (p : K ⟶ X)
    (c l : (simplicialUndercategory p) _⦋0⦌) (e : Edge l c) (f : X ⟶ C) :
    ∃ x y : (simplicialUndercategory (p ≫ f)) _⦋0⦌,
      (simplicialUndercategoryVertexEquiv (p ≫ f) x).val =
        (simplicialUndercategoryVertexEquiv p c).val ≫ f ∧
      (simplicialUndercategoryVertexEquiv (p ≫ f) y).val =
        (simplicialUndercategoryVertexEquiv p l).val ≫ f ∧
      ∃ d : Edge y x, SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm (e.map (simplicialUndercategoryProjection p)).edge ≫ f) =
        (d.map (simplicialUndercategoryProjection (p ≫ f))).edge := by
  refine ⟨_, _, simplicialUndercategoryVertexEquiv_postcomp p f c,
    simplicialUndercategoryVertexEquiv_postcomp p f l,
    e.map (simplicialUndercategoryPostcomp p f), ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom
    (congr_app (simplicialUndercategoryChange_projection p (𝟙 K) f
      (Category.id_comp _)).symm (op ⦋1⦌)) e.edge

/-- Choose pushouts coherently for a family of squares while retaining the
entire family of spans. At each parameter the comparison arrow is projected
from a map from the chosen colimit to the original cocone. -/
theorem exists_pushoutFamily_comparison [C.Quasicategory]
    (s : T ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (h : ∀ t : T _⦋0⦌,
      let σ := (functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) t)
      ∃ q : simplicialRightCone Λ[2, 0] ⟶ C,
        simplicialRightConeDiagram.app Λ[2, 0] ≫ q =
          simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ σ ∧ IsColimitDiagram q) :
    let base := simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.{u}.hom
    ∃ (r : T ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
      (η : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C),
      base ▷ T ≫ uncurry r = base ▷ T ≫ uncurry s ∧
      ∀ t : T _⦋0⦌,
        let σ := (functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) t)
        let ρ := (functionSpaceVertexEquiv _ C).symm (r.app (op ⦋0⦌) t)
        let a := (functionSpaceVertexEquiv _ C).symm (η.app (op ⦋0⦌) t)
        let q := horn20RightConeIsoSquare.hom ≫ σ
        let p := simplicialJoinInl _ Δ[0] ≫ q
        let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
        IsPushoutSquare ρ ∧ ∃ l, IsInfinityColimit p l ∧
          horn20RightConeIsoSquare.hom ≫ ρ = (simplicialUndercategoryVertexEquiv p l).val ∧
          ∃ e : Edge l c,
            SSet.yonedaEquiv a = (e.map (simplicialUndercategoryProjection p)).edge := by
  intro base
  let q := horn20RightConeIsoSquare.hom ≫ swapFamily s
  let p := simplicialJoinInl _ Δ[0] ≫ q
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have pt (t : T _⦋0⦌) : ∃ d : simplicialRightCone Λ[2, 0] ⟶ C,
      simplicialRightConeDiagram.app Λ[2, 0] ≫ d = p ≫ evalAtVertex t C ∧ IsColimitDiagram d := by
    simpa only [p, q, Category.assoc, swapFamily_evaluation] using h t
  have ex : ∃ d : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ (ihom T).obj C,
      simplicialRightConeDiagram.app Λ[2, 0] ≫ d = p ∧ IsColimitDiagram d :=
    exists_colimitDiagram_functorSimplicialSet p pt
  obtain ⟨d, hd, hlim⟩ := ex
  have point : ∀ t, IsColimitDiagram (d ≫ evalAtVertex t C) :=
    (isColimitDiagram_functorSimplicialSet_iff d (by
      intro t
      obtain ⟨c, hc, hm⟩ := pt t
      exact ⟨c, hc.trans (congrArg (· ≫ evalAtVertex t C) hd.symm), hm⟩)).mp hlim
  let l := (simplicialUndercategoryVertexEquiv p).symm ⟨d, hd⟩
  have hl : IsInfinityColimit p l := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    simpa only [l, Equiv.apply_symm_apply] using hlim
  obtain ⟨e, hs, ht⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hl c
  let E : Edge l c := Edge.mk e hs ht
  let ρ := horn20RightConeIsoSquare.inv ≫ d
  have hρ : horn20RightConeIsoSquare.hom ≫ ρ = d := Iso.hom_inv_id_assoc _ _
  let a := SSet.yonedaEquiv.symm (E.map (simplicialUndercategoryProjection p)).edge
  refine ⟨swapFamily ρ, swapFamily a, fixedBase base s ρ ?_, ?_⟩
  · dsimp only [base]
    rw [Category.assoc, hρ, Category.assoc]
    exact hd
  · intro t
    have ev := evaluateCocone p c l E (evalAtVertex t C)
    have hp : p ≫ evalAtVertex t C =
        simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom ≫
          swapFamily s ≫ evalAtVertex t C := by
      simp only [p, q, Category.assoc]
    rw [hp] at ev
    simp only [c, l, Equiv.apply_symm_apply, q, Category.assoc] at ev
    obtain ⟨x, y, hx, hy, he⟩ := ev
    rw [← swapFamily_evaluation s t, ← swapFamily_evaluation (swapFamily ρ) t,
      ← swapFamily_evaluation (swapFamily a) t, swapFamily_swapFamily, swapFamily_swapFamily]
    have hx' := congrArg (simplicialUndercategoryVertexEquiv _).symm
      (Subtype.ext hx : simplicialUndercategoryVertexEquiv _ x = ⟨_, rfl⟩)
    rw [Equiv.symm_apply_apply] at hx'
    subst x
    refine ⟨?_, y, ?_, ?_, ?_⟩
    · rw [IsPushoutSquare, ← Category.assoc, hρ]
      exact point t
    · rw [isInfinityColimit_iff_isColimitDiagram, hy]
      exact point t
    · rw [hy, ← Category.assoc, hρ]
    · exact he

end HigherAlgebra.Limits
