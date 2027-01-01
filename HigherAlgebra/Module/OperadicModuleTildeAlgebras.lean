module

import HigherAlgebra.Operad.BifunctorEdges

public import HigherAlgebra.Module.OperadicModuleTildeAlgebras.CommaFibers
import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.CommaFibers
import all HigherAlgebra.Module.OperadicModuleTildeAlgebras.RightKanCylinder
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import all HigherAlgebra.Operad.InertFactorizations
import HigherAlgebra.Quasicategories.Triangles
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.LeftKanCylinder
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.RelativeLimitFinality
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherAlgebra.AdjointableDiagrams.CylinderComma
import HigherAlgebra.Quasicategory.DiscreteCommaLimits
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherAlgebra.AdjointableDiagrams.CylinderRightKan

/-!
# Algebras in the operadic module category

For HA 3.4.1.3 the first restriction from the Cartesian cylinder has a canonical
section which is a categorical equivalence. Here the second restriction is shown
to be a trivial Kan fibration by the pointwise relative right Kan criterion.
The two tests on each cofinal square detect exactly the inert coordinates in the
complement and in the image of the semi-inert operation.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (intervalMax trivialKanFibrations fullSubcategory overMappingSpaceHomEquiv
  horn22LeftConeIsoSquare simplicialLeftConeFunctor IsEquivalenceEdge nerveEdge)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.CartesianIntervalCorrespondence (crossEdgeOver)
open HigherToposTheory.PullbackStableSaturation (IsCompositeTriangle)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareTopEdge squareLeftEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsLeftCofinal IsInitial)
open scoped CategoryTheory.Prod Simplicial

open CategoryTheory HigherAlgebra HigherAlgebra.Operad SSet
open HigherAlgebra.Quasicategories (IsTriangle isTriangle_iff_homMk)
open HigherToposTheory (IsEquivalenceEdge)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.PullbackStableSaturation (IsCompositeTriangle)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge)
open HigherToposTheory.CartesianIntervalCorrespondence (correspondence targetOver
  probeEquiv_targetOver probeEquiv_ext sourceOver probeEquiv_sourceOver crossEdgeOver
  associatedRightCylinder associatedRightCylinder_edge)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
universe u

namespace HigherAlgebra.Module.OperadicModuleTildeAlgebras

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

private theorem mapTriangle {A B : SSet.{u}} {e f g : (Δ[1] : SSet.{u}) ⟶ A}
    (h : IsCompositeTriangle e f g) (F : A ⟶ B) : IsCompositeTriangle (e ≫ F) (f ≫ F) (g ≫ F) := by
  obtain ⟨s, h₂, h₀, h₁⟩ := h
  exact ⟨s ≫ F, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) h₂),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) h₀),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) h₁)⟩

section
variable {C : SSet.{u}} [C.Quasicategory] {p : C ⟶ FinitePointed.nerve.{u}}
  {f v g d a : (Δ[1] : SSet.{u}) ⟶ C}

/-- Transfer an inert edge across an equivalence, preserving a given composite. -/
private theorem transferInertAcrossEquivalence (T : IsCompositeTriangle f v g)
    (U : IsCompositeTriangle f d a) (hv : IsEquivalenceEdge v) (hd : IsInertEdge p d) :
    ∃ k, IsCompositeTriangle v k d ∧ IsCompositeTriangle g k a ∧ IsInertEdge p k := by
  obtain ⟨x, y, z, b, e, c, rfl, rfl, rfl, ⟨t⟩⟩ := IsTriangle.exists_edges T
  obtain ⟨x', y', w, b', l, m, hb, rfl, rfl, ⟨s⟩⟩ := IsTriangle.exists_edges U
  have hb' : b'.edge = b.edge := SSet.yonedaEquiv.symm.injective hb
  obtain rfl : x' = x := b'.src_eq.symm.trans ((congrArg (C.δ 1) hb').trans b.src_eq)
  obtain rfl : y' = y := b'.tgt_eq.symm.trans ((congrArg (C.δ 0) hb').trans b.tgt_eq)
  obtain rfl : b' = b := Edge.ext hb'
  have : IsIso (homMk e) := (isEquivalenceEdge_edge_iff _).1 hv
  obtain ⟨k, hk⟩ : ∃ k : Edge z w, homMk k = inv (homMk e) ≫ homMk l :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (inv (homMk e) ≫ homMk l)
  have h₁ : homMk e ≫ homMk k = homMk l := by rw [hk, IsIso.hom_inv_id_assoc]
  have h₂ : homMk c ≫ homMk k = homMk m := by
    rw [← HomotopyCategory.homMk_comp_homMk t, Category.assoc, h₁]
    exact HomotopyCategory.homMk_comp_homMk s
  have htri := isTriangle_iff_homMk.2 h₁
  refine ⟨SSet.yonedaEquiv.symm k.edge, htri, isTriangle_iff_homMk.2 h₂, ?_⟩
  obtain ⟨σ, h₂, h₀, h₁⟩ := htri
  erw [← h₀]
  exact inertTriangle p σ (h₂.symm ▸ isInertEdge_of_isEquivalenceEdge hv) (h₁.symm ▸ hd)

/-- An edge is inert if its postcomposition with an equivalence is inert. -/
private theorem inertFirstOfEquivalentSecond (T : IsCompositeTriangle f v g)
    (hv : IsEquivalenceEdge v) (hg : IsInertEdge p g) : IsInertEdge p f := by
  obtain ⟨k, _, ⟨σ, h₂, h₀, h₁⟩, hk⟩ :=
    transferInertAcrossEquivalence T (HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle.id_right f) hv
      (HigherAlgebra.Operad.isInertEdge_const p _)
  rw [← h₁]
  exact isInertEdge_of_simplex σ (h₂.symm ▸ hg) (h₀.symm ▸ hk)
end

section
variable (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
omit [O.Quasicategory] in
private theorem isOperadMap_endpoint_source (F : M γO ⟶ C) (hF : F ≫ q = πM_O γO)
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u}))
    (hEq : ∀ y, IsEquivalenceEdge ((crossEdgeOver γO y).left ≫ F))
    (hAlg : endpointAlgebras r q (i₁M γO ≫ F)) (t : Fin 2) :
    IsOperadMap r (q ≫ r) ((lift (𝟙 O) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ γO) ≫
      i₀M γO ≫ F) := by
  have h : IsOperadMap r (q ≫ r)
      (lift (𝟙 O) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ i₁M γO ≫ F) := by
    fin_cases t
    · exact hAlg.1
    · exact hAlg.2
  rw [Category.assoc]
  refine ⟨?_, (isOperadMap_cross_iff γO F hF hγ₁ hEq _).1 h⟩
  rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc F, hF]
  dsimp only [πM_O]
  rw [Category.assoc (rM γO), ← Category.assoc (i₀M γO), i₀M_rM, Category.id_comp,
    ← Category.assoc γO, hγ₁, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
end

private theorem triangleAfterConstant {A : Type u} [SmallCategory A]
    {x : (nerve A) _⦋0⦌} {f g : (Δ[1] : SSet.{u}) ⟶ nerve A}
    (h : IsCompositeTriangle (SSet.const x) f g) : f = g := by
  have h' := HigherToposTheory.PullbackStableSaturation.IsCompositeTriangle.id_left f
  have hx := h.middle_eq.trans h'.middle_eq.symm
  rw [SSet.comp_const, SSet.comp_const] at hx
  have hv := congrArg SSet.yonedaEquiv hx
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hv
  obtain ⟨σ, ha, hb, hc⟩ := h
  obtain ⟨τ, ha', hb', hc'⟩ := h'
  rw [hv] at ha
  rw [← hc', ← hc, nerveTriangleExt (hb.trans hb'.symm) (ha.trans ha'.symm)]

omit [C.Quasicategory] in
private theorem projectedLegFactor
    {j : O ⟶ (KO r : SSet.{u})} (hj : j ≫ e₁ r = 𝟙 O)
    {H : (KO r : SSet.{u}) ⟶ C} (hP : IsOperadMap r (q ≫ r) (j ≫ H))
    {X : (KO r : SSet.{u}) _⦋0⦌} {Y Z : O _⦋0⦌}
    {a : Edge X (j.app (op ⦋0⦌) Y)} (ha : IsInitial _ (underPullbackVertex j a))
    (ha' : IsInertEdge r (SSet.yonedaEquiv.symm a.edge ≫ e₁ r))
    {b : Edge X (j.app (op ⦋0⦌) Z)}
    (hb : IsInertEdge r (SSet.yonedaEquiv.symm b.edge ≫ e₁ r)) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ C, IsInertEdge (q ≫ r) d ∧
      IsCompositeTriangle (SSet.yonedaEquiv.symm a.edge ≫ H) d
        (SSet.yonedaEquiv.symm b.edge ≫ H) := by
  obtain ⟨d, T⟩ := factorThroughInitial ha b
  have hd : IsInertEdge r (SSet.yonedaEquiv.symm d.edge) := by
    have U := mapTriangle T (e₁ r)
    rw [Category.assoc, hj, Category.comp_id] at U
    obtain ⟨σ, ha'', hd, hb'⟩ := U
    rw [← hd]
    exact HigherAlgebra.Operad.inertTriangle r σ (ha''.symm ▸ ha') (hb'.symm ▸ hb)
  refine ⟨_, ?_, mapTriangle T H⟩
  rw [Category.assoc]
  exact hP.2 _ hd

omit [O.Quasicategory] in
private theorem projectedInert
    {N : FinitePointed.{u}} {i : ULift.{u} (Fin N.arity)}
    {f v g a : (Δ[1] : SSet.{u}) ⟶ C}
    (T : IsCompositeTriangle f v g) (hv : IsEquivalenceEdge v)
    (hf : ∃ x, f ≫ q ≫ r = SSet.const x) (hv' : ∃ y, v ≫ q ≫ r = SSet.const y)
    (ha : a ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i))
    (hfac : ∃ d, IsInertEdge (q ≫ r) d ∧ IsCompositeTriangle f d a)
    (hpass : ∀ d, stdSimplex.δ 1 ≫ d = stdSimplex.δ 0 ≫ g →
        IsInertEdge (q ≫ r) d → d ≫ q ≫ r = nerveEdge (FinitePointed.ρ N i) →
        IsCompositeTriangle g d a → IsInertEdge (q ≫ r) a) :
    IsInertEdge (q ≫ r) a := by
  obtain ⟨d, hd, U⟩ := hfac
  obtain ⟨k, hk, hka, hk'⟩ := transferInertAcrossEquivalence T U hv hd
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hv'
  have Uk := mapTriangle hk (q ≫ r)
  have Ud := mapTriangle U (q ≫ r)
  rw [hy] at Uk
  rw [hx] at Ud
  exact hpass k hka.middle_eq.symm hk'
    ((triangleAfterConstant Uk).trans ((triangleAfterConstant Ud).trans ha)) hka

private theorem rightLimitAtSource [InnerFibration q]
    (hr : IsInfinityOperad r) (hs : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hPt : IsPointed O)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u}))
    (F : M γO ⟶ C) (hF : F ≫ q = πM_O γO)
    (hp : endpointAlgebras r q (i₁M γO ≫ F))
    (hAlg : cylinderAlgebras γO q F) (X : (KO r : SSet.{u}) _⦋0⦌) :
    IsRelativeLimitDiagram q (inducedRightCommaCone (P₁ γO) F ((i₀M γO).app (op ⦋0⦌) X)) := by
  obtain ⟨Y, βt, hβt, hβ, hβr, hβKO⟩ := exists_initial_fiber_zero hr hPt sSec hsSec γO hγO X
  obtain ⟨γt, hγt, hγ⟩ := exists_initial_fiber_one sSec hsSec γO hγO X
  obtain ⟨c, g, hc, hR, hb, ht, hl, htri, htri', _⟩ :=
    exists_cofinalCommaSquare γO X βt hβt γt hγt
  let z := (i₀M γO).app (op ⦋0⦌) X
  let S := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫ rightCommaCone (P₁ γO) z
  have ht' : squareTopEdge S ≫ πM_O γO = SSet.yonedaEquiv.symm βt.edge ≫ e₁ r := by
    rw [πM_O, ← Category.assoc, ht]
  have hl' : squareLeftEdge S ≫ πM_O γO = SSet.const ((e₁ r).app (op ⦋0⦌) X) := by
    rw [πM_O, ← Category.assoc, hl]
    exact hγ
  have hr' : squareRightEdge S ≫ πM_O γO = SSet.const Y := by
    rw [hR, Category.assoc, πM_O, ← Category.assoc (i₁M γO), i₁M_rM, hγ₁,
      CartesianMonoidalCategory.lift_fst]
  rw [← ht'] at hβ hβr
  refine (squareLimitCriterion hr hs hq hF hγ₁ hp.2 z c hc _ _ _ (isInert_semiInertPushoutMap _)
    _ _ g hl' hr' hβ hβr hb).2 ⟨?_, ?_⟩
  · have htF := mapTriangle htri F
    apply projectionTriangleInert htF
    · rw [Category.assoc]
      exact hAlg.2 _ hβKO
    exact isInertEdge_of_isEquivalenceEdge
      ((isPointwiseRelativeLeftKanExtension_P₀_iff γO hF).1 hAlg.1 (Y, v0))
  · obtain ⟨hα, hsemi⟩ := semiInertData X
    exact cylinderLeftProjection hr γO (gammaOne_diagonal sSec hsSec γO hγO)
      F hF hAlg X hα hsemi γt hγ _ htri'

private theorem pointwiseRightOfCylinder [InnerFibration q]
    (hr : IsInfinityOperad r) (hs : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hPt : IsPointed O)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u}))
    (F : M γO ⟶ C) (hF : F ≫ q = πM_O γO)
    (hp : endpointAlgebras r q (i₁M γO ≫ F))
    (hAlg : cylinderAlgebras γO q F) :
    IsPointwiseRelativeRightKanExtension (P₁ γO)
      ((fullSubcategory (M γO) (P₁ γO)).ι ≫ F) q (πM_O γO) F := by
  refine ⟨rfl, hF, fun x ↦ ?_⟩
  by_cases hx : P₁ γO (vertexAt x 0)
  · exact isRelativeLimitDiagram_inducedRightCommaCone_of_included _ _ _ _ hx
  · let x' : OutsideVertex (P₁ γO) := ⟨x, hx⟩
    have hx₀ := HigherAlgebra.AdjointableDiagrams.CartesianCylinder.projection_eq_zero
      γO x'.val x'.property
    let y : (fullSubcategory (M γO) (P₀ γO) : SSet.{u}) _⦋0⦌ :=
      ⟨x'.val, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 hx₀⟩
    have hy : (i₀M γO).app (op ⦋0⦌) ((M₀Iso γO).hom.app (op ⦋0⦌) y) = x'.val := by
      have h : (M₀Iso γO).hom ≫ i₀M γO = (fullSubcategory (M γO) (P₀ γO)).ι := by
        have hinv : (M₀Iso γO).inv ≫ (fullSubcategory (M γO) (P₀ γO)).ι = i₀M γO := by
          dsimp only [M₀Iso]
          exact Subcomplex.lift_ι _ _
        rw [← hinv, Iso.hom_inv_id_assoc]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y
    change IsRelativeLimitDiagram q (inducedRightCommaCone (P₁ γO) F x'.val)
    rw [← hy]
    exact rightLimitAtSource hr hs hq hPt sSec hsSec γO hγO hγ₁ F hF hp hAlg _

set_option maxHeartbeats 600000 in
private theorem cylinderOfPointwiseRight [InnerFibration q]
    (hr : IsInfinityOperad r) (hs : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hPt : IsPointed O)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u}))
    (F : M γO ⟶ C) (hF : F ≫ q = πM_O γO)
    (hp : endpointAlgebras r q (i₁M γO ≫ F))
    (hKan : IsPointwiseRelativeRightKanExtension (P₁ γO)
      ((fullSubcategory (M γO) (P₁ γO)).ι ≫ F) q (πM_O γO) F) :
    cylinderAlgebras γO q F := by
  have hcross := crossEdges_of_commaSides hr hs hPt sSec hsSec γO hγO hγ₁
    (exists_cofinalCommaSquare γO) F hF (fun z c hc N K β hβ x y g hl hr' ht htr hb ↦
      (squareLimitCriterion hr hs hq hF hγ₁ hp.2 z c hc N K β hβ x y g hl hr' ht htr hb).1
        (hKan.pointwise z))
  refine ⟨(isPointwiseRelativeLeftKanExtension_P₀_iff γO hF).2 hcross, ?_⟩
  let H := i₀M γO ≫ F
  have hH : H ≫ q = e₁ r := by
    dsimp only [H]
    rw [Category.assoc, hF, πM_O, ← Category.assoc, i₀M_rM, Category.id_comp]
  have he := isOperadMap_endpoint_source γO F hF hγ₁ hcross hp
  have heval (t : Fin 2) :
      (lift (𝟙 O) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ γO) ≫ e₁ r = 𝟙 O := by
    rw [Category.assoc, hγ₁, CartesianMonoidalCategory.lift_fst]
  refine inertByCoordinates hs H hH γO
    (fun X _ hX i ↦ exists_inertCoordinate hr hPt sSec hsSec γO hγO hγ₁ X hX i) ?_
  intro t X Z N i a ha ha'
  let α := ComposableArrows.arrowEquiv
    (r.app (op ⦋1⦌) (SSet.yonedaEquiv ((functionSpaceVertexEquiv Δ[1] O).symm X.1)))
  obtain ⟨hα, hsemi⟩ := semiInertData X
  have hX := over_source_of_vertex a
    (b := FinitePointed.ρ N i) ((Category.assoc _ _ _).trans ha')
  obtain rfl : N = α.right := congrArg
    (fun s : ComposableArrows FinitePointed.{u} 0 ↦ s.obj 0)
    (hX.symm.trans (targetOverProjection hα))
  obtain ⟨Y, βt, hβt, hβ, hβr, _⟩ := exists_initial_fiber_zero hr hPt sSec hsSec γO hγO X
  obtain ⟨γt, hγt, hγ⟩ := exists_initial_fiber_one sSec hsSec γO hγO X
  obtain ⟨c, g, hc, hR, hb, ht, hl, htri, htri', _⟩ :=
    exists_cofinalCommaSquare γO X βt hβt γt hγt
  let z := (i₀M γO).app (op ⦋0⦌) X
  let S := horn22LeftConeIsoSquare.inv ≫ simplicialLeftConeFunctor.map c ≫ rightCommaCone (P₁ γO) z
  have ht' : squareTopEdge S ≫ πM_O γO = SSet.yonedaEquiv.symm βt.edge ≫ e₁ r := by
    rw [πM_O, ← Category.assoc, ht]
  have hl' : squareLeftEdge S ≫ πM_O γO = SSet.const ((e₁ r).app (op ⦋0⦌) X) := by
    rw [πM_O, ← Category.assoc, hl]
    exact hγ
  have hr' : squareRightEdge S ≫ πM_O γO = SSet.const Y := by
    rw [hR, Category.assoc, πM_O, ← Category.assoc (i₁M γO), i₁M_rM, hγ₁,
      CartesianMonoidalCategory.lift_fst]
  have h₁ := (squareLimitCriterion hr hs hq hF hγ₁ hp.2 z c hc _ _ _
    (isInert_semiInertPushoutMap α.hom) _ _ g hl' hr' (ht'.symm ▸ hβ)
    ((congrArg (· ≫ r) ht').trans hβr) hb).1 (hKan.pointwise z)
  fin_cases t
  · have htF := mapTriangle htri F
    have htop := inertFirstOfEquivalentSecond htF (hcross _) h₁.1
    rw [Category.assoc] at htop
    obtain ⟨d, hd, hda⟩ := projectedLegFactor (heval 0) (he 0) hβt hβ (b := a) ha.2
    exact projectionTriangleInert hda htop hd
  · let δ := lift (𝟙 O) (SSet.const v1) ≫ γO
    have hdiag := gammaOne_diagonal sSec hsSec γO hγO
    have hi := inertDiagonal_image δ hdiag hα (i := i) a ha ha'
    have hlf := mapTriangle htri' F
    rw [Category.assoc] at hlf
    refine projectedInert (q := q) (r := r) (i := i) hlf (hcross _) ?_ ?_ ?_
      (projectedLegFactor (heval 1) (he 1) hγt
        (by rw [hγ]; exact HigherAlgebra.Operad.isInertEdge_const _ _) (b := a) ha.2)
      (fun d h0 hd hd' T ↦ h₁.2 i hi d _ h0 hd hd' T)
    · change ∃ x, (SSet.yonedaEquiv.symm γt.edge ≫ H) ≫ q ≫ r = SSet.const x
      rw [Category.assoc, ← Category.assoc H, hH, ← Category.assoc, hγ, SSet.const_comp]
      exact ⟨_, rfl⟩
    · rw [Category.assoc, ← Category.assoc F, hF, πM_O, Category.assoc,
        ← Category.assoc]
      erw [crossEdgeOver_base_eq γO ((e₁ r).app (op ⦋0⦌) X, v1), SSet.const_comp]
      exact ⟨_, rfl⟩
    · rw [Category.assoc, ← Category.assoc H, hH]
      exact ha'

/-- Restriction to the second fiber of the Cartesian cylinder is a trivial Kan fibration.
The outgoing comma limits exist by the inert squares. The criterion for those squares
identifies the relative right extensions with the left extensions preserving inert edges. -/
public theorem trivialKanFibrations_res₁ [InnerFibration q]
    (hr : IsInfinityOperad r) (hs : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hPt : IsPointed O)
    (sSec : O ⟶ (OPointed r : SSet.{u})) (hsSec : sSec ≫ ePointed r = 𝟙 O)
    (γO : O ⊗ (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hγO : γO ≫ (KO r).ι =
      curry (lift
        (lift (fst (Δ[1] : SSet.{u}) (O ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ snd O Δ[1]) ≫ intervalMax)
        (snd (Δ[1] : SSet.{u}) (O ⊗ Δ[1]) ≫ fst O Δ[1]) ≫
        uncurry (sSec ≫ (OPointed r).ι)))
    (hγ₁ : γO ≫ e₁ r = fst O (Δ[1] : SSet.{u})) :
    trivialKanFibrations (res₁ γO (q := q) hr sSec hsSec hγO hγ₁) := by
  have hd := cofinalSquares hr hPt sSec hsSec γO hγO hγ₁
  refine trivialKanFibrations_res₁_of_comma hr hq sSec hsSec γO hγO hγ₁
    (hasRelativeCommaLimits_of_cospans hr hs hq γO hγ₁ hd) ?_
  intro F hF hp
  exact ⟨pointwiseRightOfCylinder hr hs hq hPt sSec hsSec γO hγO hγ₁ F hF hp,
    cylinderOfPointwiseRight hr hs hq hPt sSec hsSec γO hγO hγ₁ F hF hp⟩

end HigherAlgebra.Module.OperadicModuleTildeAlgebras
