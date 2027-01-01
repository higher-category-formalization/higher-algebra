module

public import HASpec.Ch04.S08.S02.I009
import all HABook.Ch04.S08.S02.I008
-- Use the induced regular-action unit and left unitor from the localization proof.
import all HABook.Ch04.S08.S02.I004
import all HABook.Ch04.S08.S02.I007
import HigherAlgebra.Operad.TensorFunctorAssociativity
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Localization.SplitUnit
import HigherAlgebra.Localization.InvertedEdges
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter6.LocalizationIntersection
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Quasicategory.FiberProducts
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter1.SimplicialOvercategories
-- Compare the two standard-simplex join isomorphisms in the exact slice models.
import all HigherToposTheory.Chapter1.SimplicialJoin
import HABook.Ch03.S02.S01.I009
import HigherAlgebra.Operad.CommutativeAlgebraInitial
import HigherAlgebra.Operad.UnitalAlgebrasUnder
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.InitialObjectUndercategory
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter6.EffectiveEpimorphismPullbacks
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherAlgebra.Quasicategory.OverMappingPrecomposition
import HigherToposTheory.Chapter6.PresheafToposCotensors

import all HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherAlgebra.Operad.AlgebraCategory
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.SymmetricMonoidalSubcategory
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.FullSubcategory
import all HigherAlgebra.Quasicategory.MapsOverColocalization
import HigherAlgebra.Operad.SymmetricCompatibleLocalization
import all HigherAlgebra.Operad.MonoidalLocalization
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherAlgebra.Localization.RelativeReflection
import HigherAlgebra.Localization.LocalizationUnits
import HigherToposTheory.Chapter6.AdjunctionCounits

import all HigherAlgebra.Operad.TensorCoreCriterion
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherAlgebra.Pointed.ZeroMorphism

import HigherToposTheory.Chapter2.CartesianFiberSequences

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial joinExtensionsProjection)
open scoped Simplicial

universe u

namespace HABook

private theorem initialAlgebraProjection {A : SSet.{u}} (a : A _⦋0⦌) (ha : IsInitial A a) :
    trivialKanFibrations (joinExtensionsProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A)) := by
  let p := (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A)
  let e : Arrow.mk (simplicialUndercategoryProjection p) ≅ Arrow.mk (joinExtensionsProjection p) :=
    Arrow.isoMk (simplicialUndercategoryIsoShared p) (Iso.refl A) (by
      change _ = _ ≫ 𝟙 _
      rw [Category.comp_id]
      exact simplicialUndercategoryIsoShared_projection p)
  exact (trivialKanFibrations.arrow_mk_iso_iff e).mp
    ((isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection a).mp ha)

open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open CartesianMonoidalCategory (lift)
open CategoryTheory.Limits

/-- The 02 edge of the unit triangle of an initial algebra ends at its evaluation at ⟨1⟩. -/
private theorem initialAlgebraUnit {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    (ev : overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) ⟶
      nerveFiber p (FinitePointed.obj 1))
    (hev : ev ≫ nerveFiberι p (FinitePointed.obj 1) =
      lift (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) (𝟙 _) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ (𝟙 _)).val)
    (a : (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}) _⦋0⦌)
    (ha : IsInitial _ a) :
    ∃ (x : (nerveFiber p (FinitePointed.obj 0)) _⦋0⦌)
      (d : Edge ((nerveFiberι p _).app (op ⦋0⦌) x)
        ((nerveFiberι p _).app (op ⦋0⦌) (ev.app (op ⦋0⦌) a.1))),
      p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ (FinitePointed.allToOne (FinitePointed.obj 0)) ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge) := by
  let A := (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) a.1)
  have hA : A.left ≫ p = 𝟙 FinitePointed.nerve.{u} := A.w
  obtain ⟨⟨v, hv⟩, criterion⟩ := (commutativeAlgebraInitial X p ⟨hp, hop⟩).2 a
  have hc := (isEquivalenceEdge_iff_isCocartesianEdge_of_isUnitMap
    (p := p) (A := A.left) (u := v) hv).mp ((criterion v hv).mp ha)
  let zero := ComposableArrows.mk₀ (FinitePointed.obj.{u} 0)
  have hz : p.app (op ⦋0⦌) (A.left.app (op ⦋0⦌) zero) = zero :=
    ConcreteCategory.congr_hom (congr_app hA (op ⦋0⦌)) zero
  obtain ⟨x, hx⟩ := exists_nerveFiber_vertex hz
  have hy : (ev ≫ nerveFiberι p (FinitePointed.obj 1)).app (op ⦋0⦌) a.1 =
      A.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (FinitePointed.obj 1)) := by
    unfold A
    rw [hev, overMappingSpaceHomEquiv_val, Category.id_comp, overMappingSpaceVertexEquiv_left]
    exact PresheafToposCotensors.uncurry_app_vertex _ _ _
  refine ⟨x, ?_⟩
  change (nerveFiberι p _).app (op ⦋0⦌) (ev.app (op ⦋0⦌) a.1) = _ at hy
  rw [hx, hy]
  let b := FinitePointed.allToOne (FinitePointed.obj.{u} 0)
  refine ⟨(nerve.edgeMk b).map A.left,
    ConcreteCategory.congr_hom (congr_app hA (op ⦋1⦌)) (ComposableArrows.mk₁ b), ?_⟩
  change IsCocartesianEdge p (SSet.yonedaEquiv.symm (A.left.app _ (nerve.edgeMk b).edge))
  rw [← SSet.yonedaEquiv_symm_comp]
  exact hc


open MonoidalCategory
open HigherAlgebra.FinitePointed (allToOne ρ)

private theorem factorSectionEdge {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {M N : FinitePointed.{u}} (f : M ⟶ N) (A : FinitePointed.nerve.{u} ⟶ X)
    (hA : A ≫ p = 𝟙 _) {x : X _⦋0⦌} {y z : (nerveFiber p N) _⦋0⦌}
    (hx : x = A.app (op ⦋0⦌) (ComposableArrows.mk₀ M))
    (hz : (nerveFiberι p N).app (op ⦋0⦌) z = A.app (op ⦋0⦌) (ComposableArrows.mk₀ N))
    (c : Edge x ((nerveFiberι p N).app (op ⦋0⦌) y))
    (ho : p.app (op ⦋1⦌) c.edge = ComposableArrows.mk₁ f)
    (hc : IsCocartesianEdge p (SSet.yonedaEquiv.symm c.edge)) :
    ∃ (e : Edge y z) (a : Edge x ((nerveFiberι p N).app (op ⦋0⦌) z)),
      SSet.yonedaEquiv.symm a.edge = nerveEdge f ≫ A ∧
      Nonempty (Edge.CompStruct c (e.map (nerveFiberι p N)) a) := by
  let a := ((nerve.edgeMk f).map A).ofEq hx.symm hz.symm
  have ha : p.app (op ⦋1⦌) a.edge = ComposableArrows.mk₁ f :=
    ConcreteCategory.congr_hom (congr_app hA (op ⦋1⦌)) (ComposableArrows.mk₁ f)
  obtain ⟨v, hv, hτ⟩ := exists_edge_of_compStruct hc a (.compId (nerve.edgeMk f)) ho ha
  obtain ⟨e, he⟩ := exists_nerveFiber_edge v (hv.trans (nerve.σ₀_mk₀_eq N))
  exact ⟨e, a, (SSet.yonedaEquiv_symm_comp _ _).symm,
    (show e.map (nerveFiberι p N) = v from Edge.ext he).symm ▸ hτ⟩

/-- Apply the algebra criterion to the supplied tensor, factoring multiplication through
its transport cylinder and the insertion of the first input through a coCartesian lift. -/
private theorem unitTensorCriterion {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p)
    (hop : IsInfinityOperad (p ≫ 𝟙 _))
    (a : (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}) _⦋0⦌)
    {unit y : (nerveFiber p (FinitePointed.obj 1)) _⦋0⦌} (e : Edge unit y)
    (T : nerveFiber p (FinitePointed.obj 1) ⊗ nerveFiber p (FinitePointed.obj 1) ⟶
      nerveFiber p (FinitePointed.obj 1))
    (hT : ∃ F₀ F₁ H, IsFiberTransport p (ρ (FinitePointed.obj 2) ⟨0⟩) F₀ ∧
      IsFiberTransport p (ρ (FinitePointed.obj 2) ⟨1⟩) F₁ ∧
      IsFiberTransport p (allToOne (FinitePointed.obj 2)) H ∧ AreHomotopic (lift F₀ F₁ ≫ T) H) :
    let A := (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) a.1).left
    let x := A.app (op ⦋0⦌) (ComposableArrows.mk₀ (FinitePointed.obj 0))
    (nerveFiberι p _).app (op ⦋0⦌) y = A.app (op ⦋0⦌) (ComposableArrows.mk₀ (FinitePointed.obj 1)) →
    ∀ (c : Edge x ((nerveFiberι p _).app (op ⦋0⦌) unit))
      (v : Edge x ((nerveFiberι p _).app (op ⦋0⦌) y)),
      IsCocartesianEdge p (SSet.yonedaEquiv.symm c.edge) →
      p.app (op ⦋1⦌) c.edge = ComposableArrows.mk₁ (allToOne (FinitePointed.obj 0)) →
      SSet.yonedaEquiv.symm v.edge = nerveEdge (allToOne (FinitePointed.obj 0)) ≫ A →
      Nonempty (Edge.CompStruct c (e.map (nerveFiberι p _)) v) →
      let u := SSet.yonedaEquiv.symm e.edge
      IsCocartesianEdge p (nerveEdge (allToOne (FinitePointed.obj 2)) ≫ A) ↔
        IsEquivalenceEdge (lift (SSet.const y) u ≫ T) ∧ IsEquivalenceEdge (lift u (SSet.const y) ≫ T) := by
  intro A x hy c v hc hco hv hτ u
  have hA : A ≫ p = 𝟙 FinitePointed.nerve.{u} := Over.w _
  have over (M : FinitePointed.{u}) :
      p.app (op ⦋0⦌) (A.app (op ⦋0⦌) (ComposableArrows.mk₀ M)) = ComposableArrows.mk₀ M :=
    ConcreteCategory.congr_hom (congr_app hA (op ⦋0⦌)) _
  obtain ⟨x₀, hx₀⟩ := exists_nerveFiber_vertex (over (FinitePointed.obj 0))
  obtain ⟨a₂, ha₂⟩ := exists_nerveFiber_vertex (over (FinitePointed.obj 2))
  have hu : ∃ (d : Edge ((nerveFiberι p _).app (op ⦋0⦌) x₀)
      ((nerveFiberι p _).app (op ⦋0⦌) unit)),
      p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ (allToOne (FinitePointed.obj 0)) ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge) := by
    rw [hx₀]
    exact ⟨c, hco, hc⟩
  obtain ⟨F₀, F₁, H, h₀, h₁, ⟨B, b₀, b₁, hb, hbc⟩, ht⟩ := hT
  let β := allToOne (FinitePointed.obj.{u} 2)
  have tr : IsEdgeTransport p (nerve.edgeMk β) H B := ⟨b₀, b₁, hb, hbc⟩
  obtain ⟨c₂, eq, h₂, hc₂⟩ := tr.exists_edge a₂
  obtain ⟨m, μ, hμ, hm⟩ := factorSectionEdge β A hA ha₂ hy c₂ h₂ hc₂
  let i : FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj 2 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  obtain ⟨w, d, hd, hdc⟩ := exists_cocartesian_edge hp (nerve.edgeMk i) (nerveFiber_over y)
  have hw : p.app (op ⦋0⦌) w = ComposableArrows.mk₀ (FinitePointed.obj 2) :=
    EdgeOver.target (p := p) (e := d) (f := i) hd
  obtain ⟨w', rfl⟩ := exists_nerveFiber_vertex hw
  obtain ⟨k, j, hj, hk⟩ := factorSectionEdge i A hA hy ha₂ d hd hdc
  exact ((idempotentCommutativeAlgebra X p ⟨hp, hop⟩).2.2 a unit y a₂ T hy ha₂
    ⟨x₀, hu⟩ F₀ F₁ H B h₀ h₁ b₀ b₁ hb hbc ht e m w' k ⟨c, v, hc, hco, hv, hτ⟩
    ⟨c₂, μ, eq, hμ, hm⟩ ⟨d, j, hdc, hd, hj, hk⟩).2.2

open LeanFormalizations.Quasicategories (joinExtensions joinExtensionsSimplexEquiv)

/-- Read an object of the undercategory as the very edge used in the image criterion. -/
private theorem underUnitEdge {C : SSet.{u}} {x : C _⦋0⦌}
    (z : (joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    let f := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (joinExtensionsSimplexEquiv (SSet.const x) ⦋0⦌ z).val
    let y := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    y = (joinExtensionsProjection (SSet.const x)).app (op ⦋0⦌) z ∧
      ∃ e : Edge x y, SSet.yonedaEquiv.symm e.edge = f := by
  intro f y
  have h₁ : C.δ 1 (SSet.yonedaEquiv f) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl]
    simp only [f, Category.assoc, Iso.hom_inv_id_assoc,
      (joinExtensionsSimplexEquiv (SSet.const x) ⦋0⦌ z).property, SSet.yonedaEquiv_const]
  have h₀ : C.δ 0 (SSet.yonedaEquiv f) = y := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  refine ⟨?_, Edge.mk (SSet.yonedaEquiv f) h₁ h₀, Equiv.symm_apply_apply _ _⟩
  rw [← h₀, ← stdSimplex.yonedaEquiv_δ_comp, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr]
  simp only [f, Category.assoc, Iso.hom_inv_id_assoc]
  rfl
open MonoidalClosed
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories (joinExtensionsArrow)

/-- Uncurry the edge of algebras chosen by the section. Its component at ⟨1⟩ is
the edge read from the specified undercategory evaluation. -/
private theorem sectionEdgeEvaluation {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    (ev : overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) ⟶
      nerveFiber p (FinitePointed.obj 1))
    (hev : ev ≫ nerveFiberι p (FinitePointed.obj 1) =
      lift (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) (𝟙 _) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ (𝟙 _)).val)
    {triv a : (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}) _⦋0⦌}
    (s : (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}) ⟶
      joinExtensions (SSet.const triv : (Δ[0] : SSet.{u}) ⟶ (algebraSubcomplex (𝟙 _) p : SSet.{u})))
    (hs : s ≫ joinExtensionsProjection (SSet.const triv) = 𝟙 _ ) :
    let CAlg := algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p
    let ev₁ := CAlg.ι ≫ ev
    let evUnder := ((joinExtensionsArrow (Δ[0] : SSet.{u})).map
      (Under.homMk (U := Under.mk (SSet.const triv))
        (V := Under.mk (SSet.const (ev₁.app (op ⦋0⦌) triv))) ev₁
        (SSet.const_comp triv ev₁))).left
    let z := (s ≫ evUnder).app (op ⦋0⦌) a
    let eMap := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (joinExtensionsSimplexEquiv (SSet.const (ev₁.app (op ⦋0⦌) triv)) ⦋0⦌ z).val
    ∃ k : Edge triv a,
      let H := (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u}))
        (Over.mk p) _ (SSet.yonedaEquiv.symm k.edge ≫ CAlg.ι)).val
      SSet.yonedaEquiv.symm k.edge ≫ ev₁ = eMap ∧
      H ≫ p = fst _ _ ∧
      eMap ≫ nerveFiberι p (FinitePointed.obj 1) =
        lift (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) (𝟙 _) ≫ H ∧
      ∀ i : Fin 2,
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H =
          (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)
            (CAlg.ι.app (op ⦋0⦌) (if i = 0 then triv else a))).left := by
  intro CAlg ev₁ evUnder z eMap
  let w := s.app (op ⦋0⦌) a
  obtain ⟨hw, k, hk⟩ := underUnitEdge w
  have hwa : (joinExtensionsProjection (SSet.const triv)).app (op ⦋0⦌) w = a :=
    ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) a
  let k' := k.ofEq rfl (hw.trans hwa)
  let g := SSet.yonedaEquiv.symm k'.edge ≫ CAlg.ι
  let H := (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ g).val
  have hH : H ≫ p = fst _ _ := by
    exact ((overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ g).property).trans
      (Category.comp_id _)
  have hek : eMap = SSet.yonedaEquiv.symm k'.edge ≫ ev₁ := by
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      ((joinExtensionsSimplexEquiv (SSet.const triv) ⦋0⦌ w).val ≫ ev₁) = _
    rw [← Category.assoc, ← hk]
    rfl
  have hEval : eMap ≫ nerveFiberι p (FinitePointed.obj 1) =
      lift (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) (𝟙 _) ≫ H := by
    rw [hek, Category.assoc]
    change g ≫ ev ≫ nerveFiberι p (FinitePointed.obj 1) = _
    rw [hev, overMappingSpaceHomEquiv_val, Category.id_comp]
    unfold H
    rw [overMappingSpaceHomEquiv_val, uncurry_natural_left]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  refine ⟨k', hek.symm, hH, hEval, ?_⟩
  intro i
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  let A := (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)
    (CAlg.ι.app (op ⦋0⦌) (if i = 0 then triv else a)))
  have hv : v ≫ g = SSet.yonedaEquiv.symm ((overMappingSpaceVertexEquiv _ _).symm A) := by
    unfold A
    rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    unfold g
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp]
    fin_cases i
    · rw [show v = stdSimplex.δ 1 from stdSimplex.δ_one_eq_const.symm,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, k'.src_eq]
      rfl
    · rw [show v = stdSimplex.δ 0 from stdSimplex.δ_zero_eq_const.symm,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, k'.tgt_eq]
      rfl
  have h : (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)
      Δ[0] (v ≫ g)).val = FinitePointed.nerve ◁ v ≫ H := by
    unfold H
    rw [overMappingSpaceHomEquiv_val, overMappingSpaceHomEquiv_val, Category.assoc, uncurry_natural_left]
  rw [hv, overMappingSpaceVertexEquiv_symm_apply] at h
  change lift (𝟙 FinitePointed.nerve.{u}) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = A.left
  let j := lift (𝟙 FinitePointed.nerve.{u}) (stdSimplex.isTerminalObj₀.from _)
  have hj : j ≫ (FinitePointed.nerve.{u} ◁ v) = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd_assoc, SSet.comp_const, CartesianMonoidalCategory.lift_snd]
  rw [← hj, Category.assoc, ← h]
  change lift (𝟙 FinitePointed.nerve.{u}) _ ≫ fst _ _ ≫ A.left = A.left
  rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]


open SSet.HomotopyCategory (homMk homMk_comp_homMk)

/-- The unit square of an algebra map has an invertible component over ⟨0⟩.
Cancel that component to get the unit triangle. -/
private theorem unitTriangleFromCylinder {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    {A B : FinitePointed.nerve.{u} ⟶ X} (hA : A ≫ p = 𝟙 _)
    (H : FinitePointed.nerve.{u} ⊗ Δ[1] ⟶ X) (hH : H ≫ p = fst _ _)
    (h₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H = A)
    (h₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H = B)
    {unit y : (nerveFiber p (FinitePointed.obj 1)) _⦋0⦌} (e : Edge unit y)
    (he : SSet.yonedaEquiv.symm e.edge ≫ nerveFiberι p (FinitePointed.obj 1) =
      lift (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) (𝟙 _) ≫ H)
    (hc : IsCocartesianEdge p (nerveEdge (allToOne (FinitePointed.obj 0)) ≫ A)) :
    let zero : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj.{u} 0)
    let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)
    let u₁ := (nerveFiberι p _).app (op ⦋0⦌) unit
    let y₁ := (nerveFiberι p _).app (op ⦋0⦌) y
    y₁ = B.app (op ⦋0⦌) one ∧
    ∃ (c : Edge (B.app (op ⦋0⦌) zero) u₁)
      (v : Edge (B.app (op ⦋0⦌) zero) y₁),
      IsCocartesianEdge p (SSet.yonedaEquiv.symm c.edge) ∧
      p.app (op ⦋1⦌) c.edge = ComposableArrows.mk₁ (allToOne (FinitePointed.obj 0)) ∧
      SSet.yonedaEquiv.symm v.edge = nerveEdge (allToOne (FinitePointed.obj 0)) ≫ B ∧
      Nonempty (Edge.CompStruct c (e.map (nerveFiberι p _)) v) := by
  intro zero one u₁ y₁
  let c₁ := (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  let c₀ := (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  have vert₀ (q : FinitePointed.nerve.{u} _⦋0⦌) :
      stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const q) (𝟙 Δ[1]) ≫ H =
        SSet.const (A.app (op ⦋0⦌) q) := by
    rw [← SSet.const_comp, ← h₀, ← Category.assoc, ← Category.assoc,
      CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift,
      SSet.comp_const, Category.comp_id, Category.comp_id, SSet.comp_const,
      stdSimplex.δ_one_eq_const]
  have vert₁ (q : FinitePointed.nerve.{u} _⦋0⦌) :
      stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const q) (𝟙 Δ[1]) ≫ H =
        SSet.const (B.app (op ⦋0⦌) q) := by
    rw [← SSet.const_comp, ← h₁, ← Category.assoc, ← Category.assoc,
      CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift,
      SSet.comp_const, Category.comp_id, Category.comp_id, SSet.comp_const,
      stdSimplex.δ_zero_eq_const]
  have he' : SSet.yonedaEquiv.symm (e.map (nerveFiberι p _)).edge =
      lift (SSet.const one) (𝟙 _) ≫ H := (SSet.yonedaEquiv_symm_comp _ _).symm.trans he
  have hu : u₁ = A.app (op ⦋0⦌) one := by
    apply (SSet.yonedaEquiv.symm : X _⦋0⦌ ≃ _).injective
    rw [← (e.map (nerveFiberι p _)).δ_one_yonedaEquiv_symm, he', vert₀,
      SSet.yonedaEquiv_symm_zero]
  have hy : y₁ = B.app (op ⦋0⦌) one := by
    apply (SSet.yonedaEquiv.symm : X _⦋0⦌ ≃ _).injective
    rw [← (e.map (nerveFiberι p _)).δ_zero_yonedaEquiv_symm, he', vert₁,
      SSet.yonedaEquiv_symm_zero]
  refine ⟨hy, ?_⟩
  let gMap : (Δ[1] : SSet.{u}) ⟶ X := lift (SSet.const zero) (𝟙 _) ≫ H
  let g : Edge (A.app (op ⦋0⦌) zero) (B.app (op ⦋0⦌) zero) :=
    Edge.mk (SSet.yonedaEquiv gMap)
      (by unfold gMap; rw [← stdSimplex.yonedaEquiv_δ_comp, vert₀, SSet.yonedaEquiv_const])
      (by unfold gMap; rw [← stdSimplex.yonedaEquiv_δ_comp, vert₁, SSet.yonedaEquiv_const])
  have hg : EdgeOver p g (𝟙 (FinitePointed.obj 0)) := by
    change p.app _ (SSet.yonedaEquiv gMap) = _
    unfold gMap
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, CartesianMonoidalCategory.lift_fst,
      ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const]
    exact nerve.σ₀_mk₀_eq _
  obtain ⟨a₀, ha₀⟩ := exists_nerveFiber_vertex hg.source
  obtain ⟨b₀, hb₀⟩ := exists_nerveFiber_vertex hg.target
  obtain ⟨l, hl⟩ := exists_nerveFiber_edge (g.ofEq ha₀.symm hb₀.symm) hg
  let P := stdSimplex.isTerminalObj₀.from (nerveFiber p (FinitePointed.obj.{u} 0))
  have hP : (mapHomotopyCategory P).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences P).2
      hop.categoricalEquivalences_nerveFiber_zero).isEquivalence_mapHomotopyCategory
  have hpoint := (LeanFormalizations.Quasicategories.kanComplex_iff_quasicategory_and_isGroupoid _).1
    (LeanFormalizations.Quasicategories.kanComplex_standardPoint : (Δ[0] : SSet.{u}).KanComplex)
  let : IsGroupoid ((Δ[0] : SSet.{u}).HomotopyCategory) := hpoint.2
  have hlIso : IsIso (homMk l) := isIso_of_reflects_iso (homMk l) (mapHomotopyCategory P)
  have hgIso : IsIso (homMk g) := by
    have h : l.map (nerveFiberι p (FinitePointed.obj 0)) = g.ofEq ha₀.symm hb₀.symm := Edge.ext hl
    have hh : IsIso (homMk (g.ofEq ha₀.symm hb₀.symm)) := by
      rw [← h, ← mapHomotopyCategory_map_homMk]
      exact @Functor.map_isIso _ _ _ _ _ _ _ _ hlIso
    have transfer {w z w' z' : X _⦋0⦌} (m : Edge w z) (hw : w = w') (hz : z = z') :
        IsIso (homMk (m.ofEq hw hz)) → IsIso (homMk m) := by
      subst w'
      subst z'
      exact id
    exact transfer g ha₀.symm hb₀.symm hh
  have ip : InnerFibration p :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have hgc := isCocartesianEdge_of_isIso_homMk p g
  let β := allToOne (FinitePointed.obj.{u} 0)
  let b := nerve.edgeMk β
  let f' := (b.map A).ofEq rfl hu.symm
  let f := (b.map B).ofEq rfl hy.symm
  have hf' : SSet.yonedaEquiv.symm f'.edge = nerveEdge β ≫ A :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have hf : SSet.yonedaEquiv.symm f.edge = nerveEdge β ≫ B :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have hfp' : EdgeOver p f' β := by
    change (A ≫ p).app (op ⦋1⦌) (ComposableArrows.mk₁ β) = _
    exact ConcreteCategory.congr_hom (congr_app hA (op ⦋1⦌)) (ComposableArrows.mk₁ β)
  have htri := Edge.CompStruct.idComp b
  obtain ⟨c, hco, ⟨τ⟩⟩ := exists_edge_of_compStruct hgc f' htri
    (hg.trans (nerve.σ₀_mk₀_eq _).symm) hfp'
  have hcf' : IsCocartesianEdge p (SSet.yonedaEquiv.symm f'.edge) := by
    rw [hf']
    exact hc
  have hcc := (isCocartesianEdge_iff_of_compStruct τ hgc).2 hcf'
  let σ := nerveEdge β ▷ (Δ[1] : SSet.{u}) ≫ H
  have hσf : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const c₁) ≫ σ =
      SSet.yonedaEquiv.symm f.edge := by
    unfold σ
    rw [hf, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp,
      ← h₁, ← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id,
      SSet.comp_const]
  have hσf' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const c₀) ≫ σ =
      SSet.yonedaEquiv.symm f'.edge := by
    unfold σ
    rw [hf', ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp,
      ← h₀, ← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id,
      SSet.comp_const]
  have hσe : lift (SSet.const c₁) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      SSet.yonedaEquiv.symm (e.map (nerveFiberι p _)).edge := by
    unfold σ c₁
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight]
    have hv : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
        (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ nerveEdge β = SSet.const one := by
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), Category.assoc,
        ← stdSimplex.δ_zero_eq_const, δ_zero_nerveEdge, SSet.comp_const]
      rfl
    rw [hv, he']
  have hσg : lift (SSet.const c₀) (𝟙 (Δ[1] : SSet.{u})) ≫ σ = SSet.yonedaEquiv.symm g.edge := by
    unfold σ c₀
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight]
    have hv : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
        (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ nerveEdge β = SSet.const zero := by
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), Category.assoc,
        ← stdSimplex.δ_one_eq_const, δ_one_nerveEdge, SSet.comp_const]
      rfl
    rw [hv]
    change gMap = SSet.yonedaEquiv.symm (SSet.yonedaEquiv gMap)
    exact (Equiv.symm_apply_apply _ _).symm
  have hs := homMk_comp_homMk_eq_of_square hσf hσf' hσe hσg
  have hτ : homMk g ≫ homMk c = homMk f' := homMk_comp_homMk τ
  refine ⟨c, f, hcc, hco, hf, nonempty_compStruct_iff.2 ?_⟩
  apply (cancel_epi (homMk g)).1
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hτ).trans hs)

/-- Transport the triangle of a slice edge along the comparison that preserves
the underlying join extension and target projection. -/
private theorem sharedUnderTriangle {C : SSet.{u}} {x : C _⦋0⦌}
    {v w : (joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (f : Edge v w) :
    let arrow (z : (joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :=
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        (joinExtensionsSimplexEquiv (SSet.const x) ⦋0⦌ z).val
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ 2 ≫ σ = arrow v ∧ stdSimplex.δ 1 ≫ σ = arrow w ∧
      stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm f.edge ≫ joinExtensionsProjection (SSet.const x) := by
  intro arrow
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let e := simplicialUndercategoryIsoShared a
  have hArrow (z : (joinExtensions a) _⦋0⦌) :
      undercategoryArrow (e.inv.app (op ⦋0⦌) z) = arrow z := by
    let y := e.inv.app (op ⦋0⦌) z
    have hy : e.hom.app (op ⦋0⦌) y = z :=
      ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) z
    unfold undercategoryArrow arrow
    rw [simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply]
    change (simplicialJoinStdIso 0 0).inv ≫ y.right =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ z.right
    rw [← hy, simplicialUndercategoryIsoShared_hom_app_right]
    rfl
  obtain ⟨σ, h₂, h₁, h₀⟩ := exists_triangle_of_undercategoryEdge (f.map e.inv)
  refine ⟨σ, h₂.trans (hArrow v), h₁.trans (hArrow w), ?_⟩
  have hproj : e.inv ≫ simplicialUndercategoryProjection a = joinExtensionsProjection a := by
    rw [← simplicialUndercategoryIsoShared_projection a]
    exact Iso.inv_hom_id_assoc _ _
  calc
    stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm (f.map e.inv).edge ≫
        simplicialUndercategoryProjection a := h₀
    _ = SSet.yonedaEquiv.symm f.edge ≫ joinExtensionsProjection a := by
      change SSet.yonedaEquiv.symm (e.inv.app _ f.edge) ≫ _ = _
      have he : SSet.yonedaEquiv.symm (e.inv.app _ f.edge) =
          SSet.yonedaEquiv.symm f.edge ≫ e.inv := (SSet.yonedaEquiv_symm_comp f.edge e.inv).symm
      rw [he, Category.assoc, hproj]


/-- The two edges read by the specification compose through the projection of the
given edge in the undercategory. -/
private theorem underUnitFactor {C : SSet.{u}} {x : C _⦋0⦌}
    {v w : (joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (f : Edge v w) :
    let π := joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    let arrow (z : (joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :=
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        (joinExtensionsSimplexEquiv (SSet.const x) ⦋0⦌ z).val
    ∃ (e : Edge x (π.app (op ⦋0⦌) v)) (e' : Edge x (π.app (op ⦋0⦌) w)),
      SSet.yonedaEquiv.symm e.edge = arrow v ∧ SSet.yonedaEquiv.symm e'.edge = arrow w ∧
        Nonempty (Edge.CompStruct e (f.map π) e') := by
  intro π arrow
  obtain ⟨hv, e, he⟩ := underUnitEdge v
  obtain ⟨hw, e', he'⟩ := underUnitEdge w
  let ev := e.ofEq rfl hv
  let ew := e'.ofEq rfl hw
  have hev : SSet.yonedaEquiv.symm ev.edge = arrow v := he
  have hew : SSet.yonedaEquiv.symm ew.edge = arrow w := he'
  refine ⟨ev, ew, hev, hew, ?_⟩
  obtain ⟨σ, h₂, h₁, h₀⟩ := sharedUnderTriangle f
  refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₂.trans hev.symm, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁.trans hew.symm, Equiv.apply_symm_apply]

open SSet.HomotopyCategory (mk)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open CartesianMonoidalCategory (comp_lift_assoc)

/-- The two concrete projections and the fold transport give the binary tensor functor
used by the regular-action localization. -/
private theorem binaryTensorOfTransports {X : SSet.{u}}
    {p : X ⟶ FinitePointed.nerve.{u}}
    (T : nerveFiber p (FinitePointed.obj 1) ⊗ nerveFiber p (FinitePointed.obj 1) ⟶
      nerveFiber p (FinitePointed.obj 1))
    (hT : ∃ F₀ F₁ H, IsFiberTransport p (ρ (FinitePointed.obj 2) ⟨0⟩) F₀ ∧
      IsFiberTransport p (ρ (FinitePointed.obj 2) ⟨1⟩) F₁ ∧
      IsFiberTransport p (allToOne (FinitePointed.obj 2)) H ∧ AreHomotopic (lift F₀ F₁ ≫ T) H) :
    binaryTensor p T := by
  obtain ⟨F₀, F₁, H, h₀, h₁, hH, h⟩ := hT
  let F : ULift.{u} (Fin 2) → _ := fun i ↦ ![F₀, F₁] i.down
  refine isTensorFunctor_iff.2 ⟨F, H, ?_, hH, ?_⟩
  · rintro ⟨i⟩
    fin_cases i
    · exact h₀
    · exact h₁
  · let C := nerveFiber p (FinitePointed.obj 1)
    have eq : Pi.lift F ≫ lift (Pi.π (fun _ ↦ C) (⟨0⟩ : ULift.{u} (Fin 2)))
        (Pi.π (fun _ ↦ C) ⟨1⟩) ≫ T = lift F₀ F₁ ≫ T := by
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Limits.Pi.lift_comp_π,
        Limits.Pi.lift_comp_π]
      rfl
    exact (congrArg (fun f ↦ AreHomotopic f H) eq).mpr h

/-- The actual regular-action unit detects locality on evaluation at a vertex. -/
private theorem regularLocalizationUnit {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    {unit E : (nerveFiber p (FinitePointed.obj 1)) _⦋0⦌}
    (e : Edge unit E)
    (T : nerveFiber p (FinitePointed.obj 1) ⊗ nerveFiber p (FinitePointed.obj 1) ⟶
      nerveFiber p (FinitePointed.obj 1))
    (hT : binaryTensor p T)
    {x : (nerveFiber p (FinitePointed.obj 0)) _⦋0⦌}
    (d : Edge ((nerveFiberι p _).app (op ⦋0⦌) x) ((nerveFiberι p _).app (op ⦋0⦌) unit))
    (hd : p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ (allToOne (FinitePointed.obj 0)))
    (hcd : IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge))
    (h₀ : IsEquivalenceEdge (lift (SSet.const E) (SSet.yonedaEquiv.symm e.edge) ≫ T))
    (h₁ : IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const E) ≫ T)) :
    ∃ η : LocalizationUnit (actAt T E), isInducedUnit T e η ∧ η.HasInvertibleWhiskerings ∧
      ∀ a : (nerveFiber p (FinitePointed.obj 1)) _⦋0⦌,
        essentialImageProperty (actAt T E) (mk a) ↔
          IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const a) ≫ T) := by
  let C := nerveFiber p (FinitePointed.obj 1)
  have hunit := tensor_left_unit hp hop hT d hd hcd
  have ha := IsTensorFunctor.areHomotopic_assoc hp hop (G := T) hT
  have hreg : AreHomotopic (tensorThenAct T T) (actTwice T) := by
    let l : ULift.{u} (Fin 3) → ((C ⊗ C) ⊗ C ⟶ C) :=
      fun i ↦ ![fst _ _ ≫ fst _ _, fst _ _ ≫ snd _ _, snd _ _] i.down
    have h := ha.comp_left (Pi.lift l)
    simp only [comp_lift_assoc] at h
    erw [Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π] at h
    change AreHomotopic (lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ T) (snd _ _) ≫ T)
      (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ T) ≫ T) at h
    rw [CartesianMonoidalCategory.lift_comp_fst_snd] at h
    exact h
  obtain ⟨η, hInd, hη⟩ := localizationUnit_of_actionCoherence T T e hunit hreg h₀ h₁
  refine ⟨η, hInd, hη, ?_⟩
  obtain ⟨α, hα, hInduced⟩ := hInd
  intro a
  obtain ⟨f, g, hf, hg, ⟨τ⟩⟩ := hInduced a
  have hLoc := η.isLocalizationMorphism_app hη a
  have hfIso : IsIso (homMk f) := by
    apply (isEquivalenceEdge_edge_iff f).1
    rw [hf]
    exact hα a
  have hgMap : SSet.yonedaEquiv.symm g.edge =
      lift (SSet.yonedaEquiv.symm e.edge) (SSet.const a) ≫ T := by
    rw [hg]
    unfold actionCylinder
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, CartesianMonoidalCategory.lift_fst]
  rw [← hgMap, isEquivalenceEdge_edge_iff g, ← isIso_comp_left_iff (homMk f), homMk_comp_homMk τ]
  exact ⟨hLoc.isIso_homMk_of_mem, fun h ↦
    (essentialImageProperty (actAt T E)).prop_of_iso (@asIso _ _ _ _ (homMk (η.app a)) h).symm hLoc.prop_target⟩


/-- The original edge is the localization of the unit. The left whiskering is
the action of the localization functor on the original edge. -/
private theorem unitEdgeLocalization {C : SSet.{u}} [C.Quasicategory]
    (T : C ⊗ C ⟶ C) {unit E : C _⦋0⦌} (e : Edge unit E)
    (hL : IsLocalizationEndofunctor (actAt T E))
    (hE : essentialImageProperty (actAt T E) (mk E))
    (he : IsEquivalenceEdge (lift (SSet.const E) (SSet.yonedaEquiv.symm e.edge) ≫ T)) :
    IsLocalizationMorphism (essentialImageProperty (actAt T E)) (SSet.yonedaEquiv.symm e.edge) := by
  apply IsLocalizationMorphism.of_mem_arrowsInvertedBy hE
  rw [← HigherAlgebra.Localization.invertedEdges_eq_arrowsInvertedBy hL]
  change IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge ≫ actAt T E)
  unfold actAt
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
  exact he

/-- The section of the localization at E is obtained from the printed tensor triangle
and the inverse of e' tensored with E'. -/
private theorem localTargetOfUnitFactor {C : SSet.{u}} [C.Quasicategory]
    (T : C ⊗ C ⟶ C) {unit E E' : C _⦋0⦌} (e : Edge unit E) (e' : Edge unit E')
    (f : Edge E E') (τ : Edge.CompStruct e f e')
    (η : LocalizationUnit (actAt T E)) (hη : η.HasInvertibleWhiskerings)
    (hInd : isInducedUnit T e η)
    (he' : IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e'.edge) (SSet.const E') ≫ T)) :
    essentialImageProperty (actAt T E) (mk E') := by
  obtain ⟨α, hα, h⟩ := hInd
  obtain ⟨a, g, ha, hg, ⟨σ⟩⟩ := h E'
  let F := lift (𝟙 C) (SSet.const E') ≫ T
  have hG (w : (Δ[1] : SSet.{u}) ⟶ C) :
      w ≫ F = lift w (SSet.const E') ≫ T := by
    unfold F
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
  have hMap : SSet.yonedaEquiv.symm (e.map F).edge = SSet.yonedaEquiv.symm g.edge := by
    rw [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, hG, hg]
    unfold actionCylinder
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, CartesianMonoidalCategory.lift_fst]
  have hEdge := SSet.yonedaEquiv.symm.injective hMap
  have hs := (e.map F).src_eq.symm.trans ((congrArg (C.δ 1) hEdge).trans g.src_eq)
  have ht := (e.map F).tgt_eq.symm.trans ((congrArg (C.δ 0) hEdge).trans g.tgt_eq)
  let b := (f.map F).ofEq ht rfl
  let d := (e'.map F).ofEq hs rfl
  have haIso : IsIso (homMk a) := by
    apply (isEquivalenceEdge_edge_iff a).1
    rw [ha]
    exact hα E'
  have hdIso : IsIso (homMk d) := by
    apply (isEquivalenceEdge_edge_iff d).1
    change IsEquivalenceEdge (SSet.yonedaEquiv.symm (e'.map F).edge)
    rw [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, hG]
    exact he'
  have hComp : homMk g ≫ homMk b = homMk d :=
    homMk_comp_homMk ((τ.map F).ofEq hEdge rfl rfl)
  let r := homMk b ≫ inv (homMk d) ≫ inv (homMk a)
  obtain ⟨k, hk⟩ : ∃ k : Edge ((actAt T E).app (op ⦋0⦌) E') E', homMk k = r :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom r
  apply (HigherAlgebra.Localization.mem_iff_exists_localization_retraction
    (η.isLocalizationMorphism_app hη E')).2
  refine ⟨k, nonempty_compStruct_iff.2 ?_⟩
  rw [hk, ← homMk_comp_homMk σ, Category.assoc, SSet.HomotopyCategory.homMk_id]
  change homMk a ≫ homMk g ≫ homMk b ≫ inv (homMk d) ≫ inv (homMk a) = _
  rw [← Category.assoc (homMk g), hComp, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id]

private theorem localAlgebraInclusion {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p)
    (P : ObjectProperty X.HomotopyCategory)
    (hi : IsOperadMap ((fullSubcategory X P).ι ≫ p) p (fullSubcategory X P).ι) :
    let ι := (fullSubcategory X P).ι
    let Q := IsOperadMap (𝟙 FinitePointed.nerve.{u}) p
    let Q' := IsOperadMap (𝟙 FinitePointed.nerve.{u}) (ι ≫ p)
    let A := mapsOverSubcomplex (𝟙 _) p Q
    let B := mapsOverSubcomplex (𝟙 _) (ι ≫ p) Q'
    ∃ j : (B : SSet.{u}) ⟶ A,
      j ≫ mapsOverInclusion (𝟙 _) p Q = mapsOverInclusion (𝟙 _) (ι ≫ p) Q' ≫ (ihom _).map ι ∧
      SimplicialMap.IsFullyFaithful j ∧
      ∀ a : (A : SSet.{u}) _⦋0⦌, (∃ b, j.app (op ⦋0⦌) b = a) ↔
        ∀ v : FinitePointed.nerve.{u} _⦋0⦌,
          P (HomotopyCategory.mk ((mapsOverEvaluation (𝟙 _) p Q v).app (op ⦋0⦌) a)) := by
  intro ι Q Q' A B
  have hQ (F : FinitePointed.nerve.{u} ⟶ (fullSubcategory X P : SSet.{u})) :
      Q' F ↔ Q (F ≫ ι) := by
    refine ⟨fun hF ↦ hF.comp hi, fun hF ↦ ⟨?_, ?_⟩⟩
    · exact (Category.assoc _ _ _).symm.trans hF.1
    · intro e he
      obtain ⟨ho, hC⟩ := hF.2 e he
      refine ⟨?_, Operads.isCocartesianEdge_comp _ _ _ (isCocartesianEdge_fullSubcategory_ι _) ?_⟩
      · simpa only [Category.assoc] using ho
      · rw [Category.assoc]
        exact hC
  obtain ⟨j, hj⟩ := exists_comp_mapsOverInclusion_eq_comp_map ι p (𝟙 _)
    (Q := Q') (Q' := Q) fun F ↦ (hQ F).1
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  refine ⟨j, hj, isFullyFaithful_of_comp_mapsOverInclusion (fun F ↦ (hQ F).2) hj, fun a ↦ ?_⟩
  constructor
  · rintro ⟨b, rfl⟩ v
    exact prop_mapsOverEvaluation_app hj v b
  · intro ha
    let g : (Δ[0] : SSet.{u}) ⟶ A := SSet.const a
    have hG (t : (Δ[0] : SSet.{u}) _⦋0⦌) (v : FinitePointed.nerve.{u} _⦋0⦌) :
        P (HomotopyCategory.mk ((mapsOverEvaluation (𝟙 _) p Q v).app (op ⦋0⦌)
          (g.app (op ⦋0⦌) t))) := by
      unfold g
      rw [const_app_zero]
      exact ha v
    obtain ⟨g', hg'⟩ := exists_comp_eq (fun F ↦ (hQ F).2) hj g hG
    refine ⟨SSet.yonedaEquiv g', ?_⟩
    have h := congrArg SSet.yonedaEquiv hg'
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h



/-- The simplicial evaluation of an algebra at a vertex equals the value of its section. -/
private theorem mapsOverEvaluation_eq_section {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    (a : (mapsOverSubcomplex (𝟙 FinitePointed.nerve.{u}) p (IsOperadMap (𝟙 _) p) : SSet.{u}) _⦋0⦌)
    (v : FinitePointed.nerve.{u} _⦋0⦌) :
    (mapsOverEvaluation (𝟙 _) p (IsOperadMap (𝟙 _) p) v).app (op ⦋0⦌) a =
      ((overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) a.1).left).app (op ⦋0⦌) v := by
  let g := mapsOverInclusion (𝟙 FinitePointed.nerve.{u}) p (IsOperadMap (𝟙 _) p)
  have he := (uncurry_app_zero g v a).symm.trans
    (PresheafToposCotensors.uncurry_app_vertex g v a)
  change (mapsOverEvaluation (𝟙 _) p (IsOperadMap (𝟙 _) p) v).app (op ⦋0⦌) a =
    ((functionSpaceVertexEquiv _ _).symm
      ((mapsOverInclusion (𝟙 _) p (IsOperadMap (𝟙 _) p)).app (op ⦋0⦌) a)).app (op ⦋0⦌) v at he
  rw [functionSpaceVertexEquiv_symm_mapsOverInclusion] at he
  exact he

/-- An algebra takes values in the direct sums of a replete class exactly when
its underlying object at ⟨1⟩ belongs to that class. -/
private theorem commutativeAlgebraLocalValues {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {D : X _⦋0⦌ → Prop} (hD : IsRepleteClass p D)
    (a : (mapsOverSubcomplex (𝟙 FinitePointed.nerve.{u}) p (IsOperadMap (𝟙 _) p) : SSet.{u}) _⦋0⦌) :
    (∀ v : FinitePointed.nerve.{u} _⦋0⦌, directSums p D
      (HomotopyCategory.mk ((mapsOverEvaluation (𝟙 _) p (IsOperadMap (𝟙 _) p) v).app (op ⦋0⦌) a))) ↔
    D ((mapsOverEvaluation (𝟙 _) p (IsOperadMap (𝟙 _) p)
      (ComposableArrows.mk₀ (FinitePointed.obj 1))).app (op ⦋0⦌) a) := by
  let A := (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) a.1).left
  have hA : IsOperadMap (𝟙 _) p A := by
    have h := prop_of_mapsOverSubcomplex a
    rw [functionSpaceVertexEquiv_symm_mapsOverInclusion] at h
    exact h
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  have hover : p.app (op ⦋0⦌) (A.app (op ⦋0⦌) one) = one :=
    ConcreteCategory.congr_hom (congr_app hA.1 (op ⦋0⦌)) one
  have eqv (v : FinitePointed.nerve.{u} _⦋0⦌) :
      (mapsOverEvaluation (𝟙 _) p (IsOperadMap (𝟙 _) p) v).app (op ⦋0⦌) a =
        A.app (op ⦋0⦌) v := mapsOverEvaluation_eq_section a v
  change (∀ v, directSums p D (HomotopyCategory.mk
      ((mapsOverEvaluation (𝟙 _) p (IsOperadMap (𝟙 _) p) v).app (op ⦋0⦌) a))) ↔
    D ((mapsOverEvaluation (𝟙 _) p (IsOperadMap (𝟙 _) p) one).app (op ⦋0⦌) a)
  constructor
  · intro h
    rw [eqv one]
    have he := h one
    rw [eqv one] at he
    exact (hD.directSums_iff_of_one hover).1 he
  · intro h v
    rw [eqv one] at h
    rw [eqv v]
    obtain ⟨N, rfl⟩ := ComposableArrows.mk₀_surjective v
    exact (hD.directSums_iff (hA.isDirectSum_map (isDirectSum_edgeMk_ρ N))).2 (fun _ ↦ h)

open HigherToposTheory.PresentableFibrations (strictFiber)

private noncomputable def regularLocalFamily {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    (L : strictFiber p one ⟶ strictFiber p one)
    (v : FinitePointed.nerve.{u} _⦋0⦌) : strictFiber p v ⟶ strictFiber p v := by
  classical
  exact if h : v = one then h.symm ▸ L else 𝟙 _

private theorem regularLocalFamily_one {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    (L : strictFiber p one ⟶ strictFiber p one) : regularLocalFamily L one = L := by
  unfold regularLocalFamily
  rw [dite_eq_left rfl]

/-- Recover the compatible family on the fibers from the actual operation
compatibility of the regular localization. -/
private theorem regularLocalFamily_compatible {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    {T : strictFiber p one ⊗ strictFiber p one ⟶ strictFiber p one}
    (hT : binaryTensor p T) (L : strictFiber p one ⟶ strictFiber p one)
    (hcompat : ∀ (N : FinitePointed.{u})
        (G : (∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ strictFiber p one) ⟶ strictFiber p one),
        IsTensorFunctor p (T' := fun _ ↦ one) (fun i ↦ nerve.edgeMk (ρ N i))
          (nerve.edgeMk (allToOne N)) G →
        ∀ f : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ strictFiber p one),
          (∀ i, IsEquivalenceEdge (f i ≫ L)) → IsEquivalenceEdge (Pi.lift f ≫ G ≫ L)) :
    IsCompatibleFamily (𝟙 FinitePointed.nerve.{u}) p (regularLocalFamily L) := by
  apply (isCompatibleFamily_id_iff hp hop (G := T) hT).2
  rw [regularLocalFamily_one]
  intro f z hf
  let g : ULift.{u} (Fin 2) → ((Δ[1] : SSet.{u}) ⟶ strictFiber p one) :=
    fun i ↦ ![f, SSet.const z] i.down
  have hg (i : ULift.{u} (Fin 2)) : IsEquivalenceEdge (g i ≫ L) := by
    rcases i with ⟨i⟩
    fin_cases i
    · exact hf
    · change IsEquivalenceEdge (SSet.const z ≫ L)
      rw [SSet.const_comp]
      exact isEquivalenceEdge_const _
  have hh := hcompat (FinitePointed.obj 2) _ hT g hg
  have hEq : Pi.lift g ≫
      (lift (Pi.π (fun _ : ULift.{u} (Fin 2) ↦ strictFiber p one) ⟨0⟩)
        (Pi.π (fun _ : ULift.{u} (Fin 2) ↦ strictFiber p one) ⟨1⟩) ≫ T) ≫ L =
      (lift f (SSet.const z) ≫ T) ≫ L := by
    rw [← Category.assoc, ← Category.assoc (Pi.lift g),
      CartesianMonoidalCategory.comp_lift, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π]
    rfl
  exact hEq ▸ hh

/-- Postcomposition by the monoidal reflector takes the trivial algebra to the
initial algebra of the localized operad. -/
private theorem initialAlgebraPostcompose {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    (hq : IsCocartesianFibration q) (hoq : IsInfinityOperad q)
    {F : X ⟶ Y} (hF : IsOperadMap p q F)
    (hFC : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F))
    (triv : (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}) _⦋0⦌)
    (htriv : IsInitial _ triv) :
    ∃ b : (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) q : SSet.{u}) _⦋0⦌,
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk q) b.1).left =
        (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) triv.1).left ≫ F ∧
      IsInitial _ b := by
  have hA := (mem_algebraSubcomplex_zero (A := triv.1)).1 triv.2
  obtain ⟨b, hb, hbf⟩ := isOperadMap_iff_exists_mem.1 (hA.comp hF)
  let b' : (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) q : SSet.{u}) _⦋0⦌ := ⟨b, hb⟩
  refine ⟨b', hbf, (isInitial_algebraSubcomplex_iff_isCocartesianEdge hq hoq b').2 ?_⟩
  change IsCocartesianEdge q (nerveEdge (FinitePointed.allToOne (FinitePointed.obj 0)) ≫
    (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk q) b).left)
  rw [hbf, ← Category.assoc]
  exact hFC _ ((isInitial_algebraSubcomplex_iff_isCocartesianEdge hp hop triv).1 htriv)

open HigherToposTheory.SliceClassification (homEdge_yoneda)


/-- A component of the unit of the operadic reflector that is read in a fiber
is a localization morphism in that fiber. -/
private theorem reflectedFiberUnit {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    {p : X ⟶ O} [InnerFibration p] {v : O _⦋0⦌}
    {P : ObjectProperty X.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    {F : X ⟶ (fullSubcategory X P : SSet.{u})}
    (α : AdjunctionUnitTransformation F (fullSubcategory X P).ι) (hα : α.IsUnit)
    {L : strictFiber p v ⟶ strictFiber p v} (hL : IsLocalizationEndofunctor L)
    (hCompare : ∀ k : (Δ[1] : SSet.{u}) ⟶ strictFiber p v,
      IsLocalizationMorphism (essentialImageProperty L) k →
        IsLocalizationMorphism P (k ≫ pullback.fst p (SSet.const v)))
    {a b : (strictFiber p v) _⦋0⦌} (e : Edge a b)
    (he : SSet.yonedaEquiv.symm e.edge ≫ pullback.fst p (SSet.const v) =
      lift (SSet.const ((pullback.fst p (SSet.const v)).app (op ⦋0⦌) a)) (𝟙 _) ≫ α.h) :
    IsLocalizationMorphism (essentialImageProperty L) (SSet.yonedaEquiv.symm e.edge) := by
  have h := ((HigherAlgebra.Localization.isUnit_iff_forall_isLocalizationMorphism α).1 hα)
    ((pullback.fst p (SSet.const v)).app (op ⦋0⦌) a)
  rw [homEdge_yoneda, ← he, SSet.yonedaEquiv_symm_comp] at h
  exact HigherAlgebra.Localization.isLocalizationMorphism_essentialImageProperty hL hCompare e h

/-- A cylinder over the operadic base between two algebra sections is a map of
algebras, with the specified component at ⟨1⟩. -/
private theorem algebraEdgeOfCylinder {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {a b : (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}) _⦋0⦌}
    (H : FinitePointed.nerve.{u} ⊗ Δ[1] ⟶ X) (hH : H ≫ p = fst _ _)
    (h₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H =
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) a.1).left)
    (h₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H =
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) b.1).left) :
    ∃ k : Edge a b,
      (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _
        (SSet.yonedaEquiv.symm k.edge ≫ (algebraSubcomplex (𝟙 _) p).ι)).val = H := by
  let K := FinitePointed.nerve.{u}
  let U := Over.mk (𝟙 K)
  let V := Over.mk p
  let g := (overMappingSpaceHomEquiv U V (Δ[1] : SSet.{u})).symm
    ⟨H, by change H ≫ p = fst _ _ ≫ 𝟙 _; rw [Category.comp_id, hH]⟩
  have hg : (overMappingSpaceHomEquiv U V (Δ[1] : SSet.{u}) g).val = H := by
    unfold g
    rw [Equiv.apply_symm_apply]
  have face {c : (overMappingSpace U V) _⦋0⦌} (t : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (ht : lift (𝟙 K) (SSet.const (SSet.yonedaEquiv t)) ≫ H =
        (overMappingSpaceVertexEquiv U V c).left) :
      t ≫ g = SSet.yonedaEquiv.symm c := by
    apply (overMappingSpaceHomEquiv U V (Δ[0] : SSet.{u})).injective
    apply Subtype.ext
    have h : (overMappingSpaceHomEquiv U V Δ[0] (t ≫ g)).val = K ◁ t ≫ H := by
      rw [← hg]
      change _ = K ◁ t ≫ _
      rw [overMappingSpaceHomEquiv_val, overMappingSpaceHomEquiv_val, Category.assoc,
        uncurry_natural_left]
    have ht' := overMappingSpaceVertexEquiv_symm_apply U V (overMappingSpaceVertexEquiv U V c)
    rw [Equiv.symm_apply_apply] at ht'
    rw [h, ht', ← ht]
    have ht'' : (SSet.const (SSet.yonedaEquiv t) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = t :=
      (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
    have he : K ◁ t = fst K Δ[0] ≫ lift (𝟙 K) (SSet.const (SSet.yonedaEquiv t)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, Category.comp_id]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd]
        calc
          snd K Δ[0] ≫ t = snd K Δ[0] ≫ SSet.const (SSet.yonedaEquiv t) :=
            congrArg (snd K Δ[0] ≫ ·) ht''.symm
          _ = SSet.const (SSet.yonedaEquiv t) := SSet.comp_const _ _
          _ = fst K Δ[0] ≫ SSet.const (SSet.yonedaEquiv t) := (SSet.comp_const _ _).symm
    exact (congrArg (· ≫ H) he).trans (Category.assoc _ _ _)
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ g = SSet.yonedaEquiv.symm a.1 := by
    apply face
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
    exact h₀
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.yonedaEquiv.symm b.1 := by
    apply face
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
    exact h₁
  let e : Edge a.1 b.1 := Edge.mk (SSet.yonedaEquiv g)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsrc, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, htgt, Equiv.apply_symm_apply])
  obtain ⟨k, hk⟩ := exists_fullSubcategory_edge (x := a) (y := b) e
  refine ⟨k, ?_⟩
  have h : SSet.yonedaEquiv.symm k.edge ≫ (algebraSubcomplex (𝟙 _) p).ι = g :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg (fun r : Edge a.1 b.1 ↦ SSet.yonedaEquiv.symm r.edge) hk).trans
        (Equiv.symm_apply_apply _ _))
  exact (congrArg (fun w ↦ (overMappingSpaceHomEquiv U V Δ[1] w).val) h).trans hg

/-- A map between quasicategories is fully faithful if, whenever the target mapping
space is nonempty, both mapping spaces are weakly contractible. -/
private theorem fullFaithfulOfMappingContractible {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (h : ∀ x y : C _⦋0⦌, Nonempty ((LeanFormalizations.Quasicategories.rightMappingSpace (F.app (op ⦋0⦌) x)
        (F.app (op ⦋0⦌) y)) _⦋0⦌) →
      IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace x y) ∧
        IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y))) :
    SimplicialMap.IsFullyFaithful F := by
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap F).2
  intro x y
  let f := LeanFormalizations.Quasicategories.rightMappingSpaceMap F x y
  let Y := LeanFormalizations.Quasicategories.rightMappingSpace (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have : Y.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  change LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse f
  by_cases hy : Nonempty (Y _⦋0⦌)
  · have hw := simplicialGeometricWeakEquivalences_of_isWeaklyContractible f (h x y hy).1 (h x y hy).2
    exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan f).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hw)
  · have hEmpty := not_nonempty_iff.mp hy
    have : IsIso f := isIso_of_isEmpty_zero f ⟨fun a ↦ hy ⟨f.app (op ⦋0⦌) a⟩⟩ hEmpty
    exact hasSimplicialHomotopyInverse_of_isIso f

private theorem algebraPostcompose_section {X Y : SSet.{u}}
    {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}} {F : X ⟶ Y}
    {j : (algebraSubcomplex (𝟙 _) p : SSet.{u}) ⟶ algebraSubcomplex (𝟙 _) q}
    (hj : j ≫ mapsOverInclusion (𝟙 _) q (IsOperadMap (𝟙 _) q) =
      mapsOverInclusion (𝟙 _) p (IsOperadMap (𝟙 _) p) ≫ (ihom _).map F)
    (a : (algebraSubcomplex (𝟙 _) p : SSet.{u}) _⦋0⦌) :
    (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk q) (j.app (op ⦋0⦌) a).1).left =
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) a.1).left ≫ F := by
  exact postcomp_app_vertex (P := IsOperadMap (𝟙 _) p) (Q := IsOperadMap (𝟙 _) q) hj a

private theorem algebraVertexEvaluation {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    (ev : overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) ⟶
      strictFiber p one)
    (hev : ev ≫ pullback.fst p (SSet.const one) =
      lift (SSet.const one) (𝟙 _) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ (𝟙 _)).val)
    (a : (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)) _⦋0⦌) :
    ((ev ≫ pullback.fst p (SSet.const one)).app (op ⦋0⦌) a) =
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) a).left.app (op ⦋0⦌) one := by
  rw [hev, overMappingSpaceHomEquiv_val, Category.id_comp, overMappingSpaceVertexEquiv_left]
  exact PresheafToposCotensors.uncurry_app_vertex _ _ _

/-- Evaluate at ⟨1⟩ the algebra edge induced by the reflector unit. -/
private theorem reflectedAlgebraUnit {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} [InnerFibration p]
    {P : ObjectProperty X.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    {F : X ⟶ (fullSubcategory X P : SSet.{u})}
    (α : AdjunctionUnitTransformation F (fullSubcategory X P).ι) (hα : α.IsUnit)
    (hαp : α.h ≫ p = fst _ _ ≫ p)
    {L : strictFiber p one ⟶ strictFiber p one} (hL : IsLocalizationEndofunctor L)
    (hCompare : ∀ k : (Δ[1] : SSet.{u}) ⟶ strictFiber p one,
      IsLocalizationMorphism (essentialImageProperty L) k →
        IsLocalizationMorphism P (k ≫ pullback.fst p (SSet.const one)))
    (ev : overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) ⟶
      strictFiber p one)
    (hev : ev ≫ pullback.fst p (SSet.const one) =
      lift (SSet.const one) (𝟙 _) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ (𝟙 _)).val)
    (a b : (algebraSubcomplex (𝟙 _) p : SSet.{u}) _⦋0⦌)
    (hb : (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) b.1).left =
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) a.1).left ≫ F ≫ (fullSubcategory X P).ι) :
    ∃ k : Edge a b, IsLocalizationMorphism (essentialImageProperty L)
      (SSet.yonedaEquiv.symm k.edge ≫ (algebraSubcomplex (𝟙 _) p).ι ≫ ev) := by
  let A := (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) a.1).left
  have hA : A ≫ p = 𝟙 _ := Over.w (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) a.1)
  let H := A ▷ (Δ[1] : SSet.{u}) ≫ α.h
  have hH : H ≫ p = fst _ _ := by
    unfold H
    rw [Category.assoc, hαp, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      Category.assoc, hA, Category.comp_id]
  have h₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H = A := by
    have h : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        (A ▷ (Δ[1] : SSet.{u})) = A ≫ SSet.ι₀ := by
      rw [CartesianMonoidalCategory.lift_whiskerRight]
      change _ = A ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
      rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const, Category.id_comp]
    unfold H
    rw [← Category.assoc, h, Category.assoc, α.h₀]
    exact Category.comp_id A
  have h₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H =
    (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) b.1).left := by
    have h : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        (A ▷ (Δ[1] : SSet.{u})) = A ≫ SSet.ι₁ := by
      rw [CartesianMonoidalCategory.lift_whiskerRight]
      change _ = A ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
      rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const, Category.id_comp]
    unfold H
    rw [← Category.assoc, h, Category.assoc, α.h₁, hb]
  obtain ⟨k, hk⟩ := algebraEdgeOfCylinder H hH h₀ h₁
  let ev₁ := (algebraSubcomplex (𝟙 _) p).ι ≫ ev
  have he : SSet.yonedaEquiv.symm (k.map ev₁).edge ≫ pullback.fst p (SSet.const one) =
      lift (SSet.const ((pullback.fst p (SSet.const one)).app (op ⦋0⦌)
        (ev₁.app (op ⦋0⦌) a))) (𝟙 _) ≫ α.h := by
    rw [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, Category.assoc]
    change (SSet.yonedaEquiv.symm k.edge ≫ (algebraSubcomplex (𝟙 _) p).ι) ≫
      ev ≫ pullback.fst p (SSet.const one) = _
    have hEval : (SSet.yonedaEquiv.symm k.edge ≫ (algebraSubcomplex (𝟙 _) p).ι) ≫
        ev ≫ pullback.fst p (SSet.const one) = lift (SSet.const one) (𝟙 _) ≫ H := by
      rw [hev, overMappingSpaceHomEquiv_val, Category.id_comp, ← hk,
        overMappingSpaceHomEquiv_val, uncurry_natural_left]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    rw [hEval]
    change lift (SSet.const one) (𝟙 _) ≫ H =
      lift (SSet.const ((ev ≫ pullback.fst p (SSet.const one)).app (op ⦋0⦌) a.1)) (𝟙 _) ≫ α.h
    rw [algebraVertexEvaluation ev hev a.1]
    unfold H
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  refine ⟨k, ?_⟩
  rw [← HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map]
  exact reflectedFiberUnit α hα hL hCompare (k.map ev₁) he

/-- All arrows from the trivial algebra evaluate to the same homotopy class.
The section's chosen arrow therefore has the reflector's localization property. -/
private theorem localizationOfInitialAlgebraEvaluation {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}}
    {a b : (algebraSubcomplex (𝟙 _) p : SSet.{u}) _⦋0⦌} (ha : IsInitial _ a)
    {C : SSet.{u}} [C.Quasicategory] (v : (algebraSubcomplex (𝟙 _) p : SSet.{u}) ⟶ C)
    {P : ObjectProperty C.HomotopyCategory} (hP : P.IsClosedUnderIsomorphisms)
    [(algebraSubcomplex (𝟙 _) p : SSet.{u}).Quasicategory]
    (k₀ k₁ : Edge a b)
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm (k₀.map v).edge)) :
    IsLocalizationMorphism P (SSet.yonedaEquiv.symm (k₁.map v).edge) := by
  obtain ⟨hi⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 ha).isInitial_homotopyCategory
  have hk := congrArg (mapHomotopyCategory v).map (hi.hom_ext (homMk k₀) (homMk k₁))
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hk
  let pt := v.app (op ⦋0⦌) b
  let i := Edge.id pt
  have : IsIso (homMk i) := by unfold i; rw [SSet.HomotopyCategory.homMk_id]; infer_instance
  exact h.of_comp_isIso hP i (by rw [show homMk i = 𝟙 _ from SSet.HomotopyCategory.homMk_id _,
    Category.comp_id, hk])

private theorem weaklyContractibleMappingOfFullyFaithful {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} (hF : SimplicialMap.IsFullyFaithful F) (x y : C _⦋0⦌) :
    IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace x y) ↔
      IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace
        (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)) := by
  have hw :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap F).1 hF x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
  exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hw))

/-- An arrow exhibiting localization is initial among arrows with local targets.
Its lift projects to the literal join-extension vertex. -/
private theorem initialLocalSliceLift {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    {x : C _⦋0⦌}
    (v : (LeanFormalizations.Quasicategories.joinExtensions (SSet.const x :
      (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (hv : let f := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        (LeanFormalizations.Quasicategories.joinExtensionsSimplexEquiv (SSet.const x) ⦋0⦌ v).val
      IsLocalizationMorphism P f) :
    let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
    let π := pullback.fst (simplicialUndercategoryProjection a) (fullSubcategory C P).ι
    let I := simplicialUndercategoryIsoShared a
    ∃ l : (localizationUndercategory C P x) _⦋0⦌,
      LeanFormalizations.Quasicategories.IsInitial _ l ∧ (π ≫ I.hom).app (op ⦋0⦌) l = v := by
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let I := simplicialUndercategoryIsoShared a
  let f := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (LeanFormalizations.Quasicategories.joinExtensionsSimplexEquiv a ⦋0⦌ v).val
  obtain ⟨hEnd, e, he⟩ := underUnitEdge v
  change SSet.yonedaEquiv.symm e.edge = f at he
  change IsLocalizationMorphism P f at hv
  have hsrc : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    calc
      _ = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) := by
        rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      _ = x := by rw [← he, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq]
  have htarget : P (HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := hv.1
  let loc := localizationUndercategoryVertex P f htarget
  have hinit := (isLocalizationMorphism_iff_isInitial P f htarget).1 hv
  have hproject : ∀ (x' : C _⦋0⦌) (h : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x'),
      let loc' : (localizationUndercategory C P x') _⦋0⦌ :=
        Eq.rec (motive := fun c _ ↦ (localizationUndercategory C P c) _⦋0⦌) loc h
      ((pullback.fst (simplicialUndercategoryProjection (SSet.const x'))
        (fullSubcategory C P).ι).app (op ⦋0⦌) loc').right =
          (simplicialJoinStdIso 0 0).hom ≫ f := by
    intro x' h
    subst x'
    let j := pullback.fst (simplicialUndercategoryProjection (SSet.const
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) : (Δ[0] : SSet.{u}) ⟶ C))
      (fullSubcategory C P).ι
    change (j.app (op ⦋0⦌) loc).right = _
    have hh := localizationUndercategoryVertex_fst P f htarget
    have hk : SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) loc) = SSet.const loc ≫ j :=
      (SSet.yonedaEquiv_symm_comp loc j).symm.trans
        (congrArg (· ≫ j) (SSet.yonedaEquiv_symm_zero loc))
    change SSet.const loc ≫ j = _ at hh
    rw [← hk] at hh
    have h := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv _ Δ[0] k).val) hh
    rw [Equiv.apply_symm_apply, simplicialUndercategoryHomEquiv_stdSimplex_right,
      Equiv.apply_symm_apply] at h
    exact h
  let l : (localizationUndercategory C P x) _⦋0⦌ :=
    Eq.rec (motive := fun c _ ↦ (localizationUndercategory C P c) _⦋0⦌) loc hsrc
  have hl : LeanFormalizations.Quasicategories.IsInitial _ l := by
    have init (x' : C _⦋0⦌) (h : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x') :
        LeanFormalizations.Quasicategories.IsInitial (localizationUndercategory C P x')
          (Eq.rec (motive := fun c _ ↦ (localizationUndercategory C P c) _⦋0⦌) loc h) := by
      subst x'
      exact hinit
    exact init x hsrc
  let π := pullback.fst (simplicialUndercategoryProjection a) (fullSubcategory C P).ι
  have hv' : I.hom.app (op ⦋0⦌) (π.app (op ⦋0⦌) l) = v := by
    have h := hproject x hsrc
    apply (LeanFormalizations.Quasicategories.joinExtensionsSimplexEquiv a ⦋0⦌).injective
    apply Subtype.ext
    change (I.hom.app (op ⦋0⦌) (π.app (op ⦋0⦌) l)).right = _
    rw [simplicialUndercategoryIsoShared_hom_app_right]
    change (π.app (op ⦋0⦌) l).right = _
    rw [show (π.app (op ⦋0⦌) l).right = _ from h]
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ _ = _
    unfold f
    rw [Iso.hom_inv_id_assoc]
  exact ⟨l, hl, hv'⟩

/-- An arrow exhibiting localization is initial among arrows with local targets.
The full inclusion into the exact join slice preserves its mapping space. -/
private theorem localSliceMapping {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    {x : C _⦋0⦌}
    (v w : (LeanFormalizations.Quasicategories.joinExtensions (SSet.const x :
      (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (hv : let f := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        (LeanFormalizations.Quasicategories.joinExtensionsSimplexEquiv (SSet.const x) ⦋0⦌ v).val
      IsLocalizationMorphism P f)
    (hw : P (HomotopyCategory.mk ((LeanFormalizations.Quasicategories.joinExtensionsProjection
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) w))) :
    IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace v w) := by
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let U := simplicialUndercategory a
  let I := simplicialUndercategoryIsoShared a
  let π := pullback.fst (simplicialUndercategoryProjection a) (fullSubcategory C P).ι
  obtain ⟨l, hl, hv'⟩ := initialLocalSliceLift P v hv
  let y : U _⦋0⦌ := I.inv.app (op ⦋0⦌) w
  have hy : P (HomotopyCategory.mk ((simplicialUndercategoryProjection a).app (op ⦋0⦌) y)) := by
    change P (HomotopyCategory.mk ((I.inv ≫ simplicialUndercategoryProjection a).app (op ⦋0⦌) w))
    rw [← simplicialUndercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
    exact hw
  let t := (simplicialUndercategoryProjection a).app (op ⦋0⦌) y
  let t' : (fullSubcategory C P : SSet.{u}) _⦋0⦌ :=
    ⟨t, (mem_fullSubcategory_obj_zero P t).2 hy⟩
  let yy : (Δ[0] : SSet.{u}) ⟶ localizationUndercategory C P x :=
    pullback.lift (SSet.const y) (SSet.const t') (by rw [SSet.const_comp, SSet.const_comp]; rfl)
  let l' := SSet.yonedaEquiv yy
  have hl' : π.app (op ⦋0⦌) l' = y := by
    unfold l' π
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hQ : U.Quasicategory := quasicategory_simplicialUndercategory a
  have : InnerFibration (LeanFormalizations.Quasicategories.joinExtensionsProjection a) := ⟨
    LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _
      (LeanFormalizations.Quasicategories.leftFibrations_joinExtensionsProjection a)⟩
  have hQU : (LeanFormalizations.Quasicategories.joinExtensions a).Quasicategory :=
    quasicategory_of_innerFibration (LeanFormalizations.Quasicategories.joinExtensionsProjection a)
  have : InnerFibration (simplicialUndercategoryProjection a) := ⟨
    LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection a))⟩
  have hπ := isFullyFaithful_pullback_fst_of_innerFibration (simplicialUndercategoryProjection a)
    (fullSubcategory C P).ι (isFullyFaithful_fullSubcategory_ι P)
  have hI : SimplicialMap.IsFullyFaithful I.hom :=
    ((SimplicialMap.isGeometricEquivalence_iff I.hom).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso I.hom)).1
  have hW := (weaklyContractibleMappingOfFullyFaithful (AccessibleLocalization.isFullyFaithful_comp hπ hI) l l').1
    ((isWeaklyContractible_iff_shared _).2
      (HigherAlgebra.Pointed.isWeaklyContractible_rightMappingSpace_of_isInitial hl l'))
  change IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace
    (I.hom.app (op ⦋0⦌) (π.app (op ⦋0⦌) l))
    (I.hom.app (op ⦋0⦌) (π.app (op ⦋0⦌) l'))) at hW
  change I.hom.app (op ⦋0⦌) (π.app (op ⦋0⦌) l) = v at hv'
  rw [hv', hl'] at hW
  have hw' : I.hom.app (op ⦋0⦌) y = w :=
    ConcreteCategory.congr_hom (congr_app I.inv_hom_id (op ⦋0⦌)) w
  rwa [hw'] at hW

/-- Two localization arrows from the same unit are isomorphic in the given slice. -/
private theorem isoLocalSlice {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {x : C _⦋0⦌}
    (v w : (LeanFormalizations.Quasicategories.joinExtensions (SSet.const x :
      (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (hv : IsLocalizationMorphism P ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (LeanFormalizations.Quasicategories.joinExtensionsSimplexEquiv (SSet.const x) ⦋0⦌ v).val))
    (hw : IsLocalizationMorphism P ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (LeanFormalizations.Quasicategories.joinExtensionsSimplexEquiv (SSet.const x) ⦋0⦌ w).val)) :
    Nonempty (HomotopyCategory.mk v ≅ HomotopyCategory.mk w) := by
  obtain ⟨l, hi, hπ⟩ := initialLocalSliceLift P v hv
  obtain ⟨l', hi', hπ'⟩ := initialLocalSliceLift P w hw
  obtain ⟨hl⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hi).isInitial_homotopyCategory
  obtain ⟨hl'⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hi').isInitial_homotopyCategory
  let f := pullback.fst (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (fullSubcategory C P).ι ≫ (simplicialUndercategoryIsoShared (SSet.const x)).hom
  have h := (mapHomotopyCategory f).mapIso (hl.uniqueUpToIso hl')
  change HomotopyCategory.mk (f.app (op ⦋0⦌) l) ≅ HomotopyCategory.mk (f.app (op ⦋0⦌) l') at h
  rw [show f.app (op ⦋0⦌) l = v from hπ, show f.app (op ⦋0⦌) l' = w from hπ'] at h
  exact ⟨h⟩

open HigherToposTheory.SliceClassification (homEdge homEdge_naturality)

private noncomputable abbrev algebraSectionTarget {A C : SSet.{u}} (v : A ⟶ C) (triv : A _⦋0⦌)
    (s : A ⟶ joinExtensions (SSet.const triv : (Δ[0] : SSet.{u}) ⟶ A)) :
    A ⟶ joinExtensions (SSet.const (v.app (op ⦋0⦌) triv) : (Δ[0] : SSet.{u}) ⟶ C) :=
  s ≫ ((joinExtensionsArrow (Δ[0] : SSet.{u})).map
    (Under.homMk (U := Under.mk (SSet.const triv))
      (V := Under.mk (SSet.const (v.app (op ⦋0⦌) triv))) v (SSet.const_comp triv v))).left

private theorem algebraSectionTarget_projection {A C : SSet.{u}} (v : A ⟶ C) (triv : A _⦋0⦌)
    (s : A ⟶ joinExtensions (SSet.const triv : (Δ[0] : SSet.{u}) ⟶ A))
    (hs : s ≫ joinExtensionsProjection (SSet.const triv) = 𝟙 _) :
    algebraSectionTarget v triv s ≫ joinExtensionsProjection (SSet.const (v.app (op ⦋0⦌) triv)) = v := by
  let π := joinExtensionsProjection (SSet.const (v.app (op ⦋0⦌) triv) : (Δ[0] : SSet.{u}) ⟶ C)
  let f := (joinExtensionsArrow (Δ[0] : SSet.{u})).map
    (Under.homMk (U := Under.mk (SSet.const triv))
      (V := Under.mk (SSet.const (v.app (op ⦋0⦌) triv))) v (SSet.const_comp triv v))
  have hf : f.left ≫ π = joinExtensionsProjection (SSet.const triv) ≫ v := f.w
  calc
    (s ≫ f.left) ≫ π = s ≫ f.left ≫ π := Category.assoc _ _ _
    _ = s ≫ joinExtensionsProjection (SSet.const triv) ≫ v := congrArg (s ≫ ·) hf
    _ = (s ≫ joinExtensionsProjection (SSet.const triv)) ≫ v := (Category.assoc _ _ _).symm
    _ = v := (congrArg (· ≫ v) hs).trans (Category.id_comp _)

private noncomputable abbrev sectionArrow {C : SSet.{u}} {x : C _⦋0⦌}
    (z : (joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ C :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (joinExtensionsSimplexEquiv (SSet.const x) ⦋0⦌ z).val

/-- Construct the local algebra inclusion and compare the reflected trivial algebra's unit
with the edge selected by the given section. An algebra `A` lies in the image exactly when the
localization unit `e ⊗ id : A ≃ 1 ⊗ A ⟶ E ⊗ A` is an equivalence. HA p. 718 prints the target
of this map as `E ⊗ E`, which is a misprint for `E ⊗ A`. -/
private theorem localizedAlgebraModel {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p)
    (hop : IsInfinityOperad (p ≫ 𝟙 _))
    (ev1Fun : overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) ⟶ strictFiber p one)
    (hev : ev1Fun ≫ pullback.fst p (SSet.const one) =
      lift (SSet.const one) (𝟙 _) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ (𝟙 _)).val)
    (triv : (algebraSubcomplex (𝟙 _) p : SSet.{u}) _⦋0⦌) (ht : IsInitial _ triv)
    (s : (algebraSubcomplex (𝟙 _) p : SSet.{u}) ⟶
      joinExtensions (SSet.const triv : (Δ[0] : SSet.{u}) ⟶ (algebraSubcomplex (𝟙 _) p : SSet.{u})))
    (hs : s ≫ joinExtensionsProjection (SSet.const triv) = 𝟙 _)
    {E : (strictFiber p one) _⦋0⦌}
    (e : Edge (((algebraSubcomplex (𝟙 _) p).ι ≫ ev1Fun).app (op ⦋0⦌) triv) E)
    (T : strictFiber p one ⊗ strictFiber p one ⟶ strictFiber p one)
    (hT : ∃ F₀ F₁ H, IsFiberTransport p (ρ (FinitePointed.obj 2) ⟨0⟩) F₀ ∧
      IsFiberTransport p (ρ (FinitePointed.obj 2) ⟨1⟩) F₁ ∧
      IsFiberTransport p (allToOne (FinitePointed.obj 2)) H ∧ AreHomotopic (lift F₀ F₁ ≫ T) H)
    (h₀ : IsEquivalenceEdge (lift (SSet.const E) (SSet.yonedaEquiv.symm e.edge) ≫ T))
    (h₁ : IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const E) ≫ T)) :
    let C := strictFiber p one
    let L := lift (SSet.const E) (𝟙 C) ≫ T
    let ev1 := (algebraSubcomplex (𝟙 _) p).ι ≫ ev1Fun
    IsLocalizationMorphism (essentialImageProperty L) (SSet.yonedaEquiv.symm e.edge) ∧
    (∀ {E' : C _⦋0⦌} (e' : Edge (ev1.app (op ⦋0⦌) triv) E')
      (f : Edge E E'), Edge.CompStruct e f e' →
      IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e'.edge) (SSet.const E') ≫ T) →
        essentialImageProperty L (mk E')) ∧
    (∀ y : C _⦋0⦌, essentialImageProperty L (mk y) ↔
      IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const y) ≫ T)) ∧
    ∃ P : ObjectProperty X.HomotopyCategory,
      let q := (fullSubcategory X P).ι ≫ p
      IsCocartesianFibration q ∧ IsInfinityOperad q ∧
      ∃ j : (algebraSubcomplex (𝟙 _) q : SSet.{u}) ⟶ algebraSubcomplex (𝟙 _) p,
        j ≫ mapsOverInclusion (𝟙 _) p (IsOperadMap (𝟙 _) p) =
          mapsOverInclusion (𝟙 _) q (IsOperadMap (𝟙 _) q) ≫ (ihom _).map (fullSubcategory X P).ι ∧
        SimplicialMap.IsFullyFaithful j ∧
        (∀ a : (algebraSubcomplex (𝟙 _) p : SSet.{u}) _⦋0⦌,
          (∃ b, j.app (op ⦋0⦌) b = a) ↔ essentialImageProperty L (mk (ev1.app (op ⦋0⦌) a))) ∧
        ∃ b : (algebraSubcomplex (𝟙 _) q : SSet.{u}) _⦋0⦌, IsInitial _ b ∧
          IsLocalizationMorphism (essentialImageProperty L)
            (sectionArrow ((algebraSectionTarget ev1 triv s).app (op ⦋0⦌) (j.app (op ⦋0⦌) b))) := by
  intro C L ev1
  have hOp := hop
  rw [Category.comp_id] at hOp
  have hu := initialAlgebraUnit hp hOp ev1Fun hev triv ht
  obtain ⟨hL, compat, ⟨hLC, hspec⟩, hi, F, α, hF, hα, hadj, hmon⟩ :=
    idempotentLocalizationSymmetricMonoidal X p ⟨hp, hop⟩ _ E e T hu hT h₀ h₁
  obtain ⟨x₀, d, hd, hdc⟩ := hu
  obtain ⟨η, hInd, hη, hLocal⟩ :=
    regularLocalizationUnit hp hOp e T (binaryTensorOfTransports T hT) d hd hdc h₀ h₁
  have hOpLC := hspec.2
  dsimp only at hOpLC
  rw [Category.comp_id] at hOpLC
  obtain ⟨b, hb, hbInit⟩ := initialAlgebraPostcompose hp hOp hspec.1 hOpLC hmon.2.1 hmon.2.2 triv ht
  let K := regularLocalFamily L
  have hc : IsCompatibleFamily (𝟙 FinitePointed.nerve.{u}) p K :=
    regularLocalFamily_compatible hp hop (binaryTensorOfTransports T hT) L
      (fun N G hG ↦ compat N G (isTensorFunctor_iff.1 hG))
  have hlocK : ∀ t : FinitePointed.nerve.{u} _⦋0⦌, t = one →
      IsLocalizationEndofunctor (K t) := fun t ht ↦ by
    subst t
    change IsLocalizationEndofunctor (regularLocalFamily L _)
    rw [regularLocalFamily_one]
    exact hL
  have hD := hc.isRepleteClass isInfinityOperad_id hp hop hlocK
  let images : X _⦋0⦌ → Prop := fun x ↦ ∃ c : C _⦋0⦌,
    (L ≫ pullback.fst p (SSet.const one)).app (op ⦋0⦌) c = x
  let P := directSums p (IsLocalObject (𝟙 _) K)
  have hImages : images = fun x ↦ ∃ (t : FinitePointed.nerve.{u} _⦋0⦌)
      (c : (strictFiber p t) _⦋0⦌), t = one ∧
        (K t ≫ pullback.fst p (SSet.const t)).app (op ⦋0⦌) c = x := by
    funext x
    apply propext
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨one, c, rfl, by unfold K; rw [regularLocalFamily_one]; exact hc⟩
    · rintro ⟨t, c, rfl, hc⟩
      unfold K at hc
      rw [regularLocalFamily_one] at hc
      exact ⟨c, hc⟩
  have hP : directSums p images = P := by
    unfold P
    rw [hImages]
    have hD := directSums_values (r := 𝟙 _) (L := K) hp
    rw [Category.comp_id] at hD
    exact hD
  let LC := fullSubcategory X (directSums p images)
  change IsOperadMap (LC.ι ≫ p) p LC.ι at hi
  obtain ⟨j, hj, hjFF, hRange⟩ := localAlgebraInclusion hp (directSums p images) hi
  have hAt (a : (algebraSubcomplex (𝟙 _) p : SSet.{u}) _⦋0⦌) :
      (∃ b, j.app (op ⦋0⦌) b = a) ↔
        IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge)
          (SSet.const (ev1.app (op ⦋0⦌) a)) ≫ T) := by
    have hd := hRange a
    change (∃ b, j.app (op ⦋0⦌) b = a) ↔ _ at hd
    refine hd.trans ?_
    rw [hP]
    have hD' : IsRepleteClass p (IsLocalObject (𝟙 _) K) := by
      rw [Category.comp_id] at hD
      exact hD
    refine (commutativeAlgebraLocalValues hD' a).trans ?_
    have hv := mapsOverEvaluation_eq_section (p := p) a one
    have heval : (ev1 ≫ pullback.fst p (SSet.const one)).app (op ⦋0⦌) a =
        (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) a.1).left.app (op ⦋0⦌) one := by
      exact algebraVertexEvaluation ev1Fun hev a.1
    rw [hv, ← heval]
    change IsLocalObject (𝟙 _) K ((pullback.fst p (SSet.const one)).app (op ⦋0⦌)
      (ev1.app (op ⦋0⦌) a)) ↔ _
    exact (isLocalObject_iff rfl _).trans (by
      unfold K
      rw [regularLocalFamily_one]
      exact hLocal _)
  refine ⟨unitEdgeLocalization T e hL ((hLocal E).2 h₁) h₀,
    fun e' f τ h' ↦ localTargetOfUnitFactor T e e' f τ η hη hInd h',
    hLocal, directSums p images, hspec.1, hOpLC, j, hj, hjFF,
    fun a ↦ (hAt a).trans (hLocal _).symm, b, hbInit, ?_⟩
  have hPres : (directSums p images).IsClosedUnderIsomorphisms := by
    rw [hP]
    have h := hc.isClosedUnderIsomorphisms isInfinityOperad_id hp hop hlocK
    rw [Category.comp_id] at h
    exact h
  have hCompare (k : (Δ[1] : SSet.{u}) ⟶ C)
      (hk : IsLocalizationMorphism (essentialImageProperty L) k) :
      IsLocalizationMorphism (directSums p images) (k ≫ pullback.fst p (SSet.const one)) := by
    rw [hP]
    have hk' : IsLocalizationMorphism (essentialImageProperty (K one)) k := by
      unfold K
      rw [regularLocalFamily_one]
      exact hk
    have ht := hc.isLocalizationMorphism_comp_fst_of_one isInfinityOperad_id hp hop hlocK
      (T := one) (by rfl) hk'
    rw [Category.comp_id] at ht
    exact ht
  have hpI : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : InnerFibration (Over.mk p).hom := hpI
  have : (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : (algebraSubcomplex (𝟙 _) p : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hb' := (algebraPostcompose_section hj b).trans
    ((congrArg (· ≫ LC.ι) hb).trans
      (Category.assoc (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) triv.1).left F LC.ι))
  obtain ⟨k, hk⟩ := @reflectedAlgebraUnit X _ p hpI (directSums p images) hPres F α hadj hα
    L hL hCompare ev1Fun hev triv (j.app (op ⦋0⦌) b) hb'
  obtain ⟨k', hk', -, -, -⟩ := sectionEdgeEvaluation ev1Fun hev s hs (a := j.app (op ⦋0⦌) b)
  have h := localizationOfInitialAlgebraEvaluation ht ev1 (inferInstance : (essentialImageProperty L).IsClosedUnderIsomorphisms)
    k k' ((congrArg (IsLocalizationMorphism (essentialImageProperty L))
      (HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map k ev1)).mpr hk)
  exact (congrArg (IsLocalizationMorphism (essentialImageProperty L))
    ((HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map k' ev1).trans hk')).mp h

private theorem transportsOfBinaryTensor {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {T : nerveFiber p (FinitePointed.obj 1) ⊗ nerveFiber p (FinitePointed.obj 1) ⟶
      nerveFiber p (FinitePointed.obj 1)} (hT : binaryTensor p T) :
    ∃ F₀ F₁ H, IsFiberTransport p (ρ (FinitePointed.obj 2) ⟨0⟩) F₀ ∧
      IsFiberTransport p (ρ (FinitePointed.obj 2) ⟨1⟩) F₁ ∧
      IsFiberTransport p (allToOne (FinitePointed.obj 2)) H ∧ AreHomotopic (lift F₀ F₁ ≫ T) H := by
  obtain ⟨F, H, hF, hH, ht⟩ := hT
  have hF' (i : ULift.{u} (Fin 2)) : IsFiberTransport p (ρ (FinitePointed.obj 2) i) (F i) := by
    obtain ⟨K, hK⟩ := hF i
    exact ⟨K, hK.ι₀_comp, hK.ι₁_comp, hK.comp_eq, hK.isCocartesianEdge⟩
  obtain ⟨K, hK⟩ := hH
  refine ⟨F ⟨0⟩, F ⟨1⟩, H, hF' ⟨0⟩, hF' ⟨1⟩,
    ⟨K, hK.ι₀_comp, hK.ι₁_comp, hK.comp_eq, hK.isCocartesianEdge⟩, ?_⟩
  erw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Pi.lift_comp_π, Pi.lift_comp_π] at ht
  exact ht

private theorem tensorUnitSwap {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    {T : nerveFiber p (FinitePointed.obj 1) ⊗ nerveFiber p (FinitePointed.obj 1) ⟶
      nerveFiber p (FinitePointed.obj 1)} (hT : binaryTensor p T)
    (E : (nerveFiber p (FinitePointed.obj 1)) _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ nerveFiber p (FinitePointed.obj 1)) :
    IsEquivalenceEdge (lift (SSet.const E) f ≫ T) ↔ IsEquivalenceEdge (lift f (SSet.const E) ≫ T) := by
  obtain ⟨F₀, F₁, H, ⟨K₀, hk₀⟩, ⟨K₁, hk₁⟩, ⟨K, hk⟩, ht⟩ := transportsOfBinaryTensor hT
  let h₀ : IsEdgeTransport p (nerve.edgeMk (ρ (FinitePointed.obj 2) ⟨0⟩)) F₀ K₀ :=
    ⟨hk₀.1, hk₀.2.1, hk₀.2.2.1, hk₀.2.2.2⟩
  let h₁ : IsEdgeTransport p (nerve.edgeMk (ρ (FinitePointed.obj 2) ⟨1⟩)) F₁ K₁ :=
    ⟨hk₁.1, hk₁.2.1, hk₁.2.2.1, hk₁.2.2.2⟩
  let h₂ : IsEdgeTransport p (nerve.edgeMk (allToOne (FinitePointed.obj 2))) H K :=
    ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩
  have h := (tensor_swap hp hop h₀ h₁ h₂ ht).comp_left (lift (SSet.const E) f)
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst] at h
  exact (isEquivalenceEdge_iff_of_areHomotopic h).symm

/-- Change the right tensor factor along an equivalence and then use the
triangle of unit arrows. -/
private theorem rightWhiskeringOfUnitIso {C : SSet.{u}} [C.Quasicategory]
    (T : C ⊗ C ⟶ C) {x E E' : C _⦋0⦌}
    (e : Edge x E) (e' : Edge x E') (g : Edge E E') (τ : Edge.CompStruct e g e')
    (hg : IsIso (homMk g)) (he : IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e.edge) (SSet.const E) ≫ T)) :
    IsEquivalenceEdge (lift (SSet.yonedaEquiv.symm e'.edge) (SSet.const E') ≫ T) := by
  have hz := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
  have ho := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at hz
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at ho
  let β : SSet.Homotopy (actAt T x) (actAt T E) :=
    { h := actionCylinder T e
      h₀ := by change ι₀ ≫ actionCylinder T e = actAt T x
               unfold actionCylinder actAt
               rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₀_fst,
                 ← Category.assoc, ι₀_snd, SSet.const_comp, hz]
      h₁ := by change ι₁ ≫ actionCylinder T e = actAt T E
               unfold actionCylinder actAt
               rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₁_fst,
                 ← Category.assoc, ι₁_snd, SSet.const_comp, ho]
      rel := ((SSet.Subcomplex.isInitialBot (X := C)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  have heq (z : C _⦋0⦌) :
      SSet.yonedaEquiv.symm (homEdge β z).edge =
        lift (SSet.yonedaEquiv.symm e.edge) (SSet.const z) ≫ T := by
    rw [homEdge_yoneda]
    change lift (SSet.const z) (𝟙 _) ≫ actionCylinder T e = _
    unfold actionCylinder
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, CartesianMonoidalCategory.lift_fst]
  have h₀ : IsIso (homMk (homEdge β E)) := (isEquivalenceEdge_edge_iff (homEdge β E)).1 ((heq E).symm ▸ he)
  have h₁ : IsIso (homMk (homEdge β E')) := by
    have hn := homEdge_naturality β g
    have hi₀ : IsIso (homMk (g.map (actAt T x))) := by
      rw [← mapHomotopyCategory_map_homMk]
      exact @Functor.map_isIso _ _ _ _ _ _ _ _ hg
    have hi₁ : IsIso (homMk (g.map (actAt T E))) := by
      rw [← mapHomotopyCategory_map_homMk]
      exact @Functor.map_isIso _ _ _ _ _ _ _ _ hg
    have h : IsIso (homMk (g.map (actAt T x)) ≫ homMk (homEdge β E')) := by rw [hn]; infer_instance
    exact IsIso.of_isIso_comp_left (homMk (g.map (actAt T x))) (homMk (homEdge β E'))
  let F := lift (𝟙 C) (SSet.const E') ≫ T
  have hMap {v w : C _⦋0⦌} (f : Edge v w) :
      SSet.yonedaEquiv.symm (f.map F).edge =
        lift (SSet.yonedaEquiv.symm f.edge) (SSet.const E') ≫ T := by
    rw [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map]
    unfold F
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
  have h₂ : IsIso (homMk (e.map F)) := by
    rw [← isEquivalenceEdge_edge_iff, hMap, ← heq]
    exact (isEquivalenceEdge_edge_iff _).2 h₁
  have h₃ : IsIso (homMk (g.map F)) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ hg
  have h₄ : IsIso (homMk (e'.map F)) := by rw [← homMk_comp_homMk (τ.map F)]; infer_instance
  rw [← hMap]
  exact (isEquivalenceEdge_edge_iff _).2 h₄

private noncomputable def evaluationAtOne {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) ⟶ strictFiber p one :=
  pullback.lift
    (lift (SSet.const one) (𝟙 _) ≫
      (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ (𝟙 _)).val)
    (stdSimplex.isTerminalObj₀.from _) (by
      let E := overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ (𝟙 _)
      have h : E.val ≫ p = fst FinitePointed.nerve.{u} _ ≫ 𝟙 _ := E.property
      change (_ ≫ E.val) ≫ p = _
      rw [Category.assoc, h, Category.comp_id, CartesianMonoidalCategory.lift_fst, SSet.comp_const])

private noncomputable abbrev algebraEvaluationAtOne {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    (algebraSubcomplex (𝟙 _) p : SSet.{u}) ⟶ X :=
  (algebraSubcomplex (𝟙 _) p).ι ≫ evaluationAtOne p ≫ pullback.fst p (SSet.const one)

private theorem algebraEvaluationAtOne_eq_mapsOverEvaluation {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (ev : overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) ⟶ strictFiber p one)
    (hev : ev ≫ pullback.fst p (SSet.const one) =
      lift (SSet.const one) (𝟙 _) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ (𝟙 _)).val) :
    (algebraSubcomplex (𝟙 _) p).ι ≫ ev ≫ pullback.fst p (SSet.const one) =
      mapsOverEvaluation (𝟙 _) p (IsOperadMap (𝟙 _) p) one := by
  let V := (algebraSubcomplex (𝟙 _) p).ι
  let G := pullback.fst ((ihom FinitePointed.nerve.{u}).map p)
    (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint (𝟙 _))
  change V ≫ ev ≫ pullback.fst p (SSet.const one) = (V ≫ G) ≫ evalAtVertex one X
  rw [hev, overMappingSpaceHomEquiv_val, Category.id_comp, comp_evalAtVertex]
  change _ ≫ lift (SSet.const one) (𝟙 _) ≫ uncurry G = _
  rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem algebraEvaluationAtOne_comp {X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {q : Y ⟶ FinitePointed.nerve.{u}} {i : Y ⟶ X}
    {j : (mapsOverSubcomplex (𝟙 _) q (IsOperadMap (𝟙 _) q) : SSet.{u}) ⟶
      mapsOverSubcomplex (𝟙 _) p (IsOperadMap (𝟙 _) p)}
    (hj : j ≫ mapsOverInclusion (𝟙 _) p (IsOperadMap (𝟙 _) p) =
      mapsOverInclusion (𝟙 _) q (IsOperadMap (𝟙 _) q) ≫ (ihom _).map i)
    (ev : overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) ⟶ strictFiber p one)
    (hev : ev ≫ pullback.fst p (SSet.const one) =
      lift (SSet.const one) (𝟙 _) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ (𝟙 _)).val) :
    j ≫ (algebraSubcomplex (𝟙 _) p).ι ≫ ev ≫ pullback.fst p (SSet.const one) =
      algebraEvaluationAtOne q ≫ i := by
  let J := mapsOverInclusion (𝟙 _) p (IsOperadMap (𝟙 _) p)
  let K := mapsOverInclusion (𝟙 _) q (IsOperadMap (𝟙 _) q)
  have h₁ := congrArg (fun f : (mapsOverSubcomplex (𝟙 _) p (IsOperadMap (𝟙 _) p) : SSet.{u}) ⟶ X ↦
    j ≫ f) (algebraEvaluationAtOne_eq_mapsOverEvaluation p ev hev)
  have h₂ := algebraEvaluationAtOne_eq_mapsOverEvaluation q (evaluationAtOne q)
    (pullback.lift_fst _ _ _)
  refine h₁.trans (Eq.trans ?_ (congrArg (· ≫ i) h₂).symm)
  change j ≫ J ≫ evalAtVertex one X = (K ≫ evalAtVertex one Y) ≫ i
  rw [← Category.assoc, show j ≫ J = K ≫ _ from hj, Category.assoc,
    ihom_map_comp_evalAtVertex, Category.assoc]

/-- Over any symmetric monoidal operad, an algebra admitting an arrow from the
initial algebra with invertible component at ⟨1⟩ is initial. Keep the particular
arrow used for this test. -/
private theorem edgeFromInitialWithCriterion {Y : SSet.{u}} [Y.Quasicategory]
    {q : Y ⟶ FinitePointed.nerve.{u}} (hq : IsCocartesianFibration q) (hoq : IsInfinityOperad q)
    (b a : (algebraSubcomplex (𝟙 _) q : SSet.{u}) _⦋0⦌) (hb : IsInitial _ b) :
    ∃ k : Edge b a,
      (IsEquivalenceEdge (SSet.yonedaEquiv.symm k.edge ≫ algebraEvaluationAtOne q) → IsInitial _ a) := by
  let V := algebraSubcomplex (𝟙 _) q
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations (initialAlgebraProjection b hb)
  let C := strictFiber q one
  let ev := evaluationAtOne q
  let ev₁ := V.ι ≫ ev
  let eUnder := ((joinExtensionsArrow (Δ[0] : SSet.{u})).map
    (Under.homMk (U := Under.mk (SSet.const b)) (V := Under.mk (SSet.const (ev₁.app (op ⦋0⦌) b)))
      ev₁ (SSet.const_comp b ev₁))).left
  let z := (s ≫ eUnder).app (op ⦋0⦌) a
  obtain ⟨hZ, e, he⟩ := underUnitEdge z
  obtain ⟨k, hMap, hH, hEval, hSide⟩ := sectionEdgeEvaluation ev (pullback.lift_fst _ _ _)
    s hs (a := a)
  let H := (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u}))
    (Over.mk q) _ (SSet.yonedaEquiv.symm k.edge ≫ V.ι)).val
  let A := (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk q) b.1).left
  let B := (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk q) a.1).left
  have h₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H = A := hSide 0
  have h₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H = B := by
    have h := hSide 1
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h
    exact h
  have hEval' : SSet.yonedaEquiv.symm e.edge ≫ nerveFiberι q (FinitePointed.obj 1) =
      lift (SSet.const one) (𝟙 _) ≫ H := by
    rw [he]
    exact hEval
  obtain ⟨hy, c, v, hC, hco, hv, ⟨τ⟩⟩ := unitTriangleFromCylinder hq hoq (Over.w _)
    H hH h₀ h₁ e hEval' ((isInitial_algebraSubcomplex_iff_isCocartesianEdge hq hoq b).1 hb)
  refine ⟨k, fun hk ↦ (isInitial_algebraSubcomplex_iff_isCocartesianEdge hq hoq a).2 ?_⟩
  change IsCocartesianEdge q (nerveEdge (allToOne (FinitePointed.obj 0)) ≫ B)
  rw [← hv]
  have heq : SSet.yonedaEquiv.symm (e.map (nerveFiberι q (FinitePointed.obj 1))).edge =
      SSet.yonedaEquiv.symm k.edge ≫ algebraEvaluationAtOne q := by
    rw [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, he, ← hMap]
    unfold algebraEvaluationAtOne
    rw [Category.assoc, Category.assoc]
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have hi := (isEquivalenceEdge_edge_iff (e.map (nerveFiberι q _))).1 (heq.symm ▸ hk)
  exact (isCocartesianEdge_iff_of_compStruct τ hC).1 (isCocartesianEdge_of_isIso_homMk q _)

private theorem comparisonOfLocalAlgebraUnits {A C : SSet.{u}} [A.Quasicategory] [C.Quasicategory]
    (ev : A ⟶ C) {P : ObjectProperty C.HomotopyCategory}
    {triv b a : A _⦋0⦌} (ht : IsInitial A triv)
    (kb : Edge triv b) (ka : Edge triv a) (f : Edge b a)
    (hb : IsLocalizationMorphism P (SSet.yonedaEquiv.symm (kb.map ev).edge))
    (ha : IsLocalizationMorphism P (SSet.yonedaEquiv.symm (ka.map ev).edge)) :
    IsIso (homMk (f.map ev)) := by
  obtain ⟨hi⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 ht).isInitial_homotopyCategory
  have h := congrArg (mapHomotopyCategory ev).map (hi.hom_ext (homMk kb ≫ homMk f) (homMk ka))
  rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at h
  obtain ⟨m, hm, hEq⟩ := hb.exists_isIso_comp ha
  have heq := (hb.bijective_homMk_comp ha.prop_target).1 (h.trans hEq.symm)
  exact heq.symm ▸ hm

/-- If the units of two local algebras exhibit the same localization of 1,
the comparison from the initial local algebra is invertible at ⟨1⟩. -/
private theorem initialOfLocalizedAlgebraUnit {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p)
    (Q : ObjectProperty X.HomotopyCategory)
    {q : (fullSubcategory X Q : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    (hq : IsCocartesianFibration q) (hoq : IsInfinityOperad q)
    {j : (algebraSubcomplex (𝟙 _) q : SSet.{u}) ⟶ algebraSubcomplex (𝟙 _) p}
    (hj : j ≫ mapsOverInclusion (𝟙 _) p (IsOperadMap (𝟙 _) p) =
      mapsOverInclusion (𝟙 _) q (IsOperadMap (𝟙 _) q) ≫ (ihom _).map (fullSubcategory X Q).ι)
    (ev : overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) ⟶ strictFiber p one)
    (hev : ev ≫ pullback.fst p (SSet.const one) =
      lift (SSet.const one) (𝟙 _) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ (𝟙 _)).val)
    {triv : (algebraSubcomplex (𝟙 _) p : SSet.{u}) _⦋0⦌} (ht : IsInitial _ triv)
    (b a : (algebraSubcomplex (𝟙 _) q : SSet.{u}) _⦋0⦌) (hb : IsInitial _ b)
    (kb : Edge triv (j.app (op ⦋0⦌) b)) (ka : Edge triv (j.app (op ⦋0⦌) a))
    (P : ObjectProperty (strictFiber p one).HomotopyCategory)
    (hb' : IsLocalizationMorphism P (SSet.yonedaEquiv.symm kb.edge ≫ (algebraSubcomplex (𝟙 _) p).ι ≫ ev))
    (ha' : IsLocalizationMorphism P (SSet.yonedaEquiv.symm ka.edge ≫ (algebraSubcomplex (𝟙 _) p).ι ≫ ev)) :
    IsInitial _ a := by
  let ev₁ := (algebraSubcomplex (𝟙 _) p).ι ≫ ev
  have hInner : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : InnerFibration (Over.mk p).hom := hInner
  have : (strictFiber p one).Quasicategory := quasicategory_strictFiber one
  have : (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : (algebraSubcomplex (𝟙 _) p : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨k, hk⟩ := edgeFromInitialWithCriterion hq hoq b a hb
  have hIso := comparisonOfLocalAlgebraUnits ev₁ ht kb ka (k.map j)
    ((congrArg (IsLocalizationMorphism P)
      (HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map kb ev₁)).mpr hb')
    ((congrArg (IsLocalizationMorphism P)
      (HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map ka ev₁)).mpr ha')
  let kC := (k.map j).map ev₁
  let I : strictFiber p one ⟶ X := pullback.fst p (SSet.const one)
  have hImage : IsIso (homMk (kC.map I)) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ hIso
  have h' := (isEquivalenceEdge_edge_iff (kC.map I)).2 hImage
  unfold kC at h'
  rw [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map,
    HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map,
    HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map] at h'
  have h'' := algebraEvaluationAtOne_comp hj ev hev
  apply hk
  let f := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm k.edge ≫ algebraEvaluationAtOne q))
  have hf : SSet.yonedaEquiv.symm f.edge = SSet.yonedaEquiv.symm k.edge ≫ algebraEvaluationAtOne q :=
    Equiv.symm_apply_apply _ _
  let i := (fullSubcategory X Q).ι
  have hi : IsEquivalenceEdge (SSet.yonedaEquiv.symm (f.map i).edge) := by
    rw [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, hf, Category.assoc, ← h'']
    change IsEquivalenceEdge (SSet.yonedaEquiv.symm k.edge ≫ j ≫ ev₁ ≫ pullback.fst p (SSet.const one))
    simpa only [Category.assoc] using h'
  obtain ⟨hI⟩ := (isFullyFaithful_fullSubcategory_ι Q).ordinary
  let : (mapHomotopyCategory i).ReflectsIsomorphisms := hI.reflectsIsomorphisms
  have hi' := (isEquivalenceEdge_edge_iff (f.map i)).1 hi
  rw [← mapHomotopyCategory_map_homMk] at hi'
  rw [← hf, isEquivalenceEdge_edge_iff]
  exact @isIso_of_reflects_iso _ _ _ _ _ _ (homMk f) (mapHomotopyCategory i) hi' _

private noncomputable abbrev algebraSection {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (a : (algebraSubcomplex (𝟙 _) p : SSet.{u}) _⦋0⦌) : FinitePointed.nerve.{u} ⟶ X :=
  (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk p) a.1).left

private noncomputable abbrev idempotentAlgebraSubcomplex {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    (algebraSubcomplex (𝟙 _) p : SSet.{u}).Subcomplex :=
  fullSubcategory _ fun a ↦ IsCocartesianEdge p (nerveEdge (allToOne (FinitePointed.obj 2)) ≫
    algebraSection p (HomotopyCategory.objEquiv a))

private def hasTensorTransports {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (T : strictFiber p one ⊗ strictFiber p one ⟶ strictFiber p one) : Prop :=
  ∃ F₀ F₁ H, IsFiberTransport p (ρ (FinitePointed.obj 2) ⟨0⟩) F₀ ∧
    IsFiberTransport p (ρ (FinitePointed.obj 2) ⟨1⟩) F₁ ∧
    IsFiberTransport p (allToOne (FinitePointed.obj 2)) H ∧ AreHomotopic (lift F₀ F₁ ≫ T) H

set_option maxHeartbeats 1000000 in
/-- The given section induces the stated embedding and identifies the
idempotent unit arrows in its essential image. -/
private theorem embeddingFromAlgebraSection {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p)
    (hop : IsInfinityOperad (p ≫ 𝟙 _))
    (ev1Fun : overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) ⟶ strictFiber p one)
    (hev : ev1Fun ≫ pullback.fst p (SSet.const one) =
      lift (SSet.const one) (𝟙 _) ≫
        (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _ (𝟙 _)).val)
    (triv : (algebraSubcomplex (𝟙 _) p : SSet.{u}) _⦋0⦌) (ht : IsInitial _ triv)
    (s : (algebraSubcomplex (𝟙 _) p : SSet.{u}) ⟶
      joinExtensions (SSet.const triv : (Δ[0] : SSet.{u}) ⟶ (algebraSubcomplex (𝟙 _) p : SSet.{u})))
    (hs : s ≫ joinExtensionsProjection (SSet.const triv) = 𝟙 _)
    (T₀ : strictFiber p one ⊗ strictFiber p one ⟶ strictFiber p one)
    (hT₀ : hasTensorTransports p T₀) :
    let C := strictFiber p one
    let ev1 := (algebraSubcomplex (𝟙 _) p).ι ≫ ev1Fun
    let CUnder := joinExtensions (SSet.const (ev1.app (op ⦋0⦌) triv) : (Δ[0] : SSet.{u}) ⟶ C)
    let ξ := algebraSectionTarget ev1 triv s
    let CAlgIdem := idempotentAlgebraSubcomplex p
    let θ := CAlgIdem.ι ≫ ξ
    SimplicialMap.IsFullyFaithful θ ∧
      ∀ (T : C ⊗ C ⟶ C), hasTensorTransports p T → ∀ z : CUnder _⦋0⦌,
        let eMap := sectionArrow z
        let E := eMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
        (∃ a : (CAlgIdem : SSet.{u}) _⦋0⦌, Nonempty (mk (θ.app (op ⦋0⦌) a) ≅ mk z)) ↔
          (IsEquivalenceEdge (lift (SSet.const E) eMap ≫ T) ∧
            IsEquivalenceEdge (lift eMap (SSet.const E) ≫ T)) := by
  intro C ev1 CUnder ξ CAlgIdem θ
  let π := joinExtensionsProjection (SSet.const (ev1.app (op ⦋0⦌) triv) : (Δ[0] : SSet.{u}) ⟶ C)
  have hOp := hop
  rw [Category.comp_id] at hOp
  have hξ : ξ ≫ π = ev1 := algebraSectionTarget_projection ev1 triv s hs
  have hπ (a : (algebraSubcomplex (𝟙 _) p : SSet.{u}) _⦋0⦌) :
      π.app (op ⦋0⦌) (ξ.app (op ⦋0⦌) a) = ev1.app (op ⦋0⦌) a :=
    ConcreteCategory.congr_hom (congr_app hξ (op ⦋0⦌)) a
  have hInner : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : InnerFibration (Over.mk p).hom := hInner
  have : C.Quasicategory := quasicategory_strictFiber one
  have : (algebraSubcomplex (𝟙 _) p : SSet.{u}).Quasicategory := by
    have : (overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)).Quasicategory :=
      HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
    exact fullSubcategory_quasicategory _
  have : (CAlgIdem : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : InnerFibration π := ⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _
    (LeanFormalizations.Quasicategories.leftFibrations_joinExtensionsProjection _)⟩
  have : CUnder.Quasicategory := quasicategory_of_innerFibration π
  have hTensor (T : C ⊗ C ⟶ C) (hT : hasTensorTransports p T) (a : (algebraSubcomplex (𝟙 _) p : SSet.{u}) _⦋0⦌) :
      let z := ξ.app (op ⦋0⦌) a
      let A := ev1.app (op ⦋0⦌) a
      IsCocartesianEdge p (nerveEdge (allToOne (FinitePointed.obj 2)) ≫ algebraSection p a) ↔
        IsEquivalenceEdge (lift (SSet.const A) (sectionArrow z) ≫ T) ∧
        IsEquivalenceEdge (lift (sectionArrow z) (SSet.const A) ≫ T) := by
    intro z A
    obtain ⟨hy, e, he⟩ := underUnitEdge z
    let e' := e.ofEq rfl (hy.trans (hπ a))
    have he' : SSet.yonedaEquiv.symm e'.edge = sectionArrow z := he
    obtain ⟨k, _, hH, hEval, hSide⟩ := sectionEdgeEvaluation ev1Fun hev s hs (a := a)
    let H := (overMappingSpaceHomEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) _
      (SSet.yonedaEquiv.symm k.edge ≫ (algebraSubcomplex (𝟙 _) p).ι)).val
    have h₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H = algebraSection p triv := hSide 0
    have h₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H = algebraSection p a := hSide 1
    have hE : SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst p (SSet.const one) =
        lift (SSet.const one) (𝟙 _) ≫ H := by
      rw [he']
      exact hEval
    obtain ⟨hA, c, v, hc, hco, hv, hτ⟩ := unitTriangleFromCylinder hp hOp (Over.w _)
      H hH h₀ h₁ e' hE ((isInitial_algebraSubcomplex_iff_isCocartesianEdge hp hOp triv).1 ht)
    have h := unitTensorCriterion hp hop a e' T hT hA c v hc hco hv hτ
    dsimp only at h
    rw [he'] at h
    exact h
  have hTransport (T : C ⊗ C ⟶ C) (hT : hasTensorTransports p T) {v w : CUnder _⦋0⦌}
      (i : mk v ≅ mk w)
      (hv : IsEquivalenceEdge (lift (sectionArrow v) (SSet.const (π.app (op ⦋0⦌) v)) ≫ T)) :
      IsEquivalenceEdge (lift (SSet.const (π.app (op ⦋0⦌) w)) (sectionArrow w) ≫ T) ∧
      IsEquivalenceEdge (lift (sectionArrow w) (SSet.const (π.app (op ⦋0⦌) w)) ≫ T) := by
    obtain ⟨k, hk⟩ : ∃ k : Edge v w, homMk k = i.hom :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
    obtain ⟨e, e', he, he', ⟨τ⟩⟩ := underUnitFactor k
    have hIso : IsIso (homMk (k.map π)) := by
      rw [← mapHomotopyCategory_map_homMk, hk]
      exact (show IsIso (((mapHomotopyCategory π).mapIso i).hom) from inferInstance)
    change SSet.yonedaEquiv.symm e.edge = sectionArrow v at he
    change SSet.yonedaEquiv.symm e'.edge = sectionArrow w at he'
    rw [← he] at hv
    have h := rightWhiskeringOfUnitIso T e e' (k.map π) τ hIso hv
    rw [he'] at h
    exact ⟨(tensorUnitSwap hp hOp (binaryTensorOfTransports T hT) _ _).2 h, h⟩
  constructor
  · let T := T₀
    have hT : hasTensorTransports p T := hT₀
    apply fullFaithfulOfMappingContractible θ
    intro x y hy
    let v := ξ.app (op ⦋0⦌) x.1
    let w := ξ.app (op ⦋0⦌) y.1
    change Nonempty ((LeanFormalizations.Quasicategories.rightMappingSpace v w) _⦋0⦌) at hy
    obtain ⟨k⟩ := hy
    let m := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv v w k
    obtain ⟨e, e', he, he', ⟨τ⟩⟩ := underUnitFactor m
    let ex := e.ofEq rfl (hπ x.1)
    let ey := e'.ofEq rfl (hπ y.1)
    let f := (m.map π).ofEq (hπ x.1) (hπ y.1)
    have hf : Edge.CompStruct ex f ey := τ.ofEq rfl rfl rfl
    have hex : SSet.yonedaEquiv.symm ex.edge = sectionArrow v := he
    have hey : SSet.yonedaEquiv.symm ey.edge = sectionArrow w := he'
    have hX := (hTensor T hT x.1).1 ((mem_fullSubcategory_obj_zero _ _).1 x.2)
    have hY := (hTensor T hT y.1).1 ((mem_fullSubcategory_obj_zero _ _).1 y.2)
    rw [← hex] at hX
    rw [← hey] at hY
    obtain ⟨hLoc, hTarget, _, Q, hq, hoq, j, hj, hjFF, hRange, b, hb, hBLoc⟩ :=
      localizedAlgebraModel hp hop ev1Fun hev triv ht s hs ex T hT hX.1 hX.2
    have hYLoc := hTarget ey f hf hY.2
    let P := essentialImageProperty (lift (SSet.const (ev1.app (op ⦋0⦌) x.1)) (𝟙 C) ≫ T)
    have hxLoc : IsLocalizationMorphism P (sectionArrow v) :=
      (congrArg (IsLocalizationMorphism P) hex).mp hLoc
    have hwLoc : P (mk (π.app (op ⦋0⦌) w)) :=
      (congrArg (fun E' ↦ P (mk E')) (hπ y.1)).mpr hYLoc
    refine ⟨?_, localSliceMapping P v w hxLoc hwLoc⟩
    obtain ⟨a, ha⟩ := (hRange x.1).2 hLoc.prop_target
    obtain ⟨a', ha'⟩ := (hRange y.1).2 hYLoc
    obtain ⟨kb, hkb, -, -, -⟩ := sectionEdgeEvaluation ev1Fun hev s hs (a := j.app (op ⦋0⦌) b)
    obtain ⟨ka, hka, -, -, -⟩ := sectionEdgeEvaluation ev1Fun hev s hs (a := j.app (op ⦋0⦌) a)
    have hjA : IsLocalizationMorphism P (sectionArrow (ξ.app (op ⦋0⦌) (j.app (op ⦋0⦌) a))) :=
      (congrArg (fun a ↦ IsLocalizationMorphism P (sectionArrow (ξ.app (op ⦋0⦌) a))) ha).mpr hxLoc
    have haInit := initialOfLocalizedAlgebraUnit hp Q hq hoq hj ev1Fun hev ht b a hb kb ka P
      ((congrArg (IsLocalizationMorphism P) hkb).mpr hBLoc)
      ((congrArg (IsLocalizationMorphism P) hka).mpr hjA)
    let q := (fullSubcategory X Q).ι ≫ p
    have : (fullSubcategory X Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    have : (algebraSubcomplex (𝟙 _) q : SSet.{u}).Quasicategory :=
      quasicategory_algebraSubcomplex (𝟙 _) q
    have hMap := (weaklyContractibleMappingOfFullyFaithful hjFF a a').1
      ((isWeaklyContractible_iff_shared _).2
        (HigherAlgebra.Pointed.isWeaklyContractible_rightMappingSpace_of_isInitial haInit a'))
    rw [ha, ha'] at hMap
    exact (weaklyContractibleMappingOfFullyFaithful (isFullyFaithful_fullSubcategory_ι _) x y).2 hMap
  · intro T hT z eMap E
    obtain ⟨hE, e, he⟩ := underUnitEdge z
    change SSet.yonedaEquiv.symm e.edge = eMap at he
    have hEnd : E = π.app (op ⦋0⦌) z := hE
    constructor
    · rintro ⟨a, ⟨i⟩⟩
      have h := (hTensor T hT a.1).1 ((mem_fullSubcategory_obj_zero _ _).1 a.2)
      have hh : IsEquivalenceEdge
          (lift (sectionArrow (ξ.app (op ⦋0⦌) a.1)) (SSet.const (π.app (op ⦋0⦌) (ξ.app (op ⦋0⦌) a.1))) ≫ T) := by
        rw [hπ]
        exact h.2
      change mk (ξ.app (op ⦋0⦌) a.1) ≅ mk z at i
      exact (congrArg (fun y : C _⦋0⦌ ↦
        IsEquivalenceEdge (lift (SSet.const y) eMap ≫ T) ∧
          IsEquivalenceEdge (lift eMap (SSet.const y) ≫ T)) hEnd).mpr (hTransport T hT i hh)
    · rintro ⟨h₀, h₁⟩
      rw [← he] at h₀ h₁
      obtain ⟨hLoc, _, _, Q, hq, hoq, j, hj, hjFF, hRange, b, hb, hBLoc⟩ :=
        localizedAlgebraModel hp hop ev1Fun hev triv ht s hs e T hT h₀ h₁
      let w := ξ.app (op ⦋0⦌) (j.app (op ⦋0⦌) b)
      let P := essentialImageProperty (lift (SSet.const E) (𝟙 C) ≫ T)
      have hZLoc : IsLocalizationMorphism P (sectionArrow z) :=
        (congrArg (IsLocalizationMorphism P) he).mp hLoc
      obtain ⟨i⟩ := isoLocalSlice P z w hZLoc hBLoc
      have h₁' : IsEquivalenceEdge (lift (sectionArrow z) (SSet.const (π.app (op ⦋0⦌) z)) ≫ T) :=
        (congrArg₂ (fun k (y : C _⦋0⦌) ↦ IsEquivalenceEdge (lift k (SSet.const y) ≫ T))
          he hEnd).mp h₁
      have hw := hTransport T hT i h₁'
      have hEq := hπ (j.app (op ⦋0⦌) b)
      have hWhisker := (congrArg (fun y : C _⦋0⦌ ↦
        IsEquivalenceEdge (lift (SSet.const y) (sectionArrow w) ≫ T) ∧
          IsEquivalenceEdge (lift (sectionArrow w) (SSet.const y) ≫ T)) hEq).mp hw
      have hbIdem := (hTensor T hT (j.app (op ⦋0⦌) b)).2 hWhisker
      exact ⟨⟨j.app (op ⦋0⦌) b, (mem_fullSubcategory_obj_zero _ _).2 hbIdem⟩, ⟨i.symm⟩⟩

/-- HA Proposition 4.8.2.9. The full subcategory of idempotent algebras embeds
in the slice under the tensor unit. -/
public theorem idempotentCommutativeAlgebraEmbedding : HASpec.idempotentCommutativeAlgebraEmbedding.{u} := by
  unfold HASpec.idempotentCommutativeAlgebraEmbedding
  intro inert ρ β one isInfinityOperad inertEdge isOperadMap isOp Fun map CAlg fiber inc induced
    isUnit isTensor2 X hX p hp C Fp evFp ev1Fun ev1 CAlgIdem
  have hOp : IsInfinityOperad p := by
    have h : IsInfinityOperad (p ≫ 𝟙 _) := hp.2
    rw [Category.comp_id] at h
    exact h
  have hev : ev1Fun ≫ inc p one = lift (SSet.const one) (𝟙 _) ≫ evFp.val :=
    pullback.lift_fst _ _ _
  have hu (a : (CAlg p : SSet.{u}) _⦋0⦌) (ha : IsInitial _ a) :
      isUnit p (ev1.app (op ⦋0⦌) a) := initialAlgebraUnit hp.1 hOp ev1Fun hev a ha
  obtain ⟨a, ha⟩ := (commutativeAlgebraInitial X p ⟨hp.1, hOp⟩).1
  refine ⟨⟨a, ha, hu a ha⟩, ?_⟩
  intro triv ht CAlgUnder CUnder ev1Under
  refine ⟨initialAlgebraProjection triv ht, ?_⟩
  intro s hs θ
  obtain ⟨T, hT⟩ := HigherAlgebra.Operad.exists_tensorProduct hp.1 hOp
  exact embeddingFromAlgebraSection hp.1 hp.2 ev1Fun hev triv ht s hs T (transportsOfBinaryTensor hT)

end HABook
