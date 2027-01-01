module

public import HigherAlgebra.Module.NullArrowRestriction
import all HigherAlgebra.Module.NullArrowRestriction
import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen
import HigherAlgebra.Module.InertFiberObjects
import HigherAlgebra.Operads.CocartesianLifts
import all HigherAlgebra.Module.PushforwardRestriction
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import all HigherAlgebra.Operad.OperadFibrationCriterion
import all HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.FullSubcategoryCartesian
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Inert edges in operadic module categories

Source evaluation on semi-inert arrows has Cartesian lifts along inert edges.
The marking of the operadic module category is obtained by testing on these lifts.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Operad HigherAlgebra.Module.OperadicModuleTildeAlgebras
open HigherAlgebra.Quasicategories (IsTriangle)
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherAlgebra (HasCocartesianMarking)
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

noncomputable section

private abbrev sourceEval (O : SSet.{u}) := evalAtVertex v0 O
private abbrev targetEval (O : SSet.{u}) := evalAtVertex v1 O

variable {O : SSet.{u}} [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}

omit [O.Quasicategory] in
private theorem eval_eq_arrowEndpoint (i : Fin 2) :
    evalAtVertex (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) O =
      LeanFormalizations.Quasicategories.arrowEndpoint O i := by
  rw [← Category.id_comp (evalAtVertex _ O), comp_evalAtVertex]
  rfl

private theorem sourceEval_cartesianFibration : IsCartesianFibration (sourceEval O) := by
  have h := (isBifibration_arrowEndpoint O).isCartesianFibration_snd
  rwa [CartesianMonoidalCategory.lift_snd, ← eval_eq_arrowEndpoint] at h

private theorem sourceEval_cartesian_iff (e : (Δ[1] : SSet.{u}) ⟶ Arr O) :
    IsCartesianEdge (sourceEval O) e ↔ IsEquivalenceEdge (e ≫ targetEval O) := by
  have h := (isBifibration_arrowEndpoint O).isCartesianEdge_snd_iff e
  rwa [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst,
    ← eval_eq_arrowEndpoint, ← eval_eq_arrowEndpoint] at h

-- In the square for precomposition by f, the source component is f and the target component
-- is an identity. The horizontal arrows are the long and last sides of the composition triangle.
private def precompositionCoord (a b : Fin 2) : Fin 3 :=
  if a = 0 then b.castSucc else 2

private def precompositionSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app d := TypeCat.ofHom fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ precompositionCoord (stdSimplex.asOrderHom x.1 i) (stdSimplex.asOrderHom x.2 i), by
      intro i j hij
      have ha := (stdSimplex.asOrderHom x.1).monotone hij
      have hb := (stdSimplex.asOrderHom x.2).monotone hij
      change precompositionCoord (stdSimplex.asOrderHom x.1 i) (stdSimplex.asOrderHom x.2 i) ≤
        precompositionCoord (stdSimplex.asOrderHom x.1 j) (stdSimplex.asOrderHom x.2 j)
      generalize stdSimplex.asOrderHom x.1 i = a at ha ⊢
      generalize stdSimplex.asOrderHom x.1 j = a' at ha ⊢
      fin_cases a <;> fin_cases a' <;> simp_all [precompositionCoord]
      exact Fin.le_last _⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro i
    rfl

private theorem precompositionSquare_source :
    lift (SSet.const v0) (𝟙 (Δ[1] : SSet.{u})) ≫ precompositionSquare = stdSimplex.δ 2 := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro i
  change precompositionCoord 0 (stdSimplex.asOrderHom x i) =
    (2 : Fin 3).succAbove (stdSimplex.asOrderHom x i)
  generalize stdSimplex.asOrderHom x i = a
  fin_cases a <;> rfl

private theorem precompositionSquare_target :
    lift (SSet.const v1) (𝟙 (Δ[1] : SSet.{u})) ≫ precompositionSquare =
      SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro i
  rfl

private theorem precompositionSquare_vertex (j : Fin 2) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      precompositionSquare = stdSimplex.δ (if j = 0 then 1 else 0) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro i
  change precompositionCoord (stdSimplex.asOrderHom x i) j =
    (if j = 0 then (1 : Fin 3) else 0).succAbove (stdSimplex.asOrderHom x i)
  generalize stdSimplex.asOrderHom x i = a
  fin_cases j <;> fin_cases a <;> rfl

private theorem const_isEquivalenceEdge {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    IsEquivalenceEdge (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) := by
  rw [const_eq_yonedaEquiv_symm_edgeId, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff,
    HomotopyCategory.homMk_id]
  infer_instance

/-- The lift is the square exhibiting precomposition by the given inert edge. -/
private theorem exists_inert_source_lift_KO (f : (Δ[1] : SSet.{u}) ⟶ O)
    (hf : IsInertEdge r f) (y : (Δ[0] : SSet.{u}) ⟶ (KO r : SSet.{u}))
    (hy : y ≫ e₀ r = stdSimplex.δ 0 ≫ f) :
    ∃ g : (Δ[1] : SSet.{u}) ⟶ (KO r : SSet.{u}),
      stdSimplex.δ 0 ≫ g = y ∧ g ≫ e₀ r = f ∧
        IsCartesianEdge (sourceEval O) (g ≫ (KO r).ι) := by
  let v := SSet.yonedaEquiv (y ≫ (KO r).ι)
  let b := (functionSpaceVertexEquiv Δ[1] O).symm v
  have hb : SemiInertEdgeMap r b := by
    change SemiInertEdgeMap r
      ((functionSpaceVertexEquiv Δ[1] O).symm (SSet.yonedaEquiv (y ≫ (KO r).ι)))
    rw [SSet.yonedaEquiv_comp]
    exact HigherAlgebra.Quasicategory.prop_fullSubcategory (SSet.yonedaEquiv y)
  have hb₀ : stdSimplex.δ 1 ≫ b = stdSimplex.δ 0 ≫ f := by
    rw [← hy]
    change stdSimplex.δ 1 ≫ b = (y ≫ (KO r).ι) ≫ sourceEval O
    rw [comp_evalAtVertex]
    have hv : v = (y ≫ (KO r).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      dsimp only [v]
      have h : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Fin.fin_one_eq_zero _)
      rw [← h, ← SSet.yonedaEquiv_comp, Category.id_comp]
    dsimp only [b]
    rw [hv, HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id,
        CartesianMonoidalCategory.lift_fst, stdSimplex.δ_one_eq_const]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const,
        CartesianMonoidalCategory.lift_snd]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨a, ha₂, ha₀⟩ := horn₂₁.isPushout.exists_desc f b hb₀.symm
  obtain ⟨t, hfill⟩ := SSet.Quasicategory.hornFilling (by decide : (0 : Fin 3) < 1)
    (by decide : (1 : Fin 3) < Fin.last 2) a
  have ht₂ : stdSimplex.δ 2 ≫ t = f := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hfill]
    exact ha₂
  have ht₀ : stdSimplex.δ 0 ≫ t = b := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hfill]
    exact ha₀
  let w : (Δ[1] : SSet.{u}) ⟶ Arr O := curry (precompositionSquare ≫ t)
  have hw (i : Fin 2) : (functionSpaceVertexEquiv Δ[1] O).symm
      (w.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
        stdSimplex.δ (if i = 0 then 1 else 0) ≫ t := by
    rw [HigherToposTheory.LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    dsimp only [w]
    rw [uncurry_curry, ← Category.assoc, precompositionSquare_vertex]
  have ht : IsTriangle (stdSimplex.δ 2 ≫ t) (stdSimplex.δ 0 ≫ t) (stdSimplex.δ 1 ≫ t) :=
    ⟨t, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, a', b', c', ha', hb', hc', ⟨T⟩⟩ := ht.exists_edges
  have hsemi : SemiInertEdgeMap r (stdSimplex.δ 1 ≫ t) := by
    rw [← hc', semiInertEdgeMap_iff_isSemiInertEdge]
    have ha : IsInertEdge r (SSet.yonedaEquiv.symm a'.edge) := by rwa [ha', ht₂]
    apply (isSemiInertEdge_iff_of_compStruct T ha).1
    apply (semiInertEdgeMap_iff_isSemiInertEdge b').1
    rwa [hb', ht₀]
  have hrange : Subcomplex.range w ≤ KO r := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    change SemiInertEdgeMap r ((functionSpaceVertexEquiv Δ[1] O).symm
      (w.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))
    rw [hw]
    fin_cases i
    · exact hsemi
    · change SemiInertEdgeMap r (stdSimplex.δ 0 ≫ t)
      rwa [ht₀]
  refine ⟨Subcomplex.lift w hrange, ?_, ?_, ?_⟩
  · rw [← cancel_mono (KO r).ι, Category.assoc, Subcomplex.lift_ι]
    apply SSet.yonedaEquiv.injective
    apply (functionSpaceVertexEquiv Δ[1] O).symm.injective
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, hw]
    exact ht₀
  · rw [e₀, ← Category.assoc, Subcomplex.lift_ι, comp_evalAtVertex]
    dsimp only [w]
    rw [uncurry_curry, ← Category.assoc, precompositionSquare_source, ht₂]
  · rw [Subcomplex.lift_ι, sourceEval_cartesian_iff, comp_evalAtVertex]
    dsimp only [w]
    rw [uncurry_curry, ← Category.assoc, precompositionSquare_target, SSet.const_comp]
    exact const_isEquivalenceEdge _

/-- The source has the specified Cartesian lifts of inert arrows, inherited from the
ambient arrow category. Both the semi-inert and null arrow categories use this condition. -/
private def HasInertSourceLifts {J : SSet.{u}} (i : J ⟶ Arr O) : Prop :=
  ∀ (f : (Δ[1] : SSet.{u}) ⟶ O), IsInertEdge r f →
    ∀ (y : (Δ[0] : SSet.{u}) ⟶ J), y ≫ i ≫ sourceEval O = stdSimplex.δ 0 ≫ f →
      ∃ g : (Δ[1] : SSet.{u}) ⟶ J, stdSimplex.δ 0 ≫ g = y ∧
        g ≫ i ≫ sourceEval O = f ∧ IsCartesianEdge (sourceEval O) (g ≫ i)

private theorem cartesianSource_iff {J : SSet.{u}} {i : J ⟶ Arr O}
    [InnerFibration (i ≫ sourceEval O)] (hi : HasInertSourceLifts (r := r) i)
    (hι : ∀ g, IsCartesianEdge i g)
    {g : (Δ[1] : SSet.{u}) ⟶ J} (hg : IsInertEdge r (g ≫ i ≫ sourceEval O)) :
    IsLocallyCartesianEdge (i ≫ sourceEval O) g ↔
      IsEquivalenceEdge (g ≫ i ≫ targetEval O) := by
  constructor
  · intro hlocal
    let p := i ≫ sourceEval O
    obtain ⟨c, hc₀, hc₁, hc⟩ := hi (g ≫ p) hg (stdSimplex.δ 0 ≫ g) (Category.assoc _ _ _)
    have hc' : IsCartesianEdge p c := isCartesianEdge_comp _ _ _ (hι c) hc
    have hg' : IsCartesianEdge p g :=
      isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge_of_quasicategory
        hlocal hc' hc₀ hc₁
    obtain ⟨t, ht₀, ht₁, htp⟩ := exists_triangle_of_isCartesianEdge p hc' hc₀ hc₁
    have ht₂ : IsCartesianEdge p (stdSimplex.δ 2 ≫ t) :=
      (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p t
        (by rw [ht₀]; exact hc')).2 (by rw [ht₁]; exact hg')
    have hv : (stdSimplex.δ 2 ≫ t) ≫ p =
        stdSimplex.σ 0 ≫ (stdSimplex.δ (1 : Fin 2) ≫ g ≫ p) := by
      rw [Category.assoc, htp, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
    have hsource := sourceEval_cartesianFibration (O := O)
    have ht₂' := hsource.isCartesianEdge_comp_of_comp_eq_const (F := i) (G := 𝟙 O)
      (Category.comp_id _).symm ht₂ hv
    have hcart := (hsource.isCartesianEdge_first_iff_long (t ≫ i)
      (by rw [← Category.assoc, ht₀]; exact hc)).1 (by rw [← Category.assoc]; exact ht₂')
    rw [← Category.assoc, ht₁, sourceEval_cartesian_iff, Category.assoc] at hcart
    exact hcart
  · intro he
    have h : IsEquivalenceEdge ((g ≫ i) ≫ targetEval O) := by
      rwa [Category.assoc]
    exact (isCartesianEdge_comp i (sourceEval O) g (hι g)
      ((sourceEval_cartesian_iff (g ≫ i)).2 h)).isLocallyCartesianEdge

omit [O.Quasicategory] in
private theorem isCartesianFibration_source_over_inert {J : SSet.{u}} {i : J ⟶ Arr O}
    [InnerFibration (i ≫ sourceEval O)] (hi : HasInertSourceLifts (r := r) i)
    (hι : ∀ g, IsCartesianEdge i g) {f : (Δ[1] : SSet.{u}) ⟶ O} (hf : IsInertEdge r f) :
    IsCartesianFibration (pullback.snd (i ≫ sourceEval O) f) := by
  let p := i ≫ sourceEval O
  let π := pullback.snd p f
  refine ⟨inferInstance, fun e y hy ↦ ?_⟩
  rcases stdSimplex_one_edge_cases e with he | rfl
  · have he' : e = SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) := by
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), ← SSet.yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply]
      exact stdSimplex_edge_eq_of_apply_eq e he
    have hs : (SSet.const (SSet.yonedaEquiv y) : (Δ[0] : SSet.{u}) ⟶ _) = y := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    refine ⟨SSet.const (SSet.yonedaEquiv y), ?_, ?_, isPCartesianEdge_const π _⟩
    · rw [SSet.comp_const, hs]
    · rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, hy, he']
      rw [he', SSet.comp_const, SSet.yonedaEquiv_const]
  · obtain ⟨g, hg₀, hg₁, hg⟩ := hi f hf (y ≫ pullback.fst p f) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hy, Category.comp_id])
    let l := pullback.lift g (𝟙 (Δ[1] : SSet.{u})) (by rw [hg₁, Category.id_comp])
    refine ⟨l, ?_, pullback.lift_snd _ _ _, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hg₀]
      · rw [Category.assoc, pullback.lift_snd, hy, Category.comp_id]
    · apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p f) l
      rw [pullback.lift_fst]
      exact isCartesianEdge_comp _ _ _ (hι g) hg

private theorem inert_first_iff_long_of_equivalence_last {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {f g h : (Δ[1] : SSet.{u}) ⟶ X}
    (t : IsTriangle f g h) (hg : IsEquivalenceEdge g) :
    IsInertEdge p f ↔ IsInertEdge p h := by
  obtain ⟨x, y, z, a, b, c, rfl, rfl, rfl, T⟩ := t.exists_edges
  have hb : IsIso (HomotopyCategory.homMk b) :=
    (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff b).1 hg
  obtain ⟨d, hd⟩ : ∃ d : Edge z y, HomotopyCategory.homMk d = inv (HomotopyCategory.homMk b) :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (inv (HomotopyCategory.homMk b))
  have hde : IsEquivalenceEdge (SSet.yonedaEquiv.symm d.edge) := by
    apply (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff d).2
    exact hd.symm ▸ (inferInstance : IsIso (inv (HomotopyCategory.homMk b)))
  have T' : IsTriangle (SSet.yonedaEquiv.symm c.edge) (SSet.yonedaEquiv.symm d.edge)
      (SSet.yonedaEquiv.symm a.edge) := by
    rw [HigherAlgebra.Quasicategories.isTriangle_iff_homMk, hd,
      ← HigherAlgebra.Quasicategory.nonempty_compStruct_iff.1 T, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  constructor
  · intro ha
    obtain ⟨s, hs₂, hs₀, hs₁⟩ := HigherAlgebra.Quasicategories.isTriangle_iff_nonempty_compStruct.2 T
    rw [← hs₁]
    exact isInertEdge_of_simplex s (hs₂.symm ▸ ha) (hs₀.symm ▸ isInertEdge_of_isEquivalenceEdge hg)
  · intro hc
    obtain ⟨s, hs₂, hs₀, hs₁⟩ := T'
    rw [← hs₁]
    exact isInertEdge_of_simplex s (hs₂.symm ▸ hc) (hs₀.symm ▸ isInertEdge_of_isEquivalenceEdge hde)

private theorem inert_endpoints_comp {J : SSet.{u}} (a₀ a₁ : J ⟶ O)
    (t : (Δ[2] : SSet.{u}) ⟶ J)
    (hf : IsInertEdge r (stdSimplex.δ 2 ≫ t ≫ a₀) ∧ IsInertEdge r (stdSimplex.δ 2 ≫ t ≫ a₁))
    (hg : IsInertEdge r (stdSimplex.δ 0 ≫ t ≫ a₀) ∧ IsInertEdge r (stdSimplex.δ 0 ≫ t ≫ a₁)) :
    IsInertEdge r (stdSimplex.δ 1 ≫ t ≫ a₀) ∧ IsInertEdge r (stdSimplex.δ 1 ≫ t ≫ a₁) :=
  ⟨isInertEdge_of_simplex (t ≫ a₀) hf.1 hg.1, isInertEdge_of_simplex (t ≫ a₁) hf.2 hg.2⟩

private theorem inert_endpoints_first_iff_long {J : SSet.{u}} (a₀ a₁ : J ⟶ O)
    (t : (Δ[2] : SSet.{u}) ⟶ J) (hg₀ : IsInertEdge r (stdSimplex.δ 0 ≫ t ≫ a₀))
    (hg₁ : IsEquivalenceEdge (stdSimplex.δ 0 ≫ t ≫ a₁))
    (hf₀ : IsEquivalenceEdge (stdSimplex.δ 2 ≫ t ≫ a₀)) :
    (IsInertEdge r (stdSimplex.δ 2 ≫ t ≫ a₀) ∧ IsInertEdge r (stdSimplex.δ 2 ≫ t ≫ a₁)) ↔
      (IsInertEdge r (stdSimplex.δ 1 ≫ t ≫ a₀) ∧ IsInertEdge r (stdSimplex.δ 1 ≫ t ≫ a₁)) := by
  have hf := isInertEdge_of_isEquivalenceEdge (p := r) hf₀
  have hh := isInertEdge_of_simplex (t ≫ a₀) hf hg₀
  exact and_congr ⟨fun _ ↦ hh, fun _ ↦ hf⟩
    (inert_first_iff_long_of_equivalence_last ⟨t ≫ a₁, rfl, rfl, rfl⟩ hg₁)

private abbrev inertMarking (r : O ⟶ FinitePointed.nerve.{u}) : MarkedSSet.{u} where
  obj := O
  marked := {e | IsInertEdge r e}
  const_mem y := isInertEdge_of_isEquivalenceEdge (const_isEquivalenceEdge y)

private abbrev endpointMarking {J : SSet.{u}} (a₀ a₁ : J ⟶ O) : MarkedSSet.{u} where
  obj := J
  marked := {e | IsInertEdge r (e ≫ a₀) ∧ IsInertEdge r (e ≫ a₁)}
  const_mem y := by
    rw [Set.mem_ofPred_eq, SSet.const_comp, SSet.const_comp]
    exact ⟨isInertEdge_of_isEquivalenceEdge (const_isEquivalenceEdge _),
      isInertEdge_of_isEquivalenceEdge (const_isEquivalenceEdge _)⟩

private abbrev markedSource {J : SSet.{u}} (a₀ a₁ : J ⟶ O) :
    endpointMarking (r := r) a₀ a₁ ⟶ inertMarking r where
  hom := a₀
  map_mem h := h.1

variable {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ O}

private abbrev moduleInput {J : SSet.{u}} (a₀ a₁ : J ⟶ O) :
    Over (endpointMarking (r := r) a₀ a₁) :=
  let X : MarkedSSet.{u} :=
    { obj := pullback q a₁
      marked := {e | (e ≫ pullback.snd q a₁) ∈ (endpointMarking (r := r) a₀ a₁).marked ∧
        IsInertEdge (q ≫ r) (e ≫ pullback.fst q a₁)}
      const_mem := fun y ↦ ⟨by
        rw [SSet.const_comp]
        exact (endpointMarking (r := r) a₀ a₁).const_mem _,
        by rw [SSet.const_comp]; exact (inertMarking (q ≫ r)).const_mem _⟩ }
  let f : X ⟶ endpointMarking (r := r) a₀ a₁ := ⟨pullback.snd q a₁, fun h ↦ h.1⟩
  Over.mk f

private theorem exists_inert_lift_of_inert_edge
    (hq : IsOperadFibration (q ≫ r) r q) (hl : HasInertLifts (q ≫ r))
    {e : (Δ[1] : SSet.{u}) ⟶ O} (he : IsInertEdge r e)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (hx : x ≫ q = stdSimplex.δ 1 ≫ e) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ C, stdSimplex.δ 1 ≫ d = x ∧ d ≫ q = e ∧
      IsInertEdge (q ≫ r) d := by
  let D : Edge (q.app (op ⦋0⦌) (SSet.yonedaEquiv x))
      (O.δ 0 (SSet.yonedaEquiv e)) := Edge.mk (SSet.yonedaEquiv e)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← hx, SSet.yonedaEquiv_comp]) rfl
  obtain ⟨_, d, hd, hde⟩ := hq.exists_inertLift hl _ D
    (by rwa [show D.edge = SSet.yonedaEquiv e from rfl, Equiv.symm_apply_apply])
  refine ⟨SSet.yonedaEquiv.symm d.edge, ?_, ?_, hd⟩
  · rw [d.δ_one_yonedaEquiv_symm, Equiv.symm_apply_apply]
  · rw [SSet.yonedaEquiv_symm_comp, hde]
    exact Equiv.symm_apply_apply _ _

private theorem moduleInput_hasCocartesianMarking
    (hq : IsOperadFibration (q ≫ r) r q) (hl : HasInertLifts (q ≫ r))
    {J : SSet.{u}} (a₀ a₁ : J ⟶ O) :
    HasCocartesianMarking (endpointMarking (r := r) a₀ a₁).marked Set.univ
      (MarkedSSetOver.mk (moduleInput (r := r) (q := q) a₀ a₁).left (pullback.snd q a₁)) := by
  let K := endpointMarking (r := r) a₀ a₁
  let X := moduleInput (r := r) (q := q) a₀ a₁
  let p := pullback.snd q a₁
  let j := pullback.fst q a₁
  have pb := IsPullback.of_hasPullback q a₁
  have hqi : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hpi : InnerFibration p := inferInstance
  have hmarked {d : (Δ[1] : SSet.{u}) ⟶ X.left.obj} (hd : d ∈ X.left.marked) :
      IsCocartesianEdge p d :=
    isCocartesianEdge_of_isPullback pb _ ((hq.isInertEdge_iff _).1 hd.2).1
  refine ⟨hpi, ?_, ?_, ?_⟩
  · intro e he
    apply (HigherAlgebra.Quasicategory.isCocartesianFibration_pullback_snd_iff p e).2
    intro x hx
    obtain ⟨d, hd₀, hd₁, hd⟩ := exists_inert_lift_of_inert_edge hq hl he.2 (x ≫ j)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, hx, Category.assoc])
    let l := pullback.lift d e hd₁
    have h₀ : stdSimplex.δ 1 ≫ l = x := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hd₀]
      · rw [Category.assoc, pullback.lift_snd, hx]
    have hm : l ∈ X.left.marked := by
      change l ≫ p ∈ K.marked ∧ IsInertEdge (q ≫ r) (l ≫ j)
      rw [pullback.lift_snd, pullback.lift_fst]
      exact ⟨he, hd⟩
    exact ⟨l, h₀, pullback.lift_snd _ _ _, (hmarked hm).isLocallyCocartesianEdge⟩
  · intro d
    change d ∈ X.left.marked ↔ d ≫ p ∈ K.marked ∧
      HigherAlgebra.Quasicategory.IsCocartesianEdgeOver p (d ≫ p) d (𝟙 _)
    rw [HigherAlgebra.Quasicategory.isCocartesianEdgeOver_id_iff]
    refine ⟨fun hd ↦ ⟨hd.1, (hmarked hd).isLocallyCocartesianEdge⟩, ?_⟩
    rintro ⟨hb, hd⟩
    let e := d ≫ p
    let d' := pullback.lift d (𝟙 (Δ[1] : SSet.{u})) (Category.id_comp e).symm
    have hd' : IsCocartesianEdge (pullback.snd p e) d' := hd
    have sq := (IsPullback.of_hasPullback p e).paste_horiz pb
    let D := Edge.mk' (SSet.yonedaEquiv d')
    have hcD : SSet.yonedaEquiv.symm D.edge = d' := Equiv.symm_apply_apply _ _
    have hw : SSet.yonedaEquiv.symm
        (D.map (pullback.fst p e ≫ j)).edge = d ≫ j := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hcD, ← Category.assoc, pullback.lift_fst]
    have hbase : IsInertEdge r ((d ≫ j) ≫ q) := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact hb.2
    let b := (D.map (pullback.fst p e ≫ j)).map q
    obtain ⟨_, k, hk, hkb⟩ := hq.exists_inertLift hl _ b (by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hw]
      exact hbase)
    have hk' : q.app (op ⦋1⦌) k.edge = (e ≫ a₁).app (op ⦋1⦌)
        ((pullback.snd p e).app (op ⦋1⦌) D.edge) :=
      hkb.trans (congrArg (fun m : pullback p e ⟶ O ↦ m.app (op ⦋1⦌) D.edge) sq.w)
    have hc := HigherAlgebra.Quasicategory.isCocartesianEdge_map_of_isPullback sq D
      (hcD.symm ▸ hd') k ((hq.isInertEdge_iff _).1 hk).1 hk'
    rw [hw] at hc
    exact ⟨hb, (hq.isInertEdge_iff _).2 ⟨hc, hbase⟩⟩
  · intro d hd σ _ hσ
    change d ≫ p = (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ σ at hσ
    refine ⟨hσ, isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p σ)
      (pullback.lift d (stdSimplex.δ 2) hσ) ?_⟩
    exact (pullback.lift_fst (f := p) (g := σ) d (stdSimplex.δ 2) hσ).symm ▸ hmarked hd

section Pushforward

variable {J P : SSet.{u}} {a₀ a₁ : J ⟶ O} {π : P ⟶ O}
  {ev : pullback π a₀ ⟶ C} {hev : ev ≫ q = pullback.snd π a₀ ≫ a₁}

private abbrev pushforwardInput (q : C ⟶ O) (a₁ : J ⟶ O) : Over J :=
  Over.mk (pullback.snd q a₁)

private def toPushforward (hev : ev ≫ q = pullback.snd π a₀ ≫ a₁) :
    Over.mk π ⟶ (ssetPushforward a₀).obj (pushforwardInput q a₁) :=
  ssetPushforwardHomEquiv a₀ (Over.mk π) (pushforwardInput q a₁)
    (Over.homMk (pullback.lift ev (pullback.snd π a₀) hev) (pullback.lift_snd _ _ _))

omit [O.Quasicategory] [C.Quasicategory] in
private theorem toPushforward_transpose (hev : ev ≫ q = pullback.snd π a₀ ≫ a₁)
    {Y : Over O} (g : Y ⟶ Over.mk π) :
    ((ssetPushforwardHomEquiv a₀ Y (pushforwardInput q a₁)).symm
      (g ≫ toPushforward hev)).left ≫ pullback.fst q a₁ =
      HigherAlgebra.Module.transpose ev g.left (Over.w g) := by
  have h := (ssetPullbackPushforwardAdj a₀).homEquiv_naturality_left_symm
    g (toPushforward hev)
  unfold ssetPullbackPushforwardAdj at h
  rw [Adjunction.mkOfHomEquiv_homEquiv] at h
  rw [h, toPushforward, Equiv.symm_apply_apply, Over.comp_left, Category.assoc]
  change ((Over.pullback a₀).map g).left ≫
    pullback.lift ev (pullback.snd π a₀) hev ≫ pullback.fst q a₁ = _
  rw [pullback.lift_fst]
  rfl

omit [O.Quasicategory] [C.Quasicategory] in
private theorem isIso_toPushforward (hP : IsPushforward J a₀ a₁ q P π ev hev) :
    IsIso (toPushforward hev) := by
  apply isIso_of_yoneda_map_bijective
  intro Y
  change Function.Bijective (fun g : Y ⟶ Over.mk π ↦ g ≫ toPushforward hev)
  let E := ssetPushforwardHomEquiv a₀ Y (pushforwardInput q a₁)
  constructor
  · intro g h w
    change g ≫ toPushforward hev = h ≫ toPushforward hev at w
    apply Over.OverMorphism.ext
    apply HigherAlgebra.Module.eq_of_transpose_eq hP (Over.w g) (Over.w h)
    rw [← toPushforward_transpose hev g, ← toPushforward_transpose hev h, w]
  · intro h
    let F := E.symm h
    have hF : (F.left ≫ pullback.fst q a₁) ≫ q = pullback.snd Y.hom a₀ ≫ a₁ := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ a₁) (Over.w F)
    obtain ⟨g, hg, hg'⟩ := HigherAlgebra.Module.exists_transpose_eq hP Y.hom _ hF
    let G : Y ⟶ Over.mk π := Over.homMk g hg
    refine ⟨G, E.symm.injective (Over.OverMorphism.ext ?_)⟩
    apply pullback.hom_ext
    · exact (toPushforward_transpose hev G).trans hg'
    · exact (Over.w (E.symm (G ≫ toPushforward hev))).trans (Over.w F).symm

private abbrev fiberInertSubcomplex (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (a₀ a₁ : J ⟶ O) (π : P ⟶ O) (ev : pullback π a₀ ⟶ C) : P.Subcomplex :=
  fullSubcategory P fun v ↦ FiberPreservesInert r q J a₀ a₁ P π ev (HomotopyCategory.objEquiv v)

private def inertEdgePushforward (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (a₀ a₁ : J ⟶ O) (π : P ⟶ O) (ev : pullback π a₀ ⟶ C)
    (e : (Δ[1] : SSet.{u}) ⟶ (fiberInertSubcomplex r q a₀ a₁ π ev : SSet.{u})) : Prop :=
  IsInertEdge r (e ≫ (fiberInertSubcomplex r q a₀ a₁ π ev).ι ≫ π) ∧
    ∀ (g : (Δ[1] : SSet.{u}) ⟶ J)
      (hg : g ≫ a₀ = e ≫ (fiberInertSubcomplex r q a₀ a₁ π ev).ι ≫ π),
      IsEquivalenceEdge (g ≫ a₁) →
      IsInertEdge (q ≫ r)
        (pullback.lift (e ≫ (fiberInertSubcomplex r q a₀ a₁ π ev).ι) g
          ((Category.assoc _ _ _).trans hg.symm) ≫ ev)

private theorem vertexLift_iff (hev : ev ≫ q = pullback.snd π a₀ ≫ a₁)
    (y : (Δ[0] : SSet.{u}) ⟶ P) :
    let ρ := markedSource (r := r) a₀ a₁
    let X := moduleInput (r := r) (q := q) a₀ a₁
    (∃ b : (Δ[0] : SSet.{u}) ⟶ (markedPushforwardObj ρ X).obj,
      b ≫ (markedPushforwardSubcomplex ρ X).ι = y ≫ (toPushforward hev).left) ↔
      FiberPreservesInert r q J a₀ a₁ P π ev (SSet.yonedaEquiv y) := by
  let ρ := markedSource (r := r) a₀ a₁
  let X := moduleInput (r := r) (q := q) a₀ a₁
  let A := MarkedSSet.sharp.obj (Δ[0] : SSet.{u})
  let y' : A ⟶ inertMarking r := ⟨y ≫ π, fun {e} _ ↦ by
    have h : e = SSet.const (stdSimplex.obj₀Equiv.symm 0) := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h, SSet.const_comp]
    exact (inertMarking r).const_mem _⟩
  let g : Over.mk (y ≫ π) ⟶ Over.mk π := Over.homMk y rfl
  let E := ssetPushforwardHomEquiv a₀ (Over.mk (y ≫ π)) (pushforwardInput q a₁)
  let F := E.symm (g ≫ toPushforward hev)
  have hF : F.left ≫ pullback.fst q a₁ = HigherAlgebra.Module.transpose ev y rfl :=
    toPushforward_transpose hev g
  have eF : (ssetPushforwardHomEquiv ρ.hom (Over.mk y'.hom) (Over.mk X.hom.hom) F).left =
      y ≫ (toPushforward hev).left := congrArg Over.Hom.left (E.apply_symm_apply _)
  have h := markedPushforwardTranspose_iff ρ X y' F
  rw [eF] at h
  change (∃ b, b ≫ (markedPushforwardSubcomplex ρ X).ι = y ≫ (toPushforward hev).left) ↔ _
  have hleft :
      (∃ b : A ⟶ markedPushforwardObj ρ X,
        b.hom ≫ (markedPushforwardSubcomplex ρ X).ι = y ≫ (toPushforward hev).left) ↔
      (∃ b : (Δ[0] : SSet.{u}) ⟶ (markedPushforwardObj ρ X).obj,
        b ≫ (markedPushforwardSubcomplex ρ X).ι = y ≫ (toPushforward hev).left) := by
    refine ⟨fun ⟨b, hb⟩ ↦ ⟨b.hom, hb⟩, fun ⟨b, hb⟩ ↦ ⟨⟨b, ?_⟩, hb⟩⟩
    intro e _
    have he : e = SSet.const (stdSimplex.obj₀Equiv.symm 0) := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [he, SSet.const_comp]
    exact (markedPushforwardObj ρ X).const_mem _
  refine (hleft.symm.trans h).trans ?_
  let fiberTest (v : (Δ[0] : SSet.{u}) ⟶ P) :=
    ∀ u : (Δ[1] : SSet.{u}) ⟶ pullback (v ≫ π) a₀,
      IsInertEdge r (u ≫ pullback.snd (v ≫ π) a₀ ≫ a₀) →
      IsInertEdge r (u ≫ pullback.snd (v ≫ π) a₀ ≫ a₁) →
      IsInertEdge (q ≫ r) (u ≫ HigherAlgebra.Module.transpose ev v rfl)
  refine Iff.trans ?_ (iff_of_eq (congrArg fiberTest (Equiv.symm_apply_apply _ y)).symm)
  have hK (u : (Δ[1] : SSet.{u}) ⟶ pullback (y ≫ π) a₀) :
      (u ≫ F.left) ≫ pullback.snd q a₁ = u ≫ pullback.snd (y ≫ π) a₀ := by
    rw [Category.assoc]
    exact congrArg (u ≫ ·) (Over.w F)
  constructor
  · intro h u h₀ h₁
    have hu := h u (Set.mem_univ _) ⟨h₀, h₁⟩
    change (u ≫ F.left) ≫ pullback.snd q a₁ ∈ (endpointMarking (r := r) a₀ a₁).marked ∧
      IsInertEdge (q ≫ r) ((u ≫ F.left) ≫ pullback.fst q a₁) at hu
    have hv := hu.2
    rwa [Category.assoc, hF] at hv
  · intro h u _ hu
    change (u ≫ F.left) ≫ pullback.snd q a₁ ∈ (endpointMarking (r := r) a₀ a₁).marked ∧
      IsInertEdge (q ≫ r) ((u ≫ F.left) ≫ pullback.fst q a₁)
    rw [hK, Category.assoc, hF]
    exact ⟨hu, h u hu.1 hu.2⟩

private theorem vertex_mem_markedPushforward_iff (hev : ev ≫ q = pullback.snd π a₀ ≫ a₁)
    (z : P _⦋0⦌) :
    (toPushforward hev).left.app (op ⦋0⦌) z ∈
      (markedPushforwardSubcomplex (markedSource (r := r) a₀ a₁)
        (moduleInput (r := r) (q := q) a₀ a₁)).obj (op ⦋0⦌) ↔
    FiberPreservesInert r q J a₀ a₁ P π ev z := by
  let W := markedPushforwardSubcomplex (markedSource (r := r) a₀ a₁)
    (moduleInput (r := r) (q := q) a₀ a₁)
  let i : P ⟶ ssetPushforwardObj a₀ (pushforwardInput q a₁) := (toPushforward hev).left
  have h := vertexLift_iff (r := r) hev (SSet.yonedaEquiv.symm z)
  rw [Equiv.apply_symm_apply] at h
  refine Iff.trans ?_ h
  change i.app (op ⦋0⦌) z ∈ W.obj (op ⦋0⦌) ↔
    ∃ b : Δ[0] ⟶ (W : SSet.{u}), b ≫ W.ι = SSet.yonedaEquiv.symm z ≫ i
  constructor
  · intro hz
    let v : (W : SSet.{u}) _⦋0⦌ := ⟨i.app _ z, hz⟩
    refine ⟨SSet.yonedaEquiv.symm v, ?_⟩
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    rfl
  · rintro ⟨b, hb⟩
    have hb' := congrArg SSet.yonedaEquiv hb
    erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hb'
    exact hb' ▸ (SSet.yonedaEquiv b).property

private def modulePushforwardIso (hP : IsPushforward J a₀ a₁ q P π ev hev) :
    (fiberInertSubcomplex r q a₀ a₁ π ev : SSet.{u}) ≅
      (markedPushforwardSubcomplex (markedSource (r := r) a₀ a₁)
        (moduleInput (r := r) (q := q) a₀ a₁) : SSet.{u}) := by
  let D := fiberInertSubcomplex r q a₀ a₁ π ev
  let ρ := markedSource (r := r) a₀ a₁
  let X := moduleInput (r := r) (q := q) a₀ a₁
  let W := markedPushforwardSubcomplex ρ X
  have := isIso_toPushforward hP
  let e : P ≅ ssetPushforwardObj ρ.hom (Over.mk X.hom.hom) :=
    (Over.forget O).mapIso (asIso (toPushforward hev))
  have hfwd : Subcomplex.range (D.ι ≫ e.hom) ≤ W := by
    change _ ≤ markedPushforwardSubcomplex ρ X
    rw [markedPushforwardSubcomplex_eq_fullSubcategory]
    apply range_le_fullSubcategory_of_vertices
    intro z
    have hz := (vertex_mem_markedPushforward_iff (r := r) hev z.val).2
      (HigherAlgebra.Quasicategory.prop_fullSubcategory z)
    rw [markedPushforwardSubcomplex_eq_fullSubcategory] at hz
    exact (mem_fullSubcategory_obj_zero _ _).1 hz
  have hbwd : Subcomplex.range (W.ι ≫ e.inv) ≤ D := by
    apply range_le_fullSubcategory_of_vertices
    intro z
    apply (vertex_mem_markedPushforward_iff (r := r) hev _).1
    have h : e.hom.app _ (e.inv.app _ z.val) = z.val := by
      change (e.inv ≫ e.hom).app _ z.val = _
      rw [e.inv_hom_id]
      rfl
    change e.hom.app _ (e.inv.app _ z.val) ∈ W.obj _
    rw [h]
    exact z.property
  refine ⟨Subcomplex.lift _ hfwd, Subcomplex.lift _ hbwd, ?_, ?_⟩
  · rw [← cancel_mono D.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
      Subcomplex.lift_ι, Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono W.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
      Subcomplex.lift_ι, Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem modulePushforwardIso_hom_ι (hP : IsPushforward J a₀ a₁ q P π ev hev) :
    (modulePushforwardIso (r := r) hP).hom ≫
        (markedPushforwardSubcomplex (markedSource (r := r) a₀ a₁)
          (moduleInput (q := q) (r := r) a₀ a₁)).ι =
      (fiberInertSubcomplex r q a₀ a₁ π ev).ι ≫ (toPushforward hev).left := by
  simp only [modulePushforwardIso, Subcomplex.lift_ι]
  rfl

private theorem modulePushforwardIso_over (hP : IsPushforward J a₀ a₁ q P π ev hev) :
    (modulePushforwardIso (r := r) hP).hom ≫
        (markedPushforwardProj (markedSource (r := r) a₀ a₁)
          (moduleInput (r := r) (q := q) a₀ a₁)).hom =
      (fiberInertSubcomplex r q a₀ a₁ π ev).ι ≫ π := by
  change (modulePushforwardIso (r := r) hP).hom ≫ _ ≫
    ssetPushforwardProj a₀ (pushforwardInput q a₁) = _
  erw [← Category.assoc, modulePushforwardIso_hom_ι, Category.assoc, Over.w (toPushforward hev)]

private theorem endpointMarking_comp {J : SSet.{u}} (a₀ a₁ : J ⟶ O)
    (t : (Δ[2] : SSet.{u}) ⟶ J)
    (ht₂ : stdSimplex.δ 2 ≫ t ∈ (endpointMarking (r := r) a₀ a₁).marked)
    (ht₀ : stdSimplex.δ 0 ≫ t ∈ (endpointMarking (r := r) a₀ a₁).marked) :
    stdSimplex.δ 1 ≫ t ∈ (endpointMarking (r := r) a₀ a₁).marked := by
  change IsInertEdge r ((stdSimplex.δ 2 ≫ t) ≫ a₀) ∧
    IsInertEdge r ((stdSimplex.δ 2 ≫ t) ≫ a₁) at ht₂
  change IsInertEdge r ((stdSimplex.δ 0 ≫ t) ≫ a₀) ∧
    IsInertEdge r ((stdSimplex.δ 0 ≫ t) ≫ a₁) at ht₀
  simpa only [Set.mem_ofPred_eq, Category.assoc] using
    inert_endpoints_comp a₀ a₁ t (by simpa only [← Category.assoc] using ht₂)
      (by simpa only [← Category.assoc] using ht₀)

private theorem endpointMarking_first_iff_long {J : SSet.{u}} {a₀ a₁ : J ⟶ O}
    (hcart : ∀ g : (Δ[1] : SSet.{u}) ⟶ J, IsInertEdge r (g ≫ a₀) →
      (IsLocallyCartesianEdge a₀ g ↔ IsEquivalenceEdge (g ≫ a₁)))
    (t : (Δ[2] : SSet.{u}) ⟶ J)
    (ht : IsLocallyCartesianEdge a₀ (stdSimplex.δ 0 ≫ t))
    (ht₀ : IsInertEdge r ((stdSimplex.δ 0 ≫ t) ≫ a₀))
    (ht₂ : IsEquivalenceEdge ((stdSimplex.δ 2 ≫ t) ≫ a₀)) :
    stdSimplex.δ 2 ≫ t ∈ (endpointMarking (r := r) a₀ a₁).marked ↔
      stdSimplex.δ 1 ≫ t ∈ (endpointMarking (r := r) a₀ a₁).marked := by
  have ht₁ := (hcart _ ht₀).1 ht
  simpa only [Set.mem_ofPred_eq, Category.assoc] using
    inert_endpoints_first_iff_long a₀ a₁ t
      (by rwa [← Category.assoc]) (by rwa [← Category.assoc]) (by rwa [← Category.assoc])

private theorem modulePushforwardIso_marked_iff
    [InnerFibration a₀] (hP : IsPushforward J a₀ a₁ q P π ev hev)
    (h4 : ∀ f, IsInertEdge r f → IsCartesianFibration (pullback.snd a₀ f))
    (hcart : ∀ g : (Δ[1] : SSet.{u}) ⟶ J, IsInertEdge r (g ≫ a₀) →
      (IsLocallyCartesianEdge a₀ g ↔ IsEquivalenceEdge (g ≫ a₁)))
    (hX : HasCocartesianMarking (endpointMarking (r := r) a₀ a₁).marked Set.univ
      (MarkedSSetOver.mk (moduleInput (r := r) (q := q) a₀ a₁).left (pullback.snd q a₁)))
    (e : (Δ[1] : SSet.{u}) ⟶ (fiberInertSubcomplex r q a₀ a₁ π ev : SSet.{u})) :
    e ≫ (modulePushforwardIso (r := r) hP).hom ∈
      (markedPushforwardObj (markedSource (r := r) a₀ a₁)
        (moduleInput (r := r) (q := q) a₀ a₁)).marked ↔
      inertEdgePushforward r q a₀ a₁ π ev e := by
  let ρ := markedSource (r := r) a₀ a₁
  let X := moduleInput (r := r) (q := q) a₀ a₁
  let W := markedPushforwardObj ρ X
  let D := fiberInertSubcomplex r q a₀ a₁ π ev
  let α := modulePushforwardIso (r := r) hP
  let a : (Δ[1] : SSet.{u}) ⟶ W.obj := e ≫ α.hom
  let er := e ≫ D.ι
  let f := er ≫ π
  have ha : a ≫ (markedPushforwardProj ρ X).hom = f := by
    exact (Category.assoc e α.hom (markedPushforwardProj ρ X).hom).trans
      ((congrArg (e ≫ ·) (modulePushforwardIso_over (r := r) hP)).trans (Category.assoc _ _ _).symm)
  change a ∈ W.marked ↔ _
  by_cases hf : IsInertEdge r f
  · let G : Over.mk f ⟶ Over.mk π := Over.homMk er rfl
    let E := ssetPushforwardHomEquiv a₀ (Over.mk f) (pushforwardInput q a₁)
    let F := E.symm (G ≫ toPushforward hev)
    have hF : (E F).left = a ≫ (markedPushforwardSubcomplex ρ X).ι := by
      rw [E.apply_symm_apply]
      change (e ≫ D.ι) ≫ (toPushforward hev).left =
        (e ≫ α.hom) ≫ (markedPushforwardSubcomplex ρ X).ι
      exact (Category.assoc _ _ _).trans
        ((congrArg (e ≫ ·) (modulePushforwardIso_hom_ι (r := r) hP).symm).trans
          (Category.assoc _ _ _).symm)
    have hF₁ : F.left ≫ pullback.fst q a₁ = HigherAlgebra.Module.transpose ev er rfl :=
      toPushforward_transpose hev G
    have htest := markedPushforwardEdge_iff_cartesian (T := Set.univ) ρ
      (fun _ _ ↦ trivial) (endpointMarking_comp a₀ a₁)
      (endpointMarking_first_iff_long hcart) X hX hf (h4 f hf) F (stdSimplex.δ 1 ≫ a)
        ((Category.assoc _ _ _).trans (congrArg (stdSimplex.δ 1 ≫ ·) hF.symm))
    have hL :
        (∃ b ∈ W.marked, b ≫ (markedPushforwardSubcomplex ρ X).ι = (E F).left) ↔
          a ∈ W.marked := by
      let S := markedPushforwardSubcomplex ρ X
      refine ⟨fun ⟨b, hb, eq⟩ ↦ ?_, fun hb ↦ ⟨a, hb, hF.symm⟩⟩
      have hba : b = a := (cancel_mono S.ι).1 (eq.trans hF)
      exact hba ▸ hb
    refine (hL.symm.trans htest).trans ?_
    have pb := (IsPullback.of_hasPullback f a₀).flip
    have hpr (u : (Δ[1] : SSet.{u}) ⟶ pullback f a₀)
        (hu : u ≫ pullback.fst f a₀ = 𝟙 _) :
        (u ≫ pullback.snd f a₀) ≫ a₀ = f := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hu, Category.id_comp]
    have hc (u : (Δ[1] : SSet.{u}) ⟶ pullback f a₀)
        (hu : u ≫ pullback.fst f a₀ = 𝟙 _) :
        IsCartesianEdge (pullback.fst f a₀) u ↔ IsEquivalenceEdge ((u ≫ pullback.snd f a₀) ≫ a₁) := by
      rw [← hcart _ ((hpr u hu).symm ▸ hf), ← isLocallyCartesianEdge_iff_of_isPullback pb]
      exact ⟨IsCartesianEdge.isLocallyCartesianEdge,
        isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id _ _ hu⟩
    have hm (u : (Δ[1] : SSet.{u}) ⟶ pullback f a₀)
        (hu : u ≫ pullback.fst f a₀ = 𝟙 _)
        (heq : IsEquivalenceEdge ((u ≫ pullback.snd f a₀) ≫ a₁)) :
        u ≫ F.left ∈ X.left.marked ↔
          IsInertEdge (q ≫ r) (pullback.lift er (u ≫ pullback.snd f a₀) (hpr u hu).symm ≫ ev) := by
      have hp : (u ≫ F.left) ≫ pullback.snd q a₁ = u ≫ pullback.snd f a₀ := by
        rw [Category.assoc]
        exact congrArg (u ≫ ·) (Over.w F)
      have hv : u ≫ HigherAlgebra.Module.transpose ev er rfl =
          pullback.lift er (u ≫ pullback.snd f a₀) (hpr u hu).symm ≫ ev := by
        rw [← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst,
            ← Category.assoc, hu, Category.id_comp]
        · rw [Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd, Category.comp_id]
      change ((u ≫ F.left) ≫ pullback.snd q a₁ ∈ (endpointMarking (r := r) a₀ a₁).marked ∧
        IsInertEdge (q ≫ r) ((u ≫ F.left) ≫ pullback.fst q a₁)) ↔ _
      rw [hp, Category.assoc, hF₁, hv]
      exact and_iff_right ⟨(hpr u hu).symm ▸ hf, isInertEdge_of_isEquivalenceEdge heq⟩
    refine ⟨fun h ↦ ⟨hf, ?_⟩, fun h u hu hcu ↦ ?_⟩
    · intro g hg hge
      change g ≫ a₀ = f at hg
      let u : (Δ[1] : SSet.{u}) ⟶ pullback f a₀ :=
        pullback.lift (𝟙 (Δ[1] : SSet.{u})) g (by rw [Category.id_comp, hg])
      have hu : u ≫ pullback.fst f a₀ = 𝟙 _ := pullback.lift_fst _ _ _
      have hs : u ≫ pullback.snd f a₀ = g := pullback.lift_snd _ _ _
      have heq : IsEquivalenceEdge ((u ≫ pullback.snd f a₀) ≫ a₁) :=
        (congrArg (· ≫ a₁) hs).symm ▸ hge
      have H := (hm u hu heq).1 (h u hu ((hc u hu).2 heq))
      have eq : pullback.lift er (u ≫ pullback.snd f a₀) (hpr u hu).symm =
          pullback.lift er g hg.symm := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst]
        · exact (pullback.lift_snd _ _ _).trans (hs.trans (pullback.lift_snd _ _ _).symm)
      exact (congrArg (· ≫ ev) eq) ▸ H
    · have heq := (hc u hu).1 hcu
      exact (hm u hu heq).2 (h.2 _ (hpr u hu) heq)
  · exact iff_of_false (fun h ↦ hf (ha ▸ (markedPushforwardProj ρ X).map_mem h)) (fun h ↦ hf h.1)

private theorem cocartesian_of_over_identity {Y B : SSet.{u}} {p : Y ⟶ B}
    {e : (Δ[1] : SSet.{u}) ⟶ Y}
    (h : HigherAlgebra.Quasicategory.IsCocartesianEdgeOver p (𝟙 B) e (e ≫ p)) :
    IsCocartesianEdge p e := by
  let k := asIso (pullback.fst p (𝟙 B))
  have hk : k.inv ≫ pullback.snd p (𝟙 B) = p := by
    have h₀ := pullback.condition (f := p) (g := 𝟙 B)
    rw [Category.comp_id] at h₀
    rw [← h₀, ← Category.assoc]
    change (k.inv ≫ k.hom) ≫ p = p
    rw [k.inv_hom_id, Category.id_comp]
  have pb : IsPullback k.inv p (pullback.snd p (𝟙 B)) (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨hk.trans (Category.comp_id _).symm⟩
  obtain ⟨w, hw⟩ := h
  have he : e ≫ k.inv = pullback.lift e (e ≫ p) w := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      change e ≫ k.inv ≫ k.hom = e
      rw [k.inv_hom_id, Category.comp_id]
    · rw [Category.assoc, hk, pullback.lift_snd]
  exact isCocartesianEdge_of_isPullback pb e (he.symm ▸ hw)

private theorem pushforward_inert_edges
    (hq : IsOperadFibration (q ≫ r) r q) (hl : HasInertLifts (q ≫ r))
    (ha : categoricalFibrations a₀) (hflat : IsFlat a₀)
    (h4 : ∀ f, IsInertEdge r f → IsCartesianFibration (pullback.snd a₀ f))
    (hcart : ∀ g : (Δ[1] : SSet.{u}) ⟶ J, IsInertEdge r (g ≫ a₀) →
      (IsLocallyCartesianEdge a₀ g ↔ IsEquivalenceEdge (g ≫ a₁)))
    (hP : IsPushforward J a₀ a₁ q P π ev hev) :
    let D := fiberInertSubcomplex r q a₀ a₁ π ev
    let p := D.ι ≫ π
    (∀ e : (Δ[1] : SSet.{u}) ⟶ (D : SSet.{u}), inertEdgePushforward r q a₀ a₁ π ev e ↔
      IsInertEdge r (e ≫ p) ∧ IsCocartesianEdge p e) ∧
    (∀ (f : (Δ[1] : SSet.{u}) ⟶ O), IsInertEdge r f →
      ∀ x : (Δ[0] : SSet.{u}) ⟶ (D : SSet.{u}), x ≫ p = stdSimplex.δ 1 ≫ f →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ (D : SSet.{u}), stdSimplex.δ 1 ≫ e = x ∧
          e ≫ p = f ∧ IsCocartesianEdge p e) := by
  let D := fiberInertSubcomplex r q a₀ a₁ π ev
  let p := D.ι ≫ π
  let ρ := markedSource (r := r) a₀ a₁
  let X := moduleInput (r := r) (q := q) a₀ a₁
  let W := markedPushforwardObj ρ X
  let w : (markedPushforwardSubcomplex ρ X : SSet.{u}) ⟶ O := (markedPushforwardProj ρ X).hom
  let α := modulePushforwardIso (r := r) hP
  have hal : α.hom ≫ w = p := modulePushforwardIso_over hP
  have har : α.inv ≫ p = w := by
    rw [← hal, ← Category.assoc, α.inv_hom_id, Category.id_comp]
  have hpb : IsPullback α.hom p w (𝟙 O) :=
    IsPullback.of_horiz_isIso ⟨hal.trans (Category.comp_id _).symm⟩
  have hpb' : IsPullback α.inv w p (𝟙 O) :=
    IsPullback.of_horiz_isIso ⟨har.trans (Category.comp_id _).symm⟩
  have hcatq := (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2
  have hcatX : categoricalFibrations (pullback.snd q a₁) :=
    categoricalFibrations.of_isPullback (IsPullback.of_hasPullback q a₁) hcatq
  have hin : InnerFibration a₀ :=
    SimplicialMap.IsCategoricalFibration.innerFibration
      ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations a₀).2 ha)
  have hX := moduleInput_hasCocartesianMarking hq hl a₀ a₁
  have hW := hasCocartesianMarking_markedPushforward (T := Set.univ) ρ ha hflat
    h4 (fun _ _ ↦ trivial) (endpointMarking_comp a₀ a₁)
    (endpointMarking_first_iff_long hcart) X hX hcatX
  have hinW : InnerFibration w := hW.1
  have hmark (a : (Δ[1] : SSet.{u}) ⟶ W.obj) :
      a ∈ W.marked ↔ IsInertEdge r (a ≫ w) ∧ IsCocartesianEdge w a := by
    refine ⟨fun hm ↦ ⟨(markedPushforwardProj ρ X).map_mem hm, ?_⟩, fun ha ↦ ?_⟩
    · apply cocartesian_of_over_identity
      exact isCocartesianEdgeOver_markedPushforward (T := Set.univ) ρ (mem_innerFibrations _)
        (fun _ _ ↦ trivial) (endpointMarking_first_iff_long hcart) h4 X hX (b := 𝟙 O) (fun _ ↦ trivial) hm
        (Category.comp_id _).symm
    · exact (hW.2.2.1 a).2 ⟨ha.1,
        (HigherAlgebra.Quasicategory.isCocartesianEdgeOver_id_iff w a).2 ha.2.isLocallyCocartesianEdge⟩
  have hc (e : (Δ[1] : SSet.{u}) ⟶ (D : SSet.{u})) :
      IsCocartesianEdge w (e ≫ α.hom) ↔ IsCocartesianEdge p e := by
    refine ⟨isCocartesianEdge_of_isPullback hpb e, fun he ↦ ?_⟩
    apply isCocartesianEdge_of_isPullback hpb' _
    rw [Category.assoc, α.hom_inv_id, Category.comp_id]
    exact he
  refine ⟨fun e ↦ ?_, fun f hf x hx ↦ ?_⟩
  · have h := (modulePushforwardIso_marked_iff hP h4 hcart hX e).symm.trans (hmark (e ≫ α.hom))
    have he : (e ≫ α.hom) ≫ w = e ≫ p :=
      (Category.assoc _ _ _).trans (congrArg (e ≫ ·) hal)
    exact h.trans (and_congr (iff_of_eq (congrArg (IsInertEdge r) he)) (hc e))
  · obtain ⟨a, ha₀, ha₁, ha⟩ :=
      (HigherAlgebra.Quasicategory.isCocartesianFibration_pullback_snd_iff w f).1
        (hW.2.1 f hf) (x ≫ α.hom) (by rw [Category.assoc, hal, hx])
    have hm : a ∈ W.marked := (hW.2.2.1 a).2 ⟨ha₁.symm ▸ hf,
      (HigherAlgebra.Quasicategory.isCocartesianEdgeOver_id_iff w a).2 ha⟩
    refine ⟨a ≫ α.inv, ?_, ?_, isCocartesianEdge_of_isPullback hpb _ ?_⟩
    · rw [← Category.assoc, ha₀, Category.assoc, α.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, har, ha₁]
    · rw [Category.assoc, α.inv_hom_id, Category.comp_id]
      exact ((hmark a).1 hm).2

end Pushforward

private theorem hasInertSourceLifts_KO : HasInertSourceLifts (r := r) (KO r).ι :=
  exists_inert_source_lift_KO

variable {MMod : SSet.{u}} {πM : MMod ⟶ O} {evM : pullback πM (e₀ r) ⟶ C}
  {hevM : evM ≫ q = pullback.snd πM (e₀ r) ≫ e₁ r}

/-- HA 3.3.3.10. The test on source-Cartesian lifts detects precisely the relative coCartesian
edges over inert edges of the operad. Such lifts exist at every source. -/
theorem modTilde_cocartesian_inert_edges
    (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hl : HasInertLifts (q ≫ r))
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM) :
    let D := ModTilde r q πM evM
    let p := D.ι ≫ πM
    (∀ e : (Δ[1] : SSet.{u}) ⟶ (D : SSet.{u}), InertEdgeModTilde r q πM evM e ↔
      IsInertEdge r (e ≫ p) ∧ IsCocartesianEdge p e) ∧
    (∀ (f : (Δ[1] : SSet.{u}) ⟶ O), IsInertEdge r f →
      ∀ x : (Δ[0] : SSet.{u}) ⟶ (D : SSet.{u}), x ≫ p = stdSimplex.δ 1 ≫ f →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ (D : SSet.{u}), stdSimplex.δ 1 ≫ e = x ∧
          e ≫ p = f ∧ IsCocartesianEdge p e) := by
  have : InnerFibration ((KO r).ι ≫ sourceEval O) := SimplicialMap.IsCategoricalFibration.innerFibration
    ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 ha)
  exact pushforward_inert_edges hq hl ha hflat
    (fun _ hf ↦ isCartesianFibration_source_over_inert hasInertSourceLifts_KO
      HigherAlgebra.Quasicategory.isCartesianEdge_fullSubcategory_ι hf)
    (fun _ hg ↦ cartesianSource_iff hasInertSourceLifts_KO
      HigherAlgebra.Quasicategory.isCartesianEdge_fullSubcategory_ι hg) hM

private theorem categoricalFibrations_fiberInert
    {J P : SSet.{u}} {a₀ a₁ : J ⟶ O} {p : P ⟶ O}
    {ev : pullback p a₀ ⟶ C} {hev : ev ≫ q = pullback.snd p a₀ ≫ a₁}
    (ha : categoricalFibrations a₀) (hf : IsFlat a₀) (hq : categoricalFibrations q)
    (hP : IsPushforward J a₀ a₁ q P p ev hev) :
    categoricalFibrations ((fiberInertSubcomplex r q a₀ a₁ p ev).ι ≫ p) := by
  have hp := categoricalFibrations_of_isPushforward ha hf hq hP
  have : InnerFibration p := SimplicialMap.IsCategoricalFibration.innerFibration
    ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 hp)
  have : P.Quasicategory := quasicategory_of_innerFibration p
  have : ObjectProperty.IsClosedUnderIsomorphisms fun v : P.HomotopyCategory ↦
      FiberPreservesInert r q J a₀ a₁ P p ev (HomotopyCategory.objEquiv v) :=
    isClosedUnderIsomorphisms_fiberPreservesInert ha
  exact categoricalFibrations.comp_mem _ _
    (categoricalFibrations_fullSubcategory_ι _) hp

private theorem inert_edges_of_inert_cocartesian_lifts {D : SSet.{u}} {p : D ⟶ O}
    (hp : categoricalFibrations p) (hr : HasInertLifts r)
    (hL : ∀ (f : (Δ[1] : SSet.{u}) ⟶ O), IsInertEdge r f →
      ∀ x : (Δ[0] : SSet.{u}) ⟶ D, x ≫ p = stdSimplex.δ 1 ≫ f →
        ∃ d : (Δ[1] : SSet.{u}) ⟶ D, stdSimplex.δ 1 ≫ d = x ∧
          d ≫ p = f ∧ IsCocartesianEdge p d) :
    HasInertLifts (p ≫ r) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ D, IsInertEdge (p ≫ r) e ↔
        IsInertEdge r (e ≫ p) ∧ IsCocartesianEdge p e := by
  have hp' : SimplicialMap.IsCategoricalFibration p :=
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).2 hp
  have : InnerFibration p := hp'.innerFibration
  have : D.Quasicategory := quasicategory_of_innerFibration p
  have hL' (M N : FinitePointed.{u}) (f : M ⟶ N) (hf : FinitePointed.IsInert f)
      (x : D _⦋0⦌) (hx : (p ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
      ∃ (y : D _⦋0⦌) (d : Edge x y), HigherAlgebra.Quasicategory.IsCocartesianLift (p ≫ r) d f ∧
        IsInertEdge r (SSet.yonedaEquiv.symm d.edge ≫ p) := by
    obtain ⟨y, g, hg⟩ := hr M N f hf (p.app (op ⦋0⦌) x) hx
    let g' := SSet.yonedaEquiv.symm g.edge
    have hi : IsInertEdge r g' := isInertEdge_iff.2 ⟨M, N, f, hf, hg⟩
    have hsrc : SSet.yonedaEquiv.symm x ≫ p = stdSimplex.δ 1 ≫ g' := by
      rw [g.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
    obtain ⟨d, hd₀, hd₁, hd⟩ := hL g' hi (SSet.yonedaEquiv.symm x) hsrc
    let d' : Edge x (D.δ 0 (SSet.yonedaEquiv d)) := Edge.mk (SSet.yonedaEquiv d)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd₀, Equiv.apply_symm_apply]) rfl
    have hd' : SSet.yonedaEquiv.symm d'.edge = d := Equiv.symm_apply_apply _ _
    have hbase : d ≫ (p ≫ r) = nerveEdge f := by
      rw [← Category.assoc, hd₁]
      exact (symm_edge_comp_eq_nerveEdge_iff g f).2 hg.1
    refine ⟨_, d', ⟨(symm_edge_comp_eq_nerveEdge_iff d' f).1 (hd'.symm ▸ hbase), ?_⟩, ?_⟩
    · rw [hd']
      exact HigherAlgebra.Operads.isCocartesianEdge_comp p r d hd (hd₁.symm ▸ hg.2)
    · rw [hd', hd₁]
      exact hi
  have hpres : IsOperadMap (p ≫ r) r p := by
    refine ⟨rfl, fun e he ↦ ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
      SSet.yonedaEquiv.symm.surjective e
    obtain ⟨M, N, f, hf, he⟩ := isInertEdge_iff.1 he
    obtain ⟨y, g, hg, hgi⟩ := hL' M N f hf _ he.1.source
    obtain ⟨k, hk, ⟨T⟩, -⟩ := hg.exists_invStruct he
    have hke : IsEquivalenceEdge (SSet.yonedaEquiv.symm (k.map p).edge) :=
      (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff (k.map p)).2
        ((isIso_homMk_iff_nonempty_invStruct (k.map p)).2 ⟨hk.some.map p⟩)
    have ht := HigherAlgebra.Quasicategories.isTriangle_iff_nonempty_compStruct.2 ⟨T.map p⟩
    obtain ⟨t, ht₂, ht₀, ht₁⟩ := ht
    have heq : SSet.yonedaEquiv.symm ((Edge.mk' d).map p).edge =
        SSet.yonedaEquiv.symm (Edge.mk' d).edge ≫ p := by
      rw [Edge.map_edge, SSet.yonedaEquiv_symm_comp]
    rw [← heq, ← ht₁]
    exact isInertEdge_of_simplex t
      (by rw [ht₂, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]; exact hgi)
      (ht₀.symm ▸ isInertEdge_of_isEquivalenceEdge hke)
  exact ⟨fun M N f hf x hx ↦ by
    obtain ⟨y, d, hd, _⟩ := hL' M N f hf x hx
    exact ⟨y, d, hd⟩,
    fun e ↦ ((IsOperadFibration.isInertEdge_iff ⟨hpres, hp'⟩ e)).trans and_comm⟩

/-- The operad of modules has inert lifts, with inert edges given by the source-Cartesian test. -/
theorem modTilde_inert_edges (hr : IsInfinityOperad r)
    (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hl : HasInertLifts (q ≫ r))
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM) :
    let D := ModTilde r q πM evM
    let p := D.ι ≫ πM
    HasInertLifts (p ≫ r) ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ (D : SSet.{u}),
      IsInertEdge (p ≫ r) e ↔ InertEdgeModTilde r q πM evM e := by
  have h := modTilde_cocartesian_inert_edges ha hflat hq hl hM
  have hq' := (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2
  have hp := categoricalFibrations_fiberInert (r := r) ha hflat hq' hM
  have h' := inert_edges_of_inert_cocartesian_lifts hp hr.1 h.2
  exact ⟨h'.1, fun e ↦ (h'.2 e).trans (h.1 e).symm⟩

section NullArrows

private abbrev nullInclusion (r : O ⟶ FinitePointed.nerve.{u}) :=
  (nullArrows r).ι ≫ (KO r).ι

private abbrev nullSource (r : O ⟶ FinitePointed.nerve.{u}) :=
  (nullArrows r).ι ≫ e₀ r

private abbrev nullTarget (r : O ⟶ FinitePointed.nerve.{u}) :=
  (nullArrows r).ι ≫ e₁ r

private theorem hasInertSourceLifts_null (hr : IsInfinityOperad r) :
    HasInertSourceLifts (r := r) (nullInclusion r) := by
  intro f _ y hy
  let i := nullInclusion r
  obtain ⟨g, hg₀, hg₁, hg⟩ := (sourceEval_cartesianFibration (O := O)).2 f (y ≫ i)
    ((Category.assoc _ _ _).trans hy)
  have htarget : allNullArrows r (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ g))) := by
    rw [hg₀, SSet.yonedaEquiv_comp]
    exact HigherAlgebra.Quasicategory.prop_fullSubcategory (SSet.yonedaEquiv y)
  have hsource := isClosedUnderCartesianSources_null (r := r) g hg htarget
  have hv (a : (Δ[1] : SSet.{u}) _⦋0⦌) : allNullArrows r (HomotopyCategory.mk (g.app _ a)) := by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    have h (k : Fin 2) : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
        SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm k) ≫ g) := by
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
    rw [h]
    fin_cases j
    · rw [Fin.zero_eta, ← stdSimplex.δ_one_eq_const]
      exact hsource
    · rw [Fin.mk_one, ← stdSimplex.δ_zero_eq_const]
      exact htarget
  have hKO : Subcomplex.range g ≤ KO r := range_le_fullSubcategory_of_vertices _ _ fun v ↦
    semiInertEdgeMap_of_isNullEdge hr (hv v)
  let gKO := Subcomplex.lift g hKO
  have hn : Subcomplex.range gKO ≤ nullArrows r := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have h := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ Arr O ↦ k.app (op ⦋0⦌) v)
      (Subcomplex.lift_ι g hKO)
    change (gKO.app (op ⦋0⦌) v).val = g.app (op ⦋0⦌) v at h
    change IsNullEdge r ((functionSpaceVertexEquiv Δ[1] O).symm (gKO.app (op ⦋0⦌) v).val)
    rw [h]
    exact hv v
  let g' := Subcomplex.lift gKO hn
  have hg' : g' ≫ i = g := by
    rw [← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
  refine ⟨g', ?_, ?_, hg'.symm ▸ hg⟩
  · have : Mono i := inferInstance
    rw [← cancel_mono i, Category.assoc, hg', hg₀]
  · rw [← Category.assoc, hg', hg₁]

private theorem nullSource_lift_criteria (hr : IsInfinityOperad r) :
    (∀ f : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r f →
      IsCartesianFibration (pullback.snd (nullSource r) f)) ∧
    (∀ g : (Δ[1] : SSet.{u}) ⟶ (nullArrows r : SSet.{u}), IsInertEdge r (g ≫ nullSource r) →
      (IsLocallyCartesianEdge (nullSource r) g ↔ IsEquivalenceEdge (g ≫ nullTarget r))) := by
  have hi : (nullInclusion r) ≫ sourceEval O = nullSource r := Category.assoc _ _ _
  have hj : (nullInclusion r) ≫ targetEval O = nullTarget r := Category.assoc _ _ _
  have hc : ∀ g : (Δ[1] : SSet.{u}) ⟶ (nullArrows r : SSet.{u}),
      IsCartesianEdge (nullInclusion r) g := fun g ↦
    isCartesianEdge_comp _ _ _ (HigherAlgebra.Quasicategory.isCartesianEdge_fullSubcategory_ι g)
      (HigherAlgebra.Quasicategory.isCartesianEdge_fullSubcategory_ι (g ≫ (nullArrows r).ι))
  have : InnerFibration ((nullInclusion r) ≫ sourceEval O) :=
    hi.symm ▸ (isCartesianFibration_nullArrows_source hr).innerFibration
  refine ⟨fun f _ ↦ isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (nullSource r) f)
    (isCartesianFibration_nullArrows_source hr), fun g hg ↦ ?_⟩
  have hbase : IsInertEdge r (g ≫ (nullInclusion r ≫ sourceEval O)) :=
    (congrArg (g ≫ ·) hi).symm ▸ hg
  have h := cartesianSource_iff (hasInertSourceLifts_null hr) hc hbase
  exact (iff_of_eq (congrArg (IsLocallyCartesianEdge · g) hi)).symm.trans
    (h.trans (iff_of_eq (congrArg (fun a ↦ IsEquivalenceEdge (g ≫ a)) hj)))

variable {AAlg : SSet.{u}} {πA : AAlg ⟶ O}

private abbrev partialAlgebras (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (πA : AAlg ⟶ O) (evA : pullback πA (nullSource r) ⟶ C) :=
  fiberInertSubcomplex r q (nullSource r) (nullTarget r) πA evA

private theorem partialAlgebras_cocartesian_inert_edges
    {evA : pullback πA (nullSource r) ⟶ C}
    {hevA : evA ≫ q = pullback.snd πA (nullSource r) ≫ nullTarget r}
    (hr : IsInfinityOperad r) (hq : IsOperadFibration (q ≫ r) r q)
    (hl : HasInertLifts (q ≫ r))
    (hA : IsPushforward (nullArrows r : SSet.{u}) (nullSource r) (nullTarget r)
      q AAlg πA evA hevA)
    (e : (Δ[1] : SSet.{u}) ⟶ (partialAlgebras r q πA evA : SSet.{u})) :
    inertEdgePushforward r q (nullSource r) (nullTarget r) πA evA e ↔
      IsInertEdge r (e ≫ (partialAlgebras r q πA evA).ι ≫ πA) ∧
      IsCocartesianEdge ((partialAlgebras r q πA evA).ι ≫ πA) e := by
  have hN : IsCartesianFibration (nullSource r) := isCartesianFibration_nullArrows_source hr
  have h := pushforward_inert_edges hq hl hN.categoricalFibrations
    (isFlat_of_isCartesianFibration hN) (nullSource_lift_criteria hr).1
    (nullSource_lift_criteria hr).2 hA
  exact h.1 e

private theorem nullArrowRestriction_cocartesian
    {evA : pullback πA (nullSource r) ⟶ C}
    {hevA : evA ≫ q = pullback.snd πA (nullSource r) ≫ nullTarget r}
    (hr : IsInfinityOperad r) (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hl : HasInertLifts (q ≫ r))
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM)
    (hA : IsPushforward (nullArrows r : SSet.{u}) (nullSource r) (nullTarget r)
      q AAlg πA evA hevA)
    (θ : (ModTilde r q πM evM : SSet.{u}) ⟶ (partialAlgebras r q πA evA : SSet.{u}))
    (hθ : θ ≫ (partialAlgebras r q πA evA).ι ≫ πA = (ModTilde r q πM evM).ι ≫ πM)
    (hθev : pullback.map ((ModTilde r q πM evM).ι ≫ πM) (nullSource r) πA (nullSource r)
        (θ ≫ (partialAlgebras r q πA evA).ι) (𝟙 _) (𝟙 O)
          (by rw [Category.comp_id, Category.assoc, hθ]) (by rw [Category.comp_id, Category.id_comp]) ≫ evA =
      pullback.map ((ModTilde r q πM evM).ι ≫ πM) (nullSource r) πM (e₀ r)
        (ModTilde r q πM evM).ι (nullArrows r).ι (𝟙 O)
          (Category.comp_id _) (Category.comp_id _) ≫ evM)
    {e : (Δ[1] : SSet.{u}) ⟶ (ModTilde r q πM evM : SSet.{u})}
    (he : IsInertEdge r (e ≫ (ModTilde r q πM evM).ι ≫ πM))
    (hc : IsCocartesianEdge ((ModTilde r q πM evM).ι ≫ πM) e) :
    IsCocartesianEdge ((partialAlgebras r q πA evA).ι ≫ πA) (e ≫ θ) := by
  let D := ModTilde r q πM evM
  let Q := partialAlgebras r q πA evA
  let p := D.ι ≫ πM
  have h := ((modTilde_cocartesian_inert_edges ha hflat hq hl hM).1 e).2 ⟨he, hc⟩
  suffices H : inertEdgePushforward r q (nullSource r) (nullTarget r) πA evA (e ≫ θ) by
    exact ((partialAlgebras_cocartesian_inert_edges hr hq hl hA (e ≫ θ)).1 H).2
  refine ⟨by rw [Category.assoc, hθ]; exact he, ?_⟩
  intro g hg hge
  have hg' : (g ≫ (nullArrows r).ι) ≫ e₀ r = e ≫ p := by
    rw [Category.assoc, hg, Category.assoc, hθ]
  have hge' : IsEquivalenceEdge ((g ≫ (nullArrows r).ι) ≫ e₁ r) := by
    rwa [Category.assoc]
  have H := h.2 (g ≫ (nullArrows r).ι) hg' hge'
  let k : (Δ[1] : SSet.{u}) ⟶ pullback p (nullSource r) := pullback.lift e g
    (hg'.symm.trans (Category.assoc _ _ _))
  let mA := pullback.map p (nullSource r) πA (nullSource r) (θ ≫ Q.ι) (𝟙 _) (𝟙 O)
    (by rw [Category.comp_id, Category.assoc, hθ]) (by rw [Category.comp_id, Category.id_comp])
  let mM := pullback.map p (nullSource r) πM (e₀ r) D.ι (nullArrows r).ι (𝟙 O)
    (Category.comp_id _) (Category.comp_id _)
  have hlhs : k ≫ mA =
      pullback.lift ((e ≫ θ) ≫ Q.ι) g ((Category.assoc _ _ _).trans hg.symm) := by
    apply pullback.hom_ext
    · simp only [mA, Category.assoc, pullback.map, pullback.lift_fst]
      rw [← Category.assoc k, pullback.lift_fst]
    · simp only [mA, Category.assoc, pullback.map, pullback.lift_snd, Category.comp_id]
      exact pullback.lift_snd _ _ _
  have hrhs : k ≫ mM =
      pullback.lift (e ≫ D.ι) (g ≫ (nullArrows r).ι) ((Category.assoc _ _ _).trans hg'.symm) := by
    apply pullback.hom_ext
    · simp only [mM, Category.assoc, pullback.map, pullback.lift_fst]
      rw [← Category.assoc k, pullback.lift_fst]
    · simp only [mM, Category.assoc, pullback.map, pullback.lift_snd]
      rw [← Category.assoc k, pullback.lift_snd]
  have hEq : (k ≫ mA) ≫ evA = (k ≫ mM) ≫ evM :=
    (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hθev).trans (Category.assoc _ _ _).symm)
  rw [hlhs, hrhs] at hEq
  exact hEq.symm ▸ H

end NullArrows

section FixedAlgebra

/-- Adjust a coCartesian lift by the equivalence between the targets of two coCartesian edges. -/
private theorem exists_cocartesian_lift_with_prescribed_image
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {θ : X ⟶ Y} {t : Y ⟶ O} [InnerFibration t] [InnerFibration (θ ≫ t)]
    (hθ : SimplicialMap.IsCategoricalFibration θ)
    {d : (Δ[1] : SSet.{u}) ⟶ X} {a : (Δ[1] : SSet.{u}) ⟶ Y}
    (hd : IsCocartesianEdge (θ ≫ t) d) (hdY : IsCocartesianEdge t (d ≫ θ))
    (ha : IsCocartesianEdge t a) (hs : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ d ≫ θ)
    (hb : a ≫ t = (d ≫ θ) ≫ t) :
    ∃ d' : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ d' = stdSimplex.δ 1 ≫ d ∧
      d' ≫ θ = a ∧ IsCocartesianEdge (θ ≫ t) d' := by
  let D := Edge.mk' (SSet.yonedaEquiv d)
  let A : Edge (θ.app (op ⦋0⦌) (X.δ 1 (SSet.yonedaEquiv d))) (Y.δ 0 (SSet.yonedaEquiv a)) :=
    Edge.mk (SSet.yonedaEquiv a) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hs, ← Category.assoc, SSet.yonedaEquiv_comp,
        stdSimplex.yonedaEquiv_δ_comp]) rfl
  have hD : SSet.yonedaEquiv.symm D.edge = d := Equiv.symm_apply_apply _ _
  have hDY : SSet.yonedaEquiv.symm (D.map θ).edge = d ≫ θ := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hD]
  have hA : SSet.yonedaEquiv.symm A.edge = a := Equiv.symm_apply_apply _ _
  obtain ⟨k, hk, ⟨T⟩, -⟩ :=
    HigherAlgebra.Quasicategory.exists_invStruct_of_isCocartesianEdge (p := t) (D.map θ) A
      (hDY.symm ▸ hdY) (hA.symm ▸ ha) (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, hDY, hA, hb])
  have hke : IsEquivalenceEdge (SSet.yonedaEquiv.symm k.edge) :=
    (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff k).2
      ((isIso_homMk_iff_nonempty_invStruct k).2 hk)
  have hLift := (HigherAlgebra.Quasicategory.isCategoricalFibration_iff_exists_edge θ).1 hθ
  have : InnerFibration θ := hLift.1
  obtain ⟨_, l, hle, hlk⟩ := hLift.2 _ _ k hke
  obtain ⟨b, ⟨U⟩, hba⟩ := HigherAlgebra.Operad.exists_composite_over D l A k T hlk
  have : IsIso (HomotopyCategory.homMk l) :=
    (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff l).1 hle
  refine ⟨SSet.yonedaEquiv.symm b.edge, ?_, ?_, ?_⟩
  · exact b.δ_one_yonedaEquiv_symm.trans (D.δ_one_yonedaEquiv_symm.symm.trans
      (congrArg (stdSimplex.δ 1 ≫ ·) hD))
  · rw [SSet.yonedaEquiv_symm_comp, hba, hA]
  · exact (HigherAlgebra.Quasicategory.isCocartesianEdge_iff_of_compStruct U (hD.symm ▸ hd)).1
      (HigherAlgebra.Quasicategory.isCocartesianEdge_of_isIso_homMk (θ ≫ t) l)

private theorem fixedFiber_cocartesian_inert_edges
    {X Y B : SSet.{u}} {p : X ⟶ O} {t : Y ⟶ O} {θ : X ⟶ Y} {s : O ⟶ Y}
    {i : B ⟶ X} {b : B ⟶ O} (sq : IsPullback i b θ s)
    (hp : categoricalFibrations p) (ht : categoricalFibrations t)
    (hθ : categoricalFibrations θ) (hθp : θ ≫ t = p) (hs : s ≫ t = 𝟙 O)
    (hLift : ∀ f : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r f →
      ∀ x : (Δ[0] : SSet.{u}) ⟶ X, x ≫ p = stdSimplex.δ 1 ≫ f →
        ∃ d : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ d = x ∧
          d ≫ p = f ∧ IsCocartesianEdge p d)
    (hPres : ∀ d : (Δ[1] : SSet.{u}) ⟶ X, IsInertEdge r (d ≫ p) →
      IsCocartesianEdge p d → IsCocartesianEdge t (d ≫ θ))
    (hSec : ∀ f : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r f → IsCocartesianEdge t (f ≫ s)) :
    (∀ f : (Δ[1] : SSet.{u}) ⟶ O, IsInertEdge r f →
      ∀ x : (Δ[0] : SSet.{u}) ⟶ B, x ≫ b = stdSimplex.δ 1 ≫ f →
        ∃ d : (Δ[1] : SSet.{u}) ⟶ B, stdSimplex.δ 1 ≫ d = x ∧ d ≫ b = f ∧
          IsCocartesianEdge b d ∧ IsCocartesianEdge p (d ≫ i)) ∧
    (∀ d : (Δ[1] : SSet.{u}) ⟶ B, IsInertEdge r (d ≫ b) →
      (IsCocartesianEdge b d ↔ IsCocartesianEdge p (d ≫ i))) := by
  have hi : i ≫ p = b := by
    rw [← hθp, ← Category.assoc, sq.w, Category.assoc, hs, Category.comp_id]
  have hp' : SimplicialMap.IsCategoricalFibration p :=
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 hp
  have ht' : SimplicialMap.IsCategoricalFibration t :=
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 ht
  have hθ' : SimplicialMap.IsCategoricalFibration θ :=
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 hθ
  have : InnerFibration p := hp'.innerFibration
  have : InnerFibration t := ht'.innerFibration
  have : InnerFibration θ := hθ'.innerFibration
  have : InnerFibration (θ ≫ t) := hθp.symm ▸ hp'.innerFibration
  have : InnerFibration b := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations θ))
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have : Y.Quasicategory := quasicategory_of_innerFibration t
  have : B.Quasicategory := quasicategory_of_innerFibration b
  have hC (d : (Δ[1] : SSet.{u}) ⟶ B) (hd : IsInertEdge r (d ≫ b)) :
      IsCocartesianEdge p (d ≫ i) → IsCocartesianEdge b d := by
    intro H
    have H' : IsCocartesianEdge (θ ≫ t) (d ≫ i) := hθp.symm ▸ H
    have hθd : IsCocartesianEdge t ((d ≫ i) ≫ θ) := by
      rw [Category.assoc, sq.w, ← Category.assoc]
      exact hSec _ hd
    exact isCocartesianEdge_of_isPullback sq d
      ((HigherAlgebra.MarkedOver.isCocartesianEdge_comp_iff θ t (d ≫ i) hθd).1 H')
  have hL (f : (Δ[1] : SSet.{u}) ⟶ O) (hf : IsInertEdge r f)
      (x : (Δ[0] : SSet.{u}) ⟶ B) (hx : x ≫ b = stdSimplex.δ 1 ≫ f) :
      ∃ d : (Δ[1] : SSet.{u}) ⟶ B, stdSimplex.δ 1 ≫ d = x ∧ d ≫ b = f ∧
        IsCocartesianEdge b d ∧ IsCocartesianEdge p (d ≫ i) := by
    obtain ⟨e, he₀, he₁, he⟩ := hLift f hf (x ≫ i) (by rw [Category.assoc, hi, hx])
    have hei := hPres e (he₁.symm ▸ hf) he
    have hsrc : stdSimplex.δ 1 ≫ (f ≫ s) = stdSimplex.δ 1 ≫ e ≫ θ := by
      rw [← Category.assoc, ← hx, Category.assoc, ← sq.w, ← Category.assoc,
        ← he₀, Category.assoc]
    have hbase : (f ≫ s) ≫ t = (e ≫ θ) ≫ t := by
      rw [Category.assoc, hs, Category.comp_id, Category.assoc, hθp, he₁]
    obtain ⟨e', he'₀, he'₁, he'⟩ := exists_cocartesian_lift_with_prescribed_image hθ'
      (hθp.symm ▸ he) hei (hSec f hf) hsrc hbase
    let d := sq.lift e' f he'₁
    have hd₀ : stdSimplex.δ 1 ≫ d = x := by
      apply sq.hom_ext
      · rw [Category.assoc, sq.lift_fst, he'₀, he₀]
      · rw [Category.assoc, sq.lift_snd, hx]
    have hd₁ : d ≫ b = f := sq.lift_snd _ _ _
    have hd' : IsCocartesianEdge p (d ≫ i) := by
      rw [sq.lift_fst, ← hθp]
      exact he'
    exact ⟨d, hd₀, hd₁, hC d (hd₁.symm ▸ hf) hd', hd'⟩
  refine ⟨hL, fun d hd ↦ ⟨?_, hC d hd⟩⟩
  intro hcd
  obtain ⟨d', hd'₀, hd'₁, hd'b, hd'p⟩ := hL (d ≫ b) hd (stdSimplex.δ 1 ≫ d) (Category.assoc _ _ _)
  let D := Edge.mk' (SSet.yonedaEquiv d)
  let D' : Edge (B.δ 1 (SSet.yonedaEquiv d)) (B.δ 0 (SSet.yonedaEquiv d')) :=
    Edge.mk (SSet.yonedaEquiv d')
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd'₀, stdSimplex.yonedaEquiv_δ_comp]) rfl
  have hD : SSet.yonedaEquiv.symm D.edge = d := Equiv.symm_apply_apply _ _
  have hD' : SSet.yonedaEquiv.symm D'.edge = d' := Equiv.symm_apply_apply _ _
  obtain ⟨k, hk, ⟨T⟩, -⟩ :=
    HigherAlgebra.Quasicategory.exists_invStruct_of_isCocartesianEdge (p := b) D' D
      (hD'.symm ▸ hd'b) (hD.symm ▸ hcd) (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, hD', hD, hd'₁])
  have hmap {x y : B _⦋0⦌} (e : (Δ[1] : SSet.{u}) ⟶ B) (l : Edge x y)
      (hl : SSet.yonedaEquiv.symm l.edge = e) :
      SSet.yonedaEquiv.symm (l.map i).edge = e ≫ i := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hl]
  have := (isIso_homMk_iff_nonempty_invStruct (k.map i)).2 ⟨hk.some.map i⟩
  have hfirst : IsCocartesianEdge p (SSet.yonedaEquiv.symm (D'.map i).edge) :=
    (hmap d' D' hD').symm ▸ hd'p
  rw [← hmap d D hD]
  exact (HigherAlgebra.Quasicategory.isCocartesianEdge_iff_of_compStruct (p := p) (T.map i) hfirst).1
    (HigherAlgebra.Quasicategory.isCocartesianEdge_of_isIso_homMk p (k.map i))

variable {AAlg : SSet.{u}} {πA : AAlg ⟶ O}

private theorem algebraSection_cocartesian
    {evA : pullback πA (nullSource r) ⟶ C}
    {hevA : evA ≫ q = pullback.snd πA (nullSource r) ≫ nullTarget r}
    (hr : IsInfinityOperad r) (hq : IsOperadFibration (q ≫ r) r q)
    (hl : HasInertLifts (q ≫ r))
    (hA : IsPushforward (nullArrows r : SSet.{u}) (nullSource r) (nullTarget r)
      q AAlg πA evA hevA)
    (A : O ⟶ C) (s : O ⟶ (partialAlgebras r q πA evA : SSet.{u}))
    (hs : s ≫ (partialAlgebras r q πA evA).ι ≫ πA = 𝟙 O)
    (hsev : pullback.map (𝟙 O) (nullSource r) πA (nullSource r)
        (s ≫ (partialAlgebras r q πA evA).ι) (𝟙 _) (𝟙 O)
          (by rw [Category.comp_id, Category.assoc, hs]) (by rw [Category.comp_id, Category.id_comp]) ≫ evA =
      pullback.snd (𝟙 O) (nullSource r) ≫ nullTarget r ≫ A)
    (f : (Δ[1] : SSet.{u}) ⟶ O) (hf : IsInertEdge r f) :
    IsCocartesianEdge ((partialAlgebras r q πA evA).ι ≫ πA) (f ≫ s) := by
  let Q := partialAlgebras r q πA evA
  have hf' : (f ≫ s) ≫ Q.ι ≫ πA = f := by rw [Category.assoc, hs, Category.comp_id]
  suffices H : inertEdgePushforward r q (nullSource r) (nullTarget r) πA evA (f ≫ s) by
    exact ((partialAlgebras_cocartesian_inert_edges hr hq hl hA _).1 H).2
  refine ⟨hf'.symm ▸ hf, ?_⟩
  intro g hg hge
  have hgf : g ≫ nullSource r = f := hg.trans hf'
  let l : (Δ[1] : SSet.{u}) ⟶ pullback (𝟙 O) (nullSource r) :=
    pullback.lift f g (by rw [Category.comp_id, hgf])
  let m := pullback.map (𝟙 O) (nullSource r) πA (nullSource r) (s ≫ Q.ι)
    (𝟙 _) (𝟙 O) (by rw [Category.comp_id, Category.assoc, hs])
    (by rw [Category.comp_id, Category.id_comp])
  have h₁ : l ≫ m =
      pullback.lift ((f ≫ s) ≫ Q.ι) g ((Category.assoc _ _ _).trans hg.symm) := by
    apply pullback.hom_ext
    · simp only [m, Category.assoc, pullback.map, pullback.lift_fst]
      rw [← Category.assoc l, pullback.lift_fst]
    · simp only [m, Category.assoc, pullback.map, pullback.lift_snd, Category.comp_id]
      exact pullback.lift_snd _ _ _
  have hw : (l ≫ m) ≫ evA = (l ≫ pullback.snd (𝟙 O) (nullSource r)) ≫ nullTarget r ≫ A :=
    (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hsev).trans (Category.assoc _ _ _).symm)
  rw [h₁, pullback.lift_snd] at hw
  rw [hw, ← Category.assoc g]
  exact isInertEdge_of_isEquivalenceEdge ((equivalenceMarkingMap A).map_mem hge)

/-- HA 3.3.3.16, fixed-algebra case. The pullback of restriction to null arrows along the
section classified by an algebra has inert lifts. Its inert edges are exactly those seen by
the source-Cartesian test in the relative module category. -/
theorem fixedAlgebra_inert_edges
    {evA : pullback πA ((nullArrows r).ι ≫ e₀ r) ⟶ C}
    {hevA : evA ≫ q = pullback.snd πA ((nullArrows r).ι ≫ e₀ r) ≫ (nullArrows r).ι ≫ e₁ r}
    (hr : IsInfinityOperad r) (ha : categoricalFibrations (e₀ r)) (hflat : IsFlat (e₀ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hl : HasInertLifts (q ≫ r))
    (hM : IsPushforward (KO r : SSet.{u}) (e₀ r) (e₁ r) q MMod πM evM hevM)
    (hA : IsPushforward (nullArrows r : SSet.{u}) ((nullArrows r).ι ≫ e₀ r)
      ((nullArrows r).ι ≫ e₁ r) q AAlg πA evA hevA) :
    let D := ModTilde r q πM evM
    let a₀ := (nullArrows r).ι ≫ e₀ r
    let a₁ := (nullArrows r).ι ≫ e₁ r
    let Q : AAlg.Subcomplex := fullSubcategory AAlg fun v ↦
      FiberPreservesInert r q (nullArrows r : SSet.{u}) a₀ a₁ AAlg πA evA
        (HomotopyCategory.objEquiv v)
    let p := D.ι ≫ πM
    let t := Q.ι ≫ πA
    ∀ (θ : (D : SSet.{u}) ⟶ (Q : SSet.{u})) (hθ : θ ≫ t = p),
      (pullback.map p a₀ πA a₀ (θ ≫ Q.ι) (𝟙 _) (𝟙 O)
          (by rw [Category.comp_id, Category.assoc, hθ]) (by rw [Category.comp_id, Category.id_comp]) ≫ evA =
        pullback.map p a₀ πM (e₀ r) D.ι (nullArrows r).ι (𝟙 O)
          (Category.comp_id _) (Category.comp_id _) ≫ evM) →
    ∀ (A : O ⟶ C) (s : O ⟶ (Q : SSet.{u})) (hs : s ≫ t = 𝟙 O),
      (pullback.map (𝟙 O) a₀ πA a₀ (s ≫ Q.ι) (𝟙 _) (𝟙 O)
          (by rw [Category.comp_id, Category.assoc, hs]) (by rw [Category.comp_id, Category.id_comp]) ≫ evA =
        pullback.snd (𝟙 O) a₀ ≫ a₁ ≫ A) →
    ∀ {B : SSet.{u}} {i : B ⟶ (D : SSet.{u})} {b : B ⟶ O}, IsPullback i b θ s →
      HasInertLifts (b ≫ r) ∧ ∀ d : (Δ[1] : SSet.{u}) ⟶ B,
        IsInertEdge (b ≫ r) d ↔ InertEdgeModTilde r q πM evM (d ≫ i) := by
  intro D a₀ a₁ Q p t θ hθ hθev A s hs hsev B i b sq
  have hq' := (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2
  have hp : categoricalFibrations p := categoricalFibrations_fiberInert (r := r) ha hflat hq' hM
  have hN := isCartesianFibration_nullArrows_source hr
  have ht : categoricalFibrations t :=
    categoricalFibrations_fiberInert (r := r) hN.categoricalFibrations
      (isFlat_of_isCartesianFibration hN) hq' hA
  have hθ' : categoricalFibrations θ :=
    categoricalFibrations_nullArrowRestriction hr ha hflat hq' hM hA Q θ hθ hθev
  have hB : categoricalFibrations b := categoricalFibrations.of_isPullback sq hθ'
  have hD := modTilde_cocartesian_inert_edges ha hflat hq hl hM
  have hF := fixedFiber_cocartesian_inert_edges sq hp ht hθ' hθ hs hD.2
    (fun _ ↦ nullArrowRestriction_cocartesian hr ha hflat hq hl hM hA θ hθ hθev)
    (algebraSection_cocartesian hr hq hl hA A s hs hsev)
  have hB' := inert_edges_of_inert_cocartesian_lifts hB hr.1 (fun f hf x hx ↦ by
    obtain ⟨d, hd₀, hd₁, hd, _⟩ := hF.1 f hf x hx
    exact ⟨d, hd₀, hd₁, hd⟩)
  have hi : i ≫ p = b := by
    rw [← hθ, ← Category.assoc, sq.w, Category.assoc, hs, Category.comp_id]
  refine ⟨hB'.1, fun d ↦ (hB'.2 d).trans ?_⟩
  have hd : (d ≫ i) ≫ p = d ≫ b := (Category.assoc _ _ _).trans (congrArg (d ≫ ·) hi)
  rw [hD.1 (d ≫ i), hd]
  exact and_congr_right (hF.2 d)

end FixedAlgebra

end

end HigherAlgebra.Module
