module

public import HigherAlgebra.Operad.Corolla.Basic
public import HigherAlgebra.Operad.RelativeAlgebras
public import HigherToposTheory.Chapter5.SectionsOverFinitePosets
-- The private lemmas on inert edges in a fibration of ∞-operads are used for the value at the
-- source, and the private description of the unary inputs is used for the restriction to them.
import all HigherAlgebra.Operad.InertTransport
import all HigherAlgebra.Operad.Corolla.MapExtensions
import HigherAlgebra.Operad.RelativeAlgebraRestriction
import HigherAlgebra.Quasicategory.CocartesianTransport
import HigherAlgebra.Quasicategory.DiscreteSections

/-!
# Algebras over the input colors of a corolla

Let `q : Z ⟶ S` be a fibration of ∞-operads, and let `F` be a map of ∞-operads from the input
colors of a corolla to `S`. An algebra in `Z` over `F` is determined by its value at the source of
the corolla: this value is an object of the fiber of `q`, and it gives an equivalence from the
simplicial set of algebras to this fiber
(`categoricalEquivalences_sectionSpaceEval_allInputsObj`).

For the proof, the source is the direct sum of the unary inputs. An algebra is determined by its
values at the unary inputs, and these are the transports of the value at the source along inert
edges.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits
  MonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.Corolla

variable {Z S P : SSet.{u}} [Z.Quasicategory] [S.Quasicategory] {s : S ⟶ FinitePointed.nerve.{u}}
  {q : Z ⟶ S}

/-- A fibration of ∞-operads has transports along inert edges. -/
private theorem exists_isEdgeTransport_of_isInertEdge (hZ : HasInertLifts (q ≫ s))
    (hq : IsOperadFibration (q ≫ s) s q) {X Y : S _⦋0⦌} {g : Edge X Y}
    (hg : IsInertEdge s (SSet.yonedaEquiv.symm g.edge)) : ∃ F H, IsEdgeTransport q g F H := by
  have := innerFibration_of_isOperadFibration hq
  obtain ⟨F, H, h₀, h₁, hH, hc⟩ := exists_fiber_transport (p := q) g fun x hx ↦ by
    have hx' : q.app (op ⦋0⦌) (SSet.yonedaEquiv x) = X := by
      rw [← SSet.yonedaEquiv_comp, hx, g.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
    subst hx'
    obtain ⟨y, l, hl, hl'⟩ := hq.exists_inertLift hZ _ g hg
    refine ⟨SSet.yonedaEquiv.symm l.edge, ?_, ?_, ((hq.isInertEdge_iff _).1 hl).1⟩
    · rw [l.δ_one_yonedaEquiv_symm, Equiv.symm_apply_apply]
    · rw [SSet.yonedaEquiv_symm_comp, hl']
  exact ⟨F, H, h₀, h₁, hH, hc⟩

/-- Let `i` be a family of maps of ∞-operads over `S`. Its values at the ends of an inert edge
correspond to each other under transport. -/
private theorem areHomotopic_sectionSpaceEval (hZ : HasInertLifts (q ≫ s))
    (hq : IsOperadFibration (q ≫ s) s q) {K : SSet.{u}} {F : P ⟶ S} {i : K ⟶ sectionSpace q F}
    (hi : ∀ c, IsOperadMap (F ≫ s) (q ≫ s) (sectionAt i c)) {v w : P _⦋0⦌} (e : Edge v w)
    (he : IsInertEdge (F ≫ s) (SSet.yonedaEquiv.symm e.edge))
    (he' : IsInertEdge s (SSet.yonedaEquiv.symm (e.map F).edge))
    {T H} (hT : IsEdgeTransport q (e.map F) T H) :
    AreHomotopic ((i ≫ sectionSpaceEval q F v (SSet.const_comp _ _)) ≫ T)
      (i ≫ sectionSpaceEval q F w (SSet.const_comp _ _)) := by
  let E := SSet.yonedaEquiv.symm e.edge
  have hc {j : Fin 2} {x : P _⦋0⦌}
      (h : (SSet.const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ _) ≫ E = SSet.const x) :
      (SSet.const (stdSimplex.obj₀Equiv.symm j) : K ⟶ _) ≫ E = SSet.const x := by
    have h := congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) h
    rwa [SSet.comp_const, ← Category.assoc, SSet.comp_const] at h
  have hv₀ : ι₀ ≫ lift (snd K Δ[1] ≫ E) (fst _ _) = lift (SSet.const v) (𝟙 _) := by
    rw [comp_lift, ι₀_snd_assoc, ι₀_fst, hc]
    rw [← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hv₁ : ι₁ ≫ lift (snd K Δ[1] ≫ E) (fst _ _) = lift (SSet.const w) (𝟙 _) := by
    rw [comp_lift, ι₁_snd_assoc, ι₁_fst, hc]
    rw [← stdSimplex.δ_zero_eq_const, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  refine areHomotopic_of_isInertEdge hZ hq he'
    (H := (i ≫ sectionSpaceEval q F v (SSet.const_comp _ _)) ▷ _ ≫ H)
    (H' := lift (snd _ _ ≫ E) (fst _ _) ≫
      (sectionSpaceHomEquiv q F _ i).val) ?_ ?_ ?_ ?_ ?_ (fun c ↦ ?_) fun c ↦ ?_
  · rw [ι₀_comp_assoc, hT.ι₀_comp, Category.assoc, comp_sectionSpaceEval_fst,
      ← Category.assoc ι₀, hv₀]
  · rw [ι₁_comp_assoc, hT.ι₁_comp, ← Category.assoc]
  · rw [Category.assoc, comp_sectionSpaceEval_fst, ← Category.assoc, hv₁]
  · rw [Category.assoc, hT.comp_eq, whiskerRight_snd_assoc]
  · rw [Category.assoc, (sectionSpaceHomEquiv q F _ i).2, lift_fst_assoc, Category.assoc,
      SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    exact hT.isCocartesianEdge _
  · have h := (hi c).2 _ he
    rw [sectionAt, comp_lift_assoc, Category.comp_id, SSet.comp_const] at h
    rw [comp_lift_assoc, lift_snd_assoc, Category.id_comp, lift_fst]
    exact ((hq.isInertEdge_iff _).1 h).1

/-- Let `i` be a family of maps of ∞-operads over `S`, and let `v` be the direct sum of the objects
`w c`. The values at `v` give an equivalence if the values at all `w c` together do. -/
private theorem categoricalEquivalences_sectionSpaceEval_of_isDirectSum (hS : IsInfinityOperad s)
    (hZ : IsInfinityOperad (q ≫ s)) (hq : IsOperadFibration (q ≫ s) s q) {K : SSet.{u}}
    {F : P ⟶ S} {i : K ⟶ sectionSpace q F}
    (hi : ∀ c, IsOperadMap (F ≫ s) (q ≫ s) (sectionAt i c)) {N : FinitePointed.{u}} {v : P _⦋0⦌}
    {w : ULift.{u} (Fin N.arity) → P _⦋0⦌} {e : ∀ c, Edge v (w c)}
    (he : ∀ c, IsInertEdge (F ≫ s) (SSet.yonedaEquiv.symm (e c).edge))
    (he' : ∀ c, IsInertEdge s (SSet.yonedaEquiv.symm ((e c).map F).edge))
    (hv : IsDirectSum s _ _ fun c ↦ (e c).map F)
    (h : categoricalEquivalences (i ≫ Pi.lift fun c ↦
      sectionSpaceEval q F (w c) (SSet.const_comp _ _))) :
    categoricalEquivalences (i ≫ sectionSpaceEval q F v (SSet.const_comp _ _)) := by
  choose T H hT using fun c ↦ exists_isEdgeTransport_of_isInertEdge hZ.1 hq (he' c)
  have := innerFibration_of_isOperadFibration hq
  have hY := quasicategory_strictFiber (p := q)
  have := quasicategory_pi_of_factors fun c ↦ hY (F.app (op ⦋0⦌) (w c))
  refine categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalences_lift_of_isOperadFibration hS hZ hq hv fun c ↦ ⟨_, hT c⟩)
    ((HigherToposTheory.categoricalEquivalences_iff_of_areHomotopic
      ((areHomotopic_pi_iff fun c ↦ hY _).2 fun c ↦ ?_)).2 h)
  rw [Category.assoc, Limits.Pi.lift_comp_π, Category.assoc i (Pi.lift _), Limits.Pi.lift_comp_π]
  exact areHomotopic_sectionSpaceEval hZ.1 hq hi _ (he c) (he' c) (hT c)

/-- An algebra over the input colors of a corolla is determined by its value at the source. -/
theorem categoricalEquivalences_sectionSpaceEval_allInputsObj (hS : IsInfinityOperad s)
    (hZ : IsInfinityOperad (q ≫ s)) (hq : IsOperadFibration (q ≫ s) s q) {N : FinitePointed.{u}}
    {F : inputNerve N ⟶ S} (hF : IsOperadMap (inputProj N) s F)
    {x : (Δ[0] : SSet.{u}) ⟶ S} (hx : SSet.const (nerveVertex (allInputsObj N)) ≫ F = x) :
    categoricalEquivalences ((relativeAlgebraSubcomplex s F q).ι ≫
      sectionSpaceEval q F (nerveVertex (allInputsObj N)) hx) := by
  obtain rfl := hx.symm.trans (SSet.const_comp _ _)
  obtain ⟨i, sq, hi⟩ := exists_isPullback_unaryInputObj N
  have hr := categoricalEquivalences_restrictTo_unary hS (isInfinityOperad_inputProj N) hF hZ hq sq
    (rfl : i ≫ F = _)
  have hi' (c) : SSet.const (nerveVertex ⟨c⟩) ≫ i ≫ F =
      (SSet.const (F.app (op ⦋0⦌) (nerveVertex (unaryInputObj N c))) : Δ[0] ⟶ S) := by
    rw [← Category.assoc, SSet.const_comp, hi, SSet.const_comp]
  have := isIso_piLift_sectionSpaceEval (q := q) hi'
  let e (c) := nerve.edgeMk (inputLegHom N c)
  have he (c) : IsInertEdge (inputProj N) (SSet.yonedaEquiv.symm (e c).edge) :=
    isInertEdge_inputLegHom N c
  have he' (c) : IsInertEdge s (SSet.yonedaEquiv.symm ((e c).map F).edge) :=
    SSet.yonedaEquiv_symm_comp _ _ ▸ hF.2 _ (he c)
  refine categoricalEquivalences_sectionSpaceEval_of_isDirectSum hS hZ hq
    (isOperadMap_sectionAt (𝟙 (relativeAlgebraSubcomplex s F q : SSet.{u})))
    (fun c ↦ hF.1.symm ▸ he c) he'
    ⟨(ConcreteCategory.congr_hom (congr_app hF.1 _) _).trans (ComposableArrows.ext₀ rfl),
      fun c ↦ ⟨(ConcreteCategory.congr_hom (congr_app hF.1 _) _).trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm),
        (he' c).2⟩⟩ ?_
  have h : sectionSpaceRestrictTo q i rfl ≫ Pi.lift (fun c ↦ sectionSpaceEval q _ _ (hi' c)) =
      Pi.lift fun c ↦ sectionSpaceEval q F (nerveVertex (unaryInputObj N c))
        (SSet.const_comp _ _) := by
    refine Pi.hom_ext _ _ fun c ↦ ?_
    rw [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π]
    refine (sectionSpaceRestrictTo_eval q i rfl _ _ (by rw [hi, SSet.const_comp])).trans ?_
    congr 1
    exact hi c
  have h' := categoricalEquivalences.comp_mem _ _ hr (MorphismProperty.of_isIso _
    (Pi.lift fun c ↦ sectionSpaceEval q _ _ (hi' c)))
  rw [Category.assoc, h] at h'
  exact h'

end HigherAlgebra.Operad.Corolla
