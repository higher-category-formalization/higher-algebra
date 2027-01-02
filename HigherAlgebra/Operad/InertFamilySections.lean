module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Operad.RelativeDirectSums
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.NerveSectionRestriction
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

/-!
# Sections determined by inert families

Let `L` be a category over finite pointed sets, `q : X ⟶ nerve L` a coCartesian fibration such that
`X` is an ∞-operad, and `i : P ⥤ L` and `G : C ⥤ P` functors. Suppose that every object `x` of `P`
has a family of morphisms to objects `G (c x j)` that are inert in `L` and divide the elements of
`x`, such that every morphism from `x` to an object `G d` factors uniquely through exactly one
member of the family. Then a map from the nerve of `P` to `X` over `L` that sends these morphisms to
coCartesian edges is determined by its restriction along `G`, and every map on the nerve of `C` is
such a restriction (`categoricalEquivalences_restriction_of_inertFamily`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge nerveVertex
  overMappingSpace simplicialLeftConePoint)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert)

variable {C L P : Type u} [SmallCategory C] [SmallCategory L] [SmallCategory P]
  {r : L ⥤ FinitePointed.{u}} {i : P ⥤ L}

/-- Restriction along `G` is an equivalence from the maps `nerve P ⟶ X` over `L` that send the
morphisms `f x j` to coCartesian edges to all maps `nerve C ⟶ X` over `L`. -/
theorem categoricalEquivalences_restriction_of_inertFamily {X : SSet.{u}} [X.Quasicategory]
    {q : X ⟶ nerve L} (hq : IsCocartesianFibration q)
    (hr₁ : HasInertLifts (nerveMap.{u, u} r)) (hr₂ : HasSegalMappingSpaces (nerveMap.{u, u} r))
    (h : IsInfinityOperad (q ≫ nerveMap.{u, u} r)) (G : C ⥤ P)
    {J : P → Type u} [∀ x, Nonempty (J x)] {c : ∀ x, J x → C} (f : ∀ x j, x ⟶ G.obj (c x j))
    (hf : ∀ (x : P) (d : C) (g : x ⟶ G.obj d), ∃! y : Σ j, (c x j ⟶ d), f x y.1 ≫ G.map y.2 = g)
    (hG : ∀ d : C, ∃ (j : J (G.obj d)) (g : c _ j ⟶ d), IsIso g ∧ f _ j ≫ G.map g = 𝟙 _)
    (hfc : ∀ x j, IsCocartesianEdge (nerveMap.{u, u} r) (nerveEdge (i.map (f x j))))
    (hfi : ∀ x j, IsInert (r.map (i.map (f x j))))
    (α : ∀ x, (Σ j, ULift.{u} (Fin (r.obj (i.obj (G.obj (c x j)))).arity)) ≃
      ULift.{u} (Fin (r.obj (i.obj x)).arity))
    (hα : ∀ x s, (r.map (i.map (f x s.1))).toFun (some (α x s)) = some s.2)
    {Q : (nerve P ⟶ X) → Prop} (hQ : ∀ F, F ≫ q = nerveMap i →
      (Q F ↔ ∀ x j, IsCocartesianEdge q (nerveEdge (f x j) ≫ F)))
    {θ : (mapsOverSubcomplex (nerveMap i) q Q : SSet.{u}) ⟶
      overMappingSpace (Over.mk (nerveMap (G ⋙ i))) (Over.mk q)}
    (hθ : θ ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap (G ⋙ i))) =
      mapsOverInclusion (nerveMap i) q Q ≫ (pre (nerveMap G)).app X) :
    categoricalEquivalences θ := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  let p := pullback.snd q (nerveMap i)
  let k := pullback.fst q (nerveMap i)
  have sq : IsPullback k p q (nerveMap i) := .of_hasPullback _ _
  have hp : IsCocartesianFibration p := HigherToposTheory.isCocartesianFibration_of_isPullback sq hq
  have ip : InnerFibration p :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback sq (mem_innerFibrations q))
  have : (pullback q (nerveMap i)).Quasicategory := quasicategory_of_innerFibration p
  have hpk (e : (Δ[1] : SSet.{u}) ⟶ pullback q (nerveMap i)) :
      IsCocartesianEdge (p ≫ 𝟙 _) e ↔ IsCocartesianEdge q (e ≫ k) := by
    rw [Category.comp_id]
    refine ⟨fun he ↦ ?_, HigherToposTheory.isCocartesianEdge_of_isPullback sq e⟩
    obtain ⟨x, y, d, hd⟩ := Edge.exists_of_simplex (SSet.yonedaEquiv e)
    obtain rfl : e = SSet.yonedaEquiv.symm d.edge := (Equiv.eq_symm_apply _).2 hd.symm
    obtain ⟨z, l, hl, hl'⟩ := exists_cocartesian_edge hq ((d.map k).map q) rfl
    have := isCocartesianEdge_map_of_isPullback sq d he l hl'
      (hl.trans (ConcreteCategory.congr_hom (congr_app sq.w (op ⦋1⦌)) d.edge))
    rwa [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at this
  obtain ⟨e₁, he₁⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq (a := 𝟙 _) (a' := nerveMap i)
    (Category.id_comp _) (Q := fun F ↦ Q (F ≫ k)) (Q' := Q) fun F _ ↦ Iff.rfl
  obtain ⟨e₂, he₂⟩ := exists_overMappingSpace_iso_of_isPullback sq (a := nerveMap G)
    (a' := nerveMap (G ⋙ i)) rfl
  have hop := hr₁.isOperadFibration_of_isCocartesianFibration hq
  have key : categoricalEquivalences (e₁.hom ≫ θ ≫ e₂.inv) := by
    have : InnerFibration (p ≫ 𝟙 _) := by rwa [Category.comp_id]
    refine categoricalEquivalences_restriction_nerveMap (p := p) (v := 𝟙 _)
      hp.categoricalFibrations G f hf hG (fun x l hl hl' ↦ ?_) (fun x z hz ↦ ?_)
      (Q := fun F ↦ Q (F ≫ k)) (fun F hF ↦ ?_) ?_
    · have hg (j) : (discreteConeLeg j ≫ l ≫ k) ≫ q ≫ nerveMap.{u, u} r =
          nerveEdge (r.map (i.map (f x j))) := by
        have := congrArg (· ≫ nerveMap i ≫ nerveMap.{u, u} r) (hl j)
        simp only [Category.assoc] at this ⊢
        rw [reassoc_of% sq.w, this, ← Category.assoc, nerveEdge_comp_nerveMap,
          nerveEdge_comp_nerveMap]
      have hx : simplicialLeftConePoint.app (nerve (Discrete (J x))) ≫ l ≫ k =
          SSet.const (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ l ≫ k)) :=
        (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
      refine isRelativeLimitDiagram_of_isPullback sq (hop.isRelativeLimitDiagram_of_isInertEdge
        h.1 h.2.1 hr₁ hr₂ (α x) (g := fun j ↦ r.map (i.map (f x j))) (hα x) ?_ hx
        (fun j ↦ ?_) hg)
      · have j := Classical.arbitrary (J x)
        have h₁ := congrArg (stdSimplex.δ 1 ≫ ·) (hg j)
        rw [δ_one_nerveEdge, ← Category.assoc,
          ← Category.assoc (stdSimplex.δ 1) (discreteConeLeg j),
          δ_one_discreteConeLeg, hx, SSet.const_comp] at h₁
        exact const_vertex_injective h₁
      · refine ⟨⟨_, _, _, hg j, hfi x j⟩, ?_⟩
        refine Operads.isCocartesianEdge_comp q _ _ ?_ ?_
        · rw [← Category.assoc]
          exact (hpk _).1 (hl' j)
        · have : (discreteConeLeg j ≫ l ≫ k) ≫ q = nerveEdge (i.map (f x j)) := by
            have := congrArg (· ≫ nerveMap i) (hl j)
            simp only [Category.assoc] at this ⊢
            rw [sq.w, this, nerveEdge_comp_nerveMap]
          rw [this]
          exact hfc x j
    · obtain ⟨v, e, hv, he⟩ := exists_isCocartesianLift_family hr₁ hr₂ hq h (fun j ↦ i.map (f x j))
        (hfc x) (hfi x) (α x) (hα x) (fun j ↦ k.app (op ⦋0⦌) (z j)) fun j ↦ by
          exact (ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) (z j) :).trans
            ((congrArg ((nerveMap i).app (op ⦋0⦌)) (hz j)).trans (ComposableArrows.ext₀ rfl))
      replace hv : q.app (op ⦋0⦌) v = (nerveMap i).app (op ⦋0⦌) (nerveVertex x) :=
        hv.trans (ComposableArrows.ext₀ rfl)
      let v' : (Δ[0] : SSet.{u}) ⟶ pullback q (nerveMap i) :=
        sq.lift (SSet.const v) (SSet.const (nerveVertex x)) (by
          rw [SSet.const_comp, SSet.const_comp, hv])
      have hg (j) : SSet.yonedaEquiv.symm (e j).edge ≫ q = nerveEdge (f x j) ≫ nerveMap i := by
        rw [nerveEdge_comp_nerveMap]
        exact (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm (he j).1)
      have hv' : SSet.const (SSet.yonedaEquiv v') = v' :=
        (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv.symm_apply_apply _)
      refine ⟨SSet.yonedaEquiv v', fun j ↦ sq.lift _ _ (hg j), ?_, fun j ↦ ⟨?_, ?_, ?_, ?_⟩⟩
      · refine const_vertex_injective ?_
        rw [← SSet.const_comp, hv']
        exact sq.lift_snd _ _ _
      · rw [hv']
        refine sq.hom_ext ?_ ?_
        · simp only [Category.assoc, sq.lift_fst, v']
          exact (e j).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
        · simp only [Category.assoc, sq.lift_snd, v']
          exact δ_one_nerveEdge _
      · refine sq.hom_ext ?_ ?_
        · simp only [Category.assoc, sq.lift_fst]
          exact ((e j).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)).trans
            (SSet.const_comp _ _).symm
        · simp only [Category.assoc, sq.lift_snd]
          rw [δ_zero_nerveEdge, SSet.const_comp, hz]
      · exact sq.lift_snd _ _ _
      · rw [hpk, sq.lift_fst]
        exact (he j).2
    · rw [hQ _ (by rw [Category.assoc, sq.w, ← Category.assoc, hF, Category.id_comp])]
      exact forall_congr' fun x ↦ forall_congr' fun j ↦ by rw [hpk, Category.assoc]
    · refine (sq.map (ihom (nerve C))).hom_ext ?_ ?_
      · simp only [Category.assoc]
        rw [← he₂, e₂.inv_hom_id_assoc, hθ, ← Category.assoc, he₁]
        simp only [Category.assoc]
        exact congrArg (_ ≫ ·) ((pre (nerveMap G)).naturality k)
      · obtain ⟨d, hd, -⟩ := exists_overMappingSpace_precomp (p := p) (nerveMap G) (a := nerveMap G)
          (Category.comp_id _)
        have hd' : mapsOverInclusion (𝟙 _) p (fun F ↦ Q (F ≫ k)) ≫ (pre (nerveMap G)).app _ =
            ((mapsOverSubcomplex (𝟙 _) p fun F ↦ Q (F ≫ k)).ι ≫ d) ≫ pullback.fst _ _ :=
          (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hd.symm).trans (Category.assoc _ _ _).symm)
        rw [hd']
        have hc {K : SSet.{u}} (a : K ⟶ overMappingSpace (Over.mk (nerveMap G)) (Over.mk p)) :
            (a ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint (nerveMap G))) ≫
              (ihom _).map p =
                stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint (nerveMap G) := by
          rw [Category.assoc, pullback.condition, ← Category.assoc]
          exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        exact (hc _).trans (hc _).symm
  have h₁ : categoricalEquivalences e₁.inv := MorphismProperty.of_isIso _ _
  have h₂ : categoricalEquivalences e₂.hom := MorphismProperty.of_isIso _ _
  have h₃ : θ = e₁.inv ≫ (e₁.hom ≫ θ ≫ e₂.inv) ≫ e₂.hom := by simp
  rw [h₃]
  exact categoricalEquivalences.comp_mem _ _ h₁ (categoricalEquivalences.comp_mem _ _ key h₂)

end HigherAlgebra.Operad
