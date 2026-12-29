module

public import HigherAlgebra.Operad.Examples
public import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Operad.DirectSum
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.NerveSectionRestriction
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Algebras over the ∞-operad of pointed objects

The ∞-operad `𝔼₀` is the nerve of the category of finite pointed sets and morphisms with at most one
preimage for each ordinary element. It has exactly one morphism `⟨0⟩ ⟶ ⟨1⟩`. For a fibration of
∞-operads `p : X ⟶ 𝔼₀`, an algebra over `𝔼₀` with values in `X` is the same as an edge of `X` over
this morphism: restriction to the morphism is a trivial Kan fibration
(`exists_trivialKanFibrations_pointedAlgebras`). So such an algebra is an object `x` over `⟨1⟩` with
a morphism from the unit to `x`.

A morphism from `N` to `⟨0⟩` or `⟨1⟩` factors in exactly one way through one of the following
morphisms: the morphism `N ⟶ ⟨0⟩`, and the morphisms `ρ N i : N ⟶ ⟨1⟩`. These morphisms are inert.
So the value of an algebra at `N` is a limit relative to `p` of its values at `⟨0⟩` and `⟨1⟩`, and
the claim follows from the general statement on restriction of sections
(`Quasicategory.categoricalEquivalences_restriction_nerveMap`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalClosed Opposite
  SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge nerveVertex overMappingSpace
  overMappingSpaceVertexEquiv simplicialLeftCone simplicialLeftConePoint trivialKanFibrations)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert atMostOnePreimage comp_ρ_toFun_eq_some_iff ρ)

/-! ### Morphisms to `⟨0⟩` and `⟨1⟩` -/

/-- The category of finite pointed sets and morphisms with at most one preimage for each ordinary
element. -/
private abbrev PointedArity : Type u := WideSubcategory atMostOnePreimage.{u}

/-- The object `⟨n⟩`. -/
private abbrev arity (n : ℕ) : PointedArity.{u} := ⟨FinitePointed.obj n⟩

private theorem hom_ext_toFun {M N : PointedArity.{u}} {f g : M ⟶ N}
    (h : ∀ x, f.hom.toFun x = g.hom.toFun x) : f = g :=
  WideSubcategory.hom_ext _ (Pointed.Hom.ext (funext h))

private theorem eq_none_of_arity_zero
    (x : Option (ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity))) : x = none :=
  x.casesOn rfl fun i ↦ i.down.elim0

/-- The arrow `α`, as a functor from the category with two objects and one arrow between them. -/
private abbrev arrowFunctor (α : arity.{u} 0 ⟶ arity 1) : ULift.{u} (Fin 2) ⥤ PointedArity.{u} :=
  ULift.orderIso.monotone.functor ⋙ ComposableArrows.mk₁ α

/-- The target of the arrow with index `j`: the object `⟨0⟩` for `none` and `⟨1⟩` for `some i`. -/
private abbrev legTarget (N : PointedArity.{u}) (j : Option (ULift.{u} (Fin N.obj.arity))) :
    ULift.{u} (Fin 2) :=
  match j with
  | none => ⟨0⟩
  | some _ => ⟨1⟩

/-- The morphisms from `N` to `⟨0⟩`, for `none`, and `ρ N i` to `⟨1⟩`, for `some i`. -/
private def leg (α : arity.{u} 0 ⟶ arity 1) (N : PointedArity.{u})
    (j : Option (ULift.{u} (Fin N.obj.arity))) :
    N ⟶ (arrowFunctor α).obj (legTarget N j) :=
  match j with
  | none => ⟨⟨fun _ ↦ none, rfl⟩, fun _ _ _ h ↦ (Option.some_ne_none _ h.symm).elim⟩
  | some i => ⟨ρ N.obj i, fun k _ _ hx hy ↦ (FinitePointed.isInert_ρ N.obj i k).unique hx hy⟩

private theorem isInert_leg (α : arity.{u} 0 ⟶ arity 1) (N : PointedArity.{u}) (j) :
    IsInert (leg α N j).hom := by
  rcases j with _ | i
  · exact fun i ↦ i.down.elim0
  · exact FinitePointed.isInert_ρ N.obj i

/-- A morphism that factors through `⟨0⟩` sends every element to the basepoint. -/
private theorem leg_none_comp_toFun (α : arity.{u} 0 ⟶ arity 1) {N M : PointedArity.{u}}
    (k : (arrowFunctor α).obj (legTarget N none) ⟶ M) (x) :
    (leg α N none ≫ k).hom.toFun x = none :=
  k.hom.map_point

private theorem hom_ext_zero {N : PointedArity.{u}} (f g : N ⟶ arity 0) : f = g :=
  hom_ext_toFun fun _ ↦ (eq_none_of_arity_zero _).trans (eq_none_of_arity_zero _).symm

/-- A morphism to `⟨1⟩` is one of the morphisms `ρ N i`, or it factors through `⟨0⟩`. -/
private theorem existsUnique_leg_comp (α : arity.{u} 0 ⟶ arity 1) (N : PointedArity.{u})
    (d : ULift.{u} (Fin 2)) (g : N ⟶ (arrowFunctor α).obj d) :
    ∃! y : Σ j, (legTarget N j ⟶ d), leg α N y.1 ≫ (arrowFunctor α).map y.2 = g := by
  obtain ⟨d⟩ := d
  fin_cases d
  · refine ⟨⟨none, 𝟙 _⟩, hom_ext_zero _ _, ?_⟩
    rintro ⟨_ | i, h⟩ -
    · rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from h.down.down) (by decide)
  · have hsome (i) (h : legTarget N (some i) ⟶ ⟨1⟩) :
        leg α N (some i) ≫ (arrowFunctor α).map h = leg α N (some i) := by
      rw [Subsingleton.elim h (𝟙 _)]
      exact (congrArg (_ ≫ ·) ((arrowFunctor α).map_id _)).trans (Category.comp_id _)
    by_cases hg : ∃ i, g.hom.toFun (some i) = some ⟨(0 : Fin 1)⟩
    · obtain ⟨i, hi⟩ := hg
      have hg' : leg α N (some i) = g := hom_ext_toFun fun x ↦ Option.ext fun a ↦ by
        obtain rfl : a = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
        refine (comp_ρ_toFun_eq_some_iff (𝟙 N.obj) i _ x).trans ⟨?_, fun hx ↦ ?_⟩
        · rintro rfl
          exact hi
        · exact g.property _ _ _ hx hi
      refine ⟨⟨some i, 𝟙 _⟩, (hsome i _).trans hg', ?_⟩
      rintro ⟨_ | j, h⟩ hj
      · exact absurd ((leg_none_comp_toFun α _ (some i)).symm.trans
          ((congrArg (fun k ↦ k.hom.toFun (some i)) hj).trans hi)) (Option.some_ne_none _).symm
      · have h₁ : leg α N (some j) = leg α N (some i) := (hsome j h).symm.trans (hj.trans hg'.symm)
        have h₂ : (ρ N.obj i).toFun (some j) = some ⟨0⟩ :=
          (congrArg (fun k ↦ k.hom.toFun (some j)) h₁).symm.trans
            ((comp_ρ_toFun_eq_some_iff (𝟙 N.obj) j _ _).2 rfl)
        obtain rfl : j = i :=
          Option.some.inj ((comp_ρ_toFun_eq_some_iff (𝟙 N.obj) i _ _).1 h₂)
        exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)
    · refine ⟨⟨none, ⟨⟨show (0 : Fin 2) ≤ 1 by decide⟩⟩⟩, hom_ext_toFun fun x ↦ ?_, ?_⟩
      · refine (leg_none_comp_toFun α _ x).trans (Eq.symm ?_)
        rcases x with _ | i
        · exact g.hom.map_point
        · refine Option.eq_none_iff_forall_ne_some.2 fun a ha ↦ hg ⟨i, ha.trans ?_⟩
          exact congrArg some (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _))
      · rintro ⟨_ | j, h⟩ hj
        · exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)
        · exact absurd ⟨j, (congrArg (fun k ↦ k.hom.toFun (some j))
            ((hsome j h).symm.trans hj)).symm.trans
              ((comp_ρ_toFun_eq_some_iff (𝟙 N.obj) j _ _).2 rfl)⟩ hg

private theorem exists_leg_comp_eq_id (α : arity.{u} 0 ⟶ arity 1) (d : ULift.{u} (Fin 2)) :
    ∃ (j : _) (g : legTarget ((arrowFunctor α).obj d) j ⟶ d), IsIso g ∧
      leg α _ j ≫ (arrowFunctor α).map g = 𝟙 _ := by
  obtain ⟨d⟩ := d
  fin_cases d
  · exact ⟨none, 𝟙 _, inferInstance, hom_ext_zero _ _⟩
  · refine ⟨some ⟨(0 : Fin 1)⟩, 𝟙 _, inferInstance, ?_⟩
    refine (congrArg (_ ≫ ·) ((arrowFunctor α).map_id _)).trans ((Category.comp_id _).trans ?_)
    refine hom_ext_toFun fun x ↦ Option.ext fun a ↦ ?_
    obtain rfl : a = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
    exact comp_ρ_toFun_eq_some_iff (𝟙 (FinitePointed.obj 1)) ⟨0⟩ _ x

/-! ### Cones over the morphisms to `⟨0⟩` and `⟨1⟩` -/

section Cones

variable {X : SSet.{u}} [X.Quasicategory]

/-- The structure map of `𝔼₀`. -/
private abbrev pointedNerve : nerve PointedArity.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})

private instance : Mono pointedNerve.{u} :=
  HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ fun M N h ↦ by
    cases M; cases N; exact congrArg _ h

private theorem nerveEdge_leg_comp (α : arity.{u} 0 ⟶ arity 1) (N : PointedArity.{u}) (j) :
    nerveEdge (leg α N j) ≫ pointedNerve = nerveEdge (leg α N j).hom :=
  nerveEdge_comp_nerveMap _ _

/-- The ordinary elements of the targets of the morphisms with source `N` are the ordinary elements
of `N`. -/
private def legEquiv (α : arity.{u} 0 ⟶ arity 1) (N : PointedArity.{u}) :
    (Σ j, ULift.{u} (Fin ((arrowFunctor α).obj (legTarget N j)).obj.arity)) ≃
      ULift.{u} (Fin N.obj.arity) where
  toFun
    | ⟨none, i⟩ => (show Fin 0 from i.down).elim0
    | ⟨some i, _⟩ => i
  invFun i := ⟨some i, ⟨(0 : Fin 1)⟩⟩
  left_inv := by
    rintro ⟨_ | i, k⟩
    · exact (show Fin 0 from k.down).elim0
    · exact congrArg (Sigma.mk (some i)) (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _))
  right_inv _ := rfl

private theorem leg_legEquiv (α : arity.{u} 0 ⟶ arity 1) (N : PointedArity.{u}) (s) :
    (leg α N s.1).hom.toFun (some (legEquiv α N s)) = some s.2 := by
  obtain ⟨_ | i, k⟩ := s
  · exact (show Fin 0 from k.down).elim0
  · exact (comp_ρ_toFun_eq_some_iff (𝟙 N.obj) i k _).2 rfl

/-- A cone with cocartesian edges over the morphisms with source `N` is a limit relative to `p`. -/
private theorem isRelativeLimitDiagram_of_leg {p : X ⟶ nerve PointedArity.{u}}
    (α : arity.{u} 0 ⟶ arity 1)
    (h : IsInfinityOperad (p ≫ pointedNerve))
    (hp : IsOperadFibration (p ≫ pointedNerve) pointedNerve p) (N : PointedArity.{u})
    (k : simplicialLeftCone (nerve (Discrete (Option (ULift.{u} (Fin N.obj.arity))))) ⟶ X)
    (hk : ∀ j, (discreteConeLeg j ≫ k) ≫ p = nerveEdge (leg α N j))
    (hk' : ∀ j, IsCocartesianEdge (p ≫ pointedNerve) (discreteConeLeg j ≫ k)) :
    IsRelativeLimitDiagram p k := by
  have hE := isInfinityOperad_atMostOnePreimage.{u}
  let x := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ k)
  have hx : simplicialLeftConePoint.app _ ≫ k = SSet.const x :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hg (j) : (discreteConeLeg j ≫ k) ≫ p ≫ pointedNerve = nerveEdge (leg α N j).hom := by
    rw [← Category.assoc, hk, nerveEdge_leg_comp]
  refine hp.isRelativeLimitDiagram_of_isInertEdge h.1 h.2.1 hE.1 hE.2.1 (legEquiv α N)
    (g := fun j ↦ (leg α N j).hom) (leg_legEquiv α N) (N := N.obj) (x := x) ?_ hx
    (fun j ↦ ⟨⟨_, _, _, hg j, isInert_leg α N j⟩, hk' j⟩) hg
  have h₀ : stdSimplex.δ 1 ≫ discreteConeLeg none ≫ k = SSet.const x :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) (δ_one_discreteConeLeg _)).trans hx)
  have h₁ := congrArg (stdSimplex.δ 1 ≫ ·) (hg none)
  rw [δ_one_nerveEdge, ← Category.assoc, h₀, SSet.const_comp] at h₁
  exact const_vertex_injective h₁

/-- Every family of targets has a cone with cocartesian edges over the morphisms with source
`N`. -/
private theorem exists_edges_over_leg {p : X ⟶ nerve PointedArity.{u}}
    (α : arity.{u} 0 ⟶ arity 1)
    (h : IsInfinityOperad (p ≫ pointedNerve)) (N : PointedArity.{u})
    (z : Option (ULift.{u} (Fin N.obj.arity)) → X _⦋0⦌)
    (hz : ∀ j, p.app (op ⦋0⦌) (z j) = nerveVertex ((arrowFunctor α).obj (legTarget N j))) :
    ∃ (w : X _⦋0⦌) (g : ∀ _ : Option (ULift.{u} (Fin N.obj.arity)), (Δ[1] : SSet.{u}) ⟶ X),
      p.app (op ⦋0⦌) w = nerveVertex N ∧ ∀ j, stdSimplex.δ 1 ≫ g j = SSet.const w ∧
        stdSimplex.δ 0 ≫ g j = SSet.const (z j) ∧ g j ≫ p = nerveEdge (leg α N j) ∧
          IsCocartesianEdge (p ≫ pointedNerve) (g j) := by
  let q := p ≫ pointedNerve
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hz' (j) : q.app (op ⦋0⦌) (z j) =
      ComposableArrows.mk₀ ((arrowFunctor α).obj (legTarget N j)).obj :=
    (congrArg (pointedNerve.app (op ⦋0⦌)) (hz j)).trans (ComposableArrows.ext₀ rfl)
  obtain ⟨w, e, hw, he⟩ := h.2.2 N.obj (fun i ↦ z (some i)) fun i ↦ hz' (some i)
  -- a lift of the morphism to `⟨0⟩`, whose target is changed to `z none`
  obtain ⟨y, d, hd⟩ := h.1 _ _ (leg α N none).hom (isInert_leg α N none) w hw
  obtain ⟨k, hk, hk₁, -, -⟩ := IsDirectSum.exists_invStruct (p := q) h.2.1
    (N := FinitePointed.obj 0) (z := fun i ↦ (show Fin 0 from i.down).elim0) (s := y) (s' := z none)
    (e := fun i ↦ (show Fin 0 from i.down).elim0) (e' := fun i ↦ (show Fin 0 from i.down).elim0)
    ⟨hd.1.target, fun i ↦ (show Fin 0 from i.down).elim0⟩
    ⟨hz' none, fun i ↦ (show Fin 0 from i.down).elim0⟩
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 hk
  obtain ⟨d', ⟨τ⟩⟩ := exists_compStruct d k
  have hd' : IsCocartesianLift q d' (leg α N none).hom :=
    ⟨(Category.comp_id (leg α N none).hom) ▸ hd.1.comp τ hk₁,
      (isCocartesianEdge_iff_of_compStruct τ hd.2).1 (isCocartesianEdge_of_isIso_homMk q k)⟩
  have key (j) : ∃ e : Edge w (z j), IsCocartesianLift q e (leg α N j).hom := by
    rcases j with _ | i
    · exact ⟨d', hd'⟩
    · exact ⟨e i, he i⟩
  choose g hg using key
  refine ⟨w, fun j ↦ SSet.yonedaEquiv.symm (g j).edge, ?_, fun j ↦ ⟨?_, ?_, ?_, (hg j).2⟩⟩
  · refine const_vertex_injective ((cancel_mono pointedNerve).1 ?_)
    rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (hw.trans (ComposableArrows.ext₀ rfl))
  · exact (g j).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  · exact (g j).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  · rw [← cancel_mono pointedNerve, nerveEdge_leg_comp, Category.assoc]
    exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 (hg j).1

/-- A section of `p` is a map of ∞-operads if and only if it sends the morphisms to `⟨0⟩` and the
morphisms `ρ N i` to cocartesian edges. -/
private theorem isOperadMap_section_iff {p : X ⟶ nerve PointedArity.{u}}
    (α : arity.{u} 0 ⟶ arity 1) (h : IsInfinityOperad (p ≫ pointedNerve))
    {F : nerve PointedArity.{u} ⟶ X} (hF : F ≫ p = 𝟙 _) :
    IsOperadMap (𝟙 _ ≫ pointedNerve) (p ≫ pointedNerve) F ↔
      ∀ N j, IsCocartesianEdge (p ≫ pointedNerve) (nerveEdge (leg α N j) ≫ F) := by
  have hE := isInfinityOperad_atMostOnePreimage.{u}
  have hF' : F ≫ p ≫ pointedNerve = 𝟙 _ ≫ pointedNerve := by
    rw [← Category.assoc, hF]
  refine ⟨fun hF₁ N j ↦ (hF₁.2 _ ?_).2, fun hF₁ ↦ ⟨hF', ?_⟩⟩
  · rw [Category.id_comp]
    -- a cocartesian lift of an inert morphism is the edge of this morphism
    obtain ⟨M, e, he⟩ := hE.1 _ _ (leg α N j).hom (isInert_leg α N j) (nerveVertex N)
      (ComposableArrows.ext₀ rfl)
    have h₁ : SSet.yonedaEquiv.symm e.edge = nerveEdge (leg α N j) := by
      rw [← cancel_mono pointedNerve, nerveEdge_leg_comp]
      exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 he.1
    exact ⟨⟨_, _, _, nerveEdge_leg_comp α N j, isInert_leg α N j⟩, h₁ ▸ he.2⟩
  · rw [Category.id_comp] at hF' ⊢
    refine (forall_isInertEdge_iff_forall_ρ hE.1 h.1 h.2.1 hF').2 fun N i e he hi ↦ ?_
    obtain rfl : e = nerveEdge (leg α ⟨N⟩ (some i)) :=
      (cancel_mono pointedNerve).1 (he.trans (nerveEdge_leg_comp α ⟨N⟩ (some i)).symm)
    refine ⟨⟨_, _, _, ?_, FinitePointed.isInert_ρ N i⟩, hF₁ _ _⟩
    rw [Category.assoc, hF']
    exact he

end Cones

/-! ### The restriction to the morphism from `⟨0⟩` to `⟨1⟩` -/

section Algebras

variable {O P X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {α : P ⟶ O} {p : X ⟶ O}

/-- Let `p : X ⟶ O` be a fibration of ∞-operads. The algebras in `X` over `P` form a full simplicial
subset of the maps from `P` to `X` over `O` that is closed under equivalence. So its inclusion is a
categorical fibration. -/
theorem IsOperadFibration.categoricalFibrations_relativeAlgebraSubcomplex_ι [O.Quasicategory]
    [X.Quasicategory] (hp : IsOperadFibration (p ≫ r) r p) :
    categoricalFibrations (relativeAlgebraSubcomplex r α p).ι := by
  have ip : InnerFibration (Over.mk p).hom :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  have iq : InnerFibration (p ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have : (Over.mk p).left.Quasicategory := ‹X.Quasicategory›
  have : (overMappingSpace (Over.mk α) (Over.mk p)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let Q : ObjectProperty (overMappingSpace (Over.mk α) (Over.mk p)).HomotopyCategory := fun F ↦
    IsOperadMap (α ≫ r) (p ≫ r)
      (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left
  have : Q.IsClosedUnderIsomorphisms := by
    refine ⟨fun {A B} i hA ↦ ?_⟩
    obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv A)
      (G := HomotopyCategory.objEquiv B) i
    have w (C) : (overMappingSpaceVertexEquiv (Over.mk α) (Over.mk p) C).left ≫ p = α :=
      Over.w (overMappingSpaceVertexEquiv (Over.mk α) (Over.mk p) C)
    refine ⟨by rw [← Category.assoc, w], fun e he ↦ ⟨?_, ?_⟩⟩
    · rw [Category.assoc, ← Category.assoc _ p, w]
      exact he.1
    · exact (isCocartesianEdge_comp_iff_of_homotopy (q := p ≫ r) H hH e).1 (hA.2 e he).2
  exact HigherToposTheory.categoricalFibrations_fullSubcategory_ι Q

end Algebras

/-- There is exactly one morphism `⟨0⟩ ⟶ ⟨1⟩` in the category of finite pointed sets and morphisms
with at most one preimage for each ordinary element. -/
theorem nonempty_unique_pointedArrow :
    Nonempty (Unique ((⟨FinitePointed.obj 0⟩ : WideSubcategory atMostOnePreimage.{u}) ⟶
      ⟨FinitePointed.obj 1⟩)) :=
  ⟨⟨⟨⟨⟨fun _ ↦ none, rfl⟩, fun _ _ _ h ↦ (Option.some_ne_none _ h.symm).elim⟩⟩,
    fun f ↦ hom_ext_toFun fun x ↦ by
      rw [eq_none_of_arity_zero x]
      exact f.hom.map_point⟩⟩

/-- Let `p : X ⟶ 𝔼₀` be a fibration of ∞-operads. Restriction to the edge of the morphism
`α : ⟨0⟩ ⟶ ⟨1⟩` is a trivial Kan fibration from the algebras over `𝔼₀` with values in `X` to the
edges of `X` over `α`. -/
theorem exists_trivialKanFibrations_pointedAlgebras {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ nerve (WideSubcategory atMostOnePreimage.{u})}
    (h : IsInfinityOperad
      (p ≫ nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})))
    (hp : IsOperadFibration (p ≫ nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u}))
      (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})) p)
    (α : (⟨FinitePointed.obj 0⟩ : WideSubcategory atMostOnePreimage.{u}) ⟶
      ⟨FinitePointed.obj 1⟩) :
    ∃ θ : (relativeAlgebraSubcomplex
        (nerveMap.{u, u} (wideSubcategoryInclusion atMostOnePreimage.{u})) (𝟙 _) p : SSet.{u}) ⟶
          overMappingSpace (Over.mk (nerveEdge α)) (Over.mk p),
      θ ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint (nerveEdge α)) =
          mapsOverInclusion (𝟙 _) p _ ≫ (pre (nerveEdge α)).app X ∧
        trivialKanFibrations θ := by
  have hp₁ : categoricalFibrations p :=
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).1 hp.2
  have iq : InnerFibration (p ≫ pointedNerve) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  -- the edge of `α` is the nerve of the functor `arrowFunctor α`
  let k : (Δ[1] : SSet.{u}) ≅ nerve (ULift.{u} (Fin 2)) := stdSimplex.isoNerve 1
  have hk : k.hom ≫ nerveMap (arrowFunctor α) = nerveEdge α := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hmono : Mono (nerveMap (arrowFunctor α)) := by
    have : (arrowFunctor α).Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
    refine HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ ?_
    rintro ⟨i⟩ ⟨j⟩ hij
    have hn : arity.{u} 0 ≠ arity 1 := fun h ↦
      absurd (congrArg (fun N : PointedArity.{u} ↦ N.obj.arity) h) (by decide)
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hn
    · exact absurd hij.symm hn
    · rfl
  obtain ⟨c, hc⟩ := exists_overMappingSpace_iso (p := p) k hk
  obtain ⟨d, hd, hd'⟩ := exists_overMappingSpace_precomp (p := p) (nerveMap (arrowFunctor α))
    (Category.comp_id _)
  let θ := (relativeAlgebraSubcomplex pointedNerve (𝟙 _) p).ι ≫ d
  have hθ : θ ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint _) =
      mapsOverInclusion (𝟙 _) p _ ≫ (pre (nerveMap (arrowFunctor α))).app X :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hd).trans (Category.assoc _ _ _).symm)
  have hθ₁ : categoricalEquivalences θ :=
    categoricalEquivalences_restriction_nerveMap hp₁ (v := pointedNerve) (arrowFunctor α)
      (leg α) (existsUnique_leg_comp α) (exists_leg_comp_eq_id α)
      (isRelativeLimitDiagram_of_leg α h hp) (exists_edges_over_leg α h)
      (fun F hF ↦ isOperadMap_section_iff α h hF) hθ
  have hθ₂ : categoricalFibrations θ :=
    categoricalFibrations.comp_mem _ _
      hp.categoricalFibrations_relativeAlgebraSubcomplex_ι (hd' hmono hp₁)
  have hθ₃ : trivialKanFibrations θ := by
    rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms,
      ← SSet.categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨hθ₂, hθ₁⟩
  refine ⟨θ ≫ c.hom, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) hc).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hθ).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    exact (NatTrans.congr_app (pre_map k.hom _) X).symm.trans
      (congrArg (fun l ↦ (pre l).app X) hk)
  · rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hθ₃ ⊢
    exact MorphismProperty.comp_mem _ _ _ hθ₃ (MorphismProperty.rlp_of_isIso _ _)

end HigherAlgebra.Operad
