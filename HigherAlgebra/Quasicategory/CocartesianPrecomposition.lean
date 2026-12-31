module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Precomposition with a coCartesian edge

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of a category, let `d` be a
`p`-coCartesian edge from `x` to `x'` over `g`, and let `f` be a morphism whose source is the target
of `g`. Then the mapping space from `x'` to `y` over `f` is equivalent to the mapping space from `x`
to `y` over `g ≫ f` (`IsCocartesianLift.exists_hasSimplicialHomotopyInverse`).

For the proof we pull `X` back along the functor from the ordered set `0 < 1 < 2` given by `g`
and `f`. Between two objects of this ordered set there is at most one morphism, so the mapping
spaces of the pullback are the parts of the mapping spaces of `X` over a given morphism
(`exists_isIso_mappingSpaceOver_of_isPullback_nerveMap`).
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_iso_square rightMappingSpace
  rightMappingSpaceMap rightMappingSpaceVertexEquiv)
open HigherToposTheory (rightMappingSpaceHomotopyIso homotopyHomPrecompose homotopyEnrichmentEdge
  toSimplicialGeometricHomotopyCategory surjective_map_into_kan_of_geometric_localization
  map_into_kan_eq_iff_homotopy_of_geometric_localization)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C]

/-- If there is exactly one morphism from `M` to `N`, then the mapping space from `M` to `N` in the
nerve is a point. -/
theorem nonempty_isTerminal_rightMappingSpace_nerve {M N : C} (f : M ⟶ N)
    (hf : ∀ g : M ⟶ N, g = f) {a b : (nerve C) _⦋0⦌} (ha : a = ComposableArrows.mk₀ M)
    (hb : b = ComposableArrows.mk₀ N) : Nonempty (IsTerminal (rightMappingSpace a b)) := by
  subst ha hb
  let A : SSet.{u} := rightMappingSpace (X := nerve C) (ComposableArrows.mk₀ M)
    (ComposableArrows.mk₀ N)
  let e : A _⦋0⦌ ≃ _ := rightMappingSpaceVertexEquiv (X := nerve C) (ComposableArrows.mk₀ M)
    (ComposableArrows.mk₀ N)
  let v : A _⦋0⦌ := e.symm (nerve.edgeMk f)
  have unique (s : A _⦋0⦌) : s = v := by
    obtain ⟨g, hg⟩ := nerve.edgeMk_surjective (e s)
    rw [hf g] at hg
    exact (e.symm_apply_eq.2 hg).symm
  have collapse {n : SimplexCategoryᵒᵖ} (s : A.obj n) :
      A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v = s := by
    rw [← unique (A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op s),
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact (rightMappingSpace_nerve_map_eq _ (𝟙 n) s).trans (by simp)
  have : IsIso (terminal.from A) :=
    ⟨⟨SSet.const v, by
      ext n s
      exact collapse s, terminal.hom_ext _ _⟩⟩
  exact ⟨terminalIsTerminal.ofIso (asIso (terminal.from A)).symm⟩

/-- Let `P` be the pullback of `p : X ⟶ N(C)` along the nerve of a functor `G : E ⥤ C`, and let `x`
and `y` be objects of `P` over objects `M` and `N` of `E`. If `f` is the only morphism from `M`
to `N`, then the mapping space of `P` from `x` to `y` is the part over `G.map f` of the mapping
space of `X`. -/
theorem exists_isIso_mappingSpaceOver_of_isPullback_nerveMap {E : Type u} [SmallCategory E]
    {G : E ⥤ C} {P X : SSet.{u}} {a : P ⟶ X} {b : P ⟶ nerve E} {p : X ⟶ nerve C}
    (sq : IsPullback a b p (nerveMap G)) {x y : P _⦋0⦌} {M N : E} (f : M ⟶ N)
    (hf : ∀ g : M ⟶ N, g = f) (hx : b.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : b.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    ∃ l : rightMappingSpace x y ⟶
        (mappingSpaceOver p (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y) (G.map f) : SSet.{u}),
      l ≫ (mappingSpaceOver p _ _ (G.map f)).ι = rightMappingSpaceMap a x y ∧ IsIso l :=
  exists_isIso_mappingSpaceOver_of_isPullback sq x y (G.map f)
    (nonempty_isTerminal_rightMappingSpace_nerve f hf hx hy).some fun s ↦ by
      obtain ⟨k, hk⟩ := exists_edgeOver (p := 𝟙 (nerve E)) s hx hy
      obtain rfl := hf k
      exact (congrArg _ hk).trans (nerveMap_app_mk₁ G k)

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ nerve C} {L M N : C}

/-- The map of ordered sets `0 < 1 < 2` to `0 < 1` that sends `0` to `0` and the other elements
to `1`. -/
private def collapse : ULift.{u} (Fin 3) ⥤ ULift.{u} (Fin 2) :=
  Monotone.functor (f := fun i ↦ ⟨if i.down = 0 then 0 else 1⟩) (by
    rintro ⟨i⟩ ⟨j⟩ h
    change i ≤ j at h
    change (if i = 0 then (0 : Fin 2) else 1) ≤ if j = 0 then 0 else 1
    revert i j
    decide)

private theorem isStronglyCocartesian_collapse {i j : ULift.{u} (Fin 3)} (hj : j = ⟨1⟩)
    (f : i ⟶ j) : collapse.IsStronglyCocartesian (collapse.map f) f where
  universal_property' {c} g φ' _ := by
    have hc : j ≤ c := by
      subst hj
      have key : ∀ c : Fin 3, ((1 : Fin 2) ≤ if c = 0 then 0 else 1) → 1 ≤ c := by decide
      exact key c.down g.le
    refine ⟨homOfLE hc, ⟨?_, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
    rw [Subsingleton.elim g (collapse.map (homOfLE hc))]
    infer_instance

/-- Let `d` be a coCartesian lift of `g` with source `x` and target `x'`. For every morphism `f`
from the target of `g`, the space of maps from `x'` to `y` over `f` is equivalent to the space of
maps from `x` to `y` over `g ≫ f`. -/
theorem IsCocartesianLift.exists_hasSimplicialHomotopyInverse {x x' y : X _⦋0⦌} {d : Edge x x'}
    {g : L ⟶ M} (hd : IsCocartesianLift p d g) (f : M ⟶ N)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    ∃ φ : (mappingSpaceOver p x' y f : SSet.{u}) ⟶ (mappingSpaceOver p x y (g ≫ f) : SSet.{u}),
      HasSimplicialHomotopyInverse φ := by
  let I := ULift.{u} (Fin 3)
  let G : I ⥤ C := Monotone.functor (f := fun i : I ↦ i.down) (fun _ _ h ↦ h) ⋙
    ComposableArrows.mk₂ g f
  let i₀₁ : (⟨0⟩ : I) ⟶ ⟨1⟩ := homOfLE (show (0 : Fin 3) ≤ 1 by decide)
  let i₁₂ : (⟨1⟩ : I) ⟶ ⟨2⟩ := homOfLE (show (1 : Fin 3) ≤ 2 by decide)
  have h₀₁ : G.map i₀₁ = g := rfl
  have h₁₂ : G.map i₁₂ = f := rfl
  let P := pullback p (nerveMap G)
  let a : P ⟶ X := pullback.fst _ _
  let b : P ⟶ nerve I := pullback.snd _ _
  have sq : IsPullback a b p (nerveMap G) := IsPullback.of_hasPullback _ _
  have ip : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have ib : InnerFibration b := inferInstance
  have qP : P.Quasicategory := (HigherToposTheory.innerFibration_nerve_iff_quasicategory b).1 ib
  -- the objects and the edge of the pullback
  obtain ⟨y₀, hy₀, hy₀'⟩ : ∃ y₀ : P _⦋0⦌, a.app _ y₀ = y ∧ b.app _ y₀ = ComposableArrows.mk₀ ⟨2⟩ :=
    Types.exists_of_isPullback (sq.app (op ⦋0⦌)) _ _ (hy.trans (ComposableArrows.ext₀ rfl))
  obtain ⟨x₀, x₁, e, hx₀, hx₁, he, he'⟩ : ∃ (x₀ x₁ : P _⦋0⦌) (e : Edge x₀ x₁),
      a.app _ x₀ = x ∧ a.app _ x₁ = x' ∧ (e.map a).edge = d.edge ∧ EdgeOver b e i₀₁ := by
    obtain ⟨l, hl, hl'⟩ := Types.exists_of_isPullback (sq.app (op ⦋1⦌)) _ _
      (hd.1.trans (nerveMap_app_mk₁ G i₀₁).symm)
    refine ⟨_, _, Edge.mk' l, ?_, ?_, hl, hl'⟩
    · exact (ConcreteCategory.congr_hom (a.naturality (SimplexCategory.δ 1).op) l).trans
        ((congrArg (X.δ 1) hl).trans d.src_eq)
    · exact (ConcreteCategory.congr_hom (a.naturality (SimplexCategory.δ 0).op) l).trans
        ((congrArg (X.δ 0) hl).trans d.tgt_eq)
  subst hx₀ hx₁ hy₀
  obtain rfl : e.map a = d := Edge.ext he
  let i := stdSimplex.isoNerve.{u} 1
  let q : P ⟶ Δ[1] := (b ≫ nerveMap collapse) ≫ i.inv
  have hq : SSet.yonedaEquiv.symm e.edge ≫ q = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change i.inv.app _ ((nerveMap collapse).app _ (b.app _ e.edge)) = _
    rw [he']
    ext k
    fin_cases k <;> rfl
  have hq₂ : q.app _ y₀ = stdSimplex.obj₀Equiv.symm 1 := by
    change i.inv.app _ ((nerveMap collapse).app _ (b.app _ y₀)) = _
    rw [hy₀']
    ext k
    rfl
  have hqc : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
    rw [HigherToposTheory.isCocartesianEdge_iff_shared]
    refine LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback (a := 𝟙 P)
      (p := b ≫ nerveMap collapse) (b := i.hom) (IsPullback.of_horiz_isIso ⟨by simp [q]⟩) _ ?_
    rw [Category.comp_id]
    refine LeanFormalizations.Quasicategories.isCocartesianEdge_comp _ _ _
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback sq _ ?_)
      ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 ?_)
    · rw [SSet.yonedaEquiv_symm_comp]
      exact (HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 hd.2
    · have := isStronglyCocartesian_collapse rfl i₀₁
      rw [SSet.yonedaEquiv_symm_comp, show b.app _ e.edge = _ from he']
      exact isCocartesianEdge_nerveMap collapse i₀₁
  have iq : InnerFibration q :=
    (HigherToposTheory.innerFibration_iff_quasicategory_of_iso_nerve i q).2 ‹_›
  have := HigherToposTheory.isIso_enrichedHomPrecompose_of_cocartesianEdge q e hq hqc hq₂
  have kan (z : P _⦋0⦌) : (rightMappingSpace z y₀).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y₀
  obtain ⟨θ, hθ⟩ : ∃ θ : rightMappingSpace x₁ y₀ ⟶ rightMappingSpace x₀ y₀,
      HasSimplicialHomotopyInverse θ := by
    let Q := toSimplicialGeometricHomotopyCategory.{u}
    let Θ := (rightMappingSpaceHomotopyIso x₁ y₀).hom ≫ homotopyHomPrecompose
      (homotopyEnrichmentEdge e) (homotopyEnrichmentVertex P y₀) ≫
        (rightMappingSpaceHomotopyIso x₀ y₀).inv
    have : IsIso Θ := inferInstance
    obtain ⟨θ, hθ⟩ := surjective_map_into_kan_of_geometric_localization Q Θ
    obtain ⟨θ', hθ'⟩ := surjective_map_into_kan_of_geometric_localization Q (inv Θ)
    refine ⟨θ, θ', ?_, ?_⟩
    · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization Q, Functor.map_comp, hθ, hθ',
        IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization Q, Functor.map_comp, hθ, hθ',
        IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hx₀' : b.app _ x₀ = ComposableArrows.mk₀ ⟨0⟩ := he'.source
  have hx₁' : b.app _ x₁ = ComposableArrows.mk₀ ⟨1⟩ := he'.target
  have key {i j : I} (k : i ⟶ j) {z w : P _⦋0⦌} :=
    exists_isIso_mappingSpaceOver_of_isPullback_nerveMap sq (x := z) (y := w) k
      fun _ ↦ Subsingleton.elim _ _
  obtain ⟨l₁, -, hl₁⟩ := key i₁₂ hx₁' hy₀'
  obtain ⟨l₀, -, hl₀⟩ := key (i₀₁ ≫ i₁₂) hx₀' hy₀'
  exact ⟨inv l₁ ≫ θ ≫ l₀, hasSimplicialHomotopyInverse_of_iso_square
    _ _ l₁ l₀ (by rw [IsIso.hom_inv_id_assoc]) hθ⟩

end HigherAlgebra.Quasicategory
