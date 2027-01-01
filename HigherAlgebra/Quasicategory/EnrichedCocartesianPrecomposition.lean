module

public import HigherAlgebra.Quasicategory.CocartesianPrecomposition
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Enriched precomposition with a coCartesian edge

The equivalence in `IsCocartesianLift.exists_hasSimplicialHomotopyInverse` does not
specify the image of the chosen map in geometric localization. We repeat the pullback
construction over the composable pair to retain both comparison equations and identify
that image with enriched precomposition after inclusion into the ambient mapping spaces.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_iso_square rightMappingSpace
  rightMappingSpaceMap)
open HigherToposTheory (rightMappingSpaceHomotopyIso homotopyHomPrecompose homotopyEnrichmentEdge
  toSimplicialGeometricHomotopyCategory surjective_map_into_kan_of_geometric_localization
  map_into_kan_eq_iff_homotopy_of_geometric_localization)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C]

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

local notation "Q" => toSimplicialGeometricHomotopyCategory

open HigherToposTheory (homotopyHomMap homotopyHomPostcompose geometricHomOppositeIso
  geometricHomOppositeIso_naturality geometricHomOppositeIso_postcompose
  geometricHomOppositeIso_edge opEdge rightMappingSpaceHomotopyIso_naturality
  rightMappingSpaceHomotopyIso_naturality_assoc rightMappingSpaceHomotopyIso_postcompose)
open LeanFormalizations.Quasicategories (rightMappingSpacePostcompose)

/-- Transport naturality of postcomposition from Kan mapping spaces to enriched Homs. -/
private theorem postcompose_map {Y : SSet.{u}} [Y.Quasicategory] (a : X ⟶ Y)
    (z : X _⦋0⦌) {x y : X _⦋0⦌} (e : Edge x y) :
    homotopyHomMap a (x := z) (y := x) rfl rfl ≫
        homotopyHomPostcompose (homotopyEnrichmentVertex Y (a.app _ z))
          (homotopyEnrichmentEdge (e.map a)) =
      homotopyHomPostcompose (homotopyEnrichmentVertex X z) (homotopyEnrichmentEdge e) ≫
        homotopyHomMap a (x := z) (y := y) rfl rfl := by
  have : (rightMappingSpace (a.app (op ⦋0⦌) z) (a.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have h : (Q).map (rightMappingSpaceMap a z x ≫
      rightMappingSpacePostcompose (a.app _ z) (e.map a)) =
      (Q).map (rightMappingSpacePostcompose z e ≫ rightMappingSpaceMap a z y) := by
    apply (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2
    apply (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
    rw [Functor.map_comp, Functor.map_comp]
    exact HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory a z e
  apply (cancel_epi (rightMappingSpaceHomotopyIso z x).hom).1
  rw [Functor.map_comp, Functor.map_comp] at h
  rw [← rightMappingSpaceHomotopyIso_naturality_assoc, ← rightMappingSpaceHomotopyIso_postcompose,
    ← Category.assoc, h, Category.assoc, rightMappingSpaceHomotopyIso_naturality,
    ← Category.assoc, rightMappingSpaceHomotopyIso_postcompose, Category.assoc]

/-- Precomposition is postcomposition in the opposite quasicategory. -/
private theorem precompose_map {Y : SSet.{u}} [Y.Quasicategory] (a : X ⟶ Y)
    {x y : X _⦋0⦌} (e : Edge x y) (z : X _⦋0⦌) :
    homotopyHomPrecompose (homotopyEnrichmentEdge e) (homotopyEnrichmentVertex X z) ≫
        homotopyHomMap a (x := x) (y := z) rfl rfl =
      homotopyHomMap a (x := y) (y := z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (e.map a))
          (homotopyEnrichmentVertex Y (a.app _ z)) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : Y.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h := geometricHomOppositeIso_postcompose (c := z) (homotopyEnrichmentEdge (opEdge e))
  have k := geometricHomOppositeIso_postcompose (c := a.app _ z)
    (homotopyEnrichmentEdge (opEdge (e.map a)))
  rw [geometricHomOppositeIso_edge] at h k
  apply (cancel_epi (geometricHomOppositeIso y z).hom).1
  rw [← Category.assoc, ← h, Category.assoc, ← geometricHomOppositeIso_naturality,
    ← Category.assoc]
  erw [← postcompose_map (X := X.op) (Y := Y.op) (opFunctor.map a) (opObjEquiv.symm z) (opEdge e),
    Category.assoc, ← Category.assoc (geometricHomOppositeIso y z).hom,
    ← geometricHomOppositeIso_naturality, Category.assoc]
  exact congrArg (_ ≫ ·) k

/-- Precomposition with a coCartesian edge induces an equivalence over each base
morphism. After inclusion into the ambient mapping spaces and geometric localization,
the chosen map is precomposition with the given edge in the homotopy enrichment. -/
theorem exists_cocartesianPrecomposition {x x' y : X _⦋0⦌} {d : Edge x x'}
    {g : L ⟶ M} (h : EdgeOver p d g) (f : M ⟶ N)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N)
    (hc : IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge)) :
    ∃ φ : (mappingSpaceOver p x' y f : SSet.{u}) ⟶ (mappingSpaceOver p x y (g ≫ f) : SSet.{u}),
      (Q).map φ ≫ (Q).map (mappingSpaceOver p x y (g ≫ f)).ι ≫
          (rightMappingSpaceHomotopyIso x y).hom =
        (Q).map (mappingSpaceOver p x' y f).ι ≫ (rightMappingSpaceHomotopyIso x' y).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge d) (homotopyEnrichmentVertex X y) ∧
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
      (h.trans (nerveMap_app_mk₁ G i₀₁).symm)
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
      exact (HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 hc
    · have := isStronglyCocartesian_collapse rfl i₀₁
      rw [SSet.yonedaEquiv_symm_comp, show b.app _ e.edge = _ from he']
      exact isCocartesianEdge_nerveMap collapse i₀₁
  have iq : InnerFibration q :=
    (HigherToposTheory.innerFibration_iff_quasicategory_of_iso_nerve i q).2 ‹_›
  have := HigherToposTheory.isIso_enrichedHomPrecompose_of_cocartesianEdge q e hq hqc hq₂
  have kan (z : P _⦋0⦌) : (rightMappingSpace z y₀).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y₀
  let Θ := (rightMappingSpaceHomotopyIso x₁ y₀).hom ≫ homotopyHomPrecompose
    (homotopyEnrichmentEdge e) (homotopyEnrichmentVertex P y₀) ≫
      (rightMappingSpaceHomotopyIso x₀ y₀).inv
  have : IsIso Θ := inferInstance
  obtain ⟨θ, hθ⟩ := surjective_map_into_kan_of_geometric_localization Q Θ
  have hi : HasSimplicialHomotopyInverse θ := by
    obtain ⟨θ', hθ'⟩ := surjective_map_into_kan_of_geometric_localization Q (inv Θ)
    refine ⟨θ', ?_, ?_⟩
    · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization Q, Functor.map_comp, hθ, hθ',
        IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization Q, Functor.map_comp, hθ, hθ',
        IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hx₀' : b.app _ x₀ = ComposableArrows.mk₀ ⟨0⟩ := he'.source
  have hx₁' : b.app _ x₁ = ComposableArrows.mk₀ ⟨1⟩ := he'.target
  have key {i j : I} (k : i ⟶ j) {z w : P _⦋0⦌} :=
    exists_isIso_mappingSpaceOver_of_isPullback_nerveMap sq (x := z) (y := w) k
      fun _ ↦ Subsingleton.elim _ _
  obtain ⟨l₁, w₁, hl₁⟩ := key i₁₂ hx₁' hy₀'
  obtain ⟨l₀, w₀, hl₀⟩ := key (i₀₁ ≫ i₁₂) hx₀' hy₀'
  refine ⟨inv l₁ ≫ θ ≫ l₀, ?_, hasSimplicialHomotopyInverse_of_iso_square
    _ _ l₁ l₀ (by rw [IsIso.hom_inv_id_assoc]) hi⟩
  change (Q).map (inv l₁ ≫ θ ≫ l₀) ≫
      (Q).map (mappingSpaceOver p _ _ (G.map (i₀₁ ≫ i₁₂))).ι ≫
        (rightMappingSpaceHomotopyIso (a.app _ x₀) (a.app _ y₀)).hom =
    (Q).map (mappingSpaceOver p _ _ (G.map i₁₂)).ι ≫
      (rightMappingSpaceHomotopyIso (a.app _ x₁) (a.app _ y₀)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (e.map a))
          (homotopyEnrichmentVertex X (a.app _ y₀))
  apply (cancel_epi ((Q).map l₁)).1
  rw [← Functor.map_comp_assoc, IsIso.hom_inv_id_assoc, (Q).map_comp θ l₀, Category.assoc,
    ← (Q).map_comp_assoc l₀, ← (Q).map_comp_assoc l₁]
  rw [w₀, w₁,
    rightMappingSpaceHomotopyIso_naturality, rightMappingSpaceHomotopyIso_naturality_assoc, hθ]
  simp only [Θ, Category.assoc, Iso.inv_hom_id_assoc, precompose_map]

end HigherAlgebra.Quasicategory
