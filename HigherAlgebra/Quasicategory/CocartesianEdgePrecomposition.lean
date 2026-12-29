module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
-- `import all` unfolds `homotopyHomPrecompose` and `homotopyHomPostcompose`, which are not exposed,
-- to see that they commute.
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition

/-!
# Decomposing mapping spaces after a change of the source

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of a partially ordered set, given as a
category with at most one morphism between two objects in which isomorphic objects are equal. Let
`y` be an object over `N` and let `e j` be edges with source `y`. Let `x` be an object with a
coCartesian lift of a morphism `f : M ⟶ N`. The mapping spaces from `x` to `y` over `f` decompose
along the edges `e j` if the mapping spaces from the objects over `N` do
(`IsMappingSpaceProduct.of_isCocartesianLift_source`).

For the proof we map `N(C)` to `Δ[1]`. An object `c` goes to `1` if there is a morphism `N ⟶ c` and
to `0` otherwise. We may assume that `M` goes to `0`. The lift of `f` is also coCartesian over
`Δ[1]`, and precomposition with it is an equivalence on mapping spaces with target over `1`.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

section Interval

open HigherToposTheory (rightMappingSpaceHomotopyIso homotopyHomPrecompose homotopyHomPostcompose
  homotopyEnrichmentEdge toSimplicialGeometricHomotopyCategory
  surjective_map_into_kan_of_geometric_localization
  map_into_kan_eq_iff_homotopy_of_geometric_localization)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)

variable {X : SSet.{u}} [X.Quasicategory]

/-- A coCartesian edge `d : x ⟶ x'` over the nondegenerate edge of `Δ[1]` induces a homotopy
equivalence on mapping spaces with a target `y` over `1`. In the homotopy category of spaces it is
precomposition with `d`. -/
private theorem exists_precomposition {q : X ⟶ Δ[1]} [InnerFibration q] {x x' : X _⦋0⦌}
    {d : Edge x x'} (hd : SSet.yonedaEquiv.symm d.edge ≫ q = 𝟙 _)
    (hdc : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)) {y : X _⦋0⦌}
    (hy : q.app (op ⦋0⦌) y = stdSimplex.obj₀Equiv.symm 1) :
    ∃ θ : rightMappingSpace x' y ⟶ rightMappingSpace x y, HasSimplicialHomotopyInverse θ ∧
      toSimplicialGeometricHomotopyCategory.map θ ≫ (rightMappingSpaceHomotopyIso x y).hom =
        (rightMappingSpaceHomotopyIso x' y).hom ≫ homotopyHomPrecompose (homotopyEnrichmentEdge d)
          (homotopyEnrichmentVertex X y) := by
  let Q := toSimplicialGeometricHomotopyCategory.{u}
  have kan (a : X _⦋0⦌) : (rightMappingSpace a y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a y
  have := HigherToposTheory.isIso_enrichedHomPrecompose_of_cocartesianEdge q d hd hdc hy
  let Θ := (rightMappingSpaceHomotopyIso x' y).hom ≫ homotopyHomPrecompose
    (homotopyEnrichmentEdge d) (homotopyEnrichmentVertex X y) ≫
      (rightMappingSpaceHomotopyIso x y).inv
  have : IsIso Θ := inferInstance
  obtain ⟨θ, hθ⟩ := surjective_map_into_kan_of_geometric_localization Q Θ
  obtain ⟨θ', hθ'⟩ := surjective_map_into_kan_of_geometric_localization Q (inv Θ)
  refine ⟨θ, ⟨θ', ?_, ?_⟩, ?_⟩
  · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization Q, Functor.map_comp, hθ, hθ',
      IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization Q, Functor.map_comp, hθ, hθ',
      IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  · refine (congrArg (· ≫ _) hθ).trans ?_
    simp only [Θ, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Let `d : x ⟶ x'` be a coCartesian edge over the nondegenerate edge of `Δ[1]`, and let `e j` be
edges with source `y` between objects over `1`. If postcomposition with the edges `e j` identifies
the mapping space from `x'` to `y` with a product, then the same holds for the mapping space from
`x` to `y`. -/
private theorem hasSimplicialHomotopyInverse_pi_postcompose {q : X ⟶ Δ[1]} [InnerFibration q]
    {x x' : X _⦋0⦌} {d : Edge x x'} (hd : SSet.yonedaEquiv.symm d.edge ≫ q = 𝟙 _)
    (hdc : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)) {J : Type u} {y : X _⦋0⦌}
    {z : J → X _⦋0⦌} (e : ∀ j, Edge y (z j))
    (hy : q.app (op ⦋0⦌) y = stdSimplex.obj₀Equiv.symm 1)
    (hz : ∀ j, q.app (op ⦋0⦌) (z j) = stdSimplex.obj₀Equiv.symm 1)
    (h : HasSimplicialHomotopyInverse (Pi.lift fun j ↦ rightMappingSpacePostcompose x' (e j))) :
    HasSimplicialHomotopyInverse (Pi.lift fun j ↦ rightMappingSpacePostcompose x (e j)) := by
  let Q := toSimplicialGeometricHomotopyCategory.{u}
  have kan (a b : X _⦋0⦌) : (rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  have kan' (a : X _⦋0⦌) : (∏ᶜ fun j ↦ rightMappingSpace a (z j)).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  obtain ⟨θ, hθ, hθ'⟩ := exists_precomposition hd hdc hy
  choose φ hφ hφ' using fun j ↦ exists_precomposition hd hdc (hz j)
  obtain ⟨ψ, hψ, hψ'⟩ := hθ
  refine hasSimplicialHomotopyInverse_of_homotopy_comp ⟨θ, hψ', hψ⟩
    (hasSimplicialHomotopyInverse_of_homotopy_comp h
      (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_piMap _ hφ)
      (h := θ ≫ Pi.lift fun j ↦ rightMappingSpacePostcompose x (e j)) ?_) ?_
  · refine nonempty_homotopy_pi fun j ↦ ?_
    rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc, Category.assoc,
      Limits.Pi.lift_comp_π, ← map_into_kan_eq_iff_homotopy_of_geometric_localization Q,
      Functor.map_comp, Functor.map_comp,
      ← cancel_mono (rightMappingSpaceHomotopyIso x (z j)).hom, Category.assoc, Category.assoc]
    refine (congrArg (_ ≫ ·) (hφ' j)).trans ?_
    rw [HigherToposTheory.rightMappingSpaceHomotopyIso_postcompose]
    rw [reassoc_of% hθ', ← Category.assoc,
      HigherToposTheory.rightMappingSpaceHomotopyIso_postcompose, Category.assoc]
    exact congrArg (_ ≫ ·) (eHom_whisker_exchange _ _ _)
  · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization Q, ← Category.assoc,
      Functor.map_comp, (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 hψ',
      CategoryTheory.Functor.map_id, Category.id_comp]

end Interval

variable {C : Type u} [SmallCategory C]

/-- The functor to the ordered set `0 < 1` that sends `c` to `1` if there is a morphism
`N ⟶ c` and to `0` otherwise. -/
private noncomputable def coveringFunctor (N : C) : C ⥤ ULift.{u} (Fin 2) where
  obj c := open Classical in if Nonempty (N ⟶ c) then ⟨1⟩ else ⟨0⟩
  map {a b} f := homOfLE (by
    split_ifs with h h'
    · exact le_refl _
    · exact absurd ⟨h.some ≫ f⟩ h'
    · exact Fin.zero_le _
    · exact le_refl _)

private theorem coveringFunctor_eq_one_iff {N c : C} :
    (coveringFunctor N).obj c = ⟨1⟩ ↔ Nonempty (N ⟶ c) := by
  by_cases h : Nonempty (N ⟶ c) <;> simp [coveringFunctor, h]

/-- Over a partially ordered set, every morphism with target `N` is coCartesian for
`coveringFunctor N`. -/
private theorem isStronglyCocartesian_coveringFunctor [Quiver.IsThin C] {M N : C} (f : M ⟶ N) :
    (coveringFunctor N).IsStronglyCocartesian ((coveringFunctor N).map f) f where
  universal_property' {c} g φ' _ := by
    have hc : (coveringFunctor N).obj c = ⟨1⟩ := by
      have h := g.le
      rw [coveringFunctor_eq_one_iff.2 ⟨𝟙 N⟩] at h
      exact ULift.down_injective (le_antisymm (Fin.le_last _) h)
    obtain ⟨χ⟩ := coveringFunctor_eq_one_iff.1 hc
    refine ⟨χ, ⟨?_, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
    rw [Subsingleton.elim g ((coveringFunctor N).map χ)]
    infer_instance

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ nerve C} {M N : C} {J : Type u} {R : J → C}
  {r : ∀ j, N ⟶ R j}

omit [X.Quasicategory] in
private theorem isIso_mappingSpaceOver_ι [Quiver.IsThin C] {x y : X _⦋0⦌} (f : M ⟶ N)
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    IsIso (mappingSpaceOver p x y f).ι := by
  have h : mappingSpaceOver p x y f = ⊤ := by
    refine top_le_iff.1 fun n s _ v ↦ ?_
    obtain ⟨g, hg⟩ := exists_edgeOver (p := p) (rightMappingSpaceVertexEquiv x y
      ((rightMappingSpace x y).map v.op s)) hx hy
    exact Subsingleton.elim g f ▸ hg
  rw [h]
  infer_instance

/-- Over a category with at most one morphism between two objects, the condition
`IsMappingSpaceProduct` concerns whole mapping spaces. -/
private theorem isMappingSpaceProduct_iff_of_isThin [Quiver.IsThin C] {f : M ⟶ N} {x y : X _⦋0⦌}
    {z : J → X _⦋0⦌} {e : ∀ j, Edge y (z j)} (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) (he : ∀ j, EdgeOver p (e j) (r j)) :
    IsMappingSpaceProduct p r f x y z e ↔
      HasSimplicialHomotopyInverse (Pi.lift fun j ↦ rightMappingSpacePostcompose x (e j)) := by
  have := isIso_mappingSpaceOver_ι (x := x) f hx hy
  have hj (j) := isIso_mappingSpaceOver_ι (x := x) (f ≫ r j) hx (he j).target
  have kan (b : X _⦋0⦌) : (rightMappingSpace x b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x b
  have : (∏ᶜ fun j ↦ rightMappingSpace x (z j)).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have : (∏ᶜ fun j ↦ (mappingSpaceOver p x (z j) (f ≫ r j) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have w : (mappingSpaceOver p x y f).ι ≫ (Pi.lift fun j ↦ rightMappingSpacePostcompose x (e j)) =
      (Pi.lift fun j ↦ mappingSpaceOverPostcompose (p := p) (f := f) x (e j) (he j) rfl) ≫
        Limits.Pi.map fun j ↦ (mappingSpaceOver p x (z j) (f ≫ r j)).ι :=
    Pi.hom_ext _ _ fun j ↦ by
      rw [Category.assoc, Limits.Pi.lift_comp_π, Category.assoc, Limits.Pi.map_π,
        Limits.Pi.lift_comp_π_assoc, mappingSpaceOverPostcompose_ι]
  rw [isMappingSpaceProduct_iff he]
  exact ⟨fun h ↦ LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_iso_square _ _
    _ _ w.symm h, fun h ↦
      LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_iso_square _ _
        (inv (mappingSpaceOver p x y f).ι) (inv (Limits.Pi.map fun j ↦
          (mappingSpaceOver p x (z j) (f ≫ r j)).ι)) (by
            rw [IsIso.eq_inv_comp, ← Category.assoc, w, Category.assoc, IsIso.hom_inv_id,
              Category.comp_id]) h⟩

/-- Let `C` be a category with at most one morphism between two objects and without nontrivial
isomorphisms. Let `y` be an object over `N` and `e j` edges with source `y`. If the mapping spaces
over the identity of `N` decompose along the edges `e j`, then the mapping spaces from `x` to `y`
over `f` decompose as well, for every object `x` that has a coCartesian lift of `f`. -/
theorem IsMappingSpaceProduct.of_isCocartesianLift_source [Quiver.IsThin C] (hC : Skeletal C)
    {f : M ⟶ N} {x x' y : X _⦋0⦌} {d : Edge x x'} (hd : IsCocartesianLift p d f)
    {z : J → X _⦋0⦌} {e : ∀ j, Edge y (z j)} (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N)
    (he : ∀ j, EdgeOver p (e j) (r j))
    (h : ∀ a, p.app (op ⦋0⦌) a = ComposableArrows.mk₀ N → IsMappingSpaceProduct p r (𝟙 N) a y z e) :
    IsMappingSpaceProduct p r f x y z e := by
  by_cases hN : Nonempty (N ⟶ M)
  · obtain ⟨g⟩ := hN
    obtain rfl : M = N := hC ⟨⟨f, g, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    rw [Subsingleton.elim f (𝟙 M)]
    exact h x hd.1.source
  have ip : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  let G := coveringFunctor N
  have hG {c : C} (g : N ⟶ c) : G.obj c = ⟨1⟩ := coveringFunctor_eq_one_iff.2 ⟨g⟩
  have hG' : G.obj M = ⟨0⟩ := ite_eq_right hN
  let i := stdSimplex.isoNerve.{u} 1
  let q : X ⟶ Δ[1] := (p ≫ nerveMap G) ≫ i.inv
  have hq₀ (b : X _⦋0⦌) {c : C} (hb : p.app (op ⦋0⦌) b = ComposableArrows.mk₀ c) (g : N ⟶ c) :
      q.app (op ⦋0⦌) b = stdSimplex.obj₀Equiv.symm 1 := by
    change i.inv.app _ ((nerveMap G).app _ (p.app _ b)) = _
    rw [hb]
    ext k
    exact congrArg (fun a ↦ a.down.val) (hG g)
  have hq : SSet.yonedaEquiv.symm d.edge ≫ q = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change i.inv.app _ ((nerveMap G).app _ (p.app _ d.edge)) = _
    rw [hd.1]
    ext k
    fin_cases k
    · exact congrArg (fun a ↦ a.down.val) hG'
    · exact congrArg (fun a ↦ a.down.val) (hG (𝟙 N))
  have hqc : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) := by
    rw [HigherToposTheory.isCocartesianEdge_iff_shared]
    refine LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback (a := 𝟙 X)
      (p := p ≫ nerveMap G) (b := i.hom) (IsPullback.of_horiz_isIso ⟨by simp [q]⟩) _ ?_
    rw [Category.comp_id]
    refine LeanFormalizations.Quasicategories.isCocartesianEdge_comp _ _ _
      ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 hd.2)
      ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 ?_)
    have := isStronglyCocartesian_coveringFunctor f
    rw [SSet.yonedaEquiv_symm_comp, show p.app _ d.edge = _ from hd.1]
    exact isCocartesianEdge_nerveMap G f
  have : InnerFibration q :=
    (HigherToposTheory.innerFibration_iff_quasicategory_of_iso_nerve i q).2 ‹_›
  have h' := (isMappingSpaceProduct_iff_of_isThin hd.1.target hy he).1 (h x' hd.1.target)
  exact (isMappingSpaceProduct_iff_of_isThin hd.1.source hy he).2
    (hasSimplicialHomotopyInverse_pi_postcompose hq hqc e (hq₀ y hy (𝟙 N))
      (fun j ↦ hq₀ _ (he j).target (r j)) h')

end HigherAlgebra.Quasicategory
