module

public import HigherAlgebra.SimplicialCategory.NerveCocartesian
public import HigherToposTheory.Chapter1.DiscreteNerves
public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter2.TopologicalNerveCounit
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.SimplicialCategory.NerveMappingSpaces
import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# Products, discrete projections, and coCartesian edges of topological nerves

For topological categories in a common universe `u`, the topological nerve is right adjoint to
realized coherent realization, so it preserves binary products
(`isIso_topologicalNerve_prodComparison`).

Given a topological functor `F : C ⟶ discreteTopologicalCategory E` to an ordinary category with
discrete hom spaces, every singular simplex of a discrete hom space is constant. Thus `F` factors
uniquely through a simplicial functor `singularToDiscrete F` to the constant simplicial enrichment
of `E`, and the topological nerve map followed by `(discreteTopologicalNerveIso E).inv` agrees with
`CoherentNerve.toNerve (singularToDiscrete F)` (`topologicalToNerve_eq_toNerve`).

In particular, an edge of `topologicalNerve C` whose hom-space vertex is connected by a 1-simplex
to a vertex satisfying `CoherentNerve.IsDegreewiseCocartesian (singularToDiscrete F)` is
coCartesian for `topologicalNerveMap F ≫ (discreteTopologicalNerveIso E).inv`
(`isCocartesianEdge_topologicalNerve_of_path`).
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.CoherentNerve
open HigherAlgebra.Quasicategory
open HigherToposTheory.TopologicalCategory (discreteSpace discreteTopologicalCategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialCategory

noncomputable section

/-! ### Binary products of topological categories -/

/-- If `P` with projections `π₁` and `π₂` has the universal property of a binary product in
`TopologicalCategory.{u, u}`, then the canonical product comparison on topological nerves is an
isomorphism. -/
theorem isIso_topologicalNerve_prodComparison
    {C₁ C₂ P : TopologicalCategory.{u, u}} (π₁ : P ⟶ C₁) (π₂ : P ⟶ C₂)
    (pair : ∀ {D : TopologicalCategory.{u, u}}, (D ⟶ C₁) → (D ⟶ C₂) → (D ⟶ P))
    (h₁ : ∀ {D : TopologicalCategory.{u, u}} (F : D ⟶ C₁) (G : D ⟶ C₂), pair F G ≫ π₁ = F)
    (h₂ : ∀ {D : TopologicalCategory.{u, u}} (F : D ⟶ C₁) (G : D ⟶ C₂), pair F G ≫ π₂ = G)
    (huniq : ∀ {D : TopologicalCategory.{u, u}} {H₁ H₂ : D ⟶ P},
      H₁ ≫ π₁ = H₂ ≫ π₁ → H₁ ≫ π₂ = H₂ ≫ π₂ → H₁ = H₂) :
    IsIso (lift (topologicalNerveMap π₁) (topologicalNerveMap π₂)) := by
  let adj := topologicalCoherentRealizationAdjunction.{u}
  let N := topologicalNerveFunctor.{u, u}
  let prodComp : N.obj P ⟶ N.obj C₁ ⊗ N.obj C₂ := lift (N.map π₁) (N.map π₂)
  let invMap : N.obj C₁ ⊗ N.obj C₂ ⟶ N.obj P :=
    adj.homEquiv (N.obj C₁ ⊗ N.obj C₂) P
      (pair ((adj.homEquiv (N.obj C₁ ⊗ N.obj C₂) C₁).symm (fst (N.obj C₁) (N.obj C₂)))
        ((adj.homEquiv (N.obj C₁ ⊗ N.obj C₂) C₂).symm (snd (N.obj C₁) (N.obj C₂))))
  have hinv_fst : invMap ≫ N.map π₁ = fst (N.obj C₁) (N.obj C₂) := by
    dsimp only [invMap]
    rw [← adj.homEquiv_naturality_right, h₁, Equiv.apply_symm_apply]
  have hinv_snd : invMap ≫ N.map π₂ = snd (N.obj C₁) (N.obj C₂) := by
    dsimp only [invMap]
    rw [← adj.homEquiv_naturality_right, h₂, Equiv.apply_symm_apply]
  change IsIso prodComp
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · apply (adj.homEquiv (N.obj P) P).symm.injective
    apply huniq
    · rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm,
        Category.assoc, hinv_fst, Category.id_comp]
      exact congrArg ((adj.homEquiv (N.obj P) C₁).symm)
        (CartesianMonoidalCategory.lift_fst (N.map π₁) (N.map π₂))
    · rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm,
        Category.assoc, hinv_snd, Category.id_comp]
      exact congrArg ((adj.homEquiv (N.obj P) C₂).symm)
        (CartesianMonoidalCategory.lift_snd (N.map π₁) (N.map π₂))
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hinv_fst, Category.id_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hinv_snd, Category.id_comp]

/-! ### Pointwise evaluation of singular simplices in CGWH -/

/-- A distinguished point of the topological standard simplex. -/
def simplexBasepoint (n : SimplexCategory) : SimplexCategory.toTop.{u}.obj n :=
  ULift.up (Convexity.StdSimplex.single 0)

/-- The 0-simplex has a unique point. -/
theorem simplexZero_eq_basepoint (t : SimplexCategory.toTop.{u}.obj ⦋0⦌) :
    t = simplexBasepoint ⦋0⦌ := by
  apply ULift.ext
  exact Subsingleton.elim _ _

/-- Evaluate a simplex of `cgSingular.obj X` at a point of the topological standard simplex. -/
def singEval {X : CompactlyGeneratedWeakHausdorff.{u}} {n : SimplexCategoryᵒᵖ}
    (σ : (cgSingular.obj X).obj n) (t : SimplexCategory.toTop.{u}.obj n.unop) : X.obj :=
  ((cgSingularIso.app X).hom.app n σ).down.hom t

/-- Construct a simplex of `cgSingular.obj X` from a continuous map on the topological standard
simplex. -/
def singMk {X : CompactlyGeneratedWeakHausdorff.{u}} {n : SimplexCategoryᵒᵖ}
    (f : C(SimplexCategory.toTop.{u}.obj n.unop, X.obj)) : (cgSingular.obj X).obj n :=
  (cgSingularIso.app X).inv.app n (ULift.up (TopCat.ofHom f))

@[simp]
theorem singEval_singMk {X : CompactlyGeneratedWeakHausdorff.{u}} {n : SimplexCategoryᵒᵖ}
    (f : C(SimplexCategory.toTop.{u}.obj n.unop, X.obj))
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    singEval (singMk f) t = f t := by
  let y : (TopCat.toSSet.obj (cgForgetToTop.obj X)).obj n := ULift.up (TopCat.ofHom f)
  have h : (cgSingularIso.app X).hom.app n ((cgSingularIso.app X).inv.app n y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (cgSingularIso.app X).inv_hom_id n) y
  exact congrArg (fun z : (TopCat.toSSet.obj (cgForgetToTop.obj X)).obj n ↦ z.down.hom t) h

theorem singEval_continuous {X : CompactlyGeneratedWeakHausdorff.{u}} {n : SimplexCategoryᵒᵖ}
    (σ : (cgSingular.obj X).obj n) :
    Continuous (singEval σ) :=
  ((cgSingularIso.app X).hom.app n σ).down.hom.continuous

theorem singEval_ext {X : CompactlyGeneratedWeakHausdorff.{u}} {n : SimplexCategoryᵒᵖ}
    {σ₁ σ₂ : (cgSingular.obj X).obj n}
    (h : ∀ t, singEval σ₁ t = singEval σ₂ t) : σ₁ = σ₂ := by
  apply (ConcreteCategory.bijective_of_isIso ((cgSingularIso.app X).hom.app n)).injective
  apply ULift.ext
  apply ConcreteCategory.hom_ext
  exact h

theorem singEval_map {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ Y)
    {n : SimplexCategoryᵒᵖ} (σ : (cgSingular.obj X).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    singEval ((cgSingular.map f).app n σ) t = ConcreteCategory.hom f.hom (singEval σ t) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (cgSingularIso.hom.naturality f) n) σ
  exact congrArg (fun z : (TopCat.toSSet.obj (cgForgetToTop.obj Y)).obj n ↦ z.down.hom t) h

theorem singEval_simplicialMap {X : CompactlyGeneratedWeakHausdorff.{u}}
    {n k : SimplexCategoryᵒᵖ} (α : n ⟶ k) (σ : (cgSingular.obj X).obj n)
    (t : SimplexCategory.toTop.{u}.obj k.unop) :
    singEval ((cgSingular.obj X).map α σ) t =
      singEval σ (SimplexCategory.toTop.{u}.map α.unop t) := by
  have h := ConcreteCategory.congr_hom ((cgSingularIso.app X).hom.naturality α) σ
  exact congrArg (fun z : (TopCat.toSSet.obj (cgForgetToTop.obj X)).obj k ↦ z.down.hom t) h

theorem singEval_constSimplex {X : CompactlyGeneratedWeakHausdorff.{u}}
    (m : (cgSingular.obj X) _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    singEval (constSimplex m n) t = singEval m (simplexBasepoint ⦋0⦌) := by
  rw [constSimplex, singEval_simplicialMap]
  exact congrArg (singEval m) (simplexZero_eq_basepoint _)

theorem singEval_discrete_const {T : Type u} {n : SimplexCategoryᵒᵖ}
    (σ : (cgSingular.obj (discreteSpace T)).obj n)
    (t₁ t₂ : SimplexCategory.toTop.{u}.obj n.unop) :
    singEval σ t₁ = singEval σ t₂ := by
  obtain ⟨s₁⟩ := t₁
  obtain ⟨s₂⟩ := t₂
  let g : Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)) → TopCat.discrete.obj T :=
    fun s ↦ singEval σ (ULift.up s)
  have hg : Continuous g := (singEval_continuous σ).comp continuous_uliftUp
  exact (isPreconnected_range hg).subsingleton (Set.mem_range_self s₁) (Set.mem_range_self s₂)

theorem singEval_μ {X Y : CompactlyGeneratedWeakHausdorff.{u}} {n : SimplexCategoryᵒᵖ}
    (f : (cgSingular.obj X).obj n) (g : (cgSingular.obj Y).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    singEval ((Functor.LaxMonoidal.μ cgSingular.{u} X Y).app n
      ((f, g) : (cgSingular.obj X ⊗ cgSingular.obj Y).obj n)) t =
      (singEval f t, singEval g t) := by
  have hfst : Functor.LaxMonoidal.μ cgSingular.{u} X Y ≫ cgSingular.map (fst X Y) =
      fst (cgSingular.obj X) (cgSingular.obj Y) := by
    simp
  have hsnd : Functor.LaxMonoidal.μ cgSingular.{u} X Y ≫ cgSingular.map (snd X Y) =
      snd (cgSingular.obj X) (cgSingular.obj Y) := by
    simp
  let fg : (cgSingular.obj X ⊗ cgSingular.obj Y).obj n := (f, g)
  apply Prod.ext
  · have h1 := singEval_map (fst X Y) ((Functor.LaxMonoidal.μ cgSingular.{u} X Y).app n fg) t
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hfst n) fg
    exact h1.symm.trans (congrArg (fun z ↦ singEval z t) h2)
  · have h1 := singEval_map (snd X Y) ((Functor.LaxMonoidal.μ cgSingular.{u} X Y).app n fg) t
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hsnd n) fg
    exact h1.symm.trans (congrArg (fun z ↦ singEval z t) h2)

theorem singEval_comp {C : TopologicalCategory.{u, u}}
    {A B D : C} {n : SimplexCategoryᵒᵖ}
    (f : (cgSingular.obj (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B)).obj n)
    (g : (cgSingular.obj (B ⟶[CompactlyGeneratedWeakHausdorff.{u}] D)).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    singEval (comp (C := cgSingularEnrichmentFunctor.{u}.obj C)
      (A := A) (B := B) (D := D) f g) t =
      ConcreteCategory.hom (eComp CompactlyGeneratedWeakHausdorff.{u} A B D).hom
        (singEval f t, singEval g t) := by
  change singEval ((cgSingular.map (eComp CompactlyGeneratedWeakHausdorff.{u} A B D)).app n
    ((Functor.LaxMonoidal.μ cgSingular.{u} _ _).app n
      ((f, g) : (cgSingular.obj _ ⊗ cgSingular.obj _).obj n))) t = _
  rw [singEval_map, singEval_μ]

theorem singEval_id {C : TopologicalCategory.{u, u}}
    (A : C) {n : SimplexCategoryᵒᵖ}
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    singEval ((eId SSet.{u} (C := cgSingularEnrichmentFunctor.{u}.obj C) A).app n PUnit.unit) t =
      ConcreteCategory.hom (eId CompactlyGeneratedWeakHausdorff.{u} A).hom PUnit.unit := by
  change singEval ((cgSingular.map (eId CompactlyGeneratedWeakHausdorff.{u} A)).app n
    ((Functor.LaxMonoidal.ε cgSingular.{u}).app n PUnit.unit)) t = _
  rw [singEval_map]
  rfl

/-! ### Factoring topological functors to discrete categories through constant simplicial categories -/

variable {C : TopologicalCategory.{u, u}} {E : Type u} [SmallCategory E]

/-- Coerce an object of `E` to an object of `discreteSimplicialCategory (Cat.of E)`. -/
abbrev discObj (x : E) : discreteSimplicialCategory (Cat.of E) := x

/-- The isomorphism on hom simplicial sets of `discreteSingularComparison`. -/
def discreteSingularComparisonHomIso (x y : discreteSimplicialCategory (Cat.of E)) :
    (x ⟶[SSet.{u}] y) ≅
      ((discreteSingularComparison E).obj x ⟶[SSet.{u}] (discreteSingularComparison E).obj y) :=
  @asIso _ _ _ _ ((discreteSingularComparison E).map x y)
    (isIso_discreteSingularComparison_map E x y)

private theorem comp_inv_hom {A B C' : SSet.{u}} (f : A ⟶ C') (e : B ≅ C') :
    (f ≫ e.inv) ≫ e.hom = f := by
  rw [Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem comp_inv_hom_assoc {A B C' D' : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C') (e : D' ≅ C') :
    f ≫ (g ≫ e.inv) ≫ e.hom = f ≫ g := by
  rw [comp_inv_hom]

set_option backward.isDefEq.respectTransparency false in
/-- The simplicial functor to the constant simplicial enrichment of `E` induced by a topological
functor `F : C ⟶ discreteTopologicalCategory E`. -/
def singularToDiscrete (F : C ⟶ discreteTopologicalCategory E) :
    cgSingularEnrichmentFunctor.{u}.obj C ⟶ discreteSimplicialCategory (Cat.of E) where
  obj x := discObj (E := E) (F.obj x)
  map x y :=
    (cgSingularEnrichmentFunctor.{u}.map F).map x y ≫
      (discreteSingularComparisonHomIso (discObj (E := E) (F.obj x))
        (discObj (E := E) (F.obj y))).inv
  map_id x := by
    let x' := discObj (E := E) (F.obj x)
    let iso := discreteSingularComparisonHomIso (E := E) x' x'
    rw [← cancel_mono iso.hom, Category.assoc]
    exact (comp_inv_hom_assoc _ _ iso).trans
      (((cgSingularEnrichmentFunctor.{u}.map F).map_id x).trans
        ((discreteSingularComparison E).map_id x').symm)
  map_comp x y z := by
    let x' := discObj (E := E) (F.obj x)
    let y' := discObj (E := E) (F.obj y)
    let z' := discObj (E := E) (F.obj z)
    let iso₁ := discreteSingularComparisonHomIso (E := E) x' y'
    let iso₂ := discreteSingularComparisonHomIso (E := E) y' z'
    let iso₃ := discreteSingularComparisonHomIso (E := E) x' z'
    apply (cancel_mono iso₃.hom).1
    have hL : (eComp SSet.{u} x y z ≫ (cgSingularEnrichmentFunctor.{u}.map F).map x z ≫ iso₃.inv) ≫
        iso₃.hom = eComp SSet.{u} x y z ≫ (cgSingularEnrichmentFunctor.{u}.map F).map x z :=
      (Category.assoc _ _ _).trans (comp_inv_hom_assoc _ _ iso₃)
    have hR : (((cgSingularEnrichmentFunctor.{u}.map F).map x y ≫ iso₁.inv ⊗ₘ
          (cgSingularEnrichmentFunctor.{u}.map F).map y z ≫ iso₂.inv) ≫
        eComp SSet.{u} x' y' z') ≫ iso₃.hom =
        ((cgSingularEnrichmentFunctor.{u}.map F).map x y ⊗ₘ
          (cgSingularEnrichmentFunctor.{u}.map F).map y z) ≫
          eComp SSet.{u} ((discreteSingularComparison E).obj x')
            ((discreteSingularComparison E).obj y') ((discreteSingularComparison E).obj z') := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) ((discreteSingularComparison E).map_comp x' y' z')).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine congrArg (· ≫ _) ?_
      exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
        (congrArg₂ (· ⊗ₘ ·) (comp_inv_hom _ iso₁) (comp_inv_hom _ iso₂))
    exact hL.trans (((cgSingularEnrichmentFunctor.{u}.map F).map_comp x y z).trans hR.symm)

@[simp]
theorem singularToDiscrete_obj (F : C ⟶ discreteTopologicalCategory E) (x : C) :
    baseObj (singularToDiscrete F) x = (show E from F.obj x) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem singularToDiscrete_comp_discreteSingularComparison
    (F : C ⟶ discreteTopologicalCategory E) :
    singularToDiscrete F ≫ discreteSingularComparison E = cgSingularEnrichmentFunctor.map F := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  let x' := discObj (E := E) (F.obj x)
  let y' := discObj (E := E) (F.obj y)
  let iso := discreteSingularComparisonHomIso (E := E) x' y'
  exact (Category.comp_id _).trans (comp_inv_hom ((cgSingularEnrichmentFunctor.{u}.map F).map x y) iso)

private theorem singEval_discreteSingularComparison (x y : E)
    (n : SimplexCategoryᵒᵖ) (f : x ⟶ y)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    singEval (((discreteSingularComparison E).map (discObj (E := E) x) (discObj (E := E) y)).app n f) t = f := by
  have h := discreteSingularComparison_map_app E (discObj (E := E) x) (discObj (E := E) y) n f
  rw [h]
  change singEval ((cgSingular.map (cgHom (X := 𝟙_ CompactlyGeneratedWeakHausdorff.{u})
    (Y := discreteSpace (x ⟶ y)) (ContinuousMap.const _ f))).app n
    ((Functor.LaxMonoidal.ε cgSingular.{u}).app n PUnit.unit)) t = f
  rw [singEval_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem singularToDiscrete_baseMap_apply (F : C ⟶ discreteTopologicalCategory E)
    {x y : C} {n : SimplexCategoryᵒᵖ}
    (σ : (cgSingular.obj (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    (ConcreteCategory.hom (F.map x y).hom (singEval σ t) :
      (show E from F.obj x) ⟶ (show E from F.obj y)) =
      baseMap (singularToDiscrete F) (A := x) (B := y) σ := by
  let x' := discObj (E := E) (F.obj x)
  let y' := discObj (E := E) (F.obj y)
  let iso := discreteSingularComparisonHomIso (E := E) x' y'
  have h1 : iso.hom.app n (baseMap (singularToDiscrete F) (A := x) (B := y) σ) =
      (cgSingular.map (F.map x y)).app n σ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (comp_inv_hom ((cgSingularEnrichmentFunctor.{u}.map F).map x y) iso) n) σ
  have h2 := congrArg (fun z ↦ singEval z t) h1
  exact (singEval_map (F.map x y) σ t).symm.trans
    (h2.symm.trans (singEval_discreteSingularComparison (E := E) (F.obj x) (F.obj y) n
      (baseMap (singularToDiscrete F) (A := x) (B := y) σ) t))

set_option backward.isDefEq.respectTransparency false in
/-- The topological nerve projection to `nerve E` agrees with `CoherentNerve.toNerve` of
`singularToDiscrete F`. -/
theorem topologicalToNerve_eq_toNerve (F : C ⟶ discreteTopologicalCategory E) :
    topologicalNerveMap F ≫ (discreteTopologicalNerveIso E).inv =
      CoherentNerve.toNerve (singularToDiscrete F) := by
  rw [Iso.comp_inv_eq, discreteTopologicalNerveIso_hom, ← discreteSimplicialNerveIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  change simplicialNerveFunctor.map (cgSingularEnrichmentFunctor.{u}.map F) =
    simplicialNerveFunctor.map (singularToDiscrete F) ≫
      simplicialNerveFunctor.map (discreteSingularComparison E)
  rw [← simplicialNerveFunctor.map_comp, singularToDiscrete_comp_discreteSingularComparison]

/-! ### CoCartesian edges via paths to degreewise coCartesian vertices -/

/-- If an edge `e` of `topologicalNerve C` has its hom-space vertex connected by a 1-simplex in
the hom simplicial set to a vertex `m₁` satisfying `IsDegreewiseCocartesian (singularToDiscrete F)`,
then `e` is coCartesian for `topologicalNerveMap F ≫ (discreteTopologicalNerveIso E).inv`. -/
theorem isCocartesianEdge_topologicalNerve_of_path (F : C ⟶ discreteTopologicalCategory E)
    (e : (Δ[1] : SSet.{u}) ⟶ topologicalNerve C)
    (h : let SC := cgSingularEnrichmentFunctor.{u}.obj C
      let e_s : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj SC := e
      let x := (simplicialNerveFunctor.obj SC).δ (1 : Fin 2) (SSet.yonedaEquiv e_s)
      let y := (simplicialNerveFunctor.obj SC).δ (0 : Fin 2) (SSet.yonedaEquiv e_s)
      let e' : SSet.Edge x y := SSet.Edge.mk' (SSet.yonedaEquiv e_s)
      let A : SC := coherentNerveVertexEquiv SC x
      let B : SC := coherentNerveVertexEquiv SC y
      ∃ (m₁ : (A ⟶[SSet.{u}] B) _⦋0⦌) (γ : (A ⟶[SSet.{u}] B) _⦋1⦌),
        (A ⟶[SSet.{u}] B).δ 1 γ = m₁ ∧
        (A ⟶[SSet.{u}] B).δ 0 γ = edgeMap e' ∧
        IsDegreewiseCocartesian (singularToDiscrete F) m₁) :
    IsCocartesianEdge (topologicalNerveMap F ≫ (discreteTopologicalNerveIso E).inv) e := by
  let SC := cgSingularEnrichmentFunctor.{u}.obj C
  let e_s : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj SC := e
  change IsCocartesianEdge (topologicalNerveMap F ≫ (discreteTopologicalNerveIso E).inv) e_s
  rw [topologicalToNerve_eq_toNerve F]
  let x := (simplicialNerveFunctor.obj SC).δ (1 : Fin 2) (SSet.yonedaEquiv e_s)
  let y := (simplicialNerveFunctor.obj SC).δ (0 : Fin 2) (SSet.yonedaEquiv e_s)
  let e' : SSet.Edge x y := SSet.Edge.mk' (SSet.yonedaEquiv e_s)
  have he_eq : SSet.yonedaEquiv.symm e'.edge = e_s := Equiv.symm_apply_apply _ _
  rw [← he_eq]
  obtain ⟨m₁, γ, hγ₁, hγ₀, hm₁⟩ := h
  have hC : ∀ X Y : SC, (X ⟶[SSet.{u}] Y).KanComplex :=
    fun X Y ↦ singularEnrichmentHom_kanComplex C X Y
  have : (simplicialNerveFunctor.obj SC).Quasicategory := topologicalNerve_quasicategory C
  have : InnerFibration (toNerve (singularToDiscrete F)) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  obtain ⟨e₁, he₁_map⟩ := exists_coherentNerveEdgeEquiv_eq (C := SC) (x := x) (y := y) m₁
  have he₁ : IsCocartesianEdge (toNerve (singularToDiscrete F)) (SSet.yonedaEquiv.symm e₁.edge) :=
    isCocartesianEdge_toNerve hC e₁.toCoherentNerveEdge (he₁_map.symm ▸ hm₁)
  let φ := homToMappingSpace (C := SC) x y
  let γ' := φ.app (op ⦋1⦌) γ
  have hπ₀ : π₀.mk (φ.app (op ⦋0⦌) m₁) = π₀.mk (φ.app (op ⦋0⦌) (edgeMap e')) := by
    have h1 : (LeanFormalizations.Quasicategories.rightMappingSpace x y).δ 1 γ' =
        φ.app (op ⦋0⦌) m₁ := by
      rw [← hγ₁]
      exact (SSet.δ_naturality_apply φ (1 : Fin 2) γ).symm
    have h0 : (LeanFormalizations.Quasicategories.rightMappingSpace x y).δ 0 γ' =
        φ.app (op ⦋0⦌) (edgeMap e') := by
      rw [← hγ₀]
      exact (SSet.δ_naturality_apply φ (0 : Fin 2) γ).symm
    exact SSet.π₀.sound (SSet.Edge.mk γ' h1 h0)
  have hhom : SSet.HomotopyCategory.homMk e₁ = SSet.HomotopyCategory.homMk e' := by
    have h2 := (π₀_mk_eq_iff_homMk_eq (φ.app (op ⦋0⦌) m₁) (φ.app (op ⦋0⦌) (edgeMap e'))).1 hπ₀
    rw [← he₁_map, rightMappingSpaceVertexEquiv_homToMappingSpace e₁,
      rightMappingSpaceVertexEquiv_homToMappingSpace e'] at h2
    exact h2
  obtain ⟨τ⟩ : Nonempty (SSet.Edge.CompStruct e₁ (SSet.Edge.id y) e') := by
    rw [nonempty_compStruct_iff]
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id]
    exact hhom
  refine (isCocartesianEdge_iff_of_compStruct τ he₁).1 ?_
  rw [isCocartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct _ _
    ⟨(SSet.Edge.InvStruct.invStructId y).ofEq (Equiv.apply_symm_apply _ _).symm⟩

end

end HigherAlgebra.SimplicialCategory
