module

public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
public import HigherToposTheory.Chapter5.ExponentialAdjunctions
import all HigherToposTheory.Chapter5.ExponentialAdjunctions
public import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all LeanFormalizations.Quasicategories.EnrichedEquivalence

public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import HigherAlgebra.Quasicategories.TransformationComponents
import all HigherAlgebra.Quasicategories.TransformationComponents
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all LeanFormalizations.Quasicategories.RightMappingSpaces

/-!
# Detecting adjunctions by the two triangles

On each enriched mapping object the two comparison maps compose to whiskering
by the two triangles. Invertibility of the triangles therefore suffices, even
when no homotopies to the identities have been chosen.

For a classifying action we also pass from its mapping-space equivalences
to bijections in the homotopy category of functors and compute components
of the resulting transformation classes.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex_map)
open scoped Simplicial

universe u

namespace HigherAlgebra.BarrBeck.ComparisonLeftAdjoint

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "pre" => eHomWhiskerRight H
local notation "post" => eHomWhiskerLeft H

variable {C D : SSet.{u}}

private abbrev mapOnHom (f : C ⟶ D) (x y : C _⦋0⦌) :=
  homotopyHomMap f (x := x) (y := y) rfl rfl

private theorem mapOnHom_comp {A : SSet.{u}} (f : A ⟶ C) (g : C ⟶ D) (x y : A _⦋0⦌) :
    mapOnHom f x y ≫ mapOnHom g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
      mapOnHom (f ≫ g) x y :=
  homotopyHomMap_comp f g _ rfl rfl rfl rfl rfl rfl rfl

private theorem triangleIso {a b c : C _⦋0⦌} (e : Edge a b) (d : Edge b c)
    (h : IsIso (HomotopyCategory.homMk e ≫ HomotopyCategory.homMk d)) :
    IsIso (eEdge e ≫ eEdge d) := by
  rw [eEdge_eq, eEdge_eq, Category.assoc, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, ← Category.assoc ((hoToForgetEnrichment C).map _),
    ← Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem post_map (f : C ⟶ D) (x : C _⦋0⦌) {y z : C _⦋0⦌} (e : Edge y z) :
    post (eVertex C x) (eEdge e) ≫ mapOnHom f x z =
      mapOnHom f x y ≫ post (eVertex D (f.app (op ⦋0⦌) x)) (eEdge (e.map f)) := by
  unfold eEdge
  rw [← homotopyEnrichmentEdge_map]
  simp only [mapOnHom, homotopyHomMap_normalize]
  let F := SimplicialMap.homotopyEnrichedFunctor f
  have aux {a b c : SimplicialMap.homotopyEnrichment C}
      {a' b' c' : SimplicialMap.homotopyEnrichment D}
      (ha : F.obj a = a') (hb : F.obj b = b') (hc : F.obj c = c')
      (p : 𝟙_ H ⟶ (b ⟶[H] c)) :
      post (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p) ≫
        (F.map a c ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) ha hc)) =
      (F.map a b ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) ha hb)) ≫
        post (ForgetEnrichment.of H a') (ForgetEnrichment.homOf H
          (p ≫ (F.map b c ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) hb hc)))) := by
    subst a' b' c'
    have h := EnrichedEquivalence.map_postcomp F (ForgetEnrichment.of H a)
      (ForgetEnrichment.homOf H p)
    change post (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p) ≫ F.map a c =
      F.map a b ≫ post (ForgetEnrichment.of H (F.obj a))
        (ForgetEnrichment.homOf H (p ≫ F.map b c)) at h
    simpa only [eqToHom_refl, Category.comp_id] using h
  exact aux (vertex_map _ _ f x) (vertex_map _ _ f y) (vertex_map _ _ f z) (homotopyEnrichmentEdge e)

set_option backward.isDefEq.respectTransparency false in
private theorem counit_naturality {L : D ⟶ D} (ε : SSet.Homotopy L (𝟙 D)) (x y : D _⦋0⦌) :
    mapOnHom L x y ≫ post (eVertex D (L.app (op ⦋0⦌) x))
        (eEdge (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy y)) =
      pre (eEdge (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy x))
        (eVertex D y) := by
  have h := homotopyEnrichment_cylinder_naturality ε.h L (𝟙 D) x y
    (by rw [unit_cylinder_end_zero, ε.h₀]) (by rw [unit_cylinder_end_one, ε.h₁])
    (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy x)
    (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy y)
    (simplicialHomotopy_component_yoneda ε x).symm
    (simplicialHomotopy_component_yoneda ε y).symm
  change mapOnHom L x y ≫ post (eVertex D (L.app (op ⦋0⦌) x))
      (eEdge (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy y)) =
    mapOnHom (𝟙 D) x y ≫ pre (eEdge (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy x))
      (eVertex D y) at h
  have hi : mapOnHom (𝟙 D) x y = 𝟙 _ := by
    unfold mapOnHom homotopyHomMap
    erw [RightMappingComparison.realizedHomMap_id _ _ rfl]
    exact toSimplicialGeometricHomotopyCategory.map_id _
  erw [hi, Category.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- A pointwise counit makes the given transformation an adjunction unit. -/
theorem isUnit_of_pointwiseCounit [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} {η : AdjunctionUnitTransformation f g}
    (hη : η.HasPointwiseCounit) : η.IsUnit := by
  obtain ⟨ε, h₁, h₂⟩ := hη
  refine η.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_
  let fx := f.app (op ⦋0⦌) x
  let gy := g.app (op ⦋0⦌) y
  let e := η.component x
  let d := Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy y
  let p := mapOnHom g fx y ≫ pre (eEdge e) (eVertex C gy)
  let q := mapOnHom f x gy ≫ post (eVertex D fx) (eEdge d)
  have hpq : IsIso (p ≫ q) := by
    dsimp only [p, q, gy, fx]
    rw [Category.assoc, ← Category.assoc (pre _ _), preHom_map,
      Category.assoc, ← eHom_whisker_exchange, ← Category.assoc, ← Category.assoc]
    erw [mapOnHom_comp g f fx y, counit_naturality ε fx y, ← eHomWhiskerRight_comp]
    have := triangleIso _ _ (h₁ x)
    exact isIso_preHom _ _
  have hqp : IsIso (q ≫ p) := by
    dsimp only [q, p, gy, fx]
    rw [Category.assoc, ← Category.assoc (post _ _), post_map,
      Category.assoc]
    erw [eHom_whisker_exchange H (eEdge e) (eEdge (d.map g)), ← Category.assoc,
      ← Category.assoc, mapOnHom_comp f g x gy]
    have h := preHom_naturality η x (g.app (op ⦋0⦌) y)
    erw [← h, ← eHomWhiskerLeft_comp]
    have : IsIso (eEdge (LocalizationUnit.app η gy) ≫ eEdge (d.map g)) := triangleIso _ _ (h₂ y)
    exact isIso_postHom _ _
  change IsIso p
  exact ⟨⟨q ≫ inv (p ≫ q), by rw [← Category.assoc, IsIso.hom_inv_id], by
    apply (cancel_epi (q ≫ p)).1
    rw [Category.comp_id, Category.assoc q p, ← Category.assoc p, ← Category.assoc p q,
      IsIso.hom_inv_id, Category.id_comp]⟩⟩

open SSet.HomotopyCategory (homMk homMk_comp_homMk)

/-- Test the two triangles in the base of a conservative functor.
The candidate counit factors through a chosen resolution term `B`. -/
theorem isUnit_of_conservative_triangles [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g)
    (hg : ∀ e : (Δ[1] : SSet.{u}) ⟶ D, IsEquivalenceEdge (e ≫ g) → IsEquivalenceEdge e)
    {B : D ⟶ D} (β : SSet.Homotopy (g ≫ f) B) (α : SSet.Homotopy B (𝟙 D))
    (h₁ : ∀ x : C _⦋0⦌, IsIso ((mapHomotopyCategory g).map
      (homMk ((η.component x).map f) ≫
        homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy (f.app (op ⦋0⦌) x)) ≫
        homMk (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy (f.app (op ⦋0⦌) x)))))
    (h₂ : ∀ y : D _⦋0⦌, IsIso (homMk (η.component (g.app (op ⦋0⦌) y)) ≫
      (mapHomotopyCategory g).map
        (homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y) ≫
          homMk (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy y)))) :
    η.IsUnit := by
  obtain ⟨ε, hε⟩ := exists_comp_homotopies β α
  apply isUnit_of_pointwiseCounit
  refine ⟨ε, fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨t⟩ := hε (f.app (op ⦋0⦌) x)
    have h := h₁ x
    erw [homMk_comp_homMk t] at h
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
      (homMk ((η.component x).map f) ≫ homMk (atVertex ε (f.app (op ⦋0⦌) x)))
    erw [← he] at h ⊢
    apply (EdgeClass.isEquivalenceEdge_edge_iff e).1
    apply hg
    rw [SSet.yonedaEquiv_symm_comp]
    apply (EdgeClass.isEquivalenceEdge_edge_iff (e.map g)).2
    exact h
  · obtain ⟨t⟩ := hε y
    have h := h₂ y
    erw [homMk_comp_homMk t] at h
    exact h

open HigherToposTheory.CohomologyProductFunctoriality
open SSet.HomotopyCategory (mk)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse rightMappingSpacePostcompose rightMappingSpaceVertexEquiv
    rightMappingSpaceHomEquiv_vertex_val)

set_option backward.isDefEq.respectTransparency false in
private theorem action_bijective {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (F : X ⟶ Y) (x y : X _⦋0⦌) (a b c : Y _⦋0⦌)
    (ha : F.app (op ⦋0⦌) x = a) (hb : F.app (op ⦋0⦌) y = b) (e : Edge b c)
    (h : HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap F x y ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace ha hb) ≫
      rightMappingSpacePostcompose a e)) :
    Function.Bijective (fun φ : mk x ⟶ mk y ↦
      eqToHom (congrArg mk ha.symm) ≫ (mapHomotopyCategory F).map φ ≫
        eqToHom (congrArg mk hb) ≫ homMk e) := by
  subst a b
  rw [eqToHom_refl, Category.id_comp] at h
  let u := LeanFormalizations.Quasicategories.rightMappingSpaceMap F x y ≫
    rightMappingSpacePostcompose _ e
  let m := fun φ : mk x ⟶ mk y ↦ (mapHomotopyCategory F).map φ ≫ homMk e
  have hm : m ∘ sharedRightMappingComponentsEquiv x y =
      sharedRightMappingComponentsEquiv (F.app (op ⦋0⦌) x) c ∘ SSet.mapπ₀ u := by
    funext p
    obtain ⟨a,rfl⟩ := SSet.π₀.mk_surjective p
    dsimp only [m, u, Function.comp_apply]
    rw [SSet.mapπ₀_comp_apply, sharedRightMappingComponentsEquiv_postcompose, SSet.mapπ₀_mk,
      sharedRightMappingComponentsEquiv_mk, sharedRightMappingComponentsEquiv_mk,
      mapHomotopyCategory_map_homMk]
    congr 2
    apply Edge.ext
    have hh := LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv F x y
      ((SSet.yonedaEquiv (n := ⦋0⦌)).symm a)
    rw [SSet.yonedaEquiv_symm_comp, rightMappingSpaceHomEquiv_vertex_val,
      rightMappingSpaceHomEquiv_vertex_val, Category.assoc] at hh
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1 hh.symm
  simp only [eqToHom_refl, Category.id_comp]
  apply (Function.Bijective.of_comp_iff m (sharedRightMappingComponentsEquiv x y).bijective).mp
  rw [hm]
  exact (sharedRightMappingComponentsEquiv _ _).bijective.comp
    (bijective_mapπ₀_of_homotopyInverse h)

open CategoryTheory.MonoidalClosed

set_option backward.isDefEq.respectTransparency false in
/-- A classifying action induces bijections of transformation classes by restriction
and composition. The source of the given edge may be presented by any equal vertex. -/
theorem bijective_whiskerLeft_comp_of_classifying {K L Y : SSet.{u}} [Y.Quasicategory]
    (g : L ⟶ K) (U T : K ⟶ Y) (G : L ⟶ Y)
    (b : ((ihom L).obj Y) _⦋0⦌)
    (hb : ((MonoidalClosed.pre g).app Y).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv K Y T) = b)
    (e : Edge b (SSet.functionSpaceVertexEquiv L Y G))
    (h : HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      ((MonoidalClosed.pre g).app Y) (SSet.functionSpaceVertexEquiv K Y U) (SSet.functionSpaceVertexEquiv K Y T) ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
        (SSet.functionSpaceVertexEquiv_pre g U) hb) ≫
      rightMappingSpacePostcompose (SSet.functionSpaceVertexEquiv L Y (g ≫ U)) e)) :
    Function.Bijective (fun φ : functorHomotopyObj U ⟶ functorHomotopyObj T ↦ natTransWhiskerLeft g rfl rfl φ ≫
      eqToHom (congrArg mk ((SSet.functionSpaceVertexEquiv_pre g T).symm.trans hb)) ≫ homMk e) := by
  have h₀ := action_bijective _ _ _ _ _ _ (SSet.functionSpaceVertexEquiv_pre g U) hb e h
  simp only [natTransWhiskerLeft, Category.assoc, eqToHom_trans_assoc]
  exact h₀

open HigherAlgebra.Quasicategories (natTransComponent)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a transformation class represented by an edge with a specified
source identification. This also covers an action written using a composition
operation on vertices. -/
theorem natTransComponent_of_edge {K C : SSet.{u}} {f g : K ⟶ C} {w : ((ihom K).obj C) _⦋0⦌}
    (e : Edge w (SSet.functionSpaceVertexEquiv K C g))
    (hw : SSet.functionSpaceVertexEquiv K C f = w)
    (z : K _⦋0⦌) (a : Edge (f.app (op ⦋0⦌) z) (g.app (op ⦋0⦌) z))
    (ha : SSet.yonedaEquiv.symm e.edge ≫ evalAtVertex z C = SSet.yonedaEquiv.symm a.edge) :
    natTransComponent (f := f) (g := g) (eqToHom (congrArg mk hw) ≫ homMk e) z = homMk a := by
  subst w
  rw [eqToHom_refl, Category.id_comp]
  unfold natTransComponent
  refine eqToHom_homMk_eqToHom (e.map (evalAtVertex z C)) a ?_ _ _
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ha]

end

end HigherAlgebra.BarrBeck.ComparisonLeftAdjoint
