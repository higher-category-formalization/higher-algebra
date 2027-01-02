module

public import HigherAlgebra.Quasicategory.CocartesianLifts
public import HigherAlgebra.Quasicategory.MappingSpaceOver
public import HigherAlgebra.Quasicategory.MappingSpaceProduct
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import HigherAlgebra.Quasicategory.EnrichedCocartesianPrecomposition
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.OppositeMappingSpaceReversal
import HigherAlgebra.SimplicialSet.FullSubcomplexHomotopy
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
-- Unfold `homotopyHomMap`, `homotopyHomPostcompose`, and `homotopyHomPrecompose` (not `@[expose]`).
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Mapping-space comparisons in the geometric homotopy category

This file provides general lemmas for working with Kan mapping spaces and their summands
`mappingSpaceOver` inside `toSimplicialGeometricHomotopyCategory`:

* detecting simplicial homotopy equivalences via isomorphisms in the geometric homotopy category;
* cancellation of summand inclusions `mappingSpaceOver.ι` and product projections;
* functoriality and naturality of `homotopyHomPrecompose` and `homotopyHomPostcompose`;
* projecting a product of Kan complexes onto one factor when the other factors are contractible;
* reindexed wrappers for `exists_ordinary_comparison` and `exists_cocartesianPrecomposition`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HigherAlgebra.SimplicialSet Limits MonoidalCategory
  Opposite SSet
open HigherToposTheory (geometricHomOppositeIso geometricHomOppositeIso_edge
  geometricHomOppositeIso_naturality geometricHomOppositeIso_postcompose homotopyEnrichmentEdge
  homotopyHomMap homotopyHomPostcompose homotopyHomPrecompose opEdge rightMappingSpaceHomotopyIso
  rightMappingSpaceHomotopyIso_naturality rightMappingSpaceHomotopyIso_naturality_assoc
  rightMappingSpaceHomotopyIso_postcompose toSimplicialGeometricHomotopyCategory
  surjective_map_into_kan_of_geometric_localization
  map_into_kan_eq_iff_homotopy_of_geometric_localization)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse kanComplex_pi
  rightMappingSpaceMap rightMappingSpacePostcompose rightMappingSpace_kanComplex)
open HigherAlgebra.Quasicategory.OppositeMappingSpaceReversal (exists_ordinary_comparison
  reversalIso reversal_postcompose)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "V" => homotopyEnrichmentVertex

/-- Between Kan complexes, a simplicial map has a simplicial homotopy inverse if and only if its
image in the geometric homotopy category is an isomorphism. -/
theorem isIso_toSimplicialGeometricHomotopyCategory_map_iff {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] (f : A ⟶ B) :
    IsIso ((Q).map f) ↔ HasSimplicialHomotopyInverse f := by
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := surjective_map_into_kan_of_geometric_localization Q (inv ((Q).map f))
    refine ⟨g, ?_, ?_⟩
    · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization Q, Functor.map_comp, hg,
        IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    · rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization Q, Functor.map_comp, hg,
        IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  · rintro ⟨g, h₁, h₂⟩
    refine ⟨⟨(Q).map g, ?_, ?_⟩⟩
    · rw [← Functor.map_comp, (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 h₁,
        CategoryTheory.Functor.map_id]
    · rw [← Functor.map_comp, (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 h₂,
        CategoryTheory.Functor.map_id]

/-- Morphisms from a Kan complex into a summand `mappingSpaceOver` in the geometric homotopy
category are determined after composing with the summand inclusion and
`rightMappingSpaceHomotopyIso`. -/
theorem cancel_mono_mappingSpaceOver_ι {B : Type u} [SmallCategory B]
    {X Z : SSet.{u}} [X.Quasicategory] [Z.KanComplex] {p : X ⟶ nerve B}
    {x y : X _⦋0⦌} {M N : B} {f : M ⟶ N}
    {g₁ g₂ : (Q).obj Z ⟶ (Q).obj (mappingSpaceOver p x y f : SSet.{u})}
    (h : g₁ ≫ (Q).map (mappingSpaceOver p x y f).ι ≫ (rightMappingSpaceHomotopyIso x y).hom =
      g₂ ≫ (Q).map (mappingSpaceOver p x y f).ι ≫ (rightMappingSpaceHomotopyIso x y).hom) :
    g₁ = g₂ := by
  have := rightMappingSpace_kanComplex x y
  have h' : g₁ ≫ (Q).map (mappingSpaceOver p x y f).ι =
      g₂ ≫ (Q).map (mappingSpaceOver p x y f).ι :=
    (cancel_mono (rightMappingSpaceHomotopyIso x y).hom).1
      (by simpa only [Category.assoc] using h)
  obtain ⟨a₁, rfl⟩ := surjective_map_into_kan_of_geometric_localization Q g₁
  obtain ⟨a₂, rfl⟩ := surjective_map_into_kan_of_geometric_localization Q g₂
  rw [← Functor.map_comp, ← Functor.map_comp,
    map_into_kan_eq_iff_homotopy_of_geometric_localization Q] at h'
  exact (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2
    (nonempty_homotopy_of_comp_ι h')

/-- Morphisms from a Kan complex into a product of Kan complexes in the geometric homotopy
category are determined by their projections. -/
theorem toSimplicialGeometricHomotopyCategory_eq_of_pi_comp {J : Type u} {B : J → SSet.{u}}
    [∀ j, (B j).KanComplex] {Z : SSet.{u}} [Z.KanComplex]
    {g₁ g₂ : (Q).obj Z ⟶ (Q).obj (∏ᶜ B)}
    (h : ∀ j, g₁ ≫ (Q).map (Pi.π B j) = g₂ ≫ (Q).map (Pi.π B j)) : g₁ = g₂ := by
  have : (∏ᶜ B).KanComplex := kanComplex_pi B fun _ ↦ inferInstance
  obtain ⟨a₁, rfl⟩ := surjective_map_into_kan_of_geometric_localization Q g₁
  obtain ⟨a₂, rfl⟩ := surjective_map_into_kan_of_geometric_localization Q g₂
  refine (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2
    (nonempty_homotopy_pi fun j ↦ ?_)
  exact (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).1
    (by simpa only [Functor.map_comp] using h j)

/-- Projection of a `Pi.lift` in the geometric homotopy category. -/
theorem toSimplicialGeometricHomotopyCategory_map_piLift_π {J : Type u} {A : SSet.{u}}
    {B : J → SSet.{u}} (f : ∀ j, A ⟶ B j) (j : J) :
    (Q).map (Pi.lift f) ≫ (Q).map (Pi.π B j) = (Q).map (f j) := by
  rw [← Functor.map_comp, Limits.Pi.lift_comp_π]

/-- Projection of a `Pi.map` in the geometric homotopy category. -/
theorem toSimplicialGeometricHomotopyCategory_map_piMap_π {J : Type u} {A B : J → SSet.{u}}
    (f : ∀ j, A j ⟶ B j) (j : J) :
    (Q).map (Limits.Pi.map f) ≫ (Q).map (Pi.π B j) = (Q).map (Pi.π A j) ≫ (Q).map (f j) := by
  rw [← Functor.map_comp, Limits.Pi.map_π, Functor.map_comp]

/-- A 2-simplex composition triangle in `X` reverses to one in `X.op`. -/
private def opCompStruct {X : SSet.{u}} {x y z : X _⦋0⦌}
    {e₀₁ : Edge x y} {e₁₂ : Edge y z} {e₀₂ : Edge x z}
    (τ : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    Edge.CompStruct (opEdge e₁₂) (opEdge e₀₁) (opEdge e₀₂) :=
  Edge.CompStruct.mk (opObjEquiv.symm τ.simplex)
    (by
      rw [SSet.op_δ, show (2 : Fin 3).rev = 0 from rfl, Equiv.apply_symm_apply, τ.d₀]
      rfl)
    (by
      rw [SSet.op_δ, show (0 : Fin 3).rev = 2 from rfl, Equiv.apply_symm_apply, τ.d₂]
      rfl)
    (by
      rw [SSet.op_δ, show (1 : Fin 3).rev = 1 from rfl, Equiv.apply_symm_apply, τ.d₁]
      rfl)

/-- Enriched precomposition is contravariantly functorial on composition triangles. -/
theorem homotopyHomPrecompose_comp {X : SSet.{u}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {e₀₁ : Edge x y} {e₁₂ : Edge y z} {e₀₂ : Edge x z}
    (τ : Edge.CompStruct e₀₁ e₁₂ e₀₂) (w : X _⦋0⦌) :
    homotopyHomPrecompose (homotopyEnrichmentEdge e₁₂) (V X w) ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₀₁) (V X w) =
      homotopyHomPrecompose (homotopyEnrichmentEdge e₀₂) (V X w) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have := rightMappingSpace_kanComplex (opObjEquiv.symm w) (opObjEquiv.symm x)
  have hcomp :
      (Q).map (rightMappingSpacePostcompose (opObjEquiv.symm w) (opEdge e₁₂) ≫
        rightMappingSpacePostcompose (opObjEquiv.symm w) (opEdge e₀₁)) =
      (Q).map (rightMappingSpacePostcompose (opObjEquiv.symm w) (opEdge e₀₂)) :=
    (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2
      (nonempty_homotopy_postcompose_comp (opObjEquiv.symm w) (opCompStruct τ))
  rw [Functor.map_comp] at hcomp
  apply (cancel_epi ((reversalIso z w).hom ≫ (rightMappingSpaceHomotopyIso z w).hom)).1
  calc
    ((reversalIso z w).hom ≫ (rightMappingSpaceHomotopyIso z w).hom) ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₁₂) (V X w) ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₀₁) (V X w)
      = ((reversalIso z w).hom ≫ (rightMappingSpaceHomotopyIso z w).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e₁₂) (V X w)) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e₀₁) (V X w) := by
            simp only [Category.assoc]
    _ = (Q).map (rightMappingSpacePostcompose (opObjEquiv.symm w) (opEdge e₁₂)) ≫
          ((reversalIso y w).hom ≫ (rightMappingSpaceHomotopyIso y w).hom ≫
            homotopyHomPrecompose (homotopyEnrichmentEdge e₀₁) (V X w)) := by
            rw [← reversal_postcompose e₁₂ w]
            simp only [Category.assoc]
    _ = ((Q).map (rightMappingSpacePostcompose (opObjEquiv.symm w) (opEdge e₁₂)) ≫
          (Q).map (rightMappingSpacePostcompose (opObjEquiv.symm w) (opEdge e₀₁))) ≫
          (reversalIso x w).hom ≫ (rightMappingSpaceHomotopyIso x w).hom := by
            rw [← reversal_postcompose e₀₁ w]
            simp only [Category.assoc]
    _ = (Q).map (rightMappingSpacePostcompose (opObjEquiv.symm w) (opEdge e₀₂)) ≫
          (reversalIso x w).hom ≫ (rightMappingSpaceHomotopyIso x w).hom := by
            rw [hcomp]
    _ = ((reversalIso z w).hom ≫ (rightMappingSpaceHomotopyIso z w).hom) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e₀₂) (V X w) := by
            rw [reversal_postcompose e₀₂ w]
            simp only [Category.assoc]

/-- Enriched precomposition with a degenerate edge is the identity. -/
theorem homotopyHomPrecompose_id {X : SSet.{u}} [X.Quasicategory] (x w : X _⦋0⦌) :
    homotopyHomPrecompose (homotopyEnrichmentEdge (Edge.id x)) (V X w) = 𝟙 _ := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have := rightMappingSpace_kanComplex (opObjEquiv.symm w) (opObjEquiv.symm x)
  have hopId : opEdge (Edge.id x) = Edge.id (opObjEquiv.symm x) := by
    apply Edge.ext
    rw [HigherToposTheory.opEdge_edge, Edge.id_edge, Edge.id_edge, SSet.op_σ]
    rfl
  have hid : (Q).map (rightMappingSpacePostcompose (opObjEquiv.symm w) (opEdge (Edge.id x))) =
      𝟙 _ := by
    rw [hopId, ← CategoryTheory.Functor.map_id]
    refine (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 ?_
    rw [← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy,
      CategoryTheory.Functor.map_id]
    exact HigherToposTheory.rightMappingSpacePostcompose_id_in_homotopyCategory
      (opObjEquiv.symm w) (opObjEquiv.symm x)
  apply (cancel_epi ((reversalIso x w).hom ≫ (rightMappingSpaceHomotopyIso x w).hom)).1
  have h := reversal_postcompose (Edge.id x) w
  rw [hid, Category.id_comp] at h
  simpa only [Category.assoc, Category.comp_id] using h.symm

/-- Naturality of enriched postcomposition along a map of quasicategories. -/
theorem homotopyHomPostcompose_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (a : X ⟶ Y) (z : X _⦋0⦌) {x y : X _⦋0⦌} (e : Edge x y) :
    homotopyHomMap a (x := z) (y := x) rfl rfl ≫
        homotopyHomPostcompose (V Y (a.app (op ⦋0⦌) z)) (homotopyEnrichmentEdge (e.map a)) =
      homotopyHomPostcompose (V X z) (homotopyEnrichmentEdge e) ≫
        homotopyHomMap a (x := z) (y := y) rfl rfl := by
  have := rightMappingSpace_kanComplex (a.app (op ⦋0⦌) z) (a.app (op ⦋0⦌) y)
  have h : (Q).map (rightMappingSpaceMap a z x ≫
      rightMappingSpacePostcompose (a.app (op ⦋0⦌) z) (e.map a)) =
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

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of enriched precomposition along a map of quasicategories. -/
theorem homotopyHomPrecompose_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (a : X ⟶ Y) {x y : X _⦋0⦌} (e : Edge x y) (z : X _⦋0⦌) :
    homotopyHomPrecompose (homotopyEnrichmentEdge e) (V X z) ≫
        homotopyHomMap a (x := x) (y := z) rfl rfl =
      homotopyHomMap a (x := y) (y := z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (e.map a)) (V Y (a.app (op ⦋0⦌) z)) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : Y.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h := geometricHomOppositeIso_postcompose (c := z) (homotopyEnrichmentEdge (opEdge e))
  have k := geometricHomOppositeIso_postcompose (c := a.app (op ⦋0⦌) z)
    (homotopyEnrichmentEdge (opEdge (e.map a)))
  rw [geometricHomOppositeIso_edge] at h k
  have hop : (opEdge e).map (opFunctor.map a) = opEdge (e.map a) := Edge.ext rfl
  have hpost := homotopyHomPostcompose_map (X := X.op) (Y := Y.op) (opFunctor.map a)
    (opObjEquiv.symm z) (opEdge e)
  rw [hop] at hpost
  change homotopyHomMap (opFunctor.map a) (x := opObjEquiv.symm z) (y := opObjEquiv.symm y)
      rfl rfl ≫
      homotopyHomPostcompose (V Y.op (opObjEquiv.symm (a.app (op ⦋0⦌) z)))
        (homotopyEnrichmentEdge (opEdge (e.map a))) =
    homotopyHomPostcompose (V X.op (opObjEquiv.symm z)) (homotopyEnrichmentEdge (opEdge e)) ≫
      homotopyHomMap (opFunctor.map a) (x := opObjEquiv.symm z) (y := opObjEquiv.symm x)
        rfl rfl at hpost
  apply (cancel_epi (geometricHomOppositeIso y z).hom).1
  rw [← Category.assoc, ← h, Category.assoc, ← geometricHomOppositeIso_naturality,
    ← Category.assoc, ← hpost, Category.assoc, k, ← Category.assoc,
    geometricHomOppositeIso_naturality, Category.assoc]

/-- If every factor of a product of Kan complexes except index `i` is homotopy equivalent to
`Δ[0]`, then the projection onto factor `i` has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_pi_proj {J : Type u} [DecidableEq J]
    {B : J → SSet.{u}} [∀ j, (B j).KanComplex] (i : J)
    (h : ∀ k, k ≠ i → HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from (B k))) :
    HasSimplicialHomotopyInverse (Pi.π B i) := by
  choose g hg₁ hg₂ using fun (k : J) (hk : k ≠ i) ↦ h k hk
  let s : B i ⟶ ∏ᶜ B :=
    Pi.lift fun k ↦ if hk : k = i then eqToHom (congrArg B hk.symm)
      else stdSimplex.isTerminalObj₀.from (B i) ≫ g k hk
  have hsπ_self : s ≫ Pi.π B i = 𝟙 (B i) := by simp [s]
  have hsπ_ne {k : J} (hk : k ≠ i) :
      s ≫ Pi.π B k = stdSimplex.isTerminalObj₀.from (B i) ≫ g k hk := by
    simp [s, hk]
  refine ⟨s, nonempty_homotopy_pi fun k ↦ ?_,
    (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).1 (by rw [hsπ_self])⟩
  rw [Category.id_comp, Category.assoc]
  by_cases hk : k = i
  · subst hk
    rw [hsπ_self, Category.comp_id]
    exact (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).1 rfl
  · rw [hsπ_ne hk, ← Category.assoc]
    have hterm : Pi.π B i ≫ stdSimplex.isTerminalObj₀.from (B i) =
        Pi.π B k ≫ stdSimplex.isTerminalObj₀.from (B k) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hterm, Category.assoc]
    have hhom := LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp
      (Pi.π B k) (hg₁ k hk).some
    rw [Category.comp_id] at hhom
    exact hhom

/-- Rewriting the base morphism parameter of `mappingSpaceOver`. -/
noncomputable def mappingSpaceOverEqToIso {B : Type u} [SmallCategory B]
    {X : SSet.{u}} (p : X ⟶ nerve B) (x y : X _⦋0⦌) {M N : B} {f g : M ⟶ N} (h : f = g) :
    (mappingSpaceOver p x y f : SSet.{u}) ≅ (mappingSpaceOver p x y g : SSet.{u}) :=
  eqToIso (by subst h; rfl)

/-- Rewriting the base morphism parameter of `mappingSpaceOver` preserves its inclusion into the
ambient right mapping space. -/
theorem mappingSpaceOverEqToIso_hom_ι {B : Type u} [SmallCategory B]
    {X : SSet.{u}} (p : X ⟶ nerve B) (x y : X _⦋0⦌) {M N : B} {f g : M ⟶ N} (h : f = g) :
    (mappingSpaceOverEqToIso p x y h).hom ≫ (mappingSpaceOver p x y g).ι =
      (mappingSpaceOver p x y f).ι := by
  subst h
  exact Category.id_comp _

/-- A variant of `exists_ordinary_comparison` where the composite base morphism is specified by an
equality `a ≫ f = h`. -/
theorem exists_ordinary_comparison_eq {B : Type u} [SmallCategory B]
    {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ nerve B} {L M N : B} {x y z : X _⦋0⦌}
    {e : Edge x y} {a : L ⟶ M} (he : EdgeOver p e a) (f : M ⟶ N) {h : L ⟶ N}
    (hw : a ≫ f = h) :
    ∃ θ : (mappingSpaceOver p y z f : SSet.{u}) ⟶ (mappingSpaceOver p x z h : SSet.{u}),
      (Q).map θ ≫ (Q).map (mappingSpaceOver p x z h).ι ≫
          (rightMappingSpaceHomotopyIso x z).hom =
        (Q).map (mappingSpaceOver p y z f).ι ≫ (rightMappingSpaceHomotopyIso y z).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V X z) := by
  subst hw
  obtain ⟨θ₀, hθ₀, -⟩ := exists_ordinary_comparison he f z
  exact ⟨θ₀, hθ₀⟩

/-- A variant of `exists_cocartesianPrecomposition` where the composite base morphism is specified
by an equality `g ≫ f = h`. -/
theorem exists_cocartesianPrecomposition_eq {B : Type u} [SmallCategory B]
    {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ nerve B} {L M N : B} {x x' y : X _⦋0⦌}
    {d : Edge x x'} {g : L ⟶ M} (hd : IsCocartesianLift p d g) (f : M ⟶ N) {h : L ⟶ N}
    (hw : g ≫ f = h) (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    ∃ φ : (mappingSpaceOver p x' y f : SSet.{u}) ⟶ (mappingSpaceOver p x y h : SSet.{u}),
      (Q).map φ ≫ (Q).map (mappingSpaceOver p x y h).ι ≫
          (rightMappingSpaceHomotopyIso x y).hom =
        (Q).map (mappingSpaceOver p x' y f).ι ≫ (rightMappingSpaceHomotopyIso x' y).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge d) (V X y) ∧
      HasSimplicialHomotopyInverse φ := by
  subst hw
  exact exists_cocartesianPrecomposition hd.1 f hy hd.2

/-- Enriched postcomposition and precomposition commute in the geometric homotopy category. -/
theorem homotopyHomPostcompose_precompose_exchange {X : SSet.{u}} [X.Quasicategory]
    {x₀ y₀ z₀ z₁ : X _⦋0⦌} (e : Edge x₀ y₀) (d : Edge z₀ z₁) :
    homotopyHomPostcompose (V X y₀) (homotopyEnrichmentEdge d) ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e) (V X z₁) =
      homotopyHomPrecompose (homotopyEnrichmentEdge e) (V X z₀) ≫
        homotopyHomPostcompose (V X x₀) (homotopyEnrichmentEdge d) :=
  eHom_whisker_exchange _ _ _

/-- Cylinder naturality of `homotopyHomMap` for a simplicial homotopy `W : A ⊗ Δ[1] ⟶ X`. -/
theorem homotopyHomMap_cylinder_naturality {A X : SSet.{u}} [A.Quasicategory] [X.Quasicategory]
    (W : A ⊗ (Δ[1] : SSet.{u}) ⟶ X) (g₀ g₁ : A ⟶ X) (a b : A _⦋0⦌)
    (h₀ : CartesianMonoidalCategory.lift (𝟙 A)
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ W = g₀)
    (h₁ : CartesianMonoidalCategory.lift (𝟙 A)
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ W = g₁)
    (ea : Edge (g₀.app (op ⦋0⦌) a) (g₁.app (op ⦋0⦌) a))
    (eb : Edge (g₀.app (op ⦋0⦌) b) (g₁.app (op ⦋0⦌) b))
    (ha : CartesianMonoidalCategory.lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ W =
      SSet.yonedaEquiv.symm ea.edge)
    (hb : CartesianMonoidalCategory.lift (SSet.const b) (𝟙 (Δ[1] : SSet.{u})) ≫ W =
      SSet.yonedaEquiv.symm eb.edge) :
    homotopyHomMap g₀ (x := a) (y := b) rfl rfl ≫
        homotopyHomPostcompose (V X (g₀.app (op ⦋0⦌) a)) (homotopyEnrichmentEdge eb) =
      homotopyHomMap g₁ (x := a) (y := b) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge ea) (V X (g₁.app (op ⦋0⦌) b)) :=
  HigherToposTheory.homotopyEnrichment_cylinder_naturality W g₀ g₁ a b h₀ h₁ ea eb ha hb

end HigherAlgebra.Quasicategory
