module

public import HigherAlgebra.FinitePointed.Defs
public import HigherAlgebra.Quasicategory.OvercategoryPullback
public import HigherAlgebra.Quasicategory.SpannedCores
public import HigherAlgebra.SimplicialCategory.NerveMappingSpaces
public import HigherAlgebra.SimplicialCategory.TopologicalNerve
public import HigherAlgebra.SimplicialSet.PresheafElements
public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.GraphRectilinear
public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.OpenCoverBorel
public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.RightFibrationGluing
public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.SingularRestriction
public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter1.CoherentRealizationComponents
public import HigherToposTheory.Chapter1.CompactlyGeneratedProducts
public import HigherToposTheory.Chapter1.DiscreteTopologicalCategory
public import HigherToposTheory.Chapter1.EquivalenceCore
public import HigherToposTheory.Chapter1.HomotopyGroupoids
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter1.StrictCoherentDiagrams
public import HigherToposTheory.Chapter1.TopologicalEquivalenceCore
public import HigherToposTheory.Chapter1.TopologicalEquivalences
public import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
public import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
public import HigherToposTheory.Chapter2.NervePointSlicePostcomposition
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.RelativeOvercategories
public import HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening
public import HigherToposTheory.Chapter2.RightMappingComparison
public import HigherToposTheory.Chapter2.SimplicialSubcategoryNerve
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedPresentability
public import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
public import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import all HigherToposTheory.Chapter2.NervePointSlicePostcomposition
import HigherAlgebra.Quasicategory.OvercategoryBaseChange
import HigherAlgebra.SimplicialSet.FibrationBaseChange
import HigherToposTheory.Chapter1.SimplicialNerveFibrations
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import HigherToposTheory.Chapter6.CartesianSectionColimitComparison

/-!
# Topological presheaves, cone categories, and right fibrations over topological nerves

Given a topological category `C` and a topological presheaf `F : TopPresheaf C`, we form the
topological cone category `ConeCat C F` on `Option C` and the right fibration
`overOfPresheaf C F : Over (topologicalNerve C)`.

The projection is a right fibration. The singular complex of each value maps by a weak homotopy
equivalence to the corresponding vertex fiber.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory.TopologicalCategory (discreteSpace)
open HigherAlgebra.CoherentNerve HigherAlgebra.Localization HigherAlgebra.SimplicialCategory
  HigherAlgebra.SimplicialSet
open LeanFormalizations.Quasicategories (rightFibrations vertexFiberMap
  isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Topology

noncomputable section

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-! ### Topological presheaves and the cone apex -/

/-- The empty CGWH space. -/
def emptyCG : CompactlyGeneratedWeakHausdorff.{u} := discreteSpace PEmpty.{u + 1}

/-- A contravariant CGWH-valued presheaf on a topological category `C`. -/
structure TopPresheaf (C : TopologicalCategory.{u, u}) where
  obj : C → CompactlyGeneratedWeakHausdorff.{u}
  act : ∀ A B : C, ((A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ⊗ obj B) ⟶ obj A
  id_act : ∀ A : C,
    (λ_ (obj A)).inv ≫ (eId CompactlyGeneratedWeakHausdorff.{u} A ▷ obj A) ≫ act A A = 𝟙 (obj A)
  comp_act : ∀ A B D : C,
    (α_ (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B)
        (B ⟶[CompactlyGeneratedWeakHausdorff.{u}] D) (obj D)).inv ≫
      (eComp CompactlyGeneratedWeakHausdorff.{u} A B D ▷ obj D) ≫ act A D =
      ((A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ◁ act B D) ≫ act A B

/-- A morphism of topological presheaves lying over a topological functor `Φ : C ⟶ D`. -/
structure TopPresheafMap {C D : TopologicalCategory.{u, u}} (Φ : C ⟶ D)
    (F : TopPresheaf C) (G : TopPresheaf D) where
  app : ∀ A : C, F.obj A ⟶ G.obj (Φ.obj A)
  naturality : ∀ A B : C,
    F.act A B ≫ app A = (Φ.map A B ⊗ₘ app B) ≫ G.act (Φ.obj A) (Φ.obj B)

/-- Identity map of a topological presheaf. -/
def TopPresheafMap.id {C : TopologicalCategory.{u, u}} (F : TopPresheaf C) :
    TopPresheafMap (𝟙 C) F F where
  app A := 𝟙 (F.obj A)
  naturality A B := by
    change F.act A B ≫ 𝟙 (F.obj A) =
      (𝟙 (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ⊗ₘ 𝟙 (F.obj B)) ≫ F.act A B
    rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- Composition of topological presheaf maps. -/
def TopPresheafMap.comp {C D E : TopologicalCategory.{u, u}}
    {Φ : C ⟶ D} {Ψ : D ⟶ E} {F : TopPresheaf C} {G : TopPresheaf D} {H : TopPresheaf E}
    (τ : TopPresheafMap Φ F G) (υ : TopPresheafMap Ψ G H) :
    TopPresheafMap (Φ ≫ Ψ) F H where
  app A := τ.app A ≫ υ.app (Φ.obj A)
  naturality A B := by
    change F.act A B ≫ (τ.app A ≫ υ.app (Φ.obj A)) =
      ((Φ.map A B ≫ Ψ.map (Φ.obj A) (Φ.obj B)) ⊗ₘ (τ.app B ≫ υ.app (Φ.obj B))) ≫
        H.act (Ψ.obj (Φ.obj A)) (Ψ.obj (Φ.obj B))
    rw [← Category.assoc, τ.naturality A B, Category.assoc, υ.naturality (Φ.obj A) (Φ.obj B),
      ← Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]

/-- Elimination morphism out of `emptyCG ⊗ X`. -/
def emptyTensorElimLeft {X Y : CompactlyGeneratedWeakHausdorff.{u}} :
    emptyCG.{u} ⊗ X ⟶ Y :=
  cgHom (X := emptyCG.{u} ⊗ X) (Y := Y)
    ⟨fun p ↦ PEmpty.elim p.1,
      continuous_def.2 fun _ _ ↦ by
        convert isOpen_univ
        ext p
        exact PEmpty.elim p.1⟩

/-- Elimination morphism out of `X ⊗ emptyCG`. -/
def emptyTensorElimRight {X Y : CompactlyGeneratedWeakHausdorff.{u}} :
    X ⊗ emptyCG.{u} ⟶ Y :=
  cgHom (X := X ⊗ emptyCG.{u}) (Y := Y)
    ⟨fun p ↦ PEmpty.elim p.2,
      continuous_def.2 fun _ _ ↦ by
        convert isOpen_univ
        ext p
        exact PEmpty.elim p.2⟩

/-- The topological cone category `ConeCat C F` obtained by adjoining a terminal-like cone vertex
`none` with `Hom(some A, none) = F.obj A`, `Hom(none, none) = 𝟙_ CG`, and `Hom(none, some B) = ∅`. -/
def ConeCat (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) : TopologicalCategory.{u, u} where
  Obj := Option C
  enrichment :=
    { Hom := fun x y ↦ match x, y with
        | some A, some B => A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B
        | some A, none => F.obj A
        | none, none => 𝟙_ CompactlyGeneratedWeakHausdorff.{u}
        | none, some _ => emptyCG.{u}
      id := fun x ↦ match x with
        | some A => eId CompactlyGeneratedWeakHausdorff.{u} A
        | none => 𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff.{u})
      comp := fun x y z ↦ match x, y, z with
        | some A, some B, some D => eComp CompactlyGeneratedWeakHausdorff.{u} A B D
        | some A, some B, none => F.act A B
        | some A, none, none => (ρ_ (F.obj A)).hom
        | none, none, none => (λ_ (𝟙_ CompactlyGeneratedWeakHausdorff.{u})).hom
        | some _, none, some _ => emptyTensorElimRight
        | none, some _, some _ => emptyTensorElimLeft
        | none, some _, none => emptyTensorElimLeft
        | none, none, some _ => emptyTensorElimRight
      id_comp := fun x y ↦ match x, y with
        | some A, some B => e_id_comp CompactlyGeneratedWeakHausdorff.{u} A B
        | some A, none => by
            simpa only [Category.assoc] using F.id_act A
        | none, none =>
            Limits.IsTerminal.hom_ext CartesianMonoidalCategory.isTerminalTensorUnit _ _
        | none, some B => by
            apply cgHom_ext; intro p; exact PEmpty.elim p
      comp_id := fun x y ↦ match x, y with
        | some A, some B => e_comp_id CompactlyGeneratedWeakHausdorff.{u} A B
        | some A, none => by
            dsimp only
            simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
        | none, none =>
            Limits.IsTerminal.hom_ext CartesianMonoidalCategory.isTerminalTensorUnit _ _
        | none, some B => by
            apply cgHom_ext; intro p; exact PEmpty.elim p
      assoc := fun w x y z ↦ match w, x, y, z with
        | some A, some B, some D, some E => e_assoc CompactlyGeneratedWeakHausdorff.{u} A B D E
        | some A, some B, some D, none => by
            simpa only [Category.assoc] using F.comp_act A B D
        | some A, some B, none, none => by
            dsimp only
            rw [MonoidalCategory.rightUnitor_naturality, ← Category.assoc]
            congr 1
            apply CartesianMonoidalCategory.hom_ext <;> simp
        | some A, none, none, none => by
            dsimp only
            rw [← Category.assoc]
            congr 1
            rw [Iso.inv_comp_eq]
            exact (MonoidalCategory.triangle (F.obj A) (𝟙_ CompactlyGeneratedWeakHausdorff.{u})).symm
        | none, none, none, none =>
            Limits.IsTerminal.hom_ext CartesianMonoidalCategory.isTerminalTensorUnit _ _
        | some _, some _, none, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.2
        | some _, none, some _, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.1
        | some _, none, some _, none => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.1
        | some _, none, none, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.2
        | none, some _, some _, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.1
        | none, some _, some _, none => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.1
        | none, some _, none, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.1
        | none, some _, none, none => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.1
        | none, none, some _, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.1
        | none, none, some _, none => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.1
        | none, none, none, some _ => by
            apply cgHom_ext; intro p; exact PEmpty.elim p.2.2 }

/-- The cone apex object `none` of `ConeCat C F`. -/
def coneNone (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) : (ConeCat C F).Obj :=
  Option.none

/-- The embedded object `some A` of `ConeCat C F`. -/
def coneSome (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A : C) : (ConeCat C F).Obj :=
  Option.some A

/-- The canonical inclusion `C ⟶ ConeCat C F`. -/
def coneIncl (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) : C ⟶ ConeCat C F where
  obj A := coneSome C F A
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp A B D := by
    change eComp CompactlyGeneratedWeakHausdorff.{u} A B D ≫ 𝟙 _ =
      (𝟙 (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ⊗ₘ
        𝟙 (B ⟶[CompactlyGeneratedWeakHausdorff.{u}] D)) ≫
        eComp CompactlyGeneratedWeakHausdorff.{u} A B D
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- Functoriality of `ConeCat` for a presheaf morphism `τ : TopPresheafMap Φ F G`. -/
def coneMap {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D} {F : TopPresheaf C} {G : TopPresheaf D}
    (τ : TopPresheafMap Φ F G) : ConeCat C F ⟶ ConeCat D G where
  obj x := match x with
    | Option.some A => coneSome D G (Φ.obj A)
    | Option.none => coneNone D G
  map x y := match x, y with
    | some A, some B => Φ.map A B
    | some A, none => τ.app A
    | none, none => 𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff.{u})
    | none, some _ => 𝟙 emptyCG.{u}
  map_id x := match x with
    | some A => Φ.map_id A
    | none => Category.comp_id _
  map_comp x y z := match x, y, z with
    | some A, some B, some E => Φ.map_comp A B E
    | some A, some B, none => τ.naturality A B
    | some A, none, none => by
        change (ρ_ (F.obj A)).hom ≫ τ.app A =
          (τ.app A ⊗ₘ 𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff.{u})) ≫ (ρ_ (G.obj (Φ.obj A))).hom
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
          MonoidalCategory.rightUnitor_naturality]
    | none, none, none =>
        Limits.IsTerminal.hom_ext CartesianMonoidalCategory.isTerminalTensorUnit _ _
    | some _, none, some _ => by apply cgHom_ext; intro p; exact PEmpty.elim p.2
    | none, some _, some _ => by apply cgHom_ext; intro p; exact PEmpty.elim p.1
    | none, some _, none => by apply cgHom_ext; intro p; exact PEmpty.elim p.1
    | none, none, some _ => by apply cgHom_ext; intro p; exact PEmpty.elim p.2

private theorem coneIncl_comp_coneMap {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    coneIncl C F ≫ coneMap τ = Φ ≫ coneIncl D G := by
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ ↦ rfl) fun A B ↦ ?_
  change (𝟙 _ ≫ Φ.map A B) ≫ eqToHom rfl = Φ.map A B ≫ 𝟙 _
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem coneMap_id {C : TopologicalCategory.{u, u}} (F : TopPresheaf C) :
    coneMap (TopPresheafMap.id F) = 𝟙 (ConeCat C F) := by
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u}
    (fun x ↦ by cases x <;> rfl) fun x y ↦ ?_
  cases x <;> cases y
  · change 𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff.{u}) ≫ eqToHom rfl = 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]
  · change 𝟙 emptyCG.{u} ≫ eqToHom rfl = 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]
  · change 𝟙 (F.obj _) ≫ eqToHom rfl = 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]
  · change 𝟙 _ ≫ eqToHom rfl = 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]

private theorem coneMap_comp {C D E : TopologicalCategory.{u, u}} {Φ : C ⟶ D} {Ψ : D ⟶ E}
    {F : TopPresheaf C} {G : TopPresheaf D} {H : TopPresheaf E}
    (τ : TopPresheafMap Φ F G) (υ : TopPresheafMap Ψ G H) :
    coneMap (τ.comp υ) = coneMap τ ≫ coneMap υ := by
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u}
    (fun x ↦ by cases x <;> rfl) fun x y ↦ ?_
  cases x <;> cases y
  · change 𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff.{u}) ≫ eqToHom rfl = 𝟙 _ ≫ 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]
  · change 𝟙 emptyCG.{u} ≫ eqToHom rfl = 𝟙 _ ≫ 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]
  · change (τ.app _ ≫ υ.app _) ≫ eqToHom rfl = τ.app _ ≫ υ.app _
    simp only [eqToHom_refl, Category.comp_id]
  · change (Φ.map _ _ ≫ Ψ.map _ _) ≫ eqToHom rfl = Φ.map _ _ ≫ Ψ.map _ _
    simp only [eqToHom_refl, Category.comp_id]

/-! ### The right fibration `overOfPresheaf C F` -/

/-- The vertex of `topologicalNerve C` corresponding to an object `A : C`. -/
def topNerveVertex (C : TopologicalCategory.{u, u}) (A : C) : (topologicalNerve C) _⦋0⦌ :=
  (coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} (singularEnrichment C))).symm A

/-- Action of `topologicalNerveMap Φ` on 0-simplices of `topologicalNerve C`. -/
theorem topNerveMap_vertex {C D : TopologicalCategory.{u, u}} (Φ : C ⟶ D) (A : C) :
    (topologicalNerveMap Φ).app (op ⦋0⦌) (topNerveVertex C A) = topNerveVertex D (Φ.obj A) := by
  let SC := EnrichedCat.of SSet.{u} (singularEnrichment C)
  let SD := EnrichedCat.of SSet.{u} (singularEnrichment D)
  let SΦ : SC ⟶ SD := cgSingularEnrichmentFunctor.{u}.map Φ
  apply (coherentNerveVertexEquiv SD).injective
  refine (coherentNerveVertexEquiv_naturality SΦ (topNerveVertex C A)).trans ?_
  exact (congrArg SΦ.obj (Equiv.apply_symm_apply (coherentNerveVertexEquiv SC) A)).trans
    (Equiv.apply_symm_apply (coherentNerveVertexEquiv SD) (Φ.obj A)).symm

/-- The apex vertex `none` of `topologicalNerve (ConeCat C F)`. -/
def coneApex (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) :
    (topologicalNerve (ConeCat C F)) _⦋0⦌ :=
  topNerveVertex (ConeCat C F) (coneNone C F)

/-- The overcategory of `topologicalNerve (ConeCat C F)` over the cone apex `none`. -/
abbrev overConeApex (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) : SSet.{u} :=
  simplicialOvercategory (SSet.const (coneApex C F) :
    (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))

/-- The right fibration over `topologicalNerve C` classified by a topological presheaf `F`. -/
abbrev overOfPresheaf (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) :
    Over (topologicalNerve C) :=
  Over.mk (pullback.snd
    (simplicialOvercategoryProjection (SSet.const (coneApex C F) :
      (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)))
    (topologicalNerveMap (coneIncl C F)))

/-- `overOfPresheaf C F` is a right fibration over `topologicalNerve C`. -/
theorem rightFibrations_overOfPresheaf (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) :
    rightFibrations (overOfPresheaf C F).hom := by
  have : (topologicalNerve (ConeCat C F)).Quasicategory :=
    topologicalNerve_quasicategory (ConeCat C F)
  have hproj : rightFibrations (simplicialOvercategoryProjection
      (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))) :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection _)
  exact rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hproj

/-- The map on `overConeApex` induced by a presheaf map `τ : TopPresheafMap Φ F G`. -/
def overConeApexMap {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    overConeApex C F ⟶ overConeApex D G :=
  simplicialOvercategoryPostcomp
      (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
      (topologicalNerveMap (coneMap τ)) ≫
    (eqToIso (congrArg simplicialOvercategory
      (show (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) ≫
          topologicalNerveMap (coneMap τ) =
          SSet.const (coneApex D G) from
        (SSet.const_comp (coneApex C F) (topologicalNerveMap (coneMap τ))).trans
          (congrArg SSet.const (topNerveMap_vertex (coneMap τ) (coneNone C F)))))).hom

private theorem overConeApexMap_proj {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    overConeApexMap τ ≫ simplicialOvercategoryProjection
        (SSet.const (coneApex D G) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G)) =
      simplicialOvercategoryProjection
        (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) ≫
        topologicalNerveMap (coneMap τ) := by
  unfold overConeApexMap
  let p := (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
  let q := topologicalNerveMap (coneMap τ)
  let r := (SSet.const (coneApex D G) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))
  have hpr : p ≫ q = r :=
    (SSet.const_comp (coneApex C F) q).trans
      (congrArg SSet.const (topNerveMap_vertex (coneMap τ) (coneNone C F)))
  have haux : ∀ (r' : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G)) (h : p ≫ q = r'),
      (eqToIso (congrArg simplicialOvercategory h)).hom ≫ simplicialOvercategoryProjection r' =
        simplicialOvercategoryProjection (p ≫ q) := by
    rintro _ rfl
    exact Category.id_comp _
  rw [Category.assoc, haux r hpr]
  exact simplicialOvercategoryPostcomp_projection p q

/-- The map on total spaces of `overOfPresheaf` induced by a presheaf map `τ : TopPresheafMap Φ F G`. -/
def overOfPresheafMap {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    (overOfPresheaf C F).left ⟶ (overOfPresheaf D G).left :=
  pullback.lift
    (pullback.fst _ _ ≫ overConeApexMap τ)
    (pullback.snd _ _ ≫ topologicalNerveMap Φ)
    (by
      have hnat : topologicalNerveMap (coneIncl C F) ≫ topologicalNerveMap (coneMap τ) =
          topologicalNerveMap Φ ≫ topologicalNerveMap (coneIncl D G) := by
        change topologicalNerveFunctor.map (coneIncl C F) ≫ topologicalNerveFunctor.map (coneMap τ) =
          topologicalNerveFunctor.map Φ ≫ topologicalNerveFunctor.map (coneIncl D G)
        rw [← topologicalNerveFunctor.map_comp, ← topologicalNerveFunctor.map_comp,
          coneIncl_comp_coneMap τ]
      rw [Category.assoc, overConeApexMap_proj, ← Category.assoc, pullback.condition,
        Category.assoc, hnat, Category.assoc])

/-- Base projection compatibility for `overOfPresheafMap τ` over `topologicalNerveMap Φ`. -/
@[simp]
theorem overOfPresheafMap_w {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    overOfPresheafMap τ ≫ (overOfPresheaf D G).hom =
      (overOfPresheaf C F).hom ≫ topologicalNerveMap Φ :=
  pullback.lift_snd _ _ _

private theorem simplicialOvercategoryPostcomp_comp_eqToIso {K A B : SSet.{u}}
    (pA : K ⟶ A) (pB : K ⟶ B) (q : A ⟶ B) (hp : pA ≫ q = pB) :
    simplicialOvercategoryPostcomp pA q ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom =
      HigherAlgebra.Quasicategory.overcategoryMap hp := by
  subst hp
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
  exact (HigherAlgebra.Quasicategory.overcategoryMap_eq_postcomp pA q).symm

private theorem overConeApexMap_eq {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    overConeApexMap τ =
      HigherAlgebra.Quasicategory.overcategoryMap
        (show (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) ≫
            topologicalNerveMap (coneMap τ) =
            SSet.const (coneApex D G) from
          (SSet.const_comp (coneApex C F) (topologicalNerveMap (coneMap τ))).trans
            (congrArg SSet.const (topNerveMap_vertex (coneMap τ) (coneNone C F)))) :=
  simplicialOvercategoryPostcomp_comp_eqToIso _ _ _ _

private theorem overOfPresheafMap_id {C : TopologicalCategory.{u, u}} (F : TopPresheaf C) :
    overOfPresheafMap (TopPresheafMap.id F) = 𝟙 (overOfPresheaf C F).left := by
  apply pullback.hom_ext
  · rw [overOfPresheafMap, pullback.lift_fst, Category.id_comp]
    have hcone : overConeApexMap (TopPresheafMap.id F) = 𝟙 (overConeApex C F) := by
      rw [overConeApexMap_eq]
      unfold HigherAlgebra.Quasicategory.overcategoryMap
      have h1 : topologicalNerveMap (coneMap (TopPresheafMap.id F)) = 𝟙 _ := by
        rw [coneMap_id]
        exact topologicalNerveFunctor.map_id _
      have hu : Under.homMk
          (U := Under.mk (SSet.const (coneApex C F) :
            (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)))
          (V := Under.mk (SSet.const (coneApex C F) :
            (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)))
          (topologicalNerveMap (coneMap (TopPresheafMap.id F)))
          ((SSet.const_comp (coneApex C F) (topologicalNerveMap (coneMap (TopPresheafMap.id F)))).trans
            (congrArg SSet.const (topNerveMap_vertex (coneMap (TopPresheafMap.id F)) (coneNone C F)))) =
          𝟙 _ := by
        ext1
        exact h1
      rw [hu, CategoryTheory.Functor.map_id]
      exact CategoryTheory.Functor.whiskerLeft_id _
    rw [hcone, Category.comp_id]
  · rw [overOfPresheafMap, pullback.lift_snd, Category.id_comp]
    have h1 : topologicalNerveMap (𝟙 C) = 𝟙 _ := topologicalNerveFunctor.map_id C
    rw [h1, Category.comp_id]

/-- Functoriality of `overOfPresheafMap` with respect to composition of topological presheaf maps. -/
theorem overOfPresheafMap_comp {C D E : TopologicalCategory.{u, u}} {Φ : C ⟶ D} {Ψ : D ⟶ E}
    {F : TopPresheaf C} {G : TopPresheaf D} {H : TopPresheaf E}
    (τ : TopPresheafMap Φ F G) (υ : TopPresheafMap Ψ G H) :
    overOfPresheafMap (τ.comp υ) = overOfPresheafMap τ ≫ overOfPresheafMap υ := by
  apply pullback.hom_ext
  · simp only [overOfPresheafMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    congr 1
    rw [overConeApexMap_eq, overConeApexMap_eq, overConeApexMap_eq,
      HigherAlgebra.Quasicategory.overcategoryMap_comp]
    unfold HigherAlgebra.Quasicategory.overcategoryMap
    congr 2
    ext1
    change topologicalNerveFunctor.map (coneMap (τ.comp υ)) =
      topologicalNerveFunctor.map (coneMap τ) ≫ topologicalNerveFunctor.map (coneMap υ)
    rw [coneMap_comp, topologicalNerveFunctor.map_comp]
  · simp only [overOfPresheafMap, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    congr 1
    change topologicalNerveFunctor.map (Φ ≫ Ψ) =
      topologicalNerveFunctor.map Φ ≫ topologicalNerveFunctor.map Ψ
    exact topologicalNerveFunctor.map_comp Φ Ψ

/-- Congruence rule for `overOfPresheafMap` across equal base functors and component maps. -/
theorem overOfPresheafMap_congr {C D : TopologicalCategory.{u, u}} {Φ₁ Φ₂ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D}
    (τ₁ : TopPresheafMap Φ₁ F G) (τ₂ : TopPresheafMap Φ₂ F G)
    (hΦ : Φ₁ = Φ₂)
    (happ : ∀ A : C, τ₁.app A = τ₂.app A ≫ eqToHom (by rw [hΦ])) :
    overOfPresheafMap τ₁ = overOfPresheafMap τ₂ := by
  subst hΦ
  have hτ : τ₁ = τ₂ := by
    cases τ₁; cases τ₂
    congr 1
    funext A
    simpa using happ A
  subst hτ
  rfl

/-- A morphism in `Over (topologicalNerve C)` induced by a presheaf map over `𝟙 C`. -/
def overOfPresheafHom {C : TopologicalCategory.{u, u}} {F G : TopPresheaf C}
    (τ : TopPresheafMap (𝟙 C) F G) : overOfPresheaf C F ⟶ overOfPresheaf C G :=
  Over.homMk (overOfPresheafMap τ) (by
    rw [overOfPresheafMap_w]
    have h1 : topologicalNerveMap (𝟙 C) = 𝟙 _ := topologicalNerveFunctor.map_id C
    rw [h1, Category.comp_id])

/-! ### Vertex fiber comparison `cgSingular.obj (F.obj A) ⟶ vertexFiber` -/

/-- Pullback pasting isomorphism identifying the vertex fiber of `overOfPresheaf C F` over `A` with
the vertex fiber of `overConeApex C F` over `some A`. -/
def presheafFiberIsoApexFiber (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A : C) :
    pullback (overOfPresheaf C F).hom
        (SSet.const (topNerveVertex C A) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C) ≅
      pullback
        (simplicialOvercategoryProjection
          (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)))
        (SSet.const (topNerveVertex (ConeCat C F) (coneSome C F A)) :
          (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) :=
  let proj := simplicialOvercategoryProjection
    (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
  let incl := topologicalNerveMap (coneIncl C F)
  let vA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C := SSet.const (topNerveVertex C A)
  let vSomeA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F) :=
    SSet.const (topNerveVertex (ConeCat C F) (coneSome C F A))
  have hcomp : vA ≫ incl = vSomeA :=
    (SSet.const_comp (topNerveVertex C A) incl).trans
      (congrArg SSet.const (topNerveMap_vertex (coneIncl C F) A))
  { hom := pullback.lift
      (pullback.fst (overOfPresheaf C F).hom vA ≫ pullback.fst proj incl)
      (pullback.snd (overOfPresheaf C F).hom vA)
      (by
        dsimp only [overOfPresheaf, Over.mk_hom]
        rw [Category.assoc, pullback.condition, ← Category.assoc,
          pullback.condition (f := pullback.snd proj incl) (g := vA),
          Category.assoc, hcomp])
    inv := pullback.lift
      (pullback.lift (pullback.fst proj vSomeA) (pullback.snd proj vSomeA ≫ vA)
        (by rw [Category.assoc, hcomp]; exact pullback.condition))
      (pullback.snd proj vSomeA)
      (pullback.lift_snd _ _ _)
    hom_inv_id := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · dsimp only [proj, incl, vA, vSomeA]
          simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
        · dsimp only [proj, incl, vA, vSomeA]
          simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, Category.id_comp]
          exact (pullback.condition (f := (overOfPresheaf C F).hom)
            (g := SSet.const (topNerveVertex C A))).symm
      · dsimp only [proj, incl, vA, vSomeA]
        simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
    inv_hom_id := by
      apply pullback.hom_ext
      · dsimp only [proj, incl, vA, vSomeA]
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
      · dsimp only [proj, incl, vA, vSomeA]
        simp only [Category.assoc, pullback.lift_snd, Category.id_comp] }

/-- The canonical comparison map from `cgSingular.obj (F.obj A)` to the vertex fiber of
`overOfPresheaf C F` over `A : C`. -/
def presheafFiberComparison (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A : C) :
    cgSingular.obj (F.obj A) ⟶
      pullback (overOfPresheaf C F).hom
        (SSet.const (topNerveVertex C A) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C) :=
  let SC := EnrichedCat.of SSet.{u} (singularEnrichment (ConeCat C F))
  let vSomeA : (simplicialNerveFunctor.obj SC) _⦋0⦌ := topNerveVertex (ConeCat C F) (coneSome C F A)
  let vNone : (simplicialNerveFunctor.obj SC) _⦋0⦌ := coneApex C F
  let h1 : coherentNerveVertexEquiv SC vSomeA = coneSome C F A := Equiv.apply_symm_apply _ _
  let h2 : coherentNerveVertexEquiv SC vNone = coneNone C F := Equiv.apply_symm_apply _ _
  let eqHom : cgSingular.obj (F.obj A) ≅
      (coherentNerveVertexEquiv SC vSomeA ⟶[SSet.{u}] coherentNerveVertexEquiv SC vNone) :=
    eqToIso (by rw [h1, h2]; rfl)
  eqHom.hom ≫
    homToRightMappingSpace (C := SC) vSomeA vNone ≫
    (presheafFiberIsoApexFiber C F A).inv

/-- `presheafFiberComparison C F A` is a weak homotopy equivalence of simplicial sets. -/
theorem simplicialGeometricWeakEquivalences_presheafFiberComparison
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A : C) :
    simplicialGeometricWeakEquivalences (presheafFiberComparison C F A) := by
  let SC := EnrichedCat.of SSet.{u} (singularEnrichment (ConeCat C F))
  let vSomeA : (simplicialNerveFunctor.obj SC) _⦋0⦌ := topNerveVertex (ConeCat C F) (coneSome C F A)
  let vNone : (simplicialNerveFunctor.obj SC) _⦋0⦌ := coneApex C F
  have : (simplicialNerveFunctor.obj SC).Quasicategory :=
    topologicalNerve_quasicategory (ConeCat C F)
  have : (coherentNerveVertexEquiv SC vSomeA ⟶[SSet.{u}] coherentNerveVertexEquiv SC vNone).KanComplex :=
    singularEnrichmentHom_kanComplex (ConeCat C F) _ _
  have : (HigherToposTheory.rightMappingSpace vSomeA vNone).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex vSomeA vNone
  have hhtpy := hasSimplicialHomotopyInverse_homToRightMappingSpace (C := SC) vSomeA vNone
  have hwe_hom : simplicialGeometricWeakEquivalences (homToRightMappingSpace (C := SC) vSomeA vNone) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hhtpy)
  let : IsIso (presheafFiberIsoApexFiber C F A).inv := Iso.isIso_inv _
  unfold presheafFiberComparison
  refine simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) ?_
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hwe_hom
    (simplicialGeometricWeakEquivalences.of_isIso (presheafFiberIsoApexFiber C F A).inv)

private theorem rightMappingMap_fst {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    rightMappingSpaceMap f x y ≫ pullback.fst
        (simplicialOvercategoryProjection
          (SSet.const (f.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ Y))
        (SSet.const (f.app (op ⦋0⦌) x)) =
      pullback.fst
          (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
          (SSet.const x) ≫ HigherAlgebra.Quasicategory.overcategoryMap (SSet.const_comp y f) := by
  apply (simplicialOvercategoryHomEquiv
    (SSet.const (f.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ Y) _).injective
  apply Subtype.ext
  have h := rightMappingSpaceMap_homEquiv f x y (𝟙 _)
  rw [Category.id_comp, rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val,
    rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val, Category.id_comp] at h
  rw [HigherAlgebra.Quasicategory.overcategoryMap_extension]
  exact h

private theorem transported_rightMappingMap_fst {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌)
    {x' y' : Y _⦋0⦌} (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    rightMappingSpaceMap f x y ≫ (eqToIso (by rw [hx, hy]) :
      HigherToposTheory.rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) ≅
        HigherToposTheory.rightMappingSpace x' y').hom ≫
        pullback.fst (simplicialOvercategoryProjection (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ Y))
          (SSet.const x') =
      pullback.fst (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
        (SSet.const x) ≫ (HigherAlgebra.Quasicategory.overcategoryMap
          ((SSet.const_comp y f).trans (congrArg SSet.const hy))) := by
  subst x'
  subst y'
  rw [eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact rightMappingMap_fst f x y

private theorem presheafFiberComparison_toCone {C : TopologicalCategory.{u, u}}
    (F : TopPresheaf C) (A : C) :
    presheafFiberComparison C F A ≫
        pullback.fst (overOfPresheaf C F).hom (SSet.const (topNerveVertex C A)) ≫
        pullback.fst
          (simplicialOvercategoryProjection (SSet.const (coneApex C F) :
            (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))) (topologicalNerveMap (coneIncl C F)) =
      (eqToIso (show cgSingular.obj (F.obj A) =
          (coherentNerveVertexEquiv (cgSingularEnrichmentFunctor.obj (ConeCat C F))
              (topNerveVertex (ConeCat C F) (coneSome C F A)) ⟶[SSet.{u}]
            coherentNerveVertexEquiv (cgSingularEnrichmentFunctor.obj (ConeCat C F)) (coneApex C F))
        from by
          rw [show coherentNerveVertexEquiv (cgSingularEnrichmentFunctor.obj (ConeCat C F))
              (topNerveVertex (ConeCat C F) (coneSome C F A)) = coneSome C F A from
            Equiv.apply_symm_apply _ _,
            show coherentNerveVertexEquiv (cgSingularEnrichmentFunctor.obj (ConeCat C F))
              (coneApex C F) = coneNone C F from Equiv.apply_symm_apply _ _]
          rfl)).hom ≫
        homToRightMappingSpace (C := cgSingularEnrichmentFunctor.obj (ConeCat C F))
          (topNerveVertex (ConeCat C F) (coneSome C F A)) (coneApex C F) ≫
        pullback.fst (simplicialOvercategoryProjection (SSet.const (coneApex C F) :
          (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)))
          (SSet.const (topNerveVertex (ConeCat C F) (coneSome C F A))) := by
  let proj := simplicialOvercategoryProjection
    (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
  let incl := topologicalNerveMap (coneIncl C F)
  let vA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C := SSet.const (topNerveVertex C A)
  let vSomeA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F) :=
    SSet.const (topNerveVertex (ConeCat C F) (coneSome C F A))
  have h : (presheafFiberIsoApexFiber C F A).inv ≫
      pullback.fst (pullback.snd proj incl) vA ≫ pullback.fst proj incl =
        pullback.fst proj vSomeA := by
    dsimp only [presheafFiberIsoApexFiber]
    erw [pullback.lift_fst_assoc, pullback.lift_fst]
  let SC := cgSingularEnrichmentFunctor.{u}.obj (ConeCat C F)
  let x := topNerveVertex (ConeCat C F) (coneSome C F A)
  let y := coneApex C F
  let e : cgSingular.obj (F.obj A) ≅
      (coherentNerveVertexEquiv SC x ⟶[SSet.{u}] coherentNerveVertexEquiv SC y) :=
    eqToIso (by
      rw [show coherentNerveVertexEquiv SC x = coneSome C F A from Equiv.apply_symm_apply _ _,
        show coherentNerveVertexEquiv SC y = coneNone C F from Equiv.apply_symm_apply _ _]
      rfl)
  let k := homToRightMappingSpace (C := SC) x y
  change (e.hom ≫ (k ≫ (presheafFiberIsoApexFiber C F A).inv)) ≫
      pullback.fst (pullback.snd proj incl) vA ≫ pullback.fst proj incl =
      e.hom ≫ k ≫ pullback.fst proj vSomeA
  exact (Category.assoc e.hom (k ≫ (presheafFiberIsoApexFiber C F A).inv)
      (pullback.fst (pullback.snd proj incl) vA ≫ pullback.fst proj incl)).trans
    ((congrArg (e.hom ≫ ·) (Category.assoc k (presheafFiberIsoApexFiber C F A).inv
        (pullback.fst (pullback.snd proj incl) vA ≫ pullback.fst proj incl))).trans
      (congrArg (fun g ↦ e.hom ≫ k ≫ g) h))

set_option backward.isDefEq.respectTransparency false in
private theorem transport_homMap {B D : SmallSimplicialCategory.{u}} (H : B ⟶ D)
    {a b a₀ b₀ : B} {c d c₀ d₀ : D}
    (ha : a = a₀) (hb : b = b₀) (hc : c = c₀) (hd : d = d₀)
    (h₁ : H.obj a = c) (h₂ : H.obj b = d)
    (h₁₀ : H.obj a₀ = c₀) (h₂₀ : H.obj b₀ = d₀) :
    (eqToIso (by rw [ha, hb]) : (a₀ ⟶[SSet.{u}] b₀) ≅ (a ⟶[SSet.{u}] b)).hom ≫
        LeanFormalizations.Quasicategories.RightMappingComparison.homMap H h₁ h₂ =
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap H h₁₀ h₂₀ ≫
        (eqToIso (by rw [hc, hd]) : (c₀ ⟶[SSet.{u}] d₀) ≅ (c ⟶[SSet.{u}] d)).hom := by
  subst a
  subst b
  subst c
  subst d
  erw [eqToIso_refl, Iso.refl_hom, Category.id_comp]

private def fiberToConeSlice {C : TopologicalCategory.{u, u}} (F : TopPresheaf C) (A : C) :
    cgSingular.obj (F.obj A) ⟶ overConeApex C F :=
  presheafFiberComparison C F A ≫
    pullback.fst (overOfPresheaf C F).hom (SSet.const (topNerveVertex C A)) ≫
    pullback.fst (simplicialOvercategoryProjection (SSet.const (coneApex C F) :
      (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))) (topologicalNerveMap (coneIncl C F))

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coneApexRightMapping_naturality {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) (A : C) :
    fiberToConeSlice F A ≫ overConeApexMap τ =
      cgSingular.map (τ.app A) ≫ fiberToConeSlice G (Φ.obj A) := by
  let SC := cgSingularEnrichmentFunctor.{u}.obj (ConeCat C F)
  let SD := cgSingularEnrichmentFunctor.{u}.obj (ConeCat D G)
  let SΦ : SC ⟶ SD := cgSingularEnrichmentFunctor.{u}.map (coneMap τ)
  let f := topologicalNerveMap (coneMap τ)
  let x := topNerveVertex (ConeCat C F) (coneSome C F A)
  let y := coneApex C F
  let x' := topNerveVertex (ConeCat D G) (coneSome D G (Φ.obj A))
  let y' := coneApex D G
  let hx : f.app (op ⦋0⦌) x = x' := topNerveMap_vertex (coneMap τ) (coneSome C F A)
  let hy : f.app (op ⦋0⦌) y = y' := topNerveMap_vertex (coneMap τ) (coneNone C F)
  let h₁ : coherentNerveVertexEquiv SC x = coneSome C F A := Equiv.apply_symm_apply _ _
  let h₂ : coherentNerveVertexEquiv SC y = coneNone C F := Equiv.apply_symm_apply _ _
  let h₁' : coherentNerveVertexEquiv SD x' = coneSome D G (Φ.obj A) := Equiv.apply_symm_apply _ _
  let h₂' : coherentNerveVertexEquiv SD y' = coneNone D G := Equiv.apply_symm_apply _ _
  let i : cgSingular.obj (F.obj A) ≅
      (coherentNerveVertexEquiv SC x ⟶[SSet.{u}] coherentNerveVertexEquiv SC y) :=
    eqToIso (by rw [h₁, h₂]; rfl)
  let i' : cgSingular.obj (G.obj (Φ.obj A)) ≅
      (coherentNerveVertexEquiv SD x' ⟶[SSet.{u}] coherentNerveVertexEquiv SD y') :=
    eqToIso (by rw [h₁', h₂']; rfl)
  have e : i.hom ≫ homToRightMappingSpace (C := SC) x y ≫
        rightMappingSpaceMap f x y ≫ (eqToIso (by rw [hx, hy]) :
          HigherToposTheory.rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) ≅
            HigherToposTheory.rightMappingSpace x' y').hom =
      cgSingular.map (τ.app A) ≫ i'.hom ≫ homToRightMappingSpace (C := SD) x' y' := by
    have hn := homToRightMappingSpace_naturality SΦ x y
    change homToRightMappingSpace (C := SC) x y ≫ rightMappingSpaceMap f x y =
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap SΦ
          (coherentNerveVertexEquiv_naturality SΦ x).symm
          (coherentNerveVertexEquiv_naturality SΦ y).symm ≫
        homToRightMappingSpace (C := SD) (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) at hn
    erw [← Category.assoc (homToRightMappingSpace (C := SC) x y), hn]
    have aux (v w : (topologicalNerve (ConeCat D G)) _⦋0⦌)
        (h₁v : f.app (op ⦋0⦌) x = v) (h₂w : f.app (op ⦋0⦌) y = w)
        (hv : coherentNerveVertexEquiv SD v = coneSome D G (Φ.obj A))
        (hw : coherentNerveVertexEquiv SD w = coneNone D G) :
        i.hom ≫ (LeanFormalizations.Quasicategories.RightMappingComparison.homMap SΦ
            (coherentNerveVertexEquiv_naturality SΦ x).symm
            (coherentNerveVertexEquiv_naturality SΦ y).symm ≫
          homToRightMappingSpace (C := SD) (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) ≫
          (eqToIso (by rw [h₁v, h₂w]) :
            HigherToposTheory.rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) ≅
              HigherToposTheory.rightMappingSpace v w).hom =
        cgSingular.map (τ.app A) ≫
          (eqToIso (by rw [hv, hw]; rfl) : cgSingular.obj (G.obj (Φ.obj A)) ≅
            (coherentNerveVertexEquiv SD v ⟶[SSet.{u}] coherentNerveVertexEquiv SD w)).hom ≫
          homToRightMappingSpace (C := SD) v w := by
      subst v
      subst w
      rw [eqToIso_refl, Iso.refl_hom, Category.comp_id]
      have h := transport_homMap SΦ h₁ h₂ hv hw
        (coherentNerveVertexEquiv_naturality SΦ x).symm
        (coherentNerveVertexEquiv_naturality SΦ y).symm
        (show SΦ.obj (coneSome C F A) = coneSome D G (Φ.obj A) from rfl)
        (show SΦ.obj (coneNone C F) = coneNone D G from rfl)
      have h₀ : LeanFormalizations.Quasicategories.RightMappingComparison.homMap SΦ
          (a := coneSome C F A) (b := coneNone C F)
          (c := coneSome D G (Φ.obj A)) (d := coneNone D G) rfl rfl =
          cgSingular.map (τ.app A) := by
        change cgSingular.map (τ.app A) ≫ eqToHom rfl = _
        rw [eqToHom_refl, Category.comp_id]
      rw [h₀] at h
      exact (reassoc_of% h) (homToRightMappingSpace (C := SD)
        (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))
    exact aux x' y' hx hy h₁' h₂'
  let proj := simplicialOvercategoryProjection
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
  let proj' := simplicialOvercategoryProjection
    (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G))
  let v : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F) := SSet.const x
  let v' : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G) := SSet.const x'
  have h := transported_rightMappingMap_fst f x y hx hy
  unfold fiberToConeSlice
  rw [presheafFiberComparison_toCone, presheafFiberComparison_toCone]
  change (i.hom ≫ homToRightMappingSpace (C := SC) x y ≫ pullback.fst proj v) ≫ overConeApexMap τ =
    cgSingular.map (τ.app A) ≫ i'.hom ≫ homToRightMappingSpace (C := SD) x' y' ≫ pullback.fst proj' v'
  erw [overConeApexMap_eq, Category.assoc, Category.assoc, ← h]
  exact (reassoc_of% e) (pullback.fst proj' v')

set_option backward.isDefEq.respectTransparency false in
/-- The simplicial fiber comparison intertwines presheaf maps. -/
theorem presheafFiberComparison_naturality_fst {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) (A : C) :
    presheafFiberComparison C F A ≫
        pullback.fst (overOfPresheaf C F).hom (SSet.const (topNerveVertex C A)) ≫ overOfPresheafMap τ =
      cgSingular.map (τ.app A) ≫ presheafFiberComparison D G (Φ.obj A) ≫
        pullback.fst (overOfPresheaf D G).hom (SSet.const (topNerveVertex D (Φ.obj A))) := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [overOfPresheafMap, pullback.lift_fst]
    exact coneApexRightMapping_naturality τ A
  · change _ ≫ (overOfPresheaf D G).hom = _ ≫ (overOfPresheaf D G).hom
    simp only [Category.assoc]
    erw [overOfPresheafMap_w, pullback.condition_assoc, pullback.condition,
      SSet.const_comp, topNerveMap_vertex]
    have h : ∀ (X : SSet.{u}) (f g : X ⟶ (Δ[0] : SSet.{u})), f = g := by
      intro X f g
      exact stdSimplex.isTerminalObj₀.hom_ext f g
    simp only [← Category.assoc]
    exact congrArg (· ≫ SSet.const (topNerveVertex D (Φ.obj A))) (h _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `presheafFiberComparison` on strict vertex fibers for a presheaf map over `𝟙 C`. -/
theorem presheafFiberComparison_naturality_overId {C : TopologicalCategory.{u, u}}
    {F G : TopPresheaf C} (τ : TopPresheafMap (𝟙 C) F G) (A : C) :
    presheafFiberComparison C F A ≫ vertexFiberMap (overOfPresheaf C F).hom
        (overOfPresheaf C G).hom (overOfPresheafHom τ).left (Over.w (overOfPresheafHom τ))
        (SSet.const (topNerveVertex C A)) =
      cgSingular.map (τ.app A) ≫ presheafFiberComparison C G A := by
  apply pullback.hom_ext
  · unfold vertexFiberMap
    erw [Category.assoc, pullback.lift_fst, Category.assoc]
    exact presheafFiberComparison_naturality_fst τ A
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The singular enriched presheaf of a topological presheaf, represented by its cone apex. -/
def topPresheafSingularDiagram (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) :
    SimplicialPresheafDiagram (cgSingularEnrichmentFunctor.{u}.obj C) :=
  ⟨enrichedHomPresheaf (cgSingularEnrichmentFunctor.{u}.map (coneIncl C F)) (coneNone C F)⟩

/-- Value of `topPresheafSingularDiagram C F` at an object `x : C`. -/
theorem topPresheafSingularDiagram_value (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (x : C) : (topPresheafSingularDiagram C F).presheaf.value x = cgSingular.obj (F.obj x) :=
  rfl

/-- The cone total space is the coherent unstraightening of the singular presheaf at the counit. -/
@[no_expose] def coherentUnstraighteningIso_overOfPresheaf
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) :
    (coherentUnstraighteningFunctor
      (S := topologicalNerve C)
      (coherentRealizationAdjunction.counit.app (cgSingularEnrichmentFunctor.{u}.obj C))).obj
        (topPresheafSingularDiagram C F) ≅ overOfPresheaf C F := by
  let B := cgSingularEnrichmentFunctor.{u}.obj C
  let D := cgSingularEnrichmentFunctor.{u}.obj (ConeCat C F)
  let i : B ⟶ D := cgSingularEnrichmentFunctor.{u}.map (coneIncl C F)
  let v : coherentRealization.obj (topologicalNerve C) ⟶ B :=
    coherentRealizationAdjunction.counit.app B
  let a : D := coneNone C F
  have h : (coherentRealizationAdjunction.homEquiv (topologicalNerve C) D) (v ≫ i) =
      topologicalNerveMap (coneIncl C F) := by
    apply (coherentRealizationAdjunction.homEquiv (topologicalNerve C) D).symm.injective
    rw [Equiv.symm_apply_apply]
    have hc := coherentRealizationAdjunction.homEquiv_counit
      (topologicalNerve C) D (simplicialNerveFunctor.map i)
    exact (coherentRealizationAdjunction.counit.naturality i).symm.trans hc.symm
  exact coherentHomUnstraighteningIso v i a ≪≫
    eqToIso (congrArg (fun g : topologicalNerve C ⟶ topologicalNerve (ConeCat C F) ↦
      Over.mk (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) g)) h)

private theorem rightFibrations_restrictRelative {A B C D K : SSet.{u}}
    (p : A ⟶ C) (q : B ⟶ D) (f : C ⟶ D) (g : A ⟶ B) (w : g ≫ q = p ≫ f)
    (b : K ⟶ C) (b' : K ⟶ D) (hb : b ≫ f = b')
    (h : rightFibrations (pullback.lift p g w.symm)) :
    rightFibrations (pullback.lift (pullback.fst p b ≫ g) (pullback.snd p b)
      (by rw [Category.assoc, w, pullback.condition_assoc, hb]) :
      pullback p b ⟶ pullback q b') := by
  let U := pullback p b
  let V := pullback q b'
  let R := pullback f q
  let r : A ⟶ R := pullback.lift p g w.symm
  let t : V ⟶ R := pullback.lift (pullback.snd q b' ≫ b) (pullback.fst q b')
    (by rw [Category.assoc, hb, pullback.condition])
  let j : U ⟶ V := pullback.lift (pullback.fst p b ≫ g) (pullback.snd p b)
    (by rw [Category.assoc, w, pullback.condition_assoc, hb])
  have comm : CommSq j (pullback.fst p b) t r := ⟨by
    apply pullback.hom_ext
    · dsimp only [t, r, j]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc, Category.assoc,
        pullback.lift_fst, pullback.condition]
    · dsimp only [t, r, j]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.assoc,
        pullback.lift_snd]⟩
  have t₁ : t ≫ pullback.fst f q = pullback.snd q b' ≫ b := pullback.lift_fst _ _ _
  have t₂ : t ≫ pullback.snd f q = pullback.fst q b' := pullback.lift_snd _ _ _
  have r₁ : r ≫ pullback.fst f q = p := pullback.lift_fst _ _ _
  have r₂ : r ≫ pullback.snd f q = g := pullback.lift_snd _ _ _
  have j₁ : j ≫ pullback.fst q b' = pullback.fst p b ≫ g := pullback.lift_fst _ _ _
  have j₂ : j ≫ pullback.snd q b' = pullback.snd p b := pullback.lift_snd _ _ _
  have hs (s : PullbackCone t r) : s.snd ≫ p = (s.fst ≫ pullback.snd q b') ≫ b := by
    have e := congrArg (· ≫ pullback.fst f q) s.condition
    rw [Category.assoc, Category.assoc, t₁, r₁, ← Category.assoc] at e
    exact e.symm
  let l (s : PullbackCone t r) : s.pt ⟶ U := pullback.lift s.snd (s.fst ≫ pullback.snd q b') (hs s)
  have l₁ (s : PullbackCone t r) : l s ≫ pullback.fst p b = s.snd := pullback.lift_fst _ _ _
  have l₂ (s : PullbackCone t r) : l s ≫ pullback.snd p b = s.fst ≫ pullback.snd q b' :=
    pullback.lift_snd _ _ _
  have hp : IsPullback j (pullback.fst p b) t r := by
    refine ⟨comm, ⟨PullbackCone.IsLimit.mk comm.w l ?_ l₁ ?_⟩⟩
    · intro s
      apply pullback.hom_ext
      · rw [Category.assoc, j₁, ← Category.assoc, l₁]
        have e := congrArg (· ≫ pullback.snd f q) s.condition
        rw [Category.assoc, Category.assoc, t₂, r₂] at e
        exact e.symm
      · rw [Category.assoc, j₂, l₂]
    · intro s m h₁ h₂
      apply pullback.hom_ext
      · rw [l₁]
        exact h₂
      · rw [l₂, ← h₁, Category.assoc, j₂]
  exact rightFibrations.of_isPullback hp.flip h

private theorem fibration_coneMap_hom {C : TopologicalCategory.{u, u}} {F G : TopPresheaf C}
    (τ : TopPresheafMap (𝟙 C) F G)
    (h : ∀ A, Fibration (cgSingular.map (τ.app A))) :
    ∀ x y, Fibration ((cgSingularEnrichmentFunctor.map (coneMap τ)).map x y) := by
  intro x y
  cases x with
  | none =>
    cases y with
    | none =>
      change Fibration (cgSingular.map (𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff)))
      exact (CategoryTheory.Functor.map_id cgSingular _).symm ▸ (inferInstance : Fibration (𝟙 _))
    | some y =>
      have he : (coneMap τ).map (coneNone C F) (coneSome C F y) = 𝟙 emptyCG.{u} :=
        cgHom_ext fun a ↦ PEmpty.elim a
      change Fibration (cgSingular.map ((coneMap τ).map (coneNone C F) (coneSome C F y)))
      exact (congrArg cgSingular.map he).symm ▸
        ((CategoryTheory.Functor.map_id cgSingular _).symm ▸ (inferInstance : Fibration (𝟙 _)))
  | some x =>
    cases y with
    | none => exact h x
    | some y =>
      change Fibration (cgSingular.map (𝟙 (x ⟶[CompactlyGeneratedWeakHausdorff] y)))
      exact (CategoryTheory.Functor.map_id cgSingular _).symm ▸ (inferInstance : Fibration (𝟙 _))

/-- A fiberwise singular Kan fibration of topological presheaves yields the right
fibration between their total spaces. The cone model realizes this as base change
of the relative overcategory right fibration. -/
theorem rightFibrations_overOfPresheafForgetful {C : TopologicalCategory.{u, u}} {F G : TopPresheaf C}
    (τ : TopPresheafMap (𝟙 C) F G)
    (h : ∀ A, Fibration (cgSingular.map (τ.app A))) :
    rightFibrations (overOfPresheafMap τ) := by
  let f := topologicalNerveMap (coneMap τ)
  let i := topologicalNerveMap (coneIncl C F)
  let j := topologicalNerveMap (coneIncl C G)
  let a : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F) := SSet.const (coneApex C F)
  let b : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C G) := SSet.const (coneApex C G)
  have hf : InnerFibration f :=
    simplicialNerveMap_innerFibration _ (fibration_coneMap_hom τ h)
  have hi : i ≫ f = j := by
    change topologicalNerveFunctor.map (coneIncl C F) ≫ topologicalNerveFunctor.map (coneMap τ) =
      topologicalNerveFunctor.map (coneIncl C G)
    rw [← topologicalNerveFunctor.map_comp, coneIncl_comp_coneMap τ, Category.id_comp]
  have hb : a ≫ f = b :=
    (SSet.const_comp (coneApex C F) f).trans
      (congrArg SSet.const (topNerveMap_vertex (coneMap τ) (coneNone C F)))
  have hg : overConeApexMap τ ≫ simplicialOvercategoryProjection b =
        simplicialOvercategoryProjection a ≫ f := overConeApexMap_proj τ
  let m : pullback (simplicialOvercategoryProjection a) i ⟶
      pullback (simplicialOvercategoryProjection b) j :=
    pullback.lift (pullback.fst (simplicialOvercategoryProjection a) i ≫ overConeApexMap τ)
      (pullback.snd (simplicialOvercategoryProjection a) i)
      (by rw [Category.assoc, hg, pullback.condition_assoc, hi])
  have hm : overOfPresheafMap τ = m := by
    apply pullback.hom_ext
    · unfold overOfPresheafMap m
      rw [pullback.lift_fst, pullback.lift_fst]
    · unfold overOfPresheafMap m
      rw [pullback.lift_snd, pullback.lift_snd]
      change pullback.snd (simplicialOvercategoryProjection a) i ≫
        topologicalNerveFunctor.map (𝟙 C) = _
      rw [topologicalNerveFunctor.map_id]
      exact Category.comp_id _
  rw [hm]
  dsimp only [m]
  apply rightFibrations_restrictRelative (simplicialOvercategoryProjection a)
    (simplicialOvercategoryProjection b) f (overConeApexMap τ) hg i j hi
  have hg' : overConeApexMap τ =
      simplicialOvercategoryPostcomp a f ≫ (eqToIso (congrArg simplicialOvercategory hb)).hom := rfl
  have hgen (b' : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C G)) (hb' : a ≫ f = b')
      (hc : simplicialOvercategoryProjection a ≫ f =
        (simplicialOvercategoryPostcomp a f ≫ (eqToIso (congrArg simplicialOvercategory hb')).hom) ≫
          simplicialOvercategoryProjection b') :
      rightFibrations (pullback.lift (simplicialOvercategoryProjection a)
        (simplicialOvercategoryPostcomp a f ≫ (eqToIso (congrArg simplicialOvercategory hb')).hom) hc) := by
    subst b'
    have he : (eqToIso (congrArg simplicialOvercategory (rfl : a ≫ f = a ≫ f))).hom = 𝟙 _ := rfl
    have e : simplicialOvercategoryRelativeProjection a f =
        pullback.lift (simplicialOvercategoryProjection a)
          (simplicialOvercategoryPostcomp a f ≫ (eqToIso
            (congrArg simplicialOvercategory (rfl : a ≫ f = a ≫ f))).hom) hc := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, simplicialOvercategoryRelativeProjection_fst]
      · rw [pullback.lift_snd, he, Category.comp_id, simplicialOvercategoryRelativeProjection_snd]
    exact e ▸ (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryRelativeProjection a f)
  have eqLift : pullback.lift (simplicialOvercategoryProjection a) (overConeApexMap τ) hg.symm =
      pullback.lift (simplicialOvercategoryProjection a)
        (simplicialOvercategoryPostcomp a f ≫ (eqToIso (congrArg simplicialOvercategory hb)).hom)
        (hg'.symm ▸ hg.symm) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, pullback.lift_fst]
    · rw [pullback.lift_snd, pullback.lift_snd, hg']
  exact eqLift.symm ▸ hgen b hb _

section ReindexAndPosetDescent

open HigherToposTheory.BisimplicialDiagonal

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the enriched action of a topological presheaf along a topological functor. -/
def reindexTopPresheaf {C D : TopologicalCategory.{u, u}} (Φ : C ⟶ D)
    (F : TopPresheaf D) : TopPresheaf C where
  obj A := F.obj (Φ.obj A)
  act A B := Φ.map A B ▷ F.obj (Φ.obj B) ≫ F.act (Φ.obj A) (Φ.obj B)
  id_act A := by
    rw [← comp_whiskerRight_assoc, Φ.map_id]
    exact F.id_act (Φ.obj A)
  comp_act A B E := by
    let CG := CompactlyGeneratedWeakHausdorff.{u}
    let X := A ⟶[CG] B
    let Y := B ⟶[CG] E
    let X' := Φ.obj A ⟶[CG] Φ.obj B
    let Y' := Φ.obj B ⟶[CG] Φ.obj E
    let Z := F.obj (Φ.obj E)
    let f : X ⟶ X' := Φ.map A B
    let g : Y ⟶ Y' := Φ.map B E
    let w : (X ⊗ Y) ⊗ Z ⟶ (X' ⊗ Y') ⊗ Z := (f ⊗ₘ g) ▷ Z
    have e : (α_ X Y Z).inv ≫ w = (f ⊗ₘ (g ▷ Z)) ≫ (α_ X' Y' Z).inv := by
      rw [show w = ((f ⊗ₘ g) ⊗ₘ 𝟙 Z) from (tensorHom_id _ _).symm, ← tensorHom_id]
      exact (associator_inv_naturality f g (𝟙 Z)).symm
    change (α_ X Y Z).inv ≫ eComp CG A B E ▷ Z ≫
        (Φ.map A E ▷ Z ≫ F.act (Φ.obj A) (Φ.obj E)) =
      (X ◁ (g ▷ Z ≫ F.act (Φ.obj B) (Φ.obj E))) ≫
        (f ▷ F.obj (Φ.obj B) ≫ F.act (Φ.obj A) (Φ.obj B))
    rw [← comp_whiskerRight_assoc, Φ.map_comp, comp_whiskerRight_assoc]
    change (α_ X Y Z).inv ≫ w ≫
      (eComp CG (Φ.obj A) (Φ.obj B) (Φ.obj E) ▷ Z ≫ F.act (Φ.obj A) (Φ.obj E)) = _
    rw [← Category.assoc, e, Category.assoc, F.comp_act (Φ.obj A) (Φ.obj B) (Φ.obj E),
      tensorHom_comp_whiskerLeft_assoc, tensorHom_def'_assoc]

/-- A poset of presheaves over the same topological category, with strict transitions. -/
structure TopPresheafDiagram {C : TopologicalCategory.{u, u}} {P : Type u} [PartialOrder P] where
  obj : P → TopPresheaf C
  map : ∀ {p q : P}, p ≤ q → TopPresheafMap (𝟙 C) (obj p) (obj q)
  map_id : ∀ p A, (map (le_rfl : p ≤ p)).app A = 𝟙 ((obj p).obj A)
  map_comp : ∀ {p q r} (f : p ≤ q) (g : q ≤ r) A,
    (map (f.trans g)).app A = (map f).app A ≫ (map g).app A

/-- A strict augmentation of a topological presheaf diagram over its common base. -/
structure TopPresheafDiagramAug {C : TopologicalCategory.{u, u}} {P : Type u} [PartialOrder P]
    (F : TopPresheafDiagram (C := C) (P := P)) (H : TopPresheaf C) where
  app : ∀ p, TopPresheafMap (𝟙 C) (F.obj p) H
  naturality : ∀ {p q} (h : p ≤ q) A, (F.map h).app A ≫ (app q).app A = (app p).app A

private theorem presheafTotal_comp {C : TopologicalCategory.{u, u}} {F G H : TopPresheaf C}
    (f : TopPresheafMap (𝟙 C) F G) (g : TopPresheafMap (𝟙 C) G H)
    (fg : TopPresheafMap (𝟙 C) F H) (h : ∀ A, fg.app A = f.app A ≫ g.app A) :
    overOfPresheafHom fg = overOfPresheafHom f ≫ overOfPresheafHom g := by
  ext1
  change overOfPresheafMap fg = overOfPresheafMap f ≫ overOfPresheafMap g
  rw [← overOfPresheafMap_comp]
  apply overOfPresheafMap_congr _ _ (Category.id_comp _).symm
  intro A
  change fg.app A = (f.app A ≫ g.app A) ≫ (𝟙 (H.obj A))
  exact (h A).trans (Category.comp_id _).symm

/-- Induced diagram of right fibrations `P ⥤ Over (topologicalNerve C)`. -/
private def topPresheafTotalDiagram {C : TopologicalCategory.{u, u}} {P : Type u} [PartialOrder P]
    (F : TopPresheafDiagram (C := C) (P := P)) : P ⥤ Over (topologicalNerve C) where
  obj p := overOfPresheaf C (F.obj p)
  map f := overOfPresheafHom (F.map (leOfHom f))
  map_id p := by
    ext1
    change overOfPresheafMap (F.map (le_rfl : p ≤ p)) = 𝟙 (overOfPresheaf C (F.obj p)).left
    rw [← overOfPresheafMap_id]
    apply overOfPresheafMap_congr _ _ rfl
    intro A
    change (F.map (le_rfl : p ≤ p)).app A = 𝟙 _ ≫ eqToHom rfl
    rw [eqToHom_refl, Category.comp_id]
    exact F.map_id p A
  map_comp f g := presheafTotal_comp _ _ _ (F.map_comp (leOfHom f) (leOfHom g))

/-- Induced total-space augmentation in `Over (topologicalNerve C)`. -/
private def topPresheafTotalAug {C : TopologicalCategory.{u, u}} {P : Type u} [PartialOrder P]
    (F : TopPresheafDiagram (C := C) (P := P)) {H : TopPresheaf C}
    (a : TopPresheafDiagramAug F H) :
    topPresheafTotalDiagram F ⟶ (Functor.const P).obj (overOfPresheaf C H) where
  app p := overOfPresheafHom (a.app p)
  naturality _ _ f :=
    (presheafTotal_comp _ _ _ (fun A ↦ (a.naturality (leOfHom f) A).symm)).symm.trans
      (Category.comp_id _).symm

/-- Objectwise singular diagram `P ⥤ SSet` at an object `A : C`. -/
def topPresheafPointDiagram {C : TopologicalCategory.{u, u}} {P : Type u} [PartialOrder P]
    (F : TopPresheafDiagram (C := C) (P := P)) (A : C) : P ⥤ SSet.{u} where
  obj p := cgSingular.obj ((F.obj p).obj A)
  map f := cgSingular.map ((F.map (leOfHom f)).app A)
  map_id p :=
    (congrArg (cgSingular.map : ((F.obj p).obj A ⟶ (F.obj p).obj A) → _)
      (F.map_id p A)).trans (cgSingular.map_id _)
  map_comp f g :=
    (congrArg cgSingular.map (F.map_comp (leOfHom f) (leOfHom g) A)).trans
      (cgSingular.map_comp ((F.map (leOfHom f)).app A) ((F.map (leOfHom g)).app A))

/-- Objectwise singular augmentation at `A : C`. -/
def topPresheafPointAug {C : TopologicalCategory.{u, u}} {P : Type u} [PartialOrder P]
    (F : TopPresheafDiagram (C := C) (P := P)) {H : TopPresheaf C}
    (a : TopPresheafDiagramAug F H) (A : C) :
    topPresheafPointDiagram F A ⟶ (Functor.const P).obj (cgSingular.obj (H.obj A)) where
  app p := cgSingular.map ((a.app p).app A)
  naturality p q f := by
    change cgSingular.map ((F.map (leOfHom f)).app A) ≫ cgSingular.map ((a.app q).app A) =
      cgSingular.map ((a.app p).app A) ≫ (𝟙 _)
    exact (cgSingular.map_comp ((F.map (leOfHom f)).app A) ((a.app q).app A)).symm.trans
      ((congrArg cgSingular.map (a.naturality (leOfHom f) A)).trans (Category.comp_id _).symm)

private def presheafVertexPoint {C : TopologicalCategory.{u, u}} (A : C) :
    (Δ[0] : SSet.{u}) ⟶ topologicalNerve C :=
  SSet.const (topNerveVertex C A)

private def presheafFiberNatTrans {C : TopologicalCategory.{u, u}} {P : Type u} [PartialOrder P]
    (F : TopPresheafDiagram (C := C) (P := P)) (A : C) :
    topPresheafPointDiagram F A ⟶
      topPresheafTotalDiagram F ⋙ vertexFiberFunctor (presheafVertexPoint A) where
  app p := presheafFiberComparison C (F.obj p) A
  naturality p q f := by
    change cgSingular.map ((F.map (leOfHom f)).app A) ≫ presheafFiberComparison C (F.obj q) A =
      presheafFiberComparison C (F.obj p) A ≫
        (vertexFiberFunctor (presheafVertexPoint A)).map (overOfPresheafHom (F.map (leOfHom f)))
    rw [vertexFiberFunctor_map_eq]
    exact (presheafFiberComparison_naturality_overId (F.map (leOfHom f)) A).symm

/-- An augmentation of topological presheaves inducing objectwise weak homotopy equivalences
from the singular Borel objects induces a weak homotopy equivalence on total spaces. -/
private theorem simplicialGeometricWeakEquivalences_presheafTotalPosetAug
    {C : TopologicalCategory.{u, u}} {P : Type u} [PartialOrder P]
    (F : TopPresheafDiagram (C := C) (P := P)) {H : TopPresheaf C}
    (a : TopPresheafDiagramAug F H)
    (ha : ∀ A : C, simplicialGeometricWeakEquivalences
      (diagonal.map (posetReplacementAug (topPresheafPointAug F a A)))) :
    simplicialGeometricWeakEquivalences
      (diagonalOverAug (posetReplacementAug (topPresheafTotalAug F a))).left := by
  let : (topologicalNerve C).Quasicategory := topologicalNerve_quasicategory C
  apply simplicialGeometricWeakEquivalences_totalPosetAug (topPresheafTotalDiagram F) _
    (fun p ↦ rightFibrations_overOfPresheaf C (F.obj p)) (rightFibrations_overOfPresheaf C H)
  intro x
  obtain ⟨A, rfl⟩ :=
    (coherentNerveVertexEquiv (cgSingularEnrichmentFunctor.{u}.obj C)).symm.surjective x
  let e := presheafFiberNatTrans F A
  let e₀ := presheafFiberComparison C H A
  let a₀ := topPresheafPointAug F a A
  let b := vertexFiberAug (topPresheafTotalAug F a) (presheafVertexPoint A)
  have hcomm (p : P) : a₀.app p ≫ e₀ = e.app p ≫ b.app p := by
    change cgSingular.map ((a.app p).app A) ≫ e₀ = e.app p ≫
      (vertexFiberFunctor (presheafVertexPoint A)).map (overOfPresheafHom (a.app p))
    erw [vertexFiberFunctor_map_eq]
    exact (presheafFiberComparison_naturality_overId (a.app p) A).symm
  have hcomm' (n : SimplexCategoryᵒᵖ) :
      (posetReplacementAug a₀).app n ≫ e₀ =
        (posetReplacementMap e).app n ≫ (posetReplacementAug b).app n := by
    apply Sigma.hom_ext
    intro c
    erw [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Sigma.ι_comp_desc]
    exact hcomm (nerveObjZero c)
  have hsquare :
      diagonal.map (posetReplacementAug a₀) ≫ e₀ =
        diagonal.map (posetReplacementMap e) ≫ diagonal.map (posetReplacementAug b) := by
    apply NatTrans.ext
    funext n
    exact NatTrans.congr_app (hcomm' n) n
  exact simplicialGeometricWeakEquivalences.of_precomp (diagonal.map (posetReplacementMap e)) _
    (simplicialGeometricWeakEquivalences_posetDiagonalMap e fun p ↦
      simplicialGeometricWeakEquivalences_presheafFiberComparison C (F.obj p) A)
    (hsquare ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ (ha A)
      (simplicialGeometricWeakEquivalences_presheafFiberComparison C H A))

/-- Transporting a total-space poset-Borel weak homotopy equivalence from `Over (topologicalNerve C)`
to `SSet` across `posetReplacementFunctorIso` for `Over.forget`. -/
private theorem simplicialGeometricWeakEquivalences_posetTotalUnderlyingAug
    {P : Type u} [PartialOrder P] {C : TopologicalCategory.{u, u}}
    (F : TopPresheafDiagram (P := P) (C := C)) {H : TopPresheaf C}
    (a : TopPresheafDiagramAug F H)
    (ha : simplicialGeometricWeakEquivalences
      (diagonalOverAug (posetReplacementAug (topPresheafTotalAug F a))).left) :
    simplicialGeometricWeakEquivalences
      (diagonal.map (posetReplacementAug
        (Functor.whiskerRight (topPresheafTotalAug F a)
          (Over.forget (topologicalNerve C))))) := by
  let D := topPresheafTotalDiagram F
  let G := Over.forget (topologicalNerve C)
  let a_tot := topPresheafTotalAug F a
  let a_sset := Functor.whiskerRight a_tot G
  let e := posetReplacementFunctorIso D G
  have hcomp_nat : e.hom ≫ Functor.whiskerRight (posetReplacementAug a_tot) G =
      posetReplacementAug a_sset := by
    apply NatTrans.ext
    funext r
    apply Sigma.hom_ext
    intro c
    change Sigma.ι _ c ≫ (e.hom.app r ≫ G.map ((posetReplacementAug a_tot).app r)) =
      Sigma.ι _ c ≫ (posetReplacementAug a_sset).app r
    erw [← Category.assoc, posetReplacementFunctorIso_hom_ι D G c, ← G.map_comp,
      Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    rfl
  have hdiag : diagonal.map e.hom ≫ (diagonalOverAug (posetReplacementAug a_tot)).left =
      diagonal.map (posetReplacementAug a_sset) :=
    (congrArg (diagonal.map e.hom ≫ ·) (diagonalOverAug_left (posetReplacementAug a_tot))).trans
      ((diagonal.map_comp e.hom (Functor.whiskerRight (posetReplacementAug a_tot) G)).symm.trans
        (congrArg diagonal.map hcomp_nat))
  rw [← hdiag]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso (diagonal.map e.hom)) ha

/-- Poset descent for a morphism of topological presheaves (Higher Algebra, pp. 777–780):
given augmented poset diagrams of topological presheaves `F₁ → H₁` over `C₁` and
`F₂ → H₂` over `C₂`, and a compatible family of presheaf morphisms `τ_p : F₁(p) → F₂(p)`
over `Φ : C₁ ⟶ C₂` commuting on total spaces with `τ : H₁ → H₂`, if the induced
pointwise singular Borel augmentations are weak homotopy equivalences at every object of
`C₁` and `C₂` and each local total-space map `overOfPresheafMap (τ_p)` is a weak homotopy
equivalence, then `overOfPresheafMap τ` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_overOfPresheafMap_of_posetDiagram
    {P : Type u} [PartialOrder P]
    {C₁ C₂ : TopologicalCategory.{u, u}} {Φ : C₁ ⟶ C₂}
    (F₁ : TopPresheafDiagram (P := P) (C := C₁)) {H₁ : TopPresheaf C₁}
    (a₁ : TopPresheafDiagramAug F₁ H₁)
    (F₂ : TopPresheafDiagram (P := P) (C := C₂)) {H₂ : TopPresheaf C₂}
    (a₂ : TopPresheafDiagramAug F₂ H₂)
    (τ_diag : ∀ p : P, TopPresheafMap Φ (F₁.obj p) (F₂.obj p))
    (τ : TopPresheafMap Φ H₁ H₂)
    (hnat : ∀ {p q : P} (h : p ≤ q),
      overOfPresheafMap (F₁.map h) ≫ overOfPresheafMap (τ_diag q) =
        overOfPresheafMap (τ_diag p) ≫ overOfPresheafMap (F₂.map h))
    (haug : ∀ p : P,
      overOfPresheafMap (a₁.app p) ≫ overOfPresheafMap τ =
        overOfPresheafMap (τ_diag p) ≫ overOfPresheafMap (a₂.app p))
    (ha₁ : ∀ A : C₁, simplicialGeometricWeakEquivalences
      (diagonal.map (posetReplacementAug (topPresheafPointAug F₁ a₁ A))))
    (ha₂ : ∀ B : C₂, simplicialGeometricWeakEquivalences
      (diagonal.map (posetReplacementAug (topPresheafPointAug F₂ a₂ B))))
    (hlocal : ∀ p : P, simplicialGeometricWeakEquivalences
      (overOfPresheafMap (τ_diag p))) :
    simplicialGeometricWeakEquivalences (overOfPresheafMap τ) := by
  let e : topPresheafTotalDiagram F₁ ⋙ Over.forget (topologicalNerve C₁) ⟶
      topPresheafTotalDiagram F₂ ⋙ Over.forget (topologicalNerve C₂) :=
    { app := fun p ↦ overOfPresheafMap (τ_diag p)
      naturality := fun _ _ f ↦ hnat (leOfHom f) }
  let a_W := Functor.whiskerRight
    (topPresheafTotalAug F₁ a₁) (Over.forget (topologicalNerve C₁))
  let a_C := Functor.whiskerRight
    (topPresheafTotalAug F₂ a₂) (Over.forget (topologicalNerve C₂))
  have ha_W_we : simplicialGeometricWeakEquivalences
      (diagonal.map (posetReplacementAug a_W)) :=
    simplicialGeometricWeakEquivalences_posetTotalUnderlyingAug F₁ a₁
      (simplicialGeometricWeakEquivalences_presheafTotalPosetAug F₁ a₁ ha₁)
  have ha_C_we : simplicialGeometricWeakEquivalences
      (diagonal.map (posetReplacementAug a_C)) :=
    simplicialGeometricWeakEquivalences_posetTotalUnderlyingAug F₂ a₂
      (simplicialGeometricWeakEquivalences_presheafTotalPosetAug F₂ a₂ ha₂)
  exact we_postcomp_of_posetDiagonalComparison e (overOfPresheafMap τ)
    a_W a_C haug hlocal ha_W_we ha_C_we

end ReindexAndPosetDescent

end

end HigherAlgebra.Topology

end

universe u

namespace HigherAlgebra.Topology

noncomputable section

abbrev TotalAt (C : HigherToposTheory.TopologicalCategory.{u, u}) (F : TopPresheaf C) : SSet.{u} :=
  (overOfPresheaf C F).left

section OvercategoryJoinCharts

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

noncomputable section

variable {X : SSet.{u}} (z : (Δ[0] : SSet.{u}) ⟶ X)

abbrev sliceCone {d : ℕ} (s : (Δ[d] : SSet.{u}) ⟶ simplicialOvercategory z) :
    (Δ[d + 1] : SSet.{u}) ⟶ X :=
  (simplicialJoinStdIso d 0).inv ≫ (simplicialOvercategoryStdHomEquiv z ⦋d⦌ s).val

private theorem sliceCone_base {d : ℕ} (s : (Δ[d] : SSet.{u}) ⟶ simplicialOvercategory z) :
    SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋d⦌ ⦋0⦌) ≫ sliceCone z s =
      s ≫ simplicialOvercategoryProjection z := by
  unfold sliceCone
  erw [← simplicialJoinStdIso_inl d 0, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialOvercategoryProjection_homEquiv, simplicialOvercategoryHomEquiv_stdSimplex]
  rfl

theorem sliceCone_naturality {d e : ℕ} (s : (Δ[d] : SSet.{u}) ⟶ simplicialOvercategory z)
    (f : ⦋e⦌ ⟶ ⦋d⦌) :
    sliceCone z (SSet.stdSimplex.map f ≫ s) =
      SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) ≫ sliceCone z s := by
  have hNat := simplicialJoinStdIso_naturality.{u} f (𝟙 ⦋0⦌)
  erw [CategoryTheory.Functor.map_id SSet.stdSimplex] at hNat
  let m := simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let l := (simplicialOvercategoryStdHomEquiv z ⦋d⦌ s).val
  let e₁ := simplicialJoinStdIso.{u} e 0
  let e₂ := simplicialJoinStdIso.{u} d 0
  erw [sliceCone, simplicialOvercategoryStdHomEquiv_naturality]
  change e₁.inv ≫ m ≫ l = SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) ≫ e₂.inv ≫ l
  apply (cancel_epi e₁.hom).1
  rw [Iso.hom_inv_id_assoc, ← Category.assoc e₁.hom, ← hNat, Category.assoc, Iso.hom_inv_id_assoc]

theorem sliceCone_edges {d : ℕ} (s : (Δ[d] : SSet.{u}) ⟶ simplicialOvercategory z)
    (j : ⦋1⦌ ⟶ ⦋d⦌) :
    SSet.stdSimplex.map (j ≫ AugmentedSimplexCategory.inl' ⦋d⦌ ⦋0⦌) ≫ sliceCone z s =
      SSet.stdSimplex.map j ≫ s ≫ simplicialOvercategoryProjection z := by
  rw [CategoryTheory.Functor.map_comp, Category.assoc, sliceCone_base]

theorem sliceCone_apexEdges {d : ℕ} (s : (Δ[d] : SSet.{u}) ⟶ simplicialOvercategory z)
    (i : ⦋0⦌ ⟶ ⦋d⦌) :
    SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)) ≫ sliceCone z s =
      sliceCone z (SSet.stdSimplex.map i ≫ s) :=
  (sliceCone_naturality z s i).symm


end

end OvercategoryJoinCharts

section NervePointSliceCharts

open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherToposTheory Opposite SSet
open scoped Simplicial

noncomputable section

local notation "NervePoint" => LeanFormalizations.Quasicategories.EnrichedOver.nervePoint

private theorem topNerveVertex_eq_nervePoint (C : TopologicalCategory.{u, u}) (Z : C) :
    (SSet.const (topNerveVertex C Z) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C) =
      NervePoint (show ForgetEnrichment SSet.{u} (cgSingularEnrichmentFunctor.obj C) from Z) := by
  apply SSet.yonedaEquiv.injective
  erw [SSet.yonedaEquiv_const, LeanFormalizations.Quasicategories.EnrichedOver.yonedaEquiv_nervePoint]
  apply (coherentNerveVertexEquiv (cgSingularEnrichmentFunctor.obj C)).injective
  refine (Equiv.apply_symm_apply (coherentNerveVertexEquiv (cgSingularEnrichmentFunctor.obj C)) Z).trans ?_
  let E := cgSingularEnrichmentFunctor.obj C
  let f : (simplicialNerveFunctor.obj E) _⦋0⦌ :=
    LeanFormalizations.Quasicategories.EnrichedOver.constant SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (show ForgetEnrichment SSet.{u} E from Z)
  exact (coherentNerveVertexEquiv_eval (C := E) f).symm

variable {A : SmallSimplicialCategory.{u}}
  (Z : ForgetEnrichment SSet.{u} A)

private theorem sliceCone_eq_nervePointSliceSimplexEquiv (n : ℕ)
    (s : (simplicialOvercategory (NervePoint Z)) _⦋n⦌) :
    SSet.yonedaEquiv (sliceCone (NervePoint Z) (SSet.yonedaEquiv.symm s)) =
      (nervePointSliceSimplexEquiv Z n s).val := by
  let p := NervePoint Z
  let l := (simplicialOvercategorySimplexEquiv p ⦋n⦌ s).val
  change SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
    (simplicialOvercategorySimplexEquiv p ⦋n⦌
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm s))).val) =
      SSet.yonedaEquiv (((simplicialJoinStdIso n 0).inv ≫ l) ≫ 𝟙 _)
  rw [Equiv.apply_symm_apply, Category.comp_id]


end

end NervePointSliceCharts

section OvercategoryPostcompositionCharts

open CategoryTheory HigherAlgebra.Quasicategory HigherToposTheory Opposite SSet
open scoped Simplicial

noncomputable section

variable {X Y : SSet.{u}} {z : (Δ[0] : SSet.{u}) ⟶ X}
  {z' : (Δ[0] : SSet.{u}) ⟶ Y} {F : X ⟶ Y}

theorem sliceCone_map {n : ℕ} (h : z ≫ F = z')
    (s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory z) :
    sliceCone z' (s ≫ overcategoryMap h) = sliceCone z s ≫ F := by
  unfold sliceCone
  rw [← simplicialOvercategoryHomEquiv_stdSimplex, ← simplicialOvercategoryHomEquiv_stdSimplex,
    overcategoryMap_extension, Category.assoc]

theorem sliceCone_injective {n : ℕ} :
    Function.Injective (sliceCone z (d := n)) := by
  intro f g h
  apply (simplicialOvercategoryStdHomEquiv z ⦋n⦌).injective
  apply Subtype.ext
  exact (cancel_epi (simplicialJoinStdIso n 0).inv).1 h


end

end OvercategoryPostcompositionCharts

section EnrichedSimplexLifting

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)

noncomputable section

variable {B C D : SmallSimplicialCategory.{u}}

theorem homMap_id_transport (i : C ⟶ D) {a : C} {b : D} (h : i.obj a = b) :
    eId SSet.{u} a ≫ homMap i h h = eId SSet.{u} b := by
  subst b
  change eId SSet.{u} a ≫ (i.map a a ≫ eqToHom rfl) = _
  rw [eqToHom_refl, Category.comp_id, i.map_id]

private theorem homMap_comp_transport (i : C ⟶ D)
    {a b c : C} {x y z : D} (ha : i.obj a = x) (hb : i.obj b = y) (hc : i.obj c = z) :
    eComp SSet.{u} a b c ≫ homMap i ha hc =
      (homMap i ha hb ⊗ₘ homMap i hb hc) ≫ eComp SSet.{u} x y z := by
  subst x
  subst y
  subst z
  change eComp SSet.{u} a b c ≫ (i.map a c ≫ eqToHom rfl) =
    ((i.map a b ≫ eqToHom rfl) ⊗ₘ (i.map b c ≫ eqToHom rfl)) ≫ _
  simp only [eqToHom_refl, Category.comp_id, i.map_comp]

/-- Lift an enriched functor after specifying the lifted objects and a unique lift of each map of
mapping simplicial sets. The vertex choice is required because the apex can have the same ambient
image as an old object. -/
def liftEnrichedSimplex (i : C ⟶ D) (F : B ⟶ D)
    (x : B → C) (hx : ∀ a, i.obj (x a) = F.obj a)
    (m : ∀ a b : B, (a ⟶[SSet.{u}] b) ⟶ (x a ⟶[SSet.{u}] x b))
    (hm : ∀ a b, m a b ≫ homMap i (hx a) (hx b) = F.map a b)
    (hi : ∀ a b, Mono (homMap i (hx a) (hx b))) : B ⟶ C where
  obj := x
  map := m
  map_id a := by
    let := hi a a
    apply (cancel_mono (homMap i (hx a) (hx a))).1
    rw [Category.assoc, hm, F.map_id, homMap_id_transport]
  map_comp a b c := by
    let := hi a c
    apply (cancel_mono (homMap i (hx a) (hx c))).1
    rw [Category.assoc, hm, F.map_comp, Category.assoc, homMap_comp_transport i (hx a) (hx b) (hx c),
      tensorHom_comp_tensorHom_assoc, hm, hm]

theorem liftEnrichedSimplex_fac (i : C ⟶ D) (F : B ⟶ D)
    (x : B → C) (hx : ∀ a, i.obj (x a) = F.obj a)
    (m : ∀ a b : B, (a ⟶[SSet.{u}] b) ⟶ (x a ⟶[SSet.{u}] x b))
    (hm : ∀ a b, m a b ≫ homMap i (hx a) (hx b) = F.map a b)
    (hi : ∀ a b, Mono (homMap i (hx a) (hx b))) :
    liftEnrichedSimplex i F x hx m hm hi ≫ i = F :=
  EnrichedFunctor.ext _ hx fun a b ↦ (Category.assoc _ _ _).trans (hm a b)

theorem enrichedComp_inj_of_obj_eq (i : C ⟶ D) {F G : B ⟶ C}
    (hmono : ∀ a b, Mono (i.map a b)) (hObj : F.obj = G.obj)
    (h : F ≫ i = G ≫ i) : F = G := by
  obtain ⟨o, fm, fi, fc⟩ := F
  obtain ⟨o', gm, gi, gc⟩ := G
  change o = o' at hObj
  subst o'
  have heq : fm = gm := by
    funext a b
    let := hmono (o a) (o b)
    apply (cancel_mono (i.map (o a) (o b))).1
    exact eq_of_heq (congr_arg_heq (fun H : B ⟶ D ↦ H.map a b) h)
  cases heq
  rfl


end

end EnrichedSimplexLifting

section ConePrefixLifting

open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

noncomputable section

private abbrev singConeIncl (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) :
    cgSingularEnrichmentFunctor.{u}.obj C ⟶ cgSingularEnrichmentFunctor.{u}.obj (ConeCat C F) :=
  cgSingularEnrichmentFunctor.{u}.map (coneIncl C F)

theorem singConeIncl_map_id (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (A B : cgSingularEnrichmentFunctor.{u}.obj C) :
    (singConeIncl C F).map A B = 𝟙 (A ⟶[SSet.{u}] B) :=
  CategoryTheory.Functor.map_id cgSingular _

theorem liftConePrefix (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    {B : SmallSimplicialCategory.{u}} (L : B ⟶ cgSingularEnrichmentFunctor.{u}.obj (ConeCat C F))
    (hOld : ∀ a : B, ∃ A : cgSingularEnrichmentFunctor.{u}.obj C, (singConeIncl C F).obj A = L.obj a) :
    ∃ M : B ⟶ cgSingularEnrichmentFunctor.{u}.obj C, M ≫ singConeIncl C F = L := by
  choose obj hObj using hOld
  let m (a b : B) := L.map a b ≫ eqToHom
    ((congrArg₂ (fun p q : cgSingularEnrichmentFunctor.{u}.obj (ConeCat C F) ↦ p ⟶[SSet.{u}] q)
      (hObj a) (hObj b)).symm)
  have hm (a b : B) : m a b ≫ homMap (singConeIncl C F) (hObj a) (hObj b) = L.map a b := by
    change (_ ≫ _) ≫ (singConeIncl C F).map (obj a) (obj b) ≫ _ = _
    erw [singConeIncl_map_id, Category.id_comp, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  have hi (a b : B) : Mono (homMap (singConeIncl C F) (hObj a) (hObj b)) := by
    change Mono ((singConeIncl C F).map (obj a) (obj b) ≫
      eqToHom (congrArg₂ (fun p q : cgSingularEnrichmentFunctor.{u}.obj (ConeCat C F) ↦
        p ⟶[SSet.{u}] q) (hObj a) (hObj b)))
    erw [singConeIncl_map_id, Category.id_comp]
    let e := eqToIso (congrArg₂ (fun p q : cgSingularEnrichmentFunctor.{u}.obj (ConeCat C F) ↦
      p ⟶[SSet.{u}] q) (hObj a) (hObj b))
    change Mono e.hom
    infer_instance
  exact ⟨liftEnrichedSimplex _ _ obj hObj m hm hi, liftEnrichedSimplex_fac _ _ obj hObj m hm hi⟩

end

end ConePrefixLifting

section ThickenedConeCharts

open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherAlgebra.Quasicategory
  HigherToposTheory Limits Opposite SSet
open scoped Simplicial

noncomputable section

abbrev Sing (C : TopologicalCategory.{u, u}) := cgSingularEnrichmentFunctor.{u}.obj C

abbrev ordinal (n : ℕ) := thickenedSimplex.{u} (n + 1)
abbrev tip (n : ℕ) : ordinal.{u} n := ⟨⟨Fin.last (n + 1)⟩⟩

abbrev oldFaceFunctor (n : ℕ) : thickenedSimplex.{u} n ⟶ ordinal.{u} n :=
  SimplicialThickening.functor (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom.uliftMap

abbrev topPoint (C : TopologicalCategory.{u, u}) (Z : C) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C :=
  SSet.const (topNerveVertex C Z)

abbrev chart {C : TopologicalCategory.{u, u}} {Z : C} {n : ℕ}
    (s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (topPoint C Z)) :
    ordinal.{u} n ⟶ Sing C :=
  SSet.yonedaEquiv (sliceCone _ s)

theorem chart_last {C : TopologicalCategory.{u, u}} (Z : C) (n : ℕ)
    (s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (topPoint C Z)) :
    (chart s).obj (tip n) = (show Sing C from Z) := by
  let K := ForgetEnrichment SSet.{u} (Sing C)
  let Y : K := Z
  let v := LeanFormalizations.Quasicategories.EnrichedOver.nervePoint Y
  have h (p : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C)
      (hp : p = v) (x : (simplicialOvercategory p) _⦋n⦌) :
      (show ordinal.{u} n ⟶ Sing C from SSet.yonedaEquiv
        (sliceCone p (SSet.yonedaEquiv.symm x))).obj (tip n) = Z := by
    subst p
    have he := sliceCone_eq_nervePointSliceSimplexEquiv Y n x
    exact (congrArg (fun L : ordinal.{u} n ⟶ Sing C ↦ L.obj (tip n)) he).trans
      (nervePointSliceSimplexEquiv Y n x).property
  let y := SSet.yonedaEquiv s
  have he := h (topPoint C Z) (topNerveVertex_eq_nervePoint C Z) y
  change (show ordinal.{u} n ⟶ Sing C from SSet.yonedaEquiv
    (sliceCone _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv s)))).obj (tip n) = Z at he
  erw [Equiv.symm_apply_apply] at he
  exact he

theorem exists_chart {C : TopologicalCategory.{u, u}} (Z : C) (n : ℕ)
    (L : ordinal.{u} n ⟶ Sing C) (h : L.obj (tip n) = Z) :
    ∃ s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (topPoint C Z), chart s = L := by
  change ∃ s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (topPoint C Z),
    SSet.yonedaEquiv (sliceCone _ s) = L
  let Y : ForgetEnrichment SSet.{u} (Sing C) := Z
  let v := LeanFormalizations.Quasicategories.EnrichedOver.nervePoint Y
  have hex (p : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C) (hp : p = v) :
      ∃ s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory p,
        SSet.yonedaEquiv (sliceCone _ s) = L := by
    subst p
    let q := nervePointSliceSimplexEquiv Y n
    refine ⟨SSet.yonedaEquiv.symm (q.symm ⟨L, h⟩), ?_⟩
    exact (sliceCone_eq_nervePointSliceSimplexEquiv Y n _).trans
      (congrArg Subtype.val (Equiv.apply_symm_apply q ⟨L, h⟩))
  exact hex _ (topNerveVertex_eq_nervePoint C Z)

theorem chart_base {C : TopologicalCategory.{u, u}} {Z : C} {n : ℕ}
    (s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (topPoint C Z)) :
    SSet.yonedaEquiv (s ≫ simplicialOvercategoryProjection _) = oldFaceFunctor n ≫ chart s := by
  have h := congrArg (fun m : (Δ[n] : SSet.{u}) ⟶ topologicalNerve C ↦ SSet.yonedaEquiv m)
    (sliceCone_base (topPoint C Z) s)
  erw [← SSet.yonedaEquiv_naturality] at h
  exact h.symm

theorem chart_map {C D : TopologicalCategory.{u, u}} {Z : C} {Y : D}
    {F : C ⟶ D} (h : topPoint C Z ≫ topologicalNerveMap F = topPoint D Y)
    {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (topPoint C Z)) :
    chart (s ≫ overcategoryMap h) = chart s ≫ cgSingularEnrichmentFunctor.map F := by
  have hm := congrArg (fun m : (Δ[n + 1] : SSet.{u}) ⟶ topologicalNerve D ↦ SSet.yonedaEquiv m)
    (sliceCone_map h s)
  erw [SSet.yonedaEquiv_comp] at hm
  exact hm

theorem chart_injective {C : TopologicalCategory.{u, u}} {Z : C} {n : ℕ} :
    Function.Injective (chart (C := C) (Z := Z) (n := n)) := by
  intro a b h
  exact sliceCone_injective (z := topPoint C Z) (SSet.yonedaEquiv.injective h)

theorem prefix_ne_tip {n : ℕ} (a : thickenedSimplex.{u} n) :
    (oldFaceFunctor n).obj a ≠ tip n := by
  intro h
  have e := congrArg (fun b : ordinal.{u} n ↦ b.as.down) h
  change (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom a.as.down = Fin.last (n + 1) at e
  exact a.as.down.isLt.ne ((congrArg Fin.val
    (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ a.as.down)).symm.trans (congrArg Fin.val e))

theorem exists_prefixObj {n : ℕ} {a : ordinal.{u} n} (h : a ≠ tip n) :
    ∃ b : thickenedSimplex.{u} n, (oldFaceFunctor n).obj b = a := by
  have h' : a.as.down ≠ Fin.last (n + 1) := by
    intro he
    apply h
    cases a
    exact congrArg SimplicialThickening.mk (ULift.down_injective he)
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 h'
  refine ⟨⟨⟨i⟩⟩, ?_⟩
  cases a
  apply congrArg SimplicialThickening.mk
  apply ULift.down_injective
  apply Fin.ext
  exact (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ i)).trans (congrArg Fin.val hi)


end

end ThickenedConeCharts

section ProjectedEdgeLabels

open CategoryTheory EnrichedCategory HigherToposTheory Opposite SSet
open HigherAlgebra.Topology
open HigherAlgebra.SimplicialCategory (simplexBasepoint singEval singEval_comp singEval_id
  singularToDiscrete singularToDiscrete_baseMap_apply topologicalToNerve_eq_toNerve)
open HigherToposTheory.TopologicalCategory (discreteTopologicalCategory)
open scoped Simplicial

noncomputable section

local notation "CG" => CompactlyGeneratedWeakHausdorff

variable {C : TopologicalCategory.{u, u}}

open HigherAlgebra (FinitePointed)

private theorem projected_edge (F : C ⟶ discreteTopologicalCategory FinitePointed.{u})
    {A B : Sing C} (e : CoherentNerveEdge A B) :
    e.val ≫ (topologicalNerveMap F ≫ (discreteTopologicalNerveIso FinitePointed.{u}).inv) =
      nerveEdge (cgUnderlyingMap (F.map A B)
        (singEval (coherentNerveEdgeEquiv A B e) (simplexBasepoint ⦋0⦌))) := by
  exact (congrArg (e.val ≫ ·) (topologicalToNerve_eq_toNerve F)).trans (by
    apply SSet.yonedaEquiv.injective
    have h := HigherAlgebra.CoherentNerve.toNerve_app_yonedaEquiv (singularToDiscrete F) e
    have hlabel := singularToDiscrete_baseMap_apply F (coherentNerveEdgeEquiv A B e)
      (simplexBasepoint ⦋0⦌)
    exact (SSet.yonedaEquiv_comp _ _).trans
      (h.trans ((congrArg CategoryTheory.ComposableArrows.mk₁ hlabel.symm).trans
        (Equiv.apply_symm_apply _ _).symm)))

def edgeWithLabel (P : ∀ {A B : FinitePointed.{u}}, (A ⟶ B) → Prop)
    (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) : Prop :=
  ∃ (A B : FinitePointed.{u}) (f : A ⟶ B), e = nerveEdge f ∧ P f

private theorem edgeWithLabel_iff
    (P : ∀ {A B : FinitePointed.{u}}, (A ⟶ B) → Prop)
    {A B : FinitePointed.{u}} (f : A ⟶ B) :
    edgeWithLabel P (nerveEdge f) ↔ P f := by
  constructor
  · rintro ⟨A', B', g, hg, hgP⟩
    have h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g := by
      have hh := congrArg (fun q ↦ SSet.yonedaEquiv q) hg
      exact (Equiv.apply_symm_apply _ _).symm.trans (hh.trans (Equiv.apply_symm_apply _ _))
    have ha : A = A' := congrArg ComposableArrows.left h
    have hb : B = B' := congrArg ComposableArrows.right h
    subst A'
    subst B'
    have hf : f = g := eq_of_heq (congr_arg_heq ComposableArrows.hom h)
    exact hf.symm ▸ hgP
  · exact fun h ↦ ⟨A, B, f, rfl, h⟩

private theorem projectedEdgeWithLabel_iff (F : C ⟶ discreteTopologicalCategory FinitePointed.{u})
    (P : ∀ {A B : FinitePointed.{u}}, (A ⟶ B) → Prop)
    {A B : Sing C} (e : CoherentNerveEdge A B) :
    edgeWithLabel P (e.val ≫ (topologicalNerveMap F ≫
      (discreteTopologicalNerveIso FinitePointed.{u}).inv)) ↔
      P (cgUnderlyingMap (F.map A B)
        (singEval (coherentNerveEdgeEquiv A B e) (simplexBasepoint ⦋0⦌))) := by
  rw [projected_edge]
  exact edgeWithLabel_iff (fun {_ _} ↦ P) _

end

end ProjectedEdgeLabels

section EndpointDiscreteLabels

open CategoryTheory EnrichedCategory HigherToposTheory Opposite SSet
open HigherAlgebra.CoherentNerve (baseMap baseMap_map)
open scoped Simplicial

private theorem thickHom_label_eq_endpoint {C : SmallSimplicialCategory.{u}} {E : Type u}
    [SmallCategory E] {n : ℕ} (P : C ⟶ discreteSimplicialCategory (Cat.of E))
    (σ : thickenedSimplex.{u} n ⟶ C) (a b : thickenedSimplex.{u} n)
    (hab : a.as ≤ b.as) {d : SimplexCategoryᵒᵖ} (x : (a ⟶[SSet.{u}] b).obj d) :
    baseMap P ((σ.map a b).app d x) =
      baseMap P ((σ.map a b).app (op ⦋0⦌) ((nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm
        (thickeningEndpointPath a.as b.as hab))) := by
  let i : ⦋0⦌ ⟶ d.unop := SimplexCategory.const _ _ 0
  let v : (nerve (SimplicialThickening.Path a.as b.as)) _⦋0⦌ := (a ⟶[SSet.{u}] b).map i.op x
  let p : SimplicialThickening.Path a.as b.as := nerveEquiv v
  let m := thickeningEndpointPath a.as b.as hab
  let f : m ⟶ p := InducedCategory.homMk
    (homOfLE (Set.insert_subset p.left (Set.singleton_subset_iff.mpr p.right)))
  let e := (CategoryTheory.nerve.edgeMk f).map (σ.map a b)
  have hv : (σ.map a b).app (op ⦋0⦌) v =
      (σ.obj a ⟶[SSet.{u}] σ.obj b).map i.op ((σ.map a b).app d x) :=
    NatTrans.naturality_apply (σ.map a b) i.op x
  have hp : (nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm p = v :=
    Equiv.symm_apply_apply _ _
  calc
    _ = baseMap P ((σ.map a b).app (op ⦋0⦌) v) := by rw [hv, baseMap_map]
    _ = baseMap P ((σ.map a b).app (op ⦋0⦌) ((nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm p)) :=
      congrArg (fun y ↦ baseMap P ((σ.map a b).app (op ⦋0⦌) y)) hp.symm
    _ = baseMap P ((σ.obj a ⟶[SSet.{u}] σ.obj b).δ 0 e.edge) :=
      congrArg (baseMap P) e.tgt_eq.symm
    _ = baseMap P e.edge := baseMap_map P _ _
    _ = baseMap P ((σ.obj a ⟶[SSet.{u}] σ.obj b).δ 1 e.edge) := (baseMap_map P _ _).symm
    _ = _ := congrArg (baseMap P) e.src_eq

end EndpointDiscreteLabels

section SaturatedHomRanges

open CategoryTheory EnrichedCategory HigherToposTheory Opposite SSet
open HigherAlgebra.Topology
open HigherAlgebra.SimplicialCategory
  (simplexBasepoint singEval singEval_simplicialMap singularToDiscrete singularToDiscrete_baseMap_apply)
open HigherToposTheory.TopologicalCategory (discreteTopologicalCategory)
open scoped Simplicial

noncomputable section

variable {C : TopologicalCategory.{u, u}} {K : Type u} [SmallCategory K]

theorem label_eq_endpoint {n : ℕ} (F : C ⟶ discreteTopologicalCategory K)
    (σ : thickenedSimplex.{u} n ⟶ Sing C) (a b : thickenedSimplex.{u} n)
    (hab : a.as ≤ b.as) {d : SimplexCategoryᵒᵖ} (x : (a ⟶[SSet.{u}] b).obj d)
    (t : SimplexCategory.toTop.{u}.obj d.unop) :
    cgUnderlyingMap (F.map (σ.obj a) (σ.obj b)) (singEval ((σ.map a b).app d x) t) =
      cgUnderlyingMap (F.map (σ.obj a) (σ.obj b)) (singEval
        ((σ.map a b).app (op ⦋0⦌)
          ((nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm
            (thickeningEndpointPath a.as b.as hab))) (simplexBasepoint ⦋0⦌)) :=
  (singularToDiscrete_baseMap_apply F _ t).trans
    ((thickHom_label_eq_endpoint (singularToDiscrete F) σ a b hab x).trans
      (singularToDiscrete_baseMap_apply F _ (simplexBasepoint ⦋0⦌)).symm)

private abbrev ambientHom (A B : C) : CompactlyGeneratedWeakHausdorff.{u} :=
  A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B

theorem homMap_range_le_of_endpoint {n : ℕ}
    (σ : thickenedSimplex.{u} n ⟶ Sing C) (a b : thickenedSimplex.{u} n)
    (P : Set (ambientHom (C := C) (σ.obj a) (σ.obj b)).obj)
    (h : ∀ (hab : a.as ≤ b.as) {d : SimplexCategoryᵒᵖ} (x : (a ⟶[SSet.{u}] b).obj d)
        (t : SimplexCategory.toTop.{u}.obj d.unop),
      singEval ((σ.map a b).app (op ⦋0⦌)
          ((nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm
            (thickeningEndpointPath a.as b.as hab))) (simplexBasepoint ⦋0⦌) ∈ P →
      singEval ((σ.map a b).app d x) t ∈ P)
    (he : ∀ hab : a.as ≤ b.as, singEval ((σ.map a b).app (op ⦋0⦌)
          ((nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm
            (thickeningEndpointPath a.as b.as hab))) (simplexBasepoint ⦋0⦌) ∈ P)
    (hsat : ∀ {d : SimplexCategoryᵒᵖ}
      (x : ((σ.obj a) ⟶[SSet.{u}] (σ.obj b)).obj d) (t t'),
      singEval x t ∈ P → singEval x t' ∈ P) :
    Subcomplex.range (σ.map a b) ≤ Subcomplex.range (cgSingular.map (cgSubspaceInclusion _ P)) := by
  rw [singularRange_eq_vertexSpanned P (fun {d} x t t' h ↦ hsat (d := d) x t t' h)]
  rintro d _ ⟨x, rfl⟩ i
  by_cases hab : a.as ≤ b.as
  · erw [singEval_simplicialMap]
    exact h hab x _ (he hab)
  · have p : SimplicialThickening.Path a.as b.as := (show Fin (d.unop.len + 1) ⥤ SimplicialThickening.Path a.as b.as from x).obj 0
    exact (hab p.le).elim

end

end SaturatedHomRanges

section CoherentSimplexEdgeRestrictions

open CategoryTheory EnrichedCategory HigherAlgebra HigherToposTheory Opposite SSet
open HigherAlgebra.SimplicialCategory (simplexBasepoint singEval)
open HigherToposTheory.TopologicalCategory (discreteTopologicalCategory)
open scoped Simplicial

noncomputable section

abbrev oldOfEdge {n : ℕ} (θ : ⦋1⦌ ⟶ ⦋n⦌) (i : Fin 2) :
    thickenedSimplex.{u} n :=
  thickenedSimplexObj n (ULift.up (θ.toOrderHom i))

abbrev endpointVertex {C : SmallSimplicialCategory.{u}} {n : ℕ}
    (σ : thickenedSimplex.{u} n ⟶ C)
    (a b : thickenedSimplex.{u} n) (hab : a.as ≤ b.as) :=
  (σ.map a b).app (op ⦋0⦌)
    ((nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm
      (thickeningEndpointPath a.as b.as hab))

theorem edgeRestriction_iff_endpoint
    {C : TopologicalCategory.{u, u}} (F : C ⟶ discreteTopologicalCategory FinitePointed.{u})
    (P : ∀ {A B : FinitePointed.{u}}, (A ⟶ B) → Prop)
    {n : ℕ} (σ : thickenedSimplex.{u} n ⟶ Sing C)
    (θ : ⦋1⦌ ⟶ ⦋n⦌)
    {a b : thickenedSimplex.{u} n} (ha : oldOfEdge θ 0 = a) (hb : oldOfEdge θ 1 = b)
    (hab : a.as ≤ b.as) :
    edgeWithLabel (fun {_ _} ↦ P)
      ((SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ) ≫
        (topologicalNerveMap F ≫ (discreteTopologicalNerveIso FinitePointed.{u}).inv)) ↔
      P (cgUnderlyingMap (F.map (σ.obj a) (σ.obj b))
        (singEval (endpointVertex σ a b hab) (simplexBasepoint ⦋0⦌))) := by
  subst a
  subst b
  obtain ⟨e, he, hm⟩ := exists_coherentNerveEdge_of_simplex σ θ
  have he' : e.val = SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ :=
    he.trans (SSet.yonedaEquiv.injective (by
      erw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]))
  erw [← he']
  have h := projectedEdgeWithLabel_iff F (fun {_ _} ↦ P) e
  erw [hm] at h
  exact h

end

end CoherentSimplexEdgeRestrictions

section PresheafTotalVertices

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Limits SSet
open HigherAlgebra.SimplicialCategory (singEval simplexBasepoint)
open scoped Simplicial

noncomputable section

local notation "CG" => CompactlyGeneratedWeakHausdorff

private abbrev zeroThickenedVertex : thickenedSimplex.{u} 0 := thickenedSimplexObj 0 ⟨0⟩
private abbrev leftThickenedVertex : thickenedSimplex.{u} 1 := thickenedSimplexObj 1 ⟨0⟩
private abbrev rightThickenedVertex : thickenedSimplex.{u} 1 := thickenedSimplexObj 1 ⟨1⟩

variable (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)

private abbrev coneApexPoint : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F) :=
  SSet.const (coneApex C F)
private abbrev coneInclNerveMap := topologicalNerveMap (coneIncl C F)

def presheafTotalVertexBase (z : (TotalAt C F) _⦋0⦌) : C :=
  (SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ (overOfPresheaf C F).hom) :
    thickenedSimplex.{u} 0 ⟶ Sing C).obj zeroThickenedVertex

private abbrev vertexCone (z : (TotalAt C F) _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (coneApexPoint C F) :=
  SSet.yonedaEquiv.symm z ≫
    pullback.fst (simplicialOvercategoryProjection (coneApexPoint C F)) (coneInclNerveMap C F)

private theorem vertexCone_old (z : (TotalAt C F) _⦋0⦌) :
    (chart (vertexCone C F z)).obj leftThickenedVertex =
      (coneSome C F (presheafTotalVertexBase C F z) : Sing (ConeCat C F)) := by
  have h : vertexCone C F z ≫ simplicialOvercategoryProjection (coneApexPoint C F) =
      (SSet.yonedaEquiv.symm z ≫ (overOfPresheaf C F).hom) ≫ coneInclNerveMap C F := by
    unfold vertexCone
    change (SSet.yonedaEquiv.symm z ≫ pullback.fst _ _) ≫ _ =
      (SSet.yonedaEquiv.symm z ≫ pullback.snd _ _) ≫ _
    rw [Category.assoc, Category.assoc, pullback.condition]
  have he := congrArg SSet.yonedaEquiv h
  have ho := chart_base (C := ConeCat C F) (Z := coneNone C F) (vertexCone C F z)
  have he' := ho.symm.trans he
  erw [SSet.yonedaEquiv_comp] at he'
  exact congrArg (fun q : thickenedSimplex.{u} 0 ⟶ Sing (ConeCat C F) ↦
    q.obj zeroThickenedVertex) he'

private theorem vertexCone_new (z : (TotalAt C F) _⦋0⦌) :
    (chart (vertexCone C F z)).obj rightThickenedVertex = (coneNone C F : Sing (ConeCat C F)) :=
  chart_last (coneNone C F) 0 (vertexCone C F z)

/-- A vertex of the total space records a point of the presheaf over its base vertex. -/
def presheafTotalVertexValue (z : (TotalAt C F) _⦋0⦌) :
    (F.obj (presheafTotalVertexBase C F z)).obj := by
  let K := chart (vertexCone C F z)
  let e := endpointVertex K leftThickenedVertex rightThickenedVertex (by decide)
  have h := congrArg₂ (fun (a b : ConeCat C F) ↦ ((a ⟶[CG] b).obj : Type u))
    (vertexCone_old C F z) (vertexCone_new C F z)
  exact cast h (singEval e (simplexBasepoint ⦋0⦌))

end

end PresheafTotalVertices

section DiscreteGroupoidAndContractibleFiberHelpers

open CategoryTheory EnrichedCategory HigherAlgebra HigherToposTheory HomotopicalAlgebra Limits
  MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.TopologicalCategory (discreteSpace discreteTopologicalCategory
  discreteHomotopyFunctor)
open HigherAlgebra.SimplicialCategory (simplexBasepoint singEval singMk singEval_singMk
  singEval_discrete_const singEval_ext singEval_map singEval_simplicialMap
  topologicalToNerve_eq_toNerve singularToDiscrete singularToDiscrete_baseMap_apply)
open HigherAlgebra.Topology
open LeanFormalizations.Quasicategories (rightFibrations kanComplex_standardPoint
  fibration_of_rightFibrations_of_kanComplex kanComplex_pullback_of_rightFibrations
  vertexFiberMap)
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : (Δ[0] : SSet.{u}).KanComplex :=
  kanComplex_standardPoint

private theorem kanComplex_of_all_edges_isIso (C : SSet.{u}) [C.Quasicategory]
    (h : ∀ e : C _⦋1⦌, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e))) :
    C.KanComplex := by
  have htop : equivalenceCore C = ⊤ :=
    eq_top_iff.2 ((isGreatest_equivalences_equivalenceCore C).2 fun e ↦ h e.1)
  let : (equivalenceCore C : SSet.{u}).KanComplex := equivalenceCore_kanComplex C
  exact HigherToposTheory.CartesianSectionComparison.kanComplex_of_iso
    (Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso C).symm

theorem kanComplex_topologicalNerve_discrete_of_isGroupoid
    (G : Type u) [SmallCategory G] [IsGroupoid G] :
    (topologicalNerve (discreteTopologicalCategory G)).KanComplex := by
  let : (nerve G).KanComplex := HigherToposTheory.kanComplex_nerve_of_isGroupoid G
  exact HigherToposTheory.CartesianSectionComparison.kanComplex_of_iso
    (discreteTopologicalNerveIso G).symm

private theorem kanComplex_codomain_of_isCategoricalEquivalence {X Y : SSet.{u}}
    [X.KanComplex] [Y.Quasicategory] {f : X ⟶ Y}
    (hf : SimplicialMap.IsCategoricalEquivalence f) : Y.KanComplex := by
  have hGX : IsGroupoid X.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  let G := SSet.mapHomotopyCategory f
  let : G.IsEquivalence := hf.isEquivalence_mapHomotopyCategory
  let ff := Functor.FullyFaithful.ofFullyFaithful G
  refine kanComplex_of_all_edges_isIso Y fun e ↦ ?_
  let m := SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)
  let e₁ := G.objObjPreimageIso (SSet.HomotopyCategory.mk (Y.δ 1 e))
  let e₂ := G.objObjPreimageIso (SSet.HomotopyCategory.mk (Y.δ 0 e))
  let m' := ff.preimage (e₁.hom ≫ m ≫ e₂.inv)
  let : IsIso m' := hGX.all_isIso m'
  let : IsIso (G.map m') := inferInstance
  have hm' : G.map m' = e₁.hom ≫ m ≫ e₂.inv := ff.map_preimage _
  let : IsIso (e₁.hom ≫ m ≫ e₂.inv) := hm' ▸ inferInstance
  have hm_eq : e₁.inv ≫ (e₁.hom ≫ m ≫ e₂.inv) ≫ e₂.hom = m := by
    simp
  change IsIso m
  rw [← hm_eq]
  infer_instance

theorem kanComplex_topologicalNerve_codomain_of_isGeometricEquivalence
    {C D : TopologicalCategory.{u, u}} [hC : (topologicalNerve C).KanComplex]
    {Φ : C ⟶ D} (hΦ : TopologicalCategory.IsGeometricEquivalence Φ) :
    (topologicalNerve D).KanComplex :=
  @kanComplex_codomain_of_isCategoricalEquivalence (topologicalNerve C) (topologicalNerve D)
    hC (topologicalNerve_quasicategory D) (topologicalNerveMap Φ)
    ((TopologicalCategory.isGeometricEquivalence_iff_topologicalNerve Φ).1 hΦ)

theorem simplicialGeometricWeakEquivalences_topologicalNerveMap_of_isGeometricEquivalence
    {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    (hΦ : TopologicalCategory.IsGeometricEquivalence Φ) :
    simplicialGeometricWeakEquivalences (topologicalNerveMap Φ) := by
  let : (topologicalNerveFunctor.obj C).Quasicategory := topologicalNerve_quasicategory C
  let : (topologicalNerveFunctor.obj D).Quasicategory := topologicalNerve_quasicategory D
  exact simplicialGeometricWeakEquivalences_of_categoricalEquivalences
    ((TopologicalCategory.isGeometricEquivalence_iff_topologicalNerve Φ).1 hΦ).categoricalEquivalences

theorem kanComplex_totalAt_of_kanComplex_base
    (C : TopologicalCategory.{u, u}) [(topologicalNerve C).KanComplex] (F : TopPresheaf C) :
    (TotalAt C F).KanComplex := by
  let : Fibration (overOfPresheaf C F).hom :=
    fibration_of_rightFibrations_of_kanComplex (overOfPresheaf C F).hom
      (rightFibrations_overOfPresheaf C F)
  exact isFibrant_of_fibration (overOfPresheaf C F).hom

theorem simplicialGeometricWeakEquivalences_overOfPresheafMap_of_kanBase
    {C D : TopologicalCategory.{u, u}}
    [(topologicalNerve C).KanComplex] [(topologicalNerve D).KanComplex]
    {Φ : C ⟶ D} {F : TopPresheaf C} {G : TopPresheaf D}
    (τ : TopPresheafMap Φ F G)
    (hΦ : simplicialGeometricWeakEquivalences (topologicalNerveMap Φ))
    (happ : ∀ A : C, simplicialGeometricWeakEquivalences (cgSingular.map (τ.app A))) :
    simplicialGeometricWeakEquivalences (overOfPresheafMap τ) := by
  let p₁ := (overOfPresheaf C F).hom
  let p₂ := (overOfPresheaf D G).hom
  refine simplicialGeometricWeakEquivalences_of_rightFibration_over_kanEquiv
    (rightFibrations_overOfPresheaf C F) (rightFibrations_overOfPresheaf D G)
    (overOfPresheafMap τ) (topologicalNerveMap Φ) (overOfPresheafMap_w τ) hΦ fun x ↦ ?_
  let A : C := coherentNerveVertexEquiv (cgSingularEnrichmentFunctor.obj C) x
  have hx : topNerveVertex C A = x := Equiv.symm_apply_apply _ x
  rw [← hx]
  let vA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C := SSet.const (topNerveVertex C A)
  let vFA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D := SSet.const (topNerveVertex D (Φ.obj A))
  let vImg : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D :=
    SSet.const ((topologicalNerveMap Φ).app (op ⦋0⦌) (topNerveVertex C A))
  have hv_eq : vImg = vFA := congrArg SSet.const (topNerveMap_vertex Φ A)
  let isoTarget : pullback p₂ vImg ≅ pullback p₂ vFA :=
    { hom := pullback.map p₂ vImg p₂ vFA (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
        (by rw [Category.id_comp, Category.comp_id, hv_eq])
      inv := pullback.map p₂ vFA p₂ vImg (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
        (by rw [Category.id_comp, Category.comp_id, hv_eq])
      hom_inv_id := pullback.hom_ext (by simp [pullback.map]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      inv_hom_id := pullback.hom_ext (by simp [pullback.map]) (stdSimplex.isTerminalObj₀.hom_ext _ _) }
  have hcomm : presheafFiberComparison C F A ≫
      fiberMapOfSquare (overOfPresheafMap τ) (topologicalNerveMap Φ)
        (overOfPresheafMap_w τ) (topNerveVertex C A) ≫
      isoTarget.hom =
      cgSingular.map (τ.app A) ≫ presheafFiberComparison D G (Φ.obj A) := by
    apply pullback.hom_ext
    · dsimp only [isoTarget, pullback.map, fiberMapOfSquare, p₂, vImg, vFA]
      simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
      exact presheafFiberComparison_naturality_fst τ A
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hRHS : simplicialGeometricWeakEquivalences
      (cgSingular.map (τ.app A) ≫ presheafFiberComparison D G (Φ.obj A)) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (happ A)
      (simplicialGeometricWeakEquivalences_presheafFiberComparison D G (Φ.obj A))
  rw [← hcomm] at hRHS
  have hpost : simplicialGeometricWeakEquivalences
      (fiberMapOfSquare (overOfPresheafMap τ) (topologicalNerveMap Φ)
        (overOfPresheafMap_w τ) (topNerveVertex C A) ≫ isoTarget.hom) :=
    simplicialGeometricWeakEquivalences.of_precomp _ _
      (simplicialGeometricWeakEquivalences_presheafFiberComparison C F A) hRHS
  let : IsIso isoTarget.hom := isoTarget.isIso_hom
  exact simplicialGeometricWeakEquivalences.of_postcomp _ isoTarget.hom
    (simplicialGeometricWeakEquivalences.of_isIso isoTarget.hom) hpost

abbrev constSSet (T : Type u) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj T

private def constDiscreteIso (T : Type u) : nerve (Discrete T) ≅ constSSet T where
  hom :=
    { app := fun d ↦ TypeCat.ofHom fun c ↦ (c.obj (0 : Fin (d.unop.len + 1))).as
      naturality := fun {d₁ d₂} α ↦ by
        apply ConcreteCategory.hom_ext
        intro c
        exact Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le (α.unop.toOrderHom 0)))) |>.symm }
  inv :=
    { app := fun d ↦ TypeCat.ofHom fun s ↦ (Functor.const (Fin (d.unop.len + 1))).obj ⟨s⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro c
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact Discrete.ext (Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le i))))
  inv_hom_id := rfl

instance kanComplex_constSSet (T : Type u) : (constSSet T).KanComplex := by
  let : IsGroupoid (Discrete T) := ⟨fun {x y} f ↦ by
    cases Discrete.ext (Discrete.eq_of_hom f)
    rw [Subsingleton.elim f (𝟙 x)]
    infer_instance⟩
  let : (nerve (Discrete T)).KanComplex :=
    HigherToposTheory.kanComplex_nerve_of_isGroupoid (Discrete T)
  exact HigherToposTheory.CartesianSectionComparison.kanComplex_of_iso
    (constDiscreteIso T).symm

instance quasicategory_constSSet (T : Type u) : (constSSet T).Quasicategory :=
  inferInstance

def constSSetSingIso (T : Type u) :
    constSSet T ≅ cgSingular.obj (discreteSpace T) where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun s ↦
        singMk (X := discreteSpace T) (ContinuousMap.const _ (show (discreteSpace T).obj from s))
      naturality := by
        intro d₁ d₂ α
        apply ConcreteCategory.hom_ext
        intro s
        apply singEval_ext
        intro u
        change singEval (singMk (X := discreteSpace T)
            (ContinuousMap.const _ (show (discreteSpace T).obj from s))) u =
          singEval ((cgSingular.obj (discreteSpace T)).map α
            (singMk (X := discreteSpace T)
              (ContinuousMap.const _ (show (discreteSpace T).obj from s)))) u
        rw [singEval_simplicialMap, singEval_singMk, singEval_singMk]
        rfl }
  inv :=
    { app := fun d ↦ TypeCat.ofHom fun σ ↦ (show T from singEval σ (simplexBasepoint d.unop))
      naturality := by
        intro d₁ d₂ α
        apply ConcreteCategory.hom_ext
        intro σ
        change singEval ((cgSingular.obj (discreteSpace T)).map α σ) (simplexBasepoint d₂.unop) =
          singEval σ (simplexBasepoint d₁.unop)
        rw [singEval_simplicialMap]
        exact singEval_discrete_const σ _ _ }
  hom_inv_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    exact singEval_singMk (X := discreteSpace T)
      (ContinuousMap.const _ (show (discreteSpace T).obj from s)) (simplexBasepoint d.unop)
  inv_hom_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
    apply singEval_ext; intro u
    change singEval (singMk (X := discreteSpace T)
        (ContinuousMap.const _ (show (discreteSpace T).obj from
          singEval σ (simplexBasepoint d.unop)))) u = singEval σ u
    rw [singEval_singMk]
    exact singEval_discrete_const σ (simplexBasepoint d.unop) u

def stdZeroSimplex (d : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj d :=
  stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)

instance subsingleton_stdZero_obj (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{u}).obj d) :=
  stdSimplex.objEquiv.injective.subsingleton

def constSSetDesc {T : Type u} {Y : SSet.{u}}
    (pt : T → ((Δ[0] : SSet.{u}) ⟶ Y)) : constSSet T ⟶ Y where
  app d := TypeCat.ofHom fun s ↦ (pt s).app d (stdZeroSimplex d)
  naturality {d₁ d₂} α := by
    apply ConcreteCategory.hom_ext
    intro s
    change (pt s).app d₂ (stdZeroSimplex d₂) = Y.map α ((pt s).app d₁ (stdZeroSimplex d₁))
    have hnat : (pt s).app d₂ ((Δ[0] : SSet.{u}).map α (stdZeroSimplex d₁)) =
        Y.map α ((pt s).app d₁ (stdZeroSimplex d₁)) :=
      ConcreteCategory.congr_hom ((pt s).naturality α) (stdZeroSimplex d₁)
    rw [← hnat]
    exact congrArg ((pt s).app d₂) (Subsingleton.elim _ _)

theorem constSSetDesc_comp {T : Type u} {Y Z : SSet.{u}}
    (pt : T → ((Δ[0] : SSet.{u}) ⟶ Y)) (g : Y ⟶ Z) :
    constSSetDesc pt ≫ g = constSSetDesc (fun s ↦ pt s ≫ g) :=
  rfl

theorem const_comp_constSSetDesc {T : Type u} {Y : SSet.{u}}
    (pt : T → ((Δ[0] : SSet.{u}) ⟶ Y)) (s : T) :
    (SSet.const (s : (constSSet T) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ constSSet T) ≫
      constSSetDesc pt = pt s := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  change (pt s).app (op ⦋0⦌) (stdZeroSimplex (op ⦋0⦌)) =
    (pt s).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  exact congrArg ((pt s).app (op ⦋0⦌)) (Subsingleton.elim _ _)

private theorem contractibleSpace_finPi.{v} (n : ℕ) : ∀ (X : Fin n → Type v)
    (_ : ∀ i, TopologicalSpace (X i)) (_ : ∀ i, ContractibleSpace (X i)),
    ContractibleSpace (∀ i, X i) := by
  induction n with
  | zero =>
      intro X _ _
      let : Nonempty (∀ i : Fin 0, X i) := ⟨fun i ↦ Fin.elim0 i⟩
      let : Subsingleton (∀ i : Fin 0, X i) := ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
      infer_instance
  | succ n ih =>
      intro X _ _
      let : ContractibleSpace (∀ i : Fin n, X i.succ) :=
        ih (fun i ↦ X i.succ) inferInstance inferInstance
      let e : (∀ i : Fin (n + 1), X i) ≃ₜ X 0 × (∀ i : Fin n, X i.succ) :=
        { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          invFun := fun p i ↦ Fin.cases p.1 p.2 i
          left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun ⟨_, _⟩ ↦ rfl
          continuous_toFun := (continuous_apply 0).prodMk
            (continuous_pi fun i ↦ continuous_apply i.succ)
          continuous_invFun := continuous_pi fun i ↦
            Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i }
      exact e.contractibleSpace

private def castHomeomorph.{u₁, u₂} {α : Type u₁} (X : α → Type u₂)
    [∀ a, TopologicalSpace (X a)] {i j : α} (h : i = j) : X i ≃ₜ X j :=
  h ▸ Homeomorph.refl (X i)

private theorem castHomeomorph_apply.{u₁, u₂} {α : Type u₁} (X : α → Type u₂)
    [∀ a, TopologicalSpace (X a)] {i j : α} (h : i = j) (x : X i) :
    castHomeomorph X h x = cast (congrArg X h) x := by
  subst h; rfl

theorem contractibleSpace_pi.{u₁, u₂} {I : Type u₁} [Finite I] {X : I → Type u₂}
    [∀ i, TopologicalSpace (X i)] [∀ i, ContractibleSpace (X i)] :
    ContractibleSpace (∀ i, X i) := by
  let : Fintype I := Fintype.ofFinite I
  let d := Fintype.card I
  let eI : I ≃ Fin d := Fintype.equivFin I
  let : ContractibleSpace (∀ k : Fin d, X (eI.symm k)) :=
    contractibleSpace_finPi d (fun k ↦ X (eI.symm k)) inferInstance inferInstance
  let e : (∀ k : Fin d, X (eI.symm k)) ≃ₜ (∀ i : I, X i) :=
    { toFun := fun f i ↦ cast (congrArg X (eI.symm_apply_apply i)) (f (eI i))
      invFun := fun g k ↦ g (eI.symm k)
      left_inv := fun f ↦ funext fun k ↦ by
        have haux : ∀ (k' : Fin d) (_ : k' = k) (hi : eI.symm k' = eI.symm k),
            cast (congrArg X hi) (f k') = f k := by
          rintro _ rfl _; rfl
        exact haux (eI (eI.symm k)) (eI.apply_symm_apply k) (eI.symm_apply_apply (eI.symm k))
      right_inv := fun g ↦ funext fun i ↦ by
        have haux : ∀ (j : I) (_ : j = i) (hi : j = i),
            cast (congrArg X hi) (g j) = g i := by
          rintro _ rfl _; rfl
        exact haux (eI.symm (eI i)) (eI.symm_apply_apply i) (eI.symm_apply_apply i)
      continuous_toFun := continuous_pi fun i ↦ by
        have h : (fun f : ∀ k : Fin d, X (eI.symm k) ↦
            cast (congrArg X (eI.symm_apply_apply i)) (f (eI i))) =
            (castHomeomorph X (eI.symm_apply_apply i)) ∘ (fun f ↦ f (eI i)) := by
          funext f
          exact (castHomeomorph_apply X (eI.symm_apply_apply i) (f (eI i))).symm
        rw [h]
        exact (castHomeomorph X (eI.symm_apply_apply i)).continuous.comp
          (continuous_apply (eI i))
      continuous_invFun := continuous_pi fun k ↦ continuous_apply (eI.symm k) }
  exact e.symm.contractibleSpace

private def pointHomotopyEquivOfContractible {Y : Type u} [TopologicalSpace Y]
    [ContractibleSpace Y] (y₀ : Y) :
    ContinuousMap.HomotopyEquiv (ULift.{u} Unit) Y where
  toFun := ContinuousMap.const (ULift.{u} Unit) y₀
  invFun := ContinuousMap.const Y (ULift.up ())
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := by
    obtain ⟨p, hp⟩ := id_nullhomotopic Y
    let γ := PathConnectedSpace.somePath p y₀
    have hγ : ContinuousMap.Homotopic (ContinuousMap.const Y p) (ContinuousMap.const Y y₀) :=
      ⟨{ toFun := fun z ↦ γ z.1
         continuous_toFun := γ.continuous.comp continuous_fst
         map_zero_left := fun _ ↦ γ.source
         map_one_left := fun _ ↦ γ.target }⟩
    exact (hp.trans hγ).symm

theorem simplicialGeometricWeakEquivalences_discreteToSubspace_of_contractibleFibers
    {T : Type u} {X : CompactlyGeneratedWeakHausdorff.{u}} {S : Set X.obj}
    (sec : T → ↥S)
    (π : ↥S → T)
    (hπ_cont : Continuous (fun s : ↥S ↦ (show TopCat.discrete.obj T from π s)))
    (hsec : ∀ t : T, π (sec t) = t)
    (hcontr : ∀ t : T, ContractibleSpace ↥(π ⁻¹' {t})) :
    simplicialGeometricWeakEquivalences
      (cgSingular.map
        ((cgSubspaceHomEquiv (discreteSpace T) X S).symm
          ⟨fun t ↦ sec t,
            (continuous_of_discreteTopology :
              Continuous (fun t : (discreteSpace T).obj ↦ sec t))⟩)) := by
  let g : discreteSpace T ⟶ cgSubspace X S :=
    (cgSubspaceHomEquiv (discreteSpace T) X S).symm
      ⟨fun t ↦ sec t,
        (continuous_of_discreteTopology :
          Continuous (fun t : (discreteSpace T).obj ↦ sec t))⟩
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  have hπ_open : ∀ t : T, IsOpen (π ⁻¹' {t}) := fun t ↦
    isOpen_discrete ({t} : Set T) |>.preimage hπ_cont
  let e_open : ↥S ≃ₜ Σ t : T, ↥(π ⁻¹' {t}) := sigmaOpenFibers π hπ_open
  let e_unit : T ≃ₜ Σ _ : T, ULift.{u} Unit :=
    { toFun := fun t ↦ ⟨t, ULift.up ()⟩
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let e_fib : ∀ t : T, ContinuousMap.HomotopyEquiv (ULift.{u} Unit) ↥(π ⁻¹' {t}) := fun t ↦
    @pointHomotopyEquivOfContractible ↥(π ⁻¹' {t}) _ (hcontr t) ⟨sec t, hsec t⟩
  let e_tot : ContinuousMap.HomotopyEquiv T ↥S :=
    e_unit.toHomotopyEquiv.trans
      ((sigmaCenterEquiv e_fib).trans e_open.symm.toHomotopyEquiv)
  have hsq : cgSingular.map g ≫ (cgSubspaceSingularIso X S).hom =
      (cgSingularIso.app (discreteSpace T)).hom ≫
        TopCat.toSSet.map (TopCat.ofHom e_tot.toFun : TopCat.of T ⟶ TopCat.of ↥S) := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
    apply ULift.ext; apply TopCat.hom_ext; apply ContinuousMap.ext; intro u
    change ((cgSubspaceSingularIso X S).hom.app d ((cgSingular.map g).app d σ)).down.hom u =
      e_tot.toFun (singEval σ u)
    rw [cgSubspaceSingularIso_apply, singEval_map]
    rfl
  have hwe_top : simplicialGeometricWeakEquivalences
      (TopCat.toSSet.map (TopCat.ofHom e_tot.toFun : TopCat.of T ⟶ TopCat.of ↥S)) :=
    simplicialGeometricWeakEquivalences_toSSet_of_homotopyEquiv e_tot
  have hRHS : simplicialGeometricWeakEquivalences
      ((cgSingularIso.app (discreteSpace T)).hom ≫
        TopCat.toSSet.map (TopCat.ofHom e_tot.toFun : TopCat.of T ⟶ TopCat.of ↥S)) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _) hwe_top
  rw [← hsq] at hRHS
  exact simplicialGeometricWeakEquivalences.of_postcomp _ (cgSubspaceSingularIso X S).hom
    (simplicialGeometricWeakEquivalences.of_isIso _) hRHS

end

end DiscreteGroupoidAndContractibleFiberHelpers

end

end HigherAlgebra.Topology
