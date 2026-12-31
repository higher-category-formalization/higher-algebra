module

public import HigherAlgebra.MarkedSimplicialSet.MarkedFibrations
public import HigherAlgebra.MarkedSimplicialSet.MappingSpaceInclusion
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.SimplicialCategory.NerveInjective
import HigherToposTheory.Chapter1.SimplicialNerveFibrations
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport

/-!
# Fewer marked edges

Let `T₀ ⊆ T₁` be sets of edges of a simplicial set `S` that contain the degenerate edges. A marked
fibration over `S` for `T₁` is also a marked fibration for `T₀` if only its marked edges over `T₀`
stay marked. This gives a simplicial functor `restrict` between the simplicial categories of marked
fibrations. On nerves it is injective and an inner fibration.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.SimplicialCategory
open HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge simplicialEnrichmentULiftMap
  simplicialNerveFunctor)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.MarkedOver

noncomputable section

variable {S : SSet.{u}} {T₀ T₁ : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- An object with marked edges over `T₀`, as an object with marked edges over `T₁`. -/
@[expose]
def extendEdges (h : T₀ ⊆ T₁) (X : MarkedOver T₀) : MarkedOver T₁ :=
  ⟨X.obj, fun e he ↦ h (X.property e he)⟩

/-- The object in which only the marked edges over `T₀` stay marked. -/
@[expose]
def restrictEdges (h₀ : ∀ s : S _⦋0⦌, SSet.const s ∈ T₀) (X : MarkedOver T₁) : MarkedOver T₀ :=
  (restrictMarking h₀).obj X.obj

variable (h : T₀ ⊆ T₁) (h₀ : ∀ s : S _⦋0⦌, SSet.const s ∈ T₀)

/-- The maps from `X` to `Y` that preserve the marked edges over `T₀`. -/
private theorem exists_hom (X : MarkedOver T₀) (Y : MarkedOver T₁) :
    ∃ θ : (extendEdges h X ⟶[SSet.{u}] Y) ≅ (X ⟶[SSet.{u}] restrictEdges h₀ Y),
      θ.hom ≫ homInclusion X (restrictEdges h₀ Y) = homInclusion (extendEdges h X) Y := by
  obtain ⟨a, ha⟩ := (exists_uncurry_comp_homInclusion_iff (X := X) (Y := restrictEdges h₀ Y)
    (uncurry (𝟙 _ ≫ homInclusion (extendEdges h X) Y))).2 ⟨uncurry_comp_homInclusion_comp _,
      fun e he f ↦ ⟨lift_comp_uncurry_mem_marked (𝟙 _) (X := extendEdges h X) he f, by
        have h₁ := uncurry_comp_homInclusion_comp (𝟙 (extendEdges h X ⟶[SSet.{u}] Y))
        refine (congrArg (· ∈ T₀) ((Category.assoc _ _ _).trans ((congrArg (lift e f ≫ ·) h₁).trans
          (lift_fst_assoc _ _ _)))).mpr (X.property e he)⟩⟩
  obtain ⟨b, hb⟩ := (exists_uncurry_comp_homInclusion_iff (X := extendEdges h X) (Y := Y)
    (uncurry (𝟙 _ ≫ homInclusion X (restrictEdges h₀ Y)))).2 ⟨uncurry_comp_homInclusion_comp _,
      fun e he f ↦ (lift_comp_uncurry_mem_marked (𝟙 _) (Y := restrictEdges h₀ Y) he f).1⟩
  have ha := (uncurry_injective ha).trans (Category.id_comp _)
  have hb := (uncurry_injective hb).trans (Category.id_comp _)
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · rw [← cancel_mono (homInclusion (extendEdges h X) Y), Category.assoc, hb, Category.id_comp]
    exact ha
  · rw [← cancel_mono (homInclusion X (restrictEdges h₀ Y)), Category.assoc, ha, Category.id_comp]
    exact hb

/-- The mapping space from `X` to `Y`, where the marked edges of `X` lie over `T₀`, does not change
if only the marked edges of `Y` over `T₀` stay marked. -/
def extendRestrictIso (X : MarkedOver T₀) (Y : MarkedOver T₁) :
    (extendEdges h X ⟶[SSet.{u}] Y) ≅ (X ⟶[SSet.{u}] restrictEdges h₀ Y) :=
  (exists_hom h h₀ X Y).choose

/-- The isomorphism `extendRestrictIso` does not change the underlying maps. -/
@[reassoc]
theorem extendRestrictIso_hom_comp (X : MarkedOver T₀) (Y : MarkedOver T₁) :
    (extendRestrictIso h h₀ X Y).hom ≫ homInclusion X (restrictEdges h₀ Y) =
      homInclusion (extendEdges h X) Y :=
  (exists_hom h h₀ X Y).choose_spec

/-- The identity map of simplicial sets, from the object with fewer marked edges. -/
def extendRestrictHom (X : MarkedOver T₁) : extendEdges h (restrictEdges h₀ X) ⟶ X :=
  ObjectProperty.homMk ((restrictMarkingAdjunction h₀).counit.app X.obj)

/-- The map `extendRestrictHom` is the identity on the underlying simplicial sets. -/
theorem extendRestrictHom_hom (X : MarkedOver T₁) :
    (extendRestrictHom h h₀ X).hom.left.hom = 𝟙 X.obj.left.obj := by
  rfl

/-- Precomposition with the identity is the identity of the function space. -/
theorem pre_id_app (A Y : SSet.{u}) : (pre (𝟙 A)).app Y = 𝟙 _ := by
  rw [MonoidalClosed.pre_id]
  rfl

/-- The inclusion of the maps that preserve the marked edges over `T₁` into the maps that preserve
the marked edges over `T₀`. -/
def restrictMap (X Y : MarkedOver T₁) :
    (X ⟶[SSet.{u}] Y) ⟶ (restrictEdges h₀ X ⟶[SSet.{u}] restrictEdges h₀ Y) :=
  precomp (extendRestrictHom h h₀ X) Y ≫ (extendRestrictIso h h₀ _ _).hom

/-- The map `restrictMap` does not change the underlying maps. -/
@[reassoc]
theorem restrictMap_comp_homInclusion (X Y : MarkedOver T₁) :
    restrictMap h h₀ X Y ≫ homInclusion (restrictEdges h₀ X) (restrictEdges h₀ Y) =
      homInclusion X Y := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (extendRestrictIso_hom_comp h h₀ _ _)).trans
    ((precomp_comp_homInclusion _ _).trans ?_))
  have hp : (pre (extendRestrictHom h h₀ X).hom.left.hom).app Y.obj.left.obj = 𝟙 _ :=
    (congrArg (fun f ↦ (pre f).app Y.obj.left.obj) (extendRestrictHom_hom h h₀ X)).trans
      (pre_id_app _ _)
  exact (congrArg (homInclusion X Y ≫ ·) hp).trans (Category.comp_id _)

/-- The map `restrictMap` between mapping spaces is a monomorphism. -/
instance (X Y : MarkedOver T₁) : Mono (restrictMap h h₀ X Y) := by
  have : Mono (restrictMap h h₀ X Y ≫ homInclusion (restrictEdges h₀ X) (restrictEdges h₀ Y)) := by
    rw [restrictMap_comp_homInclusion]
    exact inferInstanceAs (Mono (homInclusion X Y))
  exact mono_of_mono _ (homInclusion (restrictEdges h₀ X) (restrictEdges h₀ Y))

/-- The maps `restrictMap` preserve identities. -/
theorem eId_comp_restrictMap (X : MarkedOver T₁) :
    eId SSet.{u} X ≫ restrictMap h h₀ X X = eId SSet.{u} (restrictEdges h₀ X) := by
  rw [← cancel_mono (homInclusion (restrictEdges h₀ X) (restrictEdges h₀ X)), Category.assoc,
    restrictMap_comp_homInclusion]
  exact (eId_comp_homInclusion X).trans (eId_comp_homInclusion (restrictEdges h₀ X)).symm

/-- The maps `restrictMap` preserve composition. -/
theorem eComp_comp_restrictMap (X Y Z : MarkedOver T₁) :
    eComp SSet.{u} X Y Z ≫ restrictMap h h₀ X Z =
      (restrictMap h h₀ X Y ⊗ₘ restrictMap h h₀ Y Z) ≫
        eComp SSet.{u} (restrictEdges h₀ X) (restrictEdges h₀ Y) (restrictEdges h₀ Z) := by
  rw [← cancel_mono (homInclusion (restrictEdges h₀ X) (restrictEdges h₀ Z)), Category.assoc,
    restrictMap_comp_homInclusion, Category.assoc]
  refine (eComp_comp_homInclusion X Y Z).trans (Eq.trans ?_ (congrArg (_ ≫ ·)
    (eComp_comp_homInclusion (restrictEdges h₀ X) (restrictEdges h₀ Y) (restrictEdges h₀ Z)).symm))
  refine Eq.trans ?_ (tensorHom_comp_tensorHom_assoc _ _ _ _ _).symm
  exact (congrArg₂ (fun a b ↦ (a ⊗ₘ b) ≫ MonoidalClosed.comp _ _ _)
    (restrictMap_comp_homInclusion h h₀ X Y) (restrictMap_comp_homInclusion h h₀ Y Z)).symm

/-- The map `restrictMap` between mapping spaces is a Kan fibration if its target is a marked
fibration. -/
theorem fibration_restrictMap (h₁ : ∀ s : S _⦋0⦌, SSet.const s ∈ T₁) (X : MarkedOver T₁)
    (Y : MarkedFibration T₁) : Fibration (restrictMap h h₀ X Y.1) := by
  have := hasTerminal_markedOver h₁
  have := isLocallyPresentable h₁
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := MarkedOver T₁)
  have : HasFiniteLimits (MarkedOver T₁) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (MarkedOver T₁) := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  have := fibration_precomp h₁ ((isMarkedFibration_iff_isLocal h₁).1 Y.2) (extendRestrictHom h h₀ X)
    (show Mono (𝟙 X.obj.left.obj) from inferInstance)
  exact inferInstanceAs (Fibration (_ ≫ _))

include h in
/-- Restriction to fewer marked edges preserves marked fibrations. -/
theorem isMarkedFibration_restrictEdges {X : MarkedOver T₁} (hX : IsMarkedFibration X) :
    IsMarkedFibration (restrictEdges h₀ X) := by
  refine ⟨hX.1, ?_, fun x e he hx ↦ ?_⟩
  · ext e
    change e ∈ X.obj.left.marked ∧ _ ↔ _
    rw [hX.2.1]
    exact ⟨fun H ↦ ⟨H.2, H.1.2⟩, fun H ↦ ⟨⟨h H.1, H.2⟩, H.1⟩⟩
  · obtain ⟨e', h₁, h₂, h₃⟩ := hX.2.2 x e (h he) hx
    exact ⟨e', ⟨h₁, h₃.symm ▸ he⟩, h₂, h₃⟩

namespace MarkedFibration

/-- A marked fibration for `T₁`, as a marked fibration for `T₀`. -/
@[expose]
def restrictObj (Z : MarkedFibration T₁) : MarkedFibration T₀ :=
  ⟨restrictEdges h₀ Z.1, isMarkedFibration_restrictEdges h h₀ Z.2⟩

/-- Restriction of the marked edges, as a functor enriched in simplicial sets. -/
@[expose]
def restrictEnriched : EnrichedFunctor SSet.{u} (MarkedFibration T₁) (MarkedFibration T₀) where
  obj := restrictObj h h₀
  map X Y := restrictMap h h₀ X.1 Y.1
  map_id X := eId_comp_restrictMap h h₀ X.1
  map_comp X Y Z := eComp_comp_restrictMap h h₀ X.1 Y.1 Z.1

/-- The simplicial functor that keeps only the marked edges over `T₀`. -/
abbrev restrict : simplicialCategory T₁ ⟶ simplicialCategory T₀ :=
  simplicialEnrichmentULiftMap.{u, u + 1} (MarkedFibration T₁) (restrictEnriched h h₀)

/-- A marked fibration is determined by its underlying map. -/
theorem ext {Z W : MarkedFibration T₁}
    (h : (⟨Z.1.obj.left.obj, Z.1.obj.hom.hom⟩ : Σ X : SSet.{u}, X ⟶ S) =
      ⟨W.1.obj.left.obj, W.1.obj.hom.hom⟩) : Z = W := by
  obtain ⟨⟨⟨⟨X, m, hc⟩, ⟨⟨⟩⟩, ⟨p, hp⟩⟩, hZ⟩, hZ'⟩ := Z
  obtain ⟨⟨⟨⟨Y, n, hd⟩, ⟨⟨⟩⟩, ⟨q, hq⟩⟩, hW⟩, hW'⟩ := W
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  obtain rfl : m = n := hZ'.2.1.trans hW'.2.1.symm
  rfl

/-- The functor `restrict` is injective on the simplices of the coherent nerves. -/
theorem injective_nerve_restrict (n : ℕ) :
    Function.Injective ((simplicialNerveFunctor.map (restrict h h₀)).app (op ⦋n⦌)) := by
  refine CoherentNerve.injective_map_app _ (fun Z W hZW ↦ ?_) (fun X Y n ↦ ?_) n
  · exact ext (congrArg (fun Z : MarkedFibration T₀ ↦
      (⟨Z.1.obj.left.obj, Z.1.obj.hom.hom⟩ : Σ X : SSet.{u}, X ⟶ S)) hZW)
  · have : Mono ((restrictMap h h₀ (show MarkedFibration T₁ from X).1
      (show MarkedFibration T₁ from Y).1).app n) := inferInstance
    exact fun a b hab ↦ ULift.down_injective
      ((mono_iff_injective _).1 this (congrArg ULift.down hab))

/-- The functor `restrict` is an inner fibration on the coherent nerves. -/
theorem innerFibration_nerve_restrict (h₁ : ∀ s : S _⦋0⦌, SSet.const s ∈ T₁) :
    InnerFibration (simplicialNerveFunctor.map (restrict h h₀)) := by
  refine HigherToposTheory.simplicialNerveMap_innerFibration _ fun X Y ↦ ?_
  have := fibration_restrictMap h h₀ h₁ (show MarkedFibration T₁ from X).1 Y
  exact HigherToposTheory.SplitUniverseQuillen.fibration_ulift.{u, u + 1} (restrictMap h h₀ _ _)

end MarkedFibration

end

end HigherAlgebra.MarkedOver
