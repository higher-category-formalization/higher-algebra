module

public import HigherAlgebra.Presentable.ColimitCategoryTensor.ColimitOperadDef
public import HigherAlgebra.Presentable.ColimitCategoryTensor.MultifunctorSpace
public import HigherToposTheory.Chapter5.ProductColimits

import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
import HigherAlgebra.Quasicategory.SpannedCores
import HigherToposTheory.Chapter3.MarkedSharpEnrichment
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.ColimitCompletion.Construction
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

/-!
# The spaces of multimorphisms in a smaller universe

Let `X` be a family of small ∞-categories indexed by a type `I` of the larger universe, and let
`e : I₀ ≃ I` be a bijection with a small type. The marked product of the `X i` is isomorphic to the
product of the small family `X ∘ e` with its natural marking (`prodMarkedIsoSmall`). It follows that
the space of multimorphisms `colimitMulSubcomplex 𝒦 I X Y` is the largest Kan complex in the
∞-category of functors `∏ i, X (e i) ⥤ Y` that preserve the colimits indexed by `𝒦` separately in
each variable (`colimitMulIsoULiftEquivalenceCore`).
-/

public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.CocompletionInclusionAdjoint (ColimitQuasicategory)
open HigherToposTheory.ColimitCompletion HigherToposTheory.IndAmbient
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable.ColimitCategoryTensor

noncomputable section

/-! ### The marked product -/

section Product

/-- The product of a small family of small ∞-categories. -/
@[expose] def prodSmallQuasicategory {I : Type u} (X : I → SmallQuasicategory.{u}) :
    SmallQuasicategory.{u} :=
  ⟨∏ᶜ fun i : I ↦ (X i).1, quasicategory_pi_of_factors fun i ↦ (X i).2⟩

variable {I₀ : Type u} {I : Type (u + 1)} (e : I₀ ≃ I)

private theorem pi_comp_eqToHom (C : I₀ → SSet.{u}) {a b : I₀} (h : a = b) :
    Limits.Pi.π C a ≫ eqToHom (by rw [h]) = Limits.Pi.π C b := by
  cases h; exact Category.comp_id _

private instance : PreservesLimitsOfSize.{u, u} SSet.uliftFunctor.{u + 1, u} :=
  inferInstanceAs (PreservesLimitsOfSize.{u, u}
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u + 1, u}))

/-- The universe lift of the product of `X ∘ e` is the product of the lifts of the `X i`. -/
private def uliftPiIso (X : I → SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (∏ᶜ fun i : I₀ ↦ X (e i)) ≅
      ∏ᶜ fun i : I ↦ (SSet.uliftFunctor.{u + 1, u}).obj (X i) :=
  PreservesProduct.iso SSet.uliftFunctor.{u + 1, u} (fun i : I₀ ↦ X (e i)) ≪≫
    Limits.Pi.reindex e fun i : I ↦ (SSet.uliftFunctor.{u + 1, u}).obj (X i)

private theorem uliftPiIso_hom_π_apply (X : I → SSet.{u}) (i : I₀) :
    (uliftPiIso e X).hom ≫
        Limits.Pi.π (fun j : I ↦ (SSet.uliftFunctor.{u + 1, u}).obj (X j)) (e i) =
      (SSet.uliftFunctor.{u + 1, u}).map (Limits.Pi.π (fun j : I₀ ↦ X (e j)) i) := by
  rw [uliftPiIso, Iso.trans_hom, Category.assoc]
  refine (congrArg (_ ≫ ·) (Limits.Pi.reindex_hom_π e
    (fun i : I ↦ (SSet.uliftFunctor.{u + 1, u}).obj (X i)) i)).trans ?_
  rw [PreservesProduct.iso_hom]
  exact piComparison_comp_π _ _ i

private theorem mem_smallQuasicategoryMarkedValue_iff (A : SmallQuasicategory.{u})
    (g : (Δ[1] : SSet.{u + 1}) ⟶ (smallQuasicategoryMarkedValue A).obj) :
    g ∈ (smallQuasicategoryMarkedValue A).marked ↔ IsEquivalenceEdge g := by
  let : (catInfinity.lift A).Quasicategory := inferInstance
  exact (MarkedSSet.mem_naturalQuasicategory_marked_iff (X := catInfinity.lift A) g).trans
    (isEquivalenceEdge_iff_nonempty_invStruct (C := catInfinity.lift A) g).symm

/-- The marked product of the family `X` is the product of the small family `X ∘ e` with its natural
marking. -/
def prodMarkedIsoSmall (X : I → SmallQuasicategory.{u}) :
    prodMarked I X ≅
      smallQuasicategoryMarkedValue (prodSmallQuasicategory fun i : I₀ ↦ X (e i)) := by
  let P := prodSmallQuasicategory fun i : I₀ ↦ X (e i)
  let t := uliftPiIso e fun i ↦ (X i).1
  have h (f : (Δ[1] : SSet.{u + 1}) ⟶ (smallQuasicategoryMarkedValue P).obj) :
      f ∈ (smallQuasicategoryMarkedValue P).marked ↔ f ≫ t.hom ∈ (prodMarked I X).marked := by
    have (i : I) : (catInfinity.lift (X i)).Quasicategory := inferInstance
    have hp : IsEquivalenceEdge (f ≫ t.hom) ↔ f ≫ t.hom ∈ (prodMarked I X).marked :=
      (isEquivalenceEdge_pi_iff (C := fun i ↦ catInfinity.lift (X i)) (f ≫ t.hom)).trans
        (forall_congr' fun i ↦ (mem_smallQuasicategoryMarkedValue_iff (X i) _).symm)
    refine (mem_smallQuasicategoryMarkedValue_iff P f).trans (Iff.trans ⟨fun hf ↦
      UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hf t.hom, fun hf ↦ ?_⟩ hp)
    have h' := UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hf t.inv
    exact (congrArg IsEquivalenceEdge ((Category.assoc f t.hom t.inv).trans
      ((congrArg (f ≫ ·) t.hom_inv_id).trans (Category.comp_id f)))).mp h'
  exact
    { hom := ⟨t.inv, fun {f} hf ↦ (h (f ≫ t.inv)).2 (by
        have h' : (f ≫ t.inv) ≫ t.hom = f :=
          (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) t.inv_hom_id).trans (Category.comp_id f))
        exact h'.symm ▸ hf)⟩
      inv := ⟨t.hom, fun {f} hf ↦ (h f).1 hf⟩
      hom_inv_id := MarkedSSet.hom_ext t.inv_hom_id
      inv_hom_id := MarkedSSet.hom_ext t.hom_inv_id }

private theorem prodMarkedIsoSmall_inv_comp_proj_apply (X : I → SmallQuasicategory.{u}) (i : I₀) :
    ((prodMarkedIsoSmall e X).inv ≫ prodMarkedProj I X (e i)).hom =
      (SSet.uliftFunctor.{u + 1, u}).map (Limits.Pi.π (fun j : I₀ ↦ (X (e j)).1) i) :=
  uliftPiIso_hom_π_apply e (fun j ↦ (X j).1) i

/-- The isomorphism `prodMarkedIsoSmall` is compatible with the projections. -/
theorem prodMarkedIsoSmall_inv_comp_proj (X : I → SmallQuasicategory.{u}) (i : I) :
    ((prodMarkedIsoSmall e X).inv ≫ prodMarkedProj I X i).hom =
      (SSet.uliftFunctor.{u + 1, u}).map
        (Limits.Pi.π (fun j : I₀ ↦ (X (e j)).1) (e.symm i) ≫
          eqToHom (by rw [e.apply_symm_apply])) := by
  obtain ⟨i, rfl⟩ := e.surjective i
  exact (prodMarkedIsoSmall_inv_comp_proj_apply e X i).trans (congrArg _
    (pi_comp_eqToHom (fun j : I₀ ↦ (X (e j)).1) (e.symm_apply_apply i)).symm)

end Product

/-! ### The spaces of multimorphisms -/

/-- A functor preserves the colimits indexed by `𝒦` if and only if its lift to the larger universe
preserves the colimits indexed by the lifts of the shapes in `𝒦`. -/
private theorem preservesColimitsIndexedBy_liftedShapes_iff {𝒦 : ObjectProperty SSet.{u}}
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    PreservesColimitsIndexedBy (liftedShapes 𝒦) ((SSet.uliftFunctor.{u + 1, u}).map f) ↔
      PreservesColimitsIndexedBy 𝒦 f := by
  constructor
  · intro h K hK q hq
    have h' := h ⟨K, hK, rfl⟩ _ ((isColimitDiagram_liftCone_iff.{u, u + 1} q).2 hq)
    exact (isColimitDiagram_liftCone_iff _).1
      ((congrArg IsColimitDiagram (liftCone_comp q f)).mpr h')
  · rintro h _ ⟨K, hK, rfl⟩
    exact (preservesColimitsIndexedBy_universeLift_iff.{u, u + 1} f).2 h ⟨K, hK, ⟨Iso.refl _⟩⟩

section Slices

variable {I₀ : Type u} {I : Type (u + 1)} (e : I₀ ≃ I) (X : I → SmallQuasicategory.{u}) (i₀ : I₀)
  (y : ∀ i : I, (smallQuasicategoryMarkedValue (X i)).obj _⦋0⦌)

/-- The slices of the two products agree. -/
private theorem ulift_factorInclusion_eq :
    (SSet.uliftFunctor.{u + 1, u}).map
        (factorInclusion (X := fun i ↦ (X (e i)).1) (fun i ↦ (y (e i)).down) i₀) ≫
        (prodMarkedIsoSmall e X).inv.hom = coordSlice I X (e i₀) y := by
  let := Classical.decEq I
  apply Limits.Pi.hom_ext
  intro j
  obtain ⟨j, rfl⟩ := e.surjective j
  have h : coordSlice I X (e i₀) y ≫ (prodMarkedProj I X (e j)).hom = _ :=
    congrArg MarkedSSet.Hom.hom (prodMarkedLift_comp_proj _ (e j))
  refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (prodMarkedIsoSmall_inv_comp_proj_apply e X j)).trans (Functor.map_comp _ _ _).symm)).trans
      (Eq.trans ?_ h.symm)
  by_cases hj : i₀ = j
  · subst hj
    rw [factorInclusion_π_self, dite_eq_left rfl]
    exact CategoryTheory.Functor.map_id _ _
  · rw [factorInclusion_π_of_ne _ hj, dite_eq_right fun h ↦ hj (e.injective h).symm]
    rfl

end Slices

/-- The functor given by a vertex of a simplicial set over the ∞-category of functors. -/
private theorem uliftFunctor_map_vertex {A B : SSet.{u}} {C K : SSet.{u + 1}}
    (h : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj ((ihom A).obj B))
    (g : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ C)
    (j : K ⟶ (ihom C).obj ((SSet.uliftFunctor.{u + 1, u}).obj B))
    (hj : h ≫ simplicialULiftExpComparison.{u, u + 1} A B = j ≫ (pre g).app _) (v : K _⦋0⦌)
    {F : C ⟶ (SSet.uliftFunctor.{u + 1, u}).obj B}
    (hF : F = (functionSpaceVertexEquiv _ _).symm (j.app (op ⦋0⦌) v)) :
    (SSet.uliftFunctor.{u + 1, u}).map
      ((functionSpaceVertexEquiv A B).symm (h.app (op ⦋0⦌) v).down) = g ≫ F := by
  let w := (h.app (op ⦋0⦌) v).down
  have h₁ := simplicialULiftExpComparison_vertex ((functionSpaceVertexEquiv A B).symm w)
  rw [Equiv.apply_symm_apply] at h₁
  have h₂ : (simplicialULiftExpComparison.{u, u + 1} A B).app (op ⦋0⦌) (ULift.up w) =
      ((pre g).app _).app (op ⦋0⦌) (j.app (op ⦋0⦌) v) :=
    congrArg (fun m ↦ m.app (op ⦋0⦌) v) hj
  have h₃ := functionSpaceVertexEquiv_pre g F
  rw [(Equiv.eq_symm_apply _).1 hF] at h₃
  exact (functionSpaceVertexEquiv _ _).injective (h₁.symm.trans (h₂.trans h₃))

section Space

variable (𝒦 : ObjectProperty SSet.{u}) {I₀ : Type u} {I : Type (u + 1)} (e : I₀ ≃ I)
  (X : I → SmallQuasicategory.{u}) (Y : SmallQuasicategory.{u})

attribute [local instance] MarkedSSet.sharpOrdinaryEnrichment in
/-- The space of marked maps from the product is the largest Kan complex in the small ∞-category of
functors. -/
private def sharpMapIso :
    (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) : SSet.{u + 1}) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (equivalenceCore
        ((ihom (prodSmallQuasicategory fun i : I₀ ↦ X (e i)).1).obj Y.1) : SSet.{u}) :=
  { hom := eHomWhiskerRight SSet.{u + 1} (prodMarkedIsoSmall e X).inv _
    inv := eHomWhiskerRight SSet.{u + 1} (prodMarkedIsoSmall e X).hom _
    hom_inv_id := by rw [← eHomWhiskerRight_comp, Iso.hom_inv_id, eHomWhiskerRight_id]; rfl
    inv_hom_id := by rw [← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id] } ≪≫
    catInfinity.homIsoULiftEquivalenceCore (prodSmallQuasicategory fun i : I₀ ↦ X (e i)) Y

/-- The inclusion of the space of marked maps into the small ∞-category of functors. -/
private def sharpMapι :
    (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj
        ((ihom (prodSmallQuasicategory fun i : I₀ ↦ X (e i)).1).obj Y.1) :=
  (sharpMapIso e X Y).hom ≫ (SSet.uliftFunctor.{u + 1, u}).map (equivalenceCore _).ι

attribute [local instance] MarkedSSet.sharpOrdinaryEnrichment in
private theorem sharpMapι_comp :
    sharpMapι e X Y ≫ simplicialULiftExpComparison.{u, u + 1}
        (prodSmallQuasicategory fun i : I₀ ↦ X (e i)).1 Y.1 =
      MarkedSSet.sharpMapIncl _ _ ≫ (pre (prodMarkedIsoSmall e X).inv.hom).app _ := by
  have h := MarkedSSet.sharpMap_eHomWhiskerRight_incl (prodMarkedIsoSmall e X).inv
    (smallQuasicategoryMarkedValue Y)
  refine Eq.trans ?_ h
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (catInfinity.homIsoULiftEquivalenceCore_hom_comp _ _)))

variable {X Y}

private theorem sharpVertexFunctor_eq
    (v : (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) :
      SSet.{u + 1}) _⦋0⦌) :
    sharpVertexFunctor v = (functionSpaceVertexEquiv _ _).symm
      ((MarkedSSet.sharpMapIncl _ _).app (op ⦋0⦌) v) := by
  rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app]
  have h : uncurry (SSet.yonedaEquiv.symm v ≫ MarkedSSet.sharpMapIncl _ _) = _ :=
    uncurry_natural_left _ _
  change lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (β_ _ _).hom ≫
    uncurry (SSet.yonedaEquiv.symm v ≫ MarkedSSet.sharpMapIncl _ _) ≫ 𝟙 _ = _
  rw [h]
  rfl

/-- The functor given by a vertex of the space of marked maps. -/
private theorem uliftFunctor_map_sharpMapι
    (v : (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) :
      SSet.{u + 1}) _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).map
        ((functionSpaceVertexEquiv (prodSmallQuasicategory fun i : I₀ ↦ X (e i)).1 Y.1).symm
          ((sharpMapι e X Y).app (op ⦋0⦌) v).down) =
      (prodMarkedIsoSmall e X).inv.hom ≫ sharpVertexFunctor v :=
  uliftFunctor_map_vertex _ _ _ (sharpMapι_comp e X Y) v (sharpVertexFunctor_eq v)

end Space

section Colimits

variable (𝒦 : ObjectProperty SSet.{u}) {I₀ : Type u} {I : Type (u + 1)} (e : I₀ ≃ I)
  (X : I → ColimitQuasicategory.{u} 𝒦) (Y : ColimitQuasicategory.{u} 𝒦)

/-- A vertex preserves the lifted colimits separately in each variable if and only if the functor
between the small ∞-categories preserves colimits separately in each variable. -/
private theorem preservesColimits_vertex_iff
    (v : (MarkedSSet.sharpMap (prodMarked I fun i ↦ (X i).1) (smallQuasicategoryMarkedValue Y.1) :
      SSet.{u + 1}) _⦋0⦌) :
    (∀ (i : I) (y : ∀ i, (smallQuasicategoryMarkedValue (X i).1).obj _⦋0⦌),
      PreservesColimitsIndexedBy (liftedShapes 𝒦)
        (coordSlice I (fun i ↦ (X i).1) i y ≫ sharpVertexFunctor v)) ↔
      PreservesColimitsSeparatelyFamily 𝒦 (X := fun i : I₀ ↦ (X (e i)).1.1)
        ((functionSpaceVertexEquiv _ _).symm
          ((sharpMapι e (fun i ↦ (X i).1) Y.1).app (op ⦋0⦌) v).down) := by
  have (i : I) : (X i).1.1.Quasicategory := (X i).1.2
  have : Y.1.1.Quasicategory := Y.1.2
  have h (i₀ : I₀) (y : ∀ i, (smallQuasicategoryMarkedValue (X i).1).obj _⦋0⦌) :
      PreservesColimitsIndexedBy (liftedShapes 𝒦)
        (coordSlice I (fun i ↦ (X i).1) (e i₀) y ≫ sharpVertexFunctor v) ↔
      PreservesColimitsIndexedBy 𝒦 (factorInclusion (X := fun i ↦ (X (e i)).1.1)
        (fun i ↦ (y (e i)).down) i₀ ≫ (functionSpaceVertexEquiv _ _).symm
          ((sharpMapι e (fun i ↦ (X i).1) Y.1).app (op ⦋0⦌) v).down) := by
    refine Iff.trans (Eq.to_iff (congrArg _ ?_)) (preservesColimitsIndexedBy_liftedShapes_iff _)
    rw [← ulift_factorInclusion_eq e (fun i ↦ (X i).1) i₀ y]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (uliftFunctor_map_sharpMapι e v).symm).trans (Functor.map_comp _ _ _).symm)
  refine ⟨fun H i₀ x ↦ ?_, fun H i y ↦ ?_⟩
  · have h' := (h i₀ (Equiv.piCongrLeft _ e fun i ↦ ULift.up (x i))).1 (H _ _)
    exact (funext fun i ↦ congrArg ULift.down (Equiv.piCongrLeft_apply_apply _ e _ i) :
      (fun i ↦ (Equiv.piCongrLeft (fun i ↦ (smallQuasicategoryMarkedValue (X i).1).obj _⦋0⦌) e
        (fun i ↦ ULift.up (x i)) (e i)).down) = x) ▸ h'
  · obtain ⟨i₀, rfl⟩ := e.surjective i
    exact (h i₀ y).2 (H _ _)

private theorem exists_colimitMulIso :
    ∃ t : (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj
        (equivalenceCore (multifunctorsPreservingColimits 𝒦
          (fun i : I₀ ↦ (X (e i)).1.1) Y.1.1 : SSet.{u}) : SSet.{u}),
      t.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map ((equivalenceCore _).ι ≫
          (multifunctorsPreservingColimits 𝒦 (fun i : I₀ ↦ (X (e i)).1.1) Y.1.1).ι) =
        (colimitMulSubcomplex 𝒦 I X Y).ι ≫ sharpMapι e (fun i ↦ (X i).1) Y.1 := by
  have : Y.1.1.Quasicategory := Y.1.2
  let P := prodSmallQuasicategory fun i : I₀ ↦ (X (e i)).1
  have : ((ihom P.1).obj Y.1.1).Quasicategory := quasicategory_ihom _ _
  let s := sharpMapIso e (fun i ↦ (X i).1) Y.1
  have : Mono (sharpMapι e (fun i ↦ (X i).1) Y.1) := by
    have := Quasicategory.mono_uliftFunctor_map.{u, u + 1}
      (equivalenceCore ((ihom P.1).obj Y.1.1)).ι
    exact mono_comp s.hom _
  have hs (n : SimplexCategoryᵒᵖ) (a : (SSet.uliftFunctor.{u + 1, u}.obj
      (equivalenceCore ((ihom P.1).obj Y.1.1) : SSet.{u})).obj n) :
      s.hom.app n (s.inv.app n a) = a := congrArg (fun m ↦ m.app n a) s.inv_hom_id
  exact Quasicategory.exists_iso_equivalenceCore_fullSubcategory (sharpMapι e (fun i ↦ (X i).1) Y.1)
    (fun x ↦ PreservesColimitsSeparatelyFamily 𝒦 (X := fun i : I₀ ↦ (X (e i)).1.1)
      ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv x)))
    (fun n x ↦ (s.hom.app n x).down.2)
    (fun n a ha _ ↦ ⟨_, congrArg (fun z ↦ ULift.up z.down.1) (hs n (ULift.up ⟨a, ha⟩))⟩)
    _ (preservesColimits_vertex_iff 𝒦 e X Y)

/-- The space of multimorphisms is the largest Kan complex in the ∞-category of functors on the
small product that preserve the colimits indexed by `𝒦` separately in each variable. -/
def colimitMulIsoULiftEquivalenceCore :
    (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj
        (equivalenceCore (multifunctorsPreservingColimits 𝒦
          (fun i : I₀ ↦ (X (e i)).1.1) Y.1.1 : SSet.{u}) : SSet.{u}) :=
  (exists_colimitMulIso 𝒦 e X Y).choose

/-- The isomorphism `colimitMulIsoULiftEquivalenceCore` is compatible with the inclusions into the
∞-category of functors on the marked product. -/
@[reassoc]
theorem colimitMulIsoULiftEquivalenceCore_hom_comp :
    (colimitMulIsoULiftEquivalenceCore 𝒦 e X Y).hom ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (equivalenceCoreMap (multifunctorsPreservingColimits 𝒦
            (fun i : I₀ ↦ (X (e i)).1.1) Y.1.1).ι) ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (equivalenceCore ((ihom (prodSmallQuasicategory
            fun i : I₀ ↦ (X (e i)).1).1).obj Y.1.1)).ι ≫
        simplicialULiftExpComparison.{u, u + 1}
          (prodSmallQuasicategory fun i : I₀ ↦ (X (e i)).1).1 Y.1.1 =
      (colimitMulSubcomplex 𝒦 I X Y).ι ≫
        (MarkedSSet.sharpMap (prodMarked I fun i ↦ (X i).1)
          (smallQuasicategoryMarkedValue Y.1)).ι ≫
        (MarkedSSet.ihomSubcomplex (prodMarked I fun i ↦ (X i).1)
          (smallQuasicategoryMarkedValue Y.1)).ι ≫
        (pre (prodMarkedIsoSmall e fun i ↦ (X i).1).inv.hom).app
          (smallQuasicategoryMarkedValue Y.1).obj := by
  have h := congrArg (· ≫ simplicialULiftExpComparison.{u, u + 1} _ _)
    (exists_colimitMulIso 𝒦 e X Y).choose_spec
  exact h.trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (sharpMapι_comp e (fun i ↦ (X i).1) Y.1)))

end Colimits

end

end HigherAlgebra.Presentable.ColimitCategoryTensor
