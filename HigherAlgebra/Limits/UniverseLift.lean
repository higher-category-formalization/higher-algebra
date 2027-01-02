module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
public import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.OriginalReflection
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.SiftedPresheafGeneration

/-!
# Universe lifts of classes of objects and of colimits

Let `P` be a class of objects of an ∞-category `C`, and let `R` be the corresponding class of
objects of a universe lift of `C`. Closure of `R` under colimits gives closure of `P` under
colimits, and the lift of the full subcategory on `P` is the full subcategory on `R`. The lift of a
functor preserves small `κ`-filtered colimits if the functor does.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory Opposite
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe w a

namespace HigherAlgebra.UniverseLift

/-- Homotopic maps to a universe lift have equivalent values at each vertex. -/
theorem nonempty_iso_of_areHomotopic {K : SSet.{max w a}} {C : SSet.{a}} [C.Quasicategory]
    {f g : K ⟶ (SSet.uliftFunctor.{w, a}).obj C} (h : AreHomotopic f g) (z : K _⦋0⦌) :
    Nonempty (mk (f.app (.op ⦋0⦌) z).down ≅ mk (g.app (.op ⦋0⦌) z).down) := by
  have h₁ := h.comp_left (SSet.const z : (SSet.uliftFunctor.{w, a}).obj Δ[0] ⟶ K)
  rw [SSet.const_comp, SSet.const_comp] at h₁
  have h₂ : AreHomotopic (SSet.const (f.app (.op ⦋0⦌) z).down : (Δ[0] : SSet.{a}) ⟶ C)
      (SSet.const (g.app (.op ⦋0⦌) z).down) := areHomotopic_of_ulift.{a, w} h₁
  have h₃ := h₂.nonempty_iso_app (SSet.yonedaEquiv (𝟙 _))
  simpa using h₃

/-- The universe lift of the full subcategory of `C` on `P` is the full subcategory of the universe
lift of `C` on the corresponding class. -/
theorem nonempty_uliftFullSubcategoryIso {C : SSet.{a}} (P : ObjectProperty C.HomotopyCategory)
    (R : ObjectProperty ((SSet.uliftFunctor.{w, a}).obj C).HomotopyCategory)
    (hR : ∀ x : C _⦋0⦌, R (mk (ULift.up x)) ↔ P (mk x)) :
    ∃ e : (SSet.uliftFunctor.{w, a}).obj (fullSubcategory C P : SSet.{a}) ≅
      (fullSubcategory ((SSet.uliftFunctor.{w, a}).obj C) R : SSet.{max a w}),
      e.hom ≫ (fullSubcategory _ R).ι = (SSet.uliftFunctor.{w, a}).map (fullSubcategory C P).ι :=
  ⟨{ hom :=
      { app _ := TypeCat.ofHom fun x ↦ ⟨ULift.up x.down.val, fun α ↦ (hR _).2 (x.down.property α)⟩
        naturality _ _ _ := rfl }
     inv :=
      { app _ := TypeCat.ofHom fun x ↦ ULift.up ⟨x.val.down, fun α ↦ (hR _).1 (x.property α)⟩
        naturality _ _ _ := rfl }
     hom_inv_id := rfl
     inv_hom_id := rfl }, rfl⟩

/-- Closure under colimits in a universe lift of an ∞-category gives closure under colimits in the
∞-category. -/
theorem stableUnderColimitsOfShape_of_ulift {C K : SSet.{a}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory}
    {R : ObjectProperty ((SSet.uliftFunctor.{w, a}).obj C).HomotopyCategory}
    (hR : ∀ x : C _⦋0⦌, R (mk (ULift.up x)) ↔ P (mk x))
    (h : StableUnderColimitsOfShape R ((SSet.uliftFunctor.{w, a}).obj K)) :
    StableUnderColimitsOfShape P K := by
  have : ((SSet.uliftFunctor.{w, a}).obj C).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  refine stableUnderColimitsOfShape_iff.2 fun q hq hk ↦ ?_
  have key := stableUnderColimitsOfShape_iff.1 h (IndAmbient.liftCone.{a, w} q)
    ((IndAmbient.isColimitDiagram_liftCone_iff.{a, w} q).2 hq) fun k ↦
      (congrArg (fun f : (SSet.uliftFunctor.{w, a}).obj K ⟶ (SSet.uliftFunctor.{w, a}).obj C ↦
        R (mk (f.app (.op ⦋0⦌) k))) (IndAmbient.liftCone_diagram.{a, w} q)).mpr
          ((hR _).2 (hk k.down))
  have ha : colimitConeApex (IndAmbient.liftCone.{a, w} q) = ULift.up (colimitConeApex q) :=
    (congrArg SSet.yonedaEquiv (IndAmbient.liftCone_point.{a, w} q)).trans rfl
  exact (hR _).1 (ha ▸ key)

/-- The universe lift of a functor that preserves small `κ`-filtered colimits preserves them too, if
small sets lie in the smaller universe. -/
theorem preservesSmallKappaFilteredColimits_ulift {C D : SSet.{max w a}} [C.Quasicategory]
    [D.Quasicategory] {G : D ⟶ C} {κ : Cardinal.{w}}
    (hG : PreservesSmallKappaFilteredColimits.{max w a, w, w} G κ) :
    PreservesSmallKappaFilteredColimits.{max (w + 1) a, w, w}
      ((SSet.uliftFunctor.{w + 1, max w a}).map G) κ := by
  intro K _ hK c hc
  have : ((SSet.uliftFunctor.{w + 1, max w a}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  have : ((SSet.uliftFunctor.{w + 1, max w a}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  have hs : FunctorToTypes.Small.{max w a} K := fun n ↦
    small_lift.{max (w + 1) a, a, w} (K.obj n)
  let K₁ : SSet.{max w a} := FunctorToTypes.shrink.{max w a} K
  let e : (SSet.uliftFunctor.{w + 1, max w a}).obj K₁ ≅ K :=
    IndAmbient.shrinkLiftIso.{max w a, w + 1} K
  have : FunctorToTypes.Small.{w} K₁ := fun n ↦ small_map (equivShrink.{max w a} (K.obj n)).symm
  have hK₁ : IsKappaFiltered K₁ κ := by
    rw [isKappaFiltered_iff_shared,
      ← LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{max w a, w + 1},
      ← isKappaFiltered_iff_shared, isKappaFiltered_iff_of_iso e]
    exact hK
  have he := isCofinal_of_isIso e.hom
  have hc' := (he.isColimitDiagram_reindex_iff c).2 hc
  let c₁ := IndAmbient.descendCone.{max w a, w + 1} (simplicialRightConeFunctor.map e.hom ≫ c)
  have h₁ : IsColimitDiagram c₁ := by
    rw [← IndAmbient.isColimitDiagram_liftCone_iff.{max w a, w + 1},
      IndAmbient.liftCone_descendCone]
    exact hc'
  have h₂ := (IndAmbient.isColimitDiagram_liftCone_iff.{max w a, w + 1} _).2 (hG hK₁ c₁ h₁)
  refine (he.isColimitDiagram_reindex_iff _).1 ?_
  have h₃ : IndAmbient.liftCone.{max w a, w + 1} (c₁ ≫ G) =
      (simplicialRightConeFunctor.map e.hom ≫ c) ≫ (SSet.uliftFunctor.{w + 1, max w a}).map G := by
    rw [← IndAmbient.liftCone_descendCone.{max w a, w + 1}
      (simplicialRightConeFunctor.map e.hom ≫ c)]
    exact (congrArg (_ ≫ ·) ((SSet.uliftFunctor.{w + 1, max w a}).map_comp _ _)).trans
      (Category.assoc _ _ _).symm
  exact (congrArg IsColimitDiagram (h₃.trans (Category.assoc _ _ _))).mp h₂

end HigherAlgebra.UniverseLift
