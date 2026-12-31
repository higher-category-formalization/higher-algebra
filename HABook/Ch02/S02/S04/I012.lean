module

public import HASpec.Ch02.S02.S04.I012
import HigherAlgebra.Localization.FiberwiseLocalization
import HigherAlgebra.Localization.FiberwiseReflection
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter5.ReflectorUnitEdges
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

open CategoryTheory HigherAlgebra.Localization HigherAlgebra.Quasicategory Limits MonoidalCategory
  Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality
  homEdge_homotopyPostcomp homotopyPostcomp)
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HABook

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
  {P : ObjectProperty C.HomotopyCategory}

local notation "inc" "(" d ")" => pullback.fst p (SSet.const d : Δ[0] ⟶ D)

omit [C.Quasicategory] in
/-- A fiber localization becomes a total localization by testing its transports. -/
private theorem exists_verticalLocalization (hp : IsCocartesianFibration p)
    {L : ∀ d : D _⦋0⦌, strictFiber p d ⟶ (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d) : SSet.{u})}
    (hL : ∀ d, IsQuasicategoryLeftAdjoint (L d) (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d)).ι)
    (hTrans : ∀ (d d' : D _⦋0⦌) (g : Edge d d') (F : strictFiber p d ⟶ strictFiber p d')
      (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C), IsEdgeTransport p g F H →
      ∀ f : (Δ[1] : SSet.{u}) ⟶ strictFiber p d,
        IsEquivalenceEdge (f ≫ L d) → IsEquivalenceEdge ((f ≫ F) ≫ L d'))
    (x : C _⦋0⦌) :
    ∃ (y : C _⦋0⦌) (e : Edge x y),
      IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge) ∧
      IsIso (homMk (e.map p)) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let d := p.app (op ⦋0⦌) x
  have := quasicategory_strictFiber (p := p) d
  let c : (strictFiber p d) _⦋0⦌ := strictFiberVertex p x rfl
  obtain ⟨H, h₀, h₁, hH⟩ := (hL d).exists_unitCylinder
  let η := simplicialHomotopyOfCylinder H h₀ h₁
  let k := homEdge η c
  have hk : SSet.yonedaEquiv.symm k.edge = lift (SSet.const c) (𝟙 _) ≫ H := homEdge_yoneda η c
  have hx : (𝟙 (strictFiber p d) ≫ inc(d)).app (op ⦋0⦌) c = x := by
    rw [Category.id_comp]
    exact strictFiberVertex_fst p x rfl
  let y := (inc(d)).app (op ⦋0⦌) ((L d ≫ (HigherToposTheory.fullSubcategory _ _).ι).app (op ⦋0⦌) c)
  have hP : P (HomotopyCategory.mk y) :=
    (mem_fullSubcategory_obj_zero (fiberProperty p P d) _).1 ((L d).app (op ⦋0⦌) c).property
  let e : Edge x y := (k.map (inc(d))).ofEq hx rfl
  have he : SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm k.edge ≫ inc(d) := by
    change SSet.yonedaEquiv.symm (k.map (inc(d))).edge = _
    exact HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map _ _
  refine ⟨y, e, ?_, ?_⟩
  · rw [he]
    apply isLocalizationMorphism_of_isEdgeTransport hp
    · rw [← he, ColimitCompletion.edgeTarget_yonedaEquiv_symm e]
      exact hP
    · intro V g
      obtain ⟨G, K, hG⟩ := exists_isEdgeTransport hp g
      have := quasicategory_strictFiber (p := p) V
      refine ⟨G, K, hG, (isEquivalenceEdge_comp_leftAdjoint_iff (hL V) _).1 ?_⟩
      exact hTrans d V g G K hG _ (hk.symm ▸ (hH c).2)
  · have hp' : SSet.yonedaEquiv.symm (e.map p).edge = SSet.const d := by
      rw [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, he, Category.assoc,
        pullback.condition, SSet.comp_const, SSet.comp_const]
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.const d : Δ[1] ⟶ D))) (e.map p)
      (congrArg SSet.yonedaEquiv hp'.symm |>.trans (Equiv.apply_symm_apply _ _))
      (UniversalToposSheafMorphisms.isEquivalenceEdge_const d)

private theorem totalReflection_of_fiberwise (hp : IsCocartesianFibration p)
    {L : ∀ d : D _⦋0⦌, strictFiber p d ⟶ (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d) : SSet.{u})}
    (hL : ∀ d, IsQuasicategoryLeftAdjoint (L d) (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d)).ι)
    (hTrans : ∀ (d d' : D _⦋0⦌) (g : Edge d d') (F : strictFiber p d ⟶ strictFiber p d')
      (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C), IsEdgeTransport p g F H →
      ∀ f : (Δ[1] : SSet.{u}) ⟶ strictFiber p d,
        IsEquivalenceEdge (f ≫ L d) → IsEquivalenceEdge ((f ≫ F) ≫ L d')) :
    ∃ R : C ⟶ (HigherToposTheory.fullSubcategory C P : SSet.{u}), IsQuasicategoryLeftAdjoint R (HigherToposTheory.fullSubcategory C P).ι ∧
      ∀ f : (Δ[1] : SSet.{u}) ⟶ C, IsEquivalenceEdge (f ≫ R) → IsEquivalenceEdge (f ≫ p) := by
  have h := exists_verticalLocalization hp hL hTrans
  obtain ⟨R, hR⟩ := (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism P).2
    (fun x ↦ by
      obtain ⟨y, e, he, _⟩ := h x
      exact ⟨_, ColimitCompletion.edgeSource_yonedaEquiv_symm e, he⟩)
  obtain ⟨H, h₀, h₁, hH⟩ := hR.exists_unitCylinder
  let η := simplicialHomotopyOfCylinder H h₀ h₁
  have hpη (x : C _⦋0⦌) : IsIso (homMk ((homEdge η x).map p)) := by
    have hη : IsLocalizationMorphism P (SSet.yonedaEquiv.symm (homEdge η x).edge) :=
      IsLocalizationMorphism.of_mem_arrowsInvertedBy
        ((mem_fullSubcategory_obj_zero P _).1 (R.app (op ⦋0⦌) x).property)
        (by rw [homEdge_yoneda]; exact (hH x).1)
    obtain ⟨y, e, he, heq⟩ := h x
    obtain ⟨m, hm, hcomp⟩ := he.exists_isIso_comp hη
    have hh := congrArg (mapHomotopyCategory p).map hcomp
    rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hh
    rw [← hh]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ heq
      ((mapHomotopyCategory p).map_isIso (homMk m))
  refine ⟨R, hR, fun f hf ↦ ?_⟩
  obtain ⟨x, y, e, he⟩ := Edge.exists_of_simplex (SSet.yonedaEquiv f)
  have he' : SSet.yonedaEquiv.symm e.edge = f := by rw [he, Equiv.symm_apply_apply]
  let ηp := homotopyPostcomp p η
  have hi (z : C _⦋0⦌) : IsIso (homMk (homEdge ηp z)) := by
    rw [homEdge_homotopyPostcomp]
    exact hpη z
  have hside : IsIso (homMk (e.map ((R ≫ (HigherToposTheory.fullSubcategory C P).ι) ≫ p))) := by
    have heq := UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor
      (UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hf (HigherToposTheory.fullSubcategory C P).ι) p
    have w : SSet.yonedaEquiv.symm (e.map ((R ≫ (HigherToposTheory.fullSubcategory C P).ι) ≫ p)).edge =
        ((f ≫ R) ≫ (HigherToposTheory.fullSubcategory C P).ι) ≫ p := by
      simp only [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, he', Category.assoc]
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv _)) _
      (congrArg SSet.yonedaEquiv w.symm |>.trans (Equiv.apply_symm_apply _ _)) heq
  have hnat := homEdge_naturality ηp e
  have : IsIso (homMk (e.map (𝟙 C ≫ p))) := by
    have : IsIso (homMk (e.map (𝟙 C ≫ p)) ≫ homMk (homEdge ηp y)) := hnat.symm ▸ IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right _ (homMk (homEdge ηp y))
  have w : SSet.yonedaEquiv.symm (e.map (𝟙 C ≫ p)).edge = f ≫ p := by
    simp only [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, he', Category.id_comp]
  exact isIso_homMk_of_edge_eq _ _
    ((Equiv.apply_symm_apply _ _).symm.trans (congrArg SSet.yonedaEquiv w)) this

end HABook
