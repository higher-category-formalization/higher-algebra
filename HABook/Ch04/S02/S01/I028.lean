module

public import HASpec.Ch04.S02.S01.I028
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherAlgebra.Quasicategory.MappingSpaceProductComposition
import HABook.Ch04.S02.S01.I007
import HABook.Ch04.S02.S01.I026
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherAlgebra.Quasicategory.CocartesianFamilies
import HigherAlgebra.Quasicategory.CocartesianFamilyExtension
import HigherToposTheory.Chapter5.CocartesianCylinderComposition
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import HigherAlgebra.Nerve.HomotopyCategoryFunctors
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherAlgebra.Operad.OperadEnrichment
import HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import HigherAlgebra.Fibrations.HornExtensions
import HigherAlgebra.Quasicategory.NervePullbackEdges
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import HigherAlgebra.Quasicategory.EnrichedCocartesianPrecomposition
import HigherAlgebra.SimplicialSet.FullSubcomplexHomotopy
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherAlgebra.Quasicategory.OppositeMappingSpaceReversal
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveFiber
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.Comma
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.UniversalArrows
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
import HigherToposTheory.Chapter7.ShapeMappingTests
import HigherToposTheory.Chapter7.HeytingVanishing
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import all LeanFormalizations.Quasicategories.SimplicialComponentCategory

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.CohomologyProductFunctoriality (sharedRightMappingComponentsEquiv
  sharedRightMappingComponentsEquiv_mk)
open HigherToposTheory.ShapeMappingTests
  (bijective_mapπ₀_of_hasSimplicialHomotopyInverse mapπ₀_eq_of_homotopy)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpacePostcompose_triangle
  rightMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories.SimplicialComponents (π₀ProdEquiv)
open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open scoped Simplicial

universe u

namespace HABook

/-- With the second component fixed, the inverse Segal comparison induces a bijection
onto the components over that fixed component. -/
private theorem evaluation_on_components {A B P V : SSet.{u}}
    {π : P ⟶ A ⊗ B} {σ : A ⊗ B ⟶ P} (hπ : HasSimplicialHomotopyInverse π)
    (hσ : Nonempty (SSet.Homotopy (σ ≫ π) (𝟙 _))) (b : B _⦋0⦌) (post : P ⟶ V)
    (h : HasSimplicialHomotopyInverse (lift (𝟙 A) (SSet.const b) ≫ σ ≫ post)) :
    Function.Bijective (fun c : {c : π₀ P // mapπ₀ (π ≫ snd A B) c = π₀.mk b} ↦
      mapπ₀ post c.1) := by
  let j : A ⟶ A ⊗ B := lift (𝟙 A) (SSet.const b)
  let pair (c : π₀ (A ⊗ B)) := (mapπ₀ (fst A B) c, mapπ₀ (snd A B) c)
  have pair_inj : Function.Injective pair := (π₀ProdEquiv A B).injective
  have hj (a : π₀ A) : pair (mapπ₀ j a) = (a, π₀.mk b) := by
    apply Prod.ext
    · change mapπ₀ (fst A B) (mapπ₀ j a) = a
      rw [← mapπ₀_comp_apply, CartesianMonoidalCategory.lift_fst, mapπ₀_id_apply]
    · change mapπ₀ (snd A B) (mapπ₀ j a) = π₀.mk b
      rw [← mapπ₀_comp_apply, CartesianMonoidalCategory.lift_snd]
      obtain ⟨a, rfl⟩ := π₀.mk_surjective a
      rw [mapπ₀_mk]
      congr 1
      change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
      rw [SimplexCategory.const_eq_id, op_id, B.map_id_apply]
  have hinv (a : π₀ (A ⊗ B)) : mapπ₀ π (mapπ₀ σ a) = a := by
    rw [← mapπ₀_comp_apply, mapπ₀_eq_of_homotopy hσ.some, mapπ₀_id_apply]
  let e (a : π₀ A) : {c : π₀ P // mapπ₀ (π ≫ snd A B) c = π₀.mk b} :=
    ⟨mapπ₀ σ (mapπ₀ j a), by
      rw [mapπ₀_comp_apply, hinv]
      exact congrArg Prod.snd (hj a)⟩
  have he : Function.Surjective e := by
    rintro ⟨c, hc⟩
    let a := (pair (mapπ₀ π c)).1
    refine ⟨a, Subtype.ext ((bijective_mapπ₀_of_hasSimplicialHomotopyInverse hπ).1 ?_)⟩
    change mapπ₀ π (mapπ₀ σ (mapπ₀ j a)) = mapπ₀ π c
    rw [hinv]
    apply pair_inj
    rw [hj]
    exact Prod.ext rfl (by simpa only [mapπ₀_comp_apply] using hc.symm)
  have hV : Function.Bijective (fun a ↦ mapπ₀ post (e a).1) := by
    have eq : (fun a ↦ mapπ₀ post (e a).1) = mapπ₀ (j ≫ σ ≫ post) := by
      funext a
      rw [mapπ₀_comp_apply, mapπ₀_comp_apply]
    rw [eq]
    exact bijective_mapπ₀_of_hasSimplicialHomotopyInverse h
  constructor
  · intro c d hcd
    obtain ⟨a, rfl⟩ := he c
    obtain ⟨b', rfl⟩ := he d
    exact congrArg e (hV.1 hcd)
  · intro v
    obtain ⟨a, ha⟩ := hV.2 v
    exact ⟨e a, ha⟩

section RepresentingMorphism

variable {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
  {q : C ⟶ nerve B} {S T : B} {f : S ⟶ T} {x y : C _⦋0⦌}

/-- The class of an operation is its class as a morphism in the total homotopy category. -/
private noncomputable def operationClass (c : π₀ (mappingSpaceOver q x y f : SSet.{u})) :
    HomotopyCategory.mk x ⟶ HomotopyCategory.mk y :=
  sharedRightMappingComponentsEquiv x y (mapπ₀ (mappingSpaceOver q x y f).ι c)

private theorem operationClass_mk (s : (mappingSpaceOver q x y f : SSet.{u}) _⦋0⦌) :
    operationClass (π₀.mk s) = homMk (rightMappingSpaceVertexEquiv x y s.1) :=
  sharedRightMappingComponentsEquiv_mk s.1

private theorem operationClass_injective :
    Function.Injective (operationClass (q := q) (f := f) (x := x) (y := y)) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  intro a b h
  obtain ⟨a, rfl⟩ := π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := π₀.mk_surjective b
  have eq := (sharedRightMappingComponentsEquiv x y).injective h
  exact (HigherToposTheory.piZero_mk_eq_iff_nonempty_edge a b).2
    (HigherToposTheory.nonempty_edge_fullSubcategory
      ((HigherToposTheory.piZero_mk_eq_iff_nonempty_edge a.1 b.1).1 eq))

private theorem exists_operationClass (d : Edge x y) (hd : EdgeOver q d f) :
    ∃ c : π₀ (mappingSpaceOver q x y f : SSet.{u}), operationClass c = homMk d := by
  let v := (rightMappingSpaceVertexEquiv x y).symm d
  use π₀.mk ⟨v, mem_mappingSpaceOver_zero.2 (by simpa [v] using hd)⟩
  rw [operationClass_mk, Equiv.apply_symm_apply]

private theorem operationClass_postcompose {W : B} {z : C _⦋0⦌}
    (d : Edge y z) {g : S ⟶ W}
    {F : (mappingSpaceOver q x y f : SSet.{u}) ⟶ (mappingSpaceOver q x z g : SSet.{u})}
    (hF : F ≫ (mappingSpaceOver q x z g).ι =
      (mappingSpaceOver q x y f).ι ≫ rightMappingSpacePostcompose x d)
    (c : π₀ (mappingSpaceOver q x y f : SSet.{u})) :
    operationClass (mapπ₀ F c) = operationClass c ≫ homMk d := by
  obtain ⟨s, rfl⟩ := π₀.mk_surjective c
  rw [mapπ₀_mk, operationClass_mk, operationClass_mk]
  have h := ConcreteCategory.congr_hom (congr_app hF (op ⦋0⦌)) s
  refine (congrArg (fun a ↦ homMk (rightMappingSpaceVertexEquiv x z a)) h).trans ?_
  exact (homMk_comp_homMk (rightMappingSpacePostcompose_triangle x d s.1)).symm

/-- A morphism-object evaluation bijects the classes of edges over the identity which
fix the module input with the classes of operations into the target. -/
private theorem exists_unique_comparison_class
    {A M N : B} {a m n : C _⦋0⦌} (rA : S ⟶ A) (rM : S ⟶ M) (act : S ⟶ N)
    (eM : Edge y m) (α : Edge y n) (d : Edge x m)
    (v : (mappingSpaceOver q x m rM : SSet.{u}) _⦋0⦌)
    (hv : rightMappingSpaceVertexEquiv x m v.1 = d)
    {π : (mappingSpaceOver q x y f : SSet.{u}) ⟶
      (mappingSpaceOver q x a rA : SSet.{u}) ⊗
        (mappingSpaceOver q x m rM : SSet.{u})}
    {σ : _ ⟶ (mappingSpaceOver q x y f : SSet.{u})}
    {post : (mappingSpaceOver q x y f : SSet.{u}) ⟶ (mappingSpaceOver q x n act : SSet.{u})}
    (hπ : π ≫ snd _ _ ≫ (mappingSpaceOver q x m rM).ι =
      (mappingSpaceOver q x y f).ι ≫ rightMappingSpacePostcompose x eM)
    (h₁ : Nonempty (SSet.Homotopy (π ≫ σ) (𝟙 _)))
    (h₂ : Nonempty (SSet.Homotopy (σ ≫ π) (𝟙 _)))
    (hp : post ≫ (mappingSpaceOver q x n act).ι =
      (mappingSpaceOver q x y f).ι ≫ rightMappingSpacePostcompose x α)
    (h : HasSimplicialHomotopyInverse (lift (𝟙 _) (SSet.const v) ≫ σ ≫ post))
    (β : Edge x n) (hβ : EdgeOver q β act) :
    (∃ g : Edge x y, EdgeOver q g f ∧ homMk g ≫ homMk eM = homMk d ∧
      homMk g ≫ homMk α = homMk β) ∧
    ∀ g g' : Edge x y, EdgeOver q g f → EdgeOver q g' f →
      homMk g ≫ homMk eM = homMk d → homMk g' ≫ homMk eM = homMk d →
      homMk g ≫ homMk α = homMk g' ≫ homMk α → homMk g = homMk g' := by
  have hV := evaluation_on_components ⟨σ, h₁, h₂⟩ h₂ v post h
  have vclass : operationClass (π₀.mk v) = homMk d := (operationClass_mk v).trans (congrArg homMk hv)
  have condition (c : π₀ (mappingSpaceOver q x y f : SSet.{u})) :
      mapπ₀ (π ≫ snd _ _) c = π₀.mk v ↔ operationClass c ≫ homMk eM = homMk d := by
    rw [← vclass, ← operationClass_postcompose (F := π ≫ snd _ _) eM (by
      simpa only [Category.assoc] using hπ)]
    exact operationClass_injective.eq_iff.symm
  constructor
  · obtain ⟨βc, hβc⟩ := exists_operationClass β hβ
    obtain ⟨⟨c, hc⟩, hcp⟩ := hV.2 βc
    obtain ⟨s, rfl⟩ := π₀.mk_surjective c
    have e := (condition _).1 hc
    have a := (operationClass_postcompose α hp (π₀.mk s)).symm.trans
      ((congrArg (fun c ↦ operationClass c) hcp).trans hβc)
    rw [operationClass_mk] at e a
    exact ⟨rightMappingSpaceVertexEquiv x y s.1, mem_mappingSpaceOver_zero.1 s.2, e, a⟩
  · intro g g' hg hg' hem hem' hα
    obtain ⟨c, hc⟩ := exists_operationClass g hg
    obtain ⟨c', hc'⟩ := exists_operationClass g' hg'
    have hcc : mapπ₀ post c = mapπ₀ post c' := by
      apply operationClass_injective
      simpa only [operationClass_postcompose α hp, hc, hc'] using hα
    have hcval := congrArg Subtype.val (hV.1 (a₁ := ⟨c, (condition _).2 (hc.symm ▸ hem)⟩)
      (a₂ := ⟨c', (condition _).2 (hc'.symm ▸ hem')⟩) hcc)
    exact hc.symm.trans ((congrArg (fun c ↦ operationClass c) hcval).trans hc')

/-- The comparison classes between two evaluations which fix the same input. -/
private def EvaluationComparisons {m n : C _⦋0⦌}
    (d : Edge x m) (e : Edge y m) (α : Edge x n) (β : Edge y n) : Prop :=
  (∃ g : Edge x y, EdgeOver q g f ∧ homMk g ≫ homMk e = homMk d ∧
    homMk g ≫ homMk β = homMk α) ∧
  ∀ g g' : Edge x y, EdgeOver q g f → EdgeOver q g' f →
    homMk g ≫ homMk e = homMk d → homMk g' ≫ homMk e = homMk d →
    homMk g ≫ homMk β = homMk g' ≫ homMk β → homMk g = homMk g'

private theorem isIso_evaluationComparison {U : B} {x₁ x₂ m n : C _⦋0⦌}
    {e₁ : Edge x₁ m} {e₂ : Edge x₂ m} {α₁ : Edge x₁ n} {α₂ : Edge x₂ n}
    (h₁₁ : EvaluationComparisons (q := q) (f := 𝟙 U) e₁ e₁ α₁ α₁)
    (h₁₂ : EvaluationComparisons (q := q) (f := 𝟙 U) e₁ e₂ α₁ α₂)
    (h₂₁ : EvaluationComparisons (q := q) (f := 𝟙 U) e₂ e₁ α₂ α₁)
    (h₂₂ : EvaluationComparisons (q := q) (f := 𝟙 U) e₂ e₂ α₂ α₂) :
    ∃ g : Edge x₁ x₂, EdgeOver q g (𝟙 U) ∧ IsIso (homMk g) := by
  obtain ⟨g, hg, gm, ga⟩ := h₁₂.1
  obtain ⟨k, hk, km, ka⟩ := h₂₁.1
  have inverse_id {x y : C _⦋0⦌} {e : Edge x m} {e' : Edge y m}
      {α : Edge x n} {α' : Edge y n}
      (h : EvaluationComparisons (q := q) (f := 𝟙 U) e e α α)
      {l : Edge x y} {r : Edge y x}
      (hl : EdgeOver q l (𝟙 U)) (hr : EdgeOver q r (𝟙 U))
      (hlm : homMk l ≫ homMk e' = homMk e) (hrm : homMk r ≫ homMk e = homMk e')
      (hla : homMk l ≫ homMk α' = homMk α) (hra : homMk r ≫ homMk α = homMk α') :
      homMk l ≫ homMk r = 𝟙 _ := by
    obtain ⟨v, ⟨τ⟩⟩ := exists_compStruct l r
    rw [homMk_comp_homMk τ, ← homMk_id]
    refine h.2 v (Edge.id _) (by simpa using hl.comp τ hr) (EdgeOver.id hl.source) ?_ ?_ ?_
    · rw [← homMk_comp_homMk τ, Category.assoc, hrm, hlm]
    · rw [homMk_id, Category.id_comp]
    · rw [← homMk_comp_homMk τ, Category.assoc, hra, hla, homMk_id, Category.id_comp]
  exact ⟨g, hg, ⟨homMk k, inverse_id h₁₁ hg hk gm km ga ka,
    inverse_id h₂₂ hk hg km gm ka ga⟩⟩

/-- CoCartesian algebra projections carry an equivalence of representing pairs to an
equivalence in the strict algebra fiber. -/
private theorem iso_of_inert_projections {D : Type u} [SmallCategory D] (F : B ⥤ D)
    {U A : B} (r : U ⟶ A) (reflectId : ∀ j : A ⟶ A, F.map j = 𝟙 _ → j = 𝟙 A)
    {x₁ x₂ : C _⦋0⦌} (a₁ a₂ : (nerveFiber q A) _⦋0⦌)
    (p₁ : Edge x₁ ((nerveFiberι q A).app (op ⦋0⦌) a₁))
    (p₂ : Edge x₂ ((nerveFiberι q A).app (op ⦋0⦌) a₂))
    (hp₁ : EdgeOver q p₁ r) (hp₂ : EdgeOver q p₂ r)
    (hc₁ : IsCocartesianEdge (q ≫ nerveMap F) (SSet.yonedaEquiv.symm p₁.edge))
    (hc₂ : IsCocartesianEdge (q ≫ nerveMap F) (SSet.yonedaEquiv.symm p₂.edge))
    (g : Edge x₁ x₂) (hg : EdgeOver q g (𝟙 U)) (hi : IsIso (homMk g)) :
    Nonempty (HomotopyCategory.mk a₁ ≅ HomotopyCategory.mk a₂) := by
  let p := q ≫ nerveMap F
  have ip : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have over {s t : B} {x y : C _⦋0⦌} {e : Edge x y} {j : s ⟶ t}
      (he : EdgeOver q e j) : EdgeOver p e (F.map j) :=
    (congrArg ((nerveMap F).app (op ⦋1⦌)) he).trans (nerveMap_app_mk₁ F j)
  obtain ⟨d, ⟨τ⟩⟩ := exists_compStruct g p₂
  have hdp : EdgeOver p d (F.map r) := over (by simpa using hg.comp τ hp₂)
  have hdc := (isCocartesianEdge_iff_of_compStruct τ (isCocartesianEdge_of_isIso_homMk p g)).1 hc₂
  obtain ⟨k, hk, ⟨κ⟩⟩ := exists_edge_of_compStruct hc₁ d
    (Edge.CompStruct.compId (nerve.edgeMk (F.map r))) (over hp₁) hdp
  have hkc := (isCocartesianEdge_iff_of_compStruct κ hc₁).2 hdc
  obtain ⟨j, hj⟩ := exists_edgeOver k (nerveFiber_over a₁) (nerveFiber_over a₂)
  have hj' : EdgeOver p k (𝟙 (F.obj A)) := hk.trans
    (congrArg Edge.edge (nerve.edgeMk_id (F.obj A))).symm
  rw [reflectId j ((over hj).unique hj')] at hj
  have hi' : IsIso (homMk k) := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
    (nonempty_invStruct_of_isCocartesianEdge k hkc ⟨(Edge.InvStruct.invStructId _).ofEq hk.symm⟩)
  obtain ⟨l, hl⟩ := exists_nerveFiber_edge k hj
  have : IsIso (homMk l) := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
    (nonempty_invStruct_of_nerveFiber_edge l (hl ▸ isCocartesianEdge_of_isIso_homMk q k))
  exact ⟨asIso (homMk l)⟩

end RepresentingMorphism

section Action

private abbrev pairSlots {A : Type u} (a b : A) (i : ULift.{u} (Fin 2)) : A :=
  Fin.cases a (fun _ ↦ b) i.down

private abbrev pairProjections {O : SSet.{u}} {S A M : O _⦋0⦌}
    (a : Edge S A) (m : Edge S M) (i : ULift.{u} (Fin 2)) :
    Edge S (pairSlots A M i) :=
  Fin.cases (motive := fun i ↦ Edge S (pairSlots A M (ULift.up i))) a (fun _ ↦ m) i.down

/-- The tensor of the two color fibers is the product indexed by the two inputs. -/
private noncomputable def pairFiberIso {X O : SSet.{u}} (q : X ⟶ O) (A M : O _⦋0⦌) :
    (∏ᶜ fun i ↦ strictFiber q (pairSlots A M i)) ≅ strictFiber q A ⊗ strictFiber q M where
  hom := lift (Pi.π (fun i ↦ strictFiber q (pairSlots A M i)) ⟨0⟩)
    (Pi.π (fun i ↦ strictFiber q (pairSlots A M i)) ⟨1⟩)
  inv := Pi.lift fun i ↦ Fin.cases
    (motive := fun j ↦ strictFiber q A ⊗ strictFiber q M ⟶
      strictFiber q (pairSlots A M (ULift.up j)))
    (fst _ _) (fun _ ↦ snd _ _) i.down
  hom_inv_id := by
    apply Pi.hom_ext
    rintro ⟨i⟩
    fin_cases i
    · erw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      exact CartesianMonoidalCategory.lift_fst _ _
    · erw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      exact CartesianMonoidalCategory.lift_snd _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp, Pi.lift_comp_π]
      rfl
    · erw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp, Pi.lift_comp_π]
      rfl

/-- The tensor functor for the unary active edge has exactly the two transports
along the algebra and module projections required in the action criterion. -/
private theorem exists_binaryAction {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    {r : O ⟶ HigherAlgebra.FinitePointed.nerve.{u}} {q : X ⟶ O}
    (hr : HigherAlgebra.Operad.IsInfinityOperad r) (hq : IsCocartesianFibration q)
    (hqr : HigherAlgebra.Operad.IsInfinityOperad (q ≫ r)) {S A M : O _⦋0⦌}
    (πA : Edge S A) (πM : Edge S M) (act : Edge S M)
    (hS : HigherAlgebra.Operad.IsDirectSum r (pairSlots A M) S (pairProjections πA πM)) :
    ∃ (T : strictFiber q A ⊗ strictFiber q M ⟶ strictFiber q M)
      (FA : strictFiber q S ⟶ strictFiber q A) (FM L : strictFiber q S ⟶ strictFiber q M),
      (∃ H, IsEdgeTransport q πA FA H) ∧
      (∃ H, IsEdgeTransport q πM FM H) ∧
      (∃ H, IsEdgeTransport q act L H) ∧
      AreHomotopic (lift FA FM ≫ T) L := by
  obtain ⟨G, F, L, hF, hL, hG⟩ := hr.exists_isTensorFunctor hq hqr hS act
  let e := pairFiberIso q A M
  have hE : Pi.lift F ≫ e.hom = lift (F ⟨0⟩) (F ⟨1⟩) := by
    dsimp only [e, pairFiberIso]
    apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
        Pi.lift_comp_π]
    · erw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        Pi.lift_comp_π]
  refine ⟨e.inv ≫ G, F ⟨0⟩, F ⟨1⟩, L, hF ⟨0⟩, hF ⟨1⟩, hL, ?_⟩
  erw [← hE, Category.assoc, ← Category.assoc e.hom, e.hom_inv_id, Category.id_comp]
  exact hG

end Action

open HigherToposTheory in
/-- An action slice admits a right adjoint exactly when each target admits a
universal evaluation arrow. Transport the final object to HTT's original point
overcategory along its comparison with the shared join model. -/
private theorem exists_rightAdjoint_iff_universal_evaluations
    {A M : SSet.{u}} [A.Quasicategory] [M.Quasicategory] (F : A ⟶ M) :
    (∃ G : M ⟶ A, HigherToposTheory.IsQuasicategoryLeftAdjoint F G) ↔
      ∀ n : M _⦋0⦌, ∃ (a : A _⦋0⦌) (s : Edge (F.app (op ⦋0⦌) a) n),
        HigherToposTheory.IsUniversalArrowTo F s := by
  constructor
  · rintro ⟨G, h⟩ n
    obtain ⟨ε, hε⟩ := h.exists_isUniversalArrowTo
    exact ⟨G.app (op ⦋0⦌) n, SliceClassification.homEdge ε n, hε n⟩
  · intro h
    apply (PresentableAdjointFunctor.exists_rightAdjoint_iff_pointOvercategory_final F).2
    intro n
    obtain ⟨a, α, hα⟩ := h n
    let p : (Δ[0] : SSet.{u}) ⟶ M := SSet.const n
    let i := simplicialOvercategoryIsoShared p
    have hpb : IsPullback (pullback.fst (simplicialOvercategoryProjection p) F ≫ i.hom)
        (pullback.snd _ _) (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p) F :=
      (IsPullback.of_hasPullback (simplicialOvercategoryProjection p) F).of_iso
        (Iso.refl _) i (Iso.refl _) (Iso.refl _)
        (by simp) (by simp)
        (by rw [Iso.refl_hom, Category.comp_id, simplicialOvercategoryIsoShared_projection])
        (by simp)
    let e := hpb.isoPullback.symm
    exact ⟨e.hom.app (op ⦋0⦌) (arrowsIntoVertex F α),
      ((isUniversalArrowTo_iff_isFinal F α).1 hα).map_iso e⟩

open HigherToposTheory (rightMappingSpaceHomotopyIso homotopyHomPrecompose homotopyEnrichmentEdge)
local notation "G" => HigherToposTheory.toSimplicialGeometricHomotopyCategory
local notation "enrV" => HigherToposTheory.SimplicialMap.homotopyEnrichmentVertex

/-- Apply pseudo-enrichment on the named action summand. Keeping the composite
as a separate index lets us use the same comparison for the empty prefix and
for the pair of algebra inputs without transporting either endpoint. -/
private theorem prefixComparison {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    {L P M : B} {x y z : C _⦋0⦌} {ψ : Edge x y}
    {t : L ⟶ P} {a : P ⟶ M} {b : L ⟶ M}
    (he : EdgeOver q ψ t) (w : t ≫ a = b)
    (h : OppositeMappingSpaceReversal.compares q z ψ a b) :
    ∃ θ : (mappingSpaceOver q y z a : SSet.{u}) ⟶ (mappingSpaceOver q x z b : SSet.{u}),
      (G).map θ ≫ (G).map (mappingSpaceOver q x z b).ι ≫
          (rightMappingSpaceHomotopyIso x z).hom =
        (G).map (mappingSpaceOver q y z a).ι ≫ (rightMappingSpaceHomotopyIso y z).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge ψ) (enrV C z) ∧
      HasSimplicialHomotopyInverse θ := by
  subst b
  obtain ⟨θ, hθ, hi⟩ := OppositeMappingSpaceReversal.exists_ordinary_comparison he a z
  exact ⟨θ, hθ, hi.mp h⟩

open HigherAlgebra.SimplicialSet (nonempty_homotopy_of_comp_ι)
open HigherToposTheory (map_into_kan_eq_iff_homotopy_of_geometric_localization
  IsUniversalArrowTo universalArrowComparison toKanHomotopyCategory_map_eq_iff_homotopy)
open LeanFormalizations.Quasicategories (rightMappingSpaceMap toKanHomotopyCategory
  isIso_toKanHomotopyCategory_map_iff_of_kan)

/-- Restrict the coCartesian comparison to the actual strict fiber and eliminate
the identity from the action index while retaining the enriched equation. -/
private theorem strictActionComparison {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] (q : C ⟶ nerve B) {S M : B} (act : S ⟶ M)
    {X : C _⦋0⦌} (target N : (nerveFiber q M) _⦋0⦌)
    (t : Edge X ((nerveFiberι q M).app (op ⦋0⦌) target))
    (ht : EdgeOver q t act) (hc : IsCocartesianEdge q (SSet.yonedaEquiv.symm t.edge)) :
    ∃ γ : rightMappingSpace target N ⟶
      (mappingSpaceOver q X ((nerveFiberι q M).app (op ⦋0⦌) N) act : SSet.{u}),
      (G).map γ ≫ (G).map (mappingSpaceOver q X ((nerveFiberι q M).app (op ⦋0⦌) N) act).ι ≫
          (rightMappingSpaceHomotopyIso X ((nerveFiberι q M).app (op ⦋0⦌) N)).hom =
        (G).map (rightMappingSpaceMap (nerveFiberι q M) target N) ≫
          (rightMappingSpaceHomotopyIso _ _).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge t) (enrV C ((nerveFiberι q M).app (op ⦋0⦌) N)) ∧
      HasSimplicialHomotopyInverse γ := by
  let z := (nerveFiberι q M).app (op ⦋0⦌) N
  obtain ⟨θ, hcomp, hθ⟩ := exists_cocartesianPrecomposition ht (𝟙 M) (nerveFiber_over N) hc
  obtain ⟨l, hl, hi⟩ := exists_isIso_mappingSpaceOver_nerveFiber target N
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex target N
  let φ := l ≫ θ
  have hφ : HasSimplicialHomotopyInverse φ := by
    have : IsIso (toKanHomotopyCategory.map θ) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan θ).2 hθ
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan φ).1
    rw [show φ = l ≫ θ from rfl, Functor.map_comp]
    infer_instance
  generalize hw : act = b
  have w : act ≫ 𝟙 M = b := (Category.comp_id _).trans hw
  clear hw
  subst b
  refine ⟨l ≫ θ, ?_, hφ⟩
  rw [Functor.map_comp, Category.assoc, hcomp, ← hl, Functor.map_comp, Category.assoc]

/-- The output mapping-space comparison needed by the full exponential test.
The particular source, target, unary operation and binary operation all vary. -/
private theorem strictBinaryComparison {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] (q : C ⟶ nerve B)
    {S₁ S₂ M : B} (act₁ : S₁ ⟶ M) (act₂ : S₂ ⟶ M) (idActR : S₂ ⟶ S₁)
    (w : idActR ≫ act₁ = act₂) {Y₂ Y₁ : C _⦋0⦌} (N : (nerveFiber q M) _⦋0⦌)
    (ψ : Edge Y₂ Y₁) (hψ : EdgeOver q ψ idActR)
    (hc : IsCocartesianEdge q (SSet.yonedaEquiv.symm ψ.edge)) :
    ∃ γ : (mappingSpaceOver q Y₁ ((nerveFiberι q M).app (op ⦋0⦌) N) act₁ : SSet.{u}) ⟶
          (mappingSpaceOver q Y₂ ((nerveFiberι q M).app (op ⦋0⦌) N) act₂ : SSet.{u}),
      (G).map γ ≫ (G).map (mappingSpaceOver q Y₂ ((nerveFiberι q M).app (op ⦋0⦌) N) act₂).ι ≫
          (rightMappingSpaceHomotopyIso Y₂ ((nerveFiberι q M).app (op ⦋0⦌) N)).hom =
        (G).map (mappingSpaceOver q Y₁ ((nerveFiberι q M).app (op ⦋0⦌) N) act₁).ι ≫
          (rightMappingSpaceHomotopyIso _ _).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge ψ) (enrV C ((nerveFiberι q M).app (op ⦋0⦌) N)) ∧
      HasSimplicialHomotopyInverse γ := by
  subst act₂
  exact exists_cocartesianPrecomposition hψ act₁ (nerveFiber_over N) hc

/-- The remaining compatibility for the reviewed evaluation at a unary input pair.
The two map summands are the literal summands over the fixed projection and action. -/
private theorem universalEvaluation_iff_operationTests
    {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    (q : C ⟶ nerve B) {S D M : B}
    (F : nerveFiber q D ⟶ nerveFiber q M) (r : S ⟶ D) (act : S ⟶ M)
    (R : (nerveFiber q D) _⦋0⦌) (N : (nerveFiber q M) _⦋0⦌)
    (s : Edge (F.app (op ⦋0⦌) R) N) (X : (nerveFiber q D) _⦋0⦌ → C _⦋0⦌)
    (test : ∀ x, (mappingSpaceOver q (X x) ((nerveFiberι q D).app (op ⦋0⦌) R) r : SSet.{u}) ⟶
      (mappingSpaceOver q (X x) ((nerveFiberι q M).app (op ⦋0⦌) N) act : SSet.{u}))
    (input : ∀ x, rightMappingSpace x R ⟶
      (mappingSpaceOver q (X x) ((nerveFiberι q D).app (op ⦋0⦌) R) r : SSet.{u}))
    (output : ∀ x, rightMappingSpace (F.app (op ⦋0⦌) x) N ⟶
      (mappingSpaceOver q (X x) ((nerveFiberι q M).app (op ⦋0⦌) N) act : SSet.{u}))
    (hInput : ∀ x, HasSimplicialHomotopyInverse (input x))
    (hOutput : ∀ x, HasSimplicialHomotopyInverse (output x))
    (square : ∀ x, Nonempty (SSet.Homotopy (input x ≫ test x)
      (universalArrowComparison F s x ≫ output x))) :
    IsUniversalArrowTo F s ↔ ∀ x, HasSimplicialHomotopyInverse (test x) := by
  unfold IsUniversalArrowTo
  apply forall_congr'
  intro x
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x R
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (F.app (op ⦋0⦌) x) N
  let h₁ := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (hInput x)
  let h₂ := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (hOutput x)
  have eq := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 (square x)
  rw [Functor.map_comp, Functor.map_comp] at eq
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan]
  rw [← isIso_comp_right_iff (toKanHomotopyCategory.map (universalArrowComparison F s x))
    (toKanHomotopyCategory.map (output x)), ← eq, isIso_comp_left_iff]

private theorem strictEvaluation
    {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    (q : C ⟶ nerve B) {S D M : B}
    (F : nerveFiber q D ⟶ nerveFiber q M) (r : S ⟶ D) (act : S ⟶ M)
    (R : (nerveFiber q D) _⦋0⦌) (N : (nerveFiber q M) _⦋0⦌)
    (s : Edge (F.app (op ⦋0⦌) R) N) (X : (nerveFiber q D) _⦋0⦌ → C _⦋0⦌)
    (test : ∀ x, (mappingSpaceOver q (X x) ((nerveFiberι q D).app (op ⦋0⦌) R) r : SSet.{u}) ⟶
      (mappingSpaceOver q (X x) ((nerveFiberι q M).app (op ⦋0⦌) N) act : SSet.{u}))
    (d : ∀ x, Edge (X x) ((nerveFiberι q D).app (op ⦋0⦌) x))
    (t : ∀ x, Edge (X x) ((nerveFiberι q M).app (op ⦋0⦌) (F.app (op ⦋0⦌) x)))
    (hd : ∀ x, IsCocartesianLift q (d x) r)
    (ht : ∀ x, IsCocartesianLift q (t x) act)
    (square : ∀ x (i : rightMappingSpace x R ⟶
        (mappingSpaceOver q (X x) ((nerveFiberι q D).app (op ⦋0⦌) R) r : SSet.{u})),
      (G).map i ≫ (G).map (mappingSpaceOver q (X x) ((nerveFiberι q D).app (op ⦋0⦌) R) r).ι ≫
        (rightMappingSpaceHomotopyIso _ _).hom =
        (G).map (rightMappingSpaceMap (nerveFiberι q D) x R) ≫
        (rightMappingSpaceHomotopyIso _ _).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (d x)) (enrV C ((nerveFiberι q D).app (op ⦋0⦌) R)) →
      (G).map i ≫ (G).map (test x) ≫
        (G).map (mappingSpaceOver q (X x) ((nerveFiberι q M).app (op ⦋0⦌) N) act).ι ≫
        (rightMappingSpaceHomotopyIso _ _).hom =
      (G).map (universalArrowComparison F s x) ≫
        (G).map (rightMappingSpaceMap (nerveFiberι q M) (F.app (op ⦋0⦌) x) N) ≫
        (rightMappingSpaceHomotopyIso _ _).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (t x)) (enrV C ((nerveFiberι q M).app (op ⦋0⦌) N))) :
    IsUniversalArrowTo F s ↔ ∀ x, HasSimplicialHomotopyInverse (test x) := by
  choose i hi ei using fun x ↦ strictActionComparison q r x R (d x) (hd x).1 (hd x).2
  choose o ho eo using fun x ↦ strictActionComparison q act (F.app (op ⦋0⦌) x) N (t x) (ht x).1 (ht x).2
  refine universalEvaluation_iff_operationTests q F r act R N s X test i o ei eo ?_
  intro x
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (X x)
    ((nerveFiberι q M).app (op ⦋0⦌) N)
  apply nonempty_homotopy_of_comp_ι
  rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G,
    ← cancel_mono (rightMappingSpaceHomotopyIso (X x) ((nerveFiberι q M).app (op ⦋0⦌) N)).hom]
  rw [(G).map_comp_assoc, (G).map_comp_assoc, (G).map_comp_assoc, (G).map_comp_assoc]
  rw [ho x]
  exact square x (i x) (hi x)

/-- Pass to the image subcomplex so that the initial-vertex criterion applies. -/
private theorem overRange {A B : SSet.{u}} {C : SSet.{u}} (q : C ⟶ B) (F : A ⟶ B) [Mono F]
    (ea : (Δ[1] : SSet.{u}) ⟶ pullback q F) (hc : IsCocartesianEdge (pullback.snd q F) ea)
    (closed : ∀ n (c : Δ[n] ⟶ B) (a : A _⦋0⦌),
      c.app _ (stdSimplex.obj₀Equiv.symm 0) = F.app _ a →
      SSet.yonedaEquiv c ∈ (Subcomplex.range F).obj (op ⦋n⦌)) :
    IsCocartesianEdge q (ea ≫ pullback.fst q F) := by
  have : IsIso (Subcomplex.toRange F) := inferInstanceAs (IsIso (Subfunctor.toRange F))
  let u := Subcomplex.toRange F
  let p := pullback.snd q F
  have pb : IsPullback (pullback.fst q F) (p ≫ u) q (Subcomplex.range F).ι :=
    (IsPullback.of_hasPullback q F).of_iso (Iso.refl _) (Iso.refl _) (asIso u) (Iso.refl _)
      (by simp) (by simp [p]) (by simp) (by simp [u])
  have aux : IsPullback (𝟙 _) (p ≫ u) p (inv u) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h := HigherToposTheory.isCocartesianEdge_of_isPullback aux ea (by simpa using hc)
  exact HigherAlgebra.Fibrations.isCocartesianEdge_comp_of_isPullback pb h
    fun n c eq ↦ closed n c (p.app _ (ea.app _ (stdSimplex.obj₀Equiv.symm 0))) eq

/-- Every simplex starting in the algebra colors stays in those colors. -/
private theorem algebraRange {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (R : B ⥤ A)
    (closed : ∀ (X : A) (Y : B), (F.obj X ⟶ Y) → F.obj (R.obj Y) = Y)
    (arrows : ∀ (X Y : A) (g : F.obj X ⟶ F.obj Y), HEq (F.map (R.map g)) g)
    (n : ℕ) (c : Δ[n] ⟶ nerve B) (a : (nerve A) _⦋0⦌)
    (ha : c.app _ (stdSimplex.obj₀Equiv.symm 0) = (nerveMap F).app _ a) :
    SSet.yonedaEquiv c ∈ (Subcomplex.range (nerveMap F)).obj (op ⦋n⦌) := by
  let σ := SSet.yonedaEquiv c
  have h₀ : σ.obj 0 = F.obj (a.obj 0) := by
    have h := SSet.yonedaEquiv_symm_app_objEquiv_symm σ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
    dsimp only [σ] at h
    rw [Equiv.symm_apply_apply] at h
    exact congrArg (fun t : ComposableArrows B 0 ↦ t.obj 0) (h.symm.trans ha)
  have hs (j) := closed (a.obj 0) (σ.obj j) (eqToHom h₀.symm ≫ σ.map (homOfLE (Fin.zero_le j)))
  refine ⟨(nerveMap R).app _ σ, ?_⟩
  have map {X Y : B} (p : F.obj (R.obj X) = X) (r : F.obj (R.obj Y) = Y) (g : X ⟶ Y) :
      HEq (F.map (R.map g)) g := by
    exact (show ∀ {X' Y' : A}, F.obj X' = X → F.obj Y' = Y → HEq (F.map (R.map g)) g from by
      intro X' Y' hx hy
      subst X Y
      exact arrows _ _ _) p r
  exact Functor.hext hs (fun i j f ↦ map (hs i) (hs j) (σ.map f))

/-- Transport the nullary or binary algebra operation in the restriction. Keep both
the actual restricted simplex for pseudo-enrichment and the lift in the total category. -/
private theorem algebraInput {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (R : B ⥤ A) (ret : nerveMap.{u,u} F ≫ nerveMap R = 𝟙 _)
    (closed : ∀ (X : A) (Y : B), (F.obj X ⟶ Y) → F.obj (R.obj Y) = Y)
    (arrows : ∀ (X Y : A) (g : F.obj X ⟶ F.obj Y), HEq (F.map (R.map g)) g)
    {C : SSet.{u}} (q : C ⟶ nerve B) (ha : IsCocartesianFibration (pullback.snd q (nerveMap F)))
    {S T : A} (f : S ⟶ T) {x : C _⦋0⦌} (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (F.obj S)) :
    ∃ (c : (nerveFiber q (F.obj T)) _⦋0⦌)
      (α : Edge x ((nerveFiberι q (F.obj T)).app (op ⦋0⦌) c)),
      IsCocartesianLift q α (F.map f) ∧
      ∃ ea : (Δ[1] : SSet.{u}) ⟶ pullback q (nerveMap F),
        ea ≫ pullback.fst q (nerveMap F) = SSet.yonedaEquiv.symm α.edge ∧
        IsCocartesianEdge (pullback.snd q (nerveMap F)) ea := by
  have : Mono (nerveMap F) := mono_of_mono_fac ret
  let P := IsPullback.of_hasPullback q (nerveMap F)
  obtain ⟨z, hz, hS⟩ := Types.exists_of_isPullback (P.app (op ⦋0⦌)) x (ComposableArrows.mk₀ S)
    (hx.trans (nerveMap_app_mk₀ F S).symm)
  obtain ⟨w, d, hd, hc⟩ := exists_cocartesian_edge ha (nerve.edgeMk f) hS
  have h : EdgeOver (pullback.snd q (nerveMap F)) d f := hd
  have ho := h.map_of_isPullback P
  obtain ⟨c, he⟩ := exists_nerveFiber_vertex ho.target
  let a := d.map (pullback.fst q (nerveMap F))
  have ht := overRange q (nerveMap F) _ hc (algebraRange F R closed arrows)
  rw [SSet.yonedaEquiv_symm_comp] at ht
  exact ⟨c, Edge.mk a.edge (a.src_eq.trans hz) (a.tgt_eq.trans he.symm),
    ⟨ho, ht⟩, _, SSet.yonedaEquiv_symm_comp d.edge _, hc⟩

open HigherAlgebra
open HigherAlgebra.Quasicategory.OppositeMappingSpaceReversal
open HigherToposTheory (opEdge)

/-- The selected inert output projections decompose each operation summand
relative to the operad fibration, including the unit insertion summand. -/
private theorem operationProduct {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {b : nerve B ⟶ FinitePointed.nerve.{u}}
    (hq : Operad.IsOperadFibration (q ≫ b) b q)
    (hc : Operad.IsInfinityOperad (q ≫ b)) (hb : Operad.IsInfinityOperad b)
    {S T : B} {x y : C _⦋0⦌} (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S)
    (hy : q.app (op ⦋0⦌) y = ComposableArrows.mk₀ T)
    {N : FinitePointed.{u}} (hn : (q ≫ b).app (op ⦋0⦌) y = ComposableArrows.mk₀ N)
    {R : ULift.{u} (Fin N.arity) → B} {r : ∀ j, T ⟶ R j}
    {z : ULift.{u} (Fin N.arity) → C _⦋0⦌} {e : ∀ j, Edge y (z j)}
    (he : ∀ j, EdgeOver q (e j) (r j))
    (hl : ∀ j, IsCocartesianLift (q ≫ b) (e j) (FinitePointed.ρ N j))
    (f : S ⟶ T) : IsMappingSpaceProduct q r f x y z e := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨D, ⟨hp, hd⟩, -⟩ := existsUnique_discreteCone y
    (fun i ↦ SSet.yonedaEquiv.symm (e i).edge)
    (fun i ↦ (e i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
  refine (isRelativeLimitDiagram_iff_isMappingSpaceProduct hp hd he hy).1 ?_ x S f hx
  refine hq.isRelativeLimitDiagram_of_isInertEdge (g := FinitePointed.ρ N)
    hc.1 hc.2.1 hb.1 hb.2.1 (Equiv.sigmaUnique _ (fun _ ↦ ULift.{u} (Fin 1)))
    (fun s ↦ (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) s.1 s.2 _).2 rfl)
    hn hp (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [hd]
    exact Operad.isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ N j, hl j⟩
  · rw [hd, SSet.yonedaEquiv_symm_comp, (hl j).1]
    rfl

/-- Surjectivity on components for the empty prefix supplies a retraction
of the specified unit insertion. -/
private theorem unitSection {B : Type u} [SmallCategory B]
    {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    {M T : B} {x y : C _⦋0⦌} {i : Edge x y} {a : T ⟶ M}
    {M₀ : B} {a₀ : M₀ ⟶ M} (hx : EdgeOver q (Edge.id x) a₀)
    (h : compares q x i a a₀) :
    ∃ u : Edge y x, EdgeOver q u a ∧ homMk i ≫ homMk u = 𝟙 _ := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  unfold compares at h
  rw [moduleMappingSpace_eq, moduleMappingSpace_eq] at h
  obtain ⟨γ, hγ, hi⟩ := h
  have hd : EdgeOver (oppositeNerveProjection q) (opEdge (Edge.id x)) a₀.op :=
    (edgeOver_oppositeNerveProjection q _ _).2 (by
      rw [HigherToposTheory.opEdge_edge, Equiv.apply_symm_apply]
      exact hx)
  obtain ⟨c, hc⟩ := exists_operationClass _ hd
  obtain ⟨b, hb⟩ := (bijective_mapπ₀_of_hasSimplicialHomotopyInverse hi).2 c
  obtain ⟨v, rfl⟩ := π₀.mk_surjective b
  rw [← hb, operationClass_postcompose (opEdge i) hγ, operationClass_mk] at hc
  let d := rightMappingSpaceVertexEquiv _ _ v.1
  let u : Edge y x := Edge.mk (opObjEquiv d.edge)
    (by rw [SSet.δ_opObjEquiv]; exact congrArg opObjEquiv d.tgt_eq)
    (by rw [SSet.δ_opObjEquiv]; exact congrArg opObjEquiv d.src_eq)
  have hu : opEdge u = d := Edge.ext (Equiv.symm_apply_apply _ _)
  refine ⟨u, (edgeOver_oppositeNerveProjection q a d).1 (mem_mappingSpaceOver_zero.1 v.2), ?_⟩
  have ht : Nonempty (Edge.CompStruct (opEdge u) (opEdge i) (opEdge (Edge.id x))) :=
    nonempty_compStruct_iff.2 (by rw [hu]; exact hc)
  exact (homMk_comp_homMk (HigherToposTheory.unopTriangle ht.some)).trans (homMk_id _)

/-- A unit insertion with a retraction over the right-hand action transfers
the binary evaluation property to the ordinary comparison classes. -/
private theorem evaluationComparisons_of_section
    {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B}
    {S T M : B} {x y v a n : C _⦋0⦌} {s : S ⟶ T} {r : T ⟶ S}
    (w : s ≫ r = 𝟙 S) {act : S ⟶ M} {j : Edge x v} {k : Edge v x}
    (hj : EdgeOver q j s) (hk : EdgeOver q k r) (hjk : homMk j ≫ homMk k = 𝟙 _)
    {d : Edge x a} {d' : Edge v a} {e : Edge y a} (hd : homMk k ≫ homMk d = homMk d')
    {α : Edge x n} (hα : EdgeOver q α act) {β : Edge y n}
    (h : ∀ (γ : Edge v n), EdgeOver q γ (r ≫ act) →
      EvaluationComparisons (q := q) (f := r) d' e γ β) :
    EvaluationComparisons (q := q) (f := 𝟙 S) d e α β := by
  obtain ⟨γ, ⟨τ⟩⟩ := exists_compStruct k α
  obtain ⟨⟨g, hg, gd, gβ⟩, uniq⟩ := h γ (hk.comp τ hα)
  constructor
  · obtain ⟨l, ⟨σ⟩⟩ := exists_compStruct j g
    refine ⟨l, w ▸ hj.comp σ hg, ?_, ?_⟩
    · rw [← homMk_comp_homMk σ, Category.assoc, gd, ← hd, ← Category.assoc, hjk, Category.id_comp]
    · rw [← homMk_comp_homMk σ, Category.assoc, gβ, ← homMk_comp_homMk τ, ← Category.assoc,
        hjk, Category.id_comp]
  · intro l m hl hm ld md eq
    obtain ⟨l', ⟨u⟩⟩ := exists_compStruct k l
    obtain ⟨m', ⟨t⟩⟩ := exists_compStruct k m
    have same := uniq l' m' (by simpa using hk.comp u hl) (by simpa using hk.comp t hm)
      (by rw [← homMk_comp_homMk u, Category.assoc, ld, hd])
      (by rw [← homMk_comp_homMk t, Category.assoc, md, hd])
      (by rw [← homMk_comp_homMk u, ← homMk_comp_homMk t, Category.assoc, Category.assoc, eq])
    have h' := congrArg (homMk j ≫ ·) same
    rwa [← homMk_comp_homMk u, ← homMk_comp_homMk t, ← Category.assoc, ← Category.assoc,
      hjk, Category.id_comp, Category.id_comp] at h'

private theorem braidedInverse {A B P : SSet.{u}} (π : P ⟶ A ⊗ B) (σ : A ⊗ B ⟶ P)
    (h₂ : Nonempty (SSet.Homotopy (σ ≫ π) (𝟙 _))) :
    Nonempty (SSet.Homotopy (((β_ B A).hom ≫ σ) ≫ π ≫ (β_ A B).hom) (𝟙 _)) := by
  let r := (β_ A B).hom
  let t := (β_ B A).hom
  refine ⟨LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
    (t ▷ Δ[1] ≫ h₂.some.h ≫ r) ?_ ?_⟩
  · rw [← Category.assoc, show ι₀ ≫ t ▷ Δ[1] = t ≫ ι₀ from rfl, Category.assoc, SSet.Homotopy.h₀_assoc]
    rfl
  · rw [← Category.assoc, show ι₁ ≫ t ▷ Δ[1] = t ≫ ι₁ from rfl, Category.assoc, SSet.Homotopy.h₁_assoc]
    rfl

/-- Exchange the fixed and varying inputs for an exponential evaluation. -/
private theorem swapEvaluation {A B P V W : SSet.{u}} (π : P ⟶ A ⊗ B)
    (σ : A ⊗ B ⟶ P) (post : P ⟶ V) (v : A _⦋0⦌) (j : A ⟶ W) (d : P ⟶ W)
    (hf : π ≫ fst _ _ ≫ j = d)
    (h₁ : Nonempty (SSet.Homotopy (π ≫ σ) (𝟙 _)))
    (h₂ : Nonempty (SSet.Homotopy (σ ≫ π) (𝟙 _)))
    (huv : HasSimplicialHomotopyInverse (lift (SSet.const v) (𝟙 B) ≫ σ ≫ post)) :
    ∃ (p : P ⟶ B ⊗ A) (s : B ⊗ A ⟶ P), p ≫ snd _ _ ≫ j = d ∧
      Nonempty (SSet.Homotopy (p ≫ s) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (s ≫ p) (𝟙 _)) ∧
      HasSimplicialHomotopyInverse (lift (𝟙 B) (SSet.const v) ≫ s ≫ post) := by
  let r := (β_ A B).hom
  let t := (β_ B A).hom
  exact ⟨π ≫ r, t ≫ σ, hf, h₁, braidedInverse π σ h₂, huv⟩

private abbrev pairArrows {B : Type u} [SmallCategory B] {T A M : B}
    (a : T ⟶ A) (m : T ⟶ M) (i : ULift.{u} (Fin 2)) : T ⟶ pairSlots A M i :=
  Fin.cases (motive := fun j ↦ T ⟶ pairSlots A M (ULift.up j)) a (fun _ ↦ m) i.down

private theorem pairProduct {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {b : nerve B ⟶ FinitePointed.nerve.{u}}
    (hq : Operad.IsOperadFibration (q ≫ b) b q)
    (hc : Operad.IsInfinityOperad (q ≫ b)) (hb : Operad.IsInfinityOperad b)
    {S T A M : B} {x y a m : C _⦋0⦌} (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S)
    (hy : q.app (op ⦋0⦌) y = ComposableArrows.mk₀ T)
    (hn : (q ≫ b).app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 2))
    {r : T ⟶ A} {s : T ⟶ M} {e : Edge y a} {d : Edge y m}
    (he : EdgeOver q e r) (hd : EdgeOver q d s)
    (h₀ : IsCocartesianLift (q ≫ b) e (FinitePointed.ρ (FinitePointed.obj 2) ⟨0⟩))
    (h₁ : IsCocartesianLift (q ≫ b) d (FinitePointed.ρ (FinitePointed.obj 2) ⟨1⟩))
    (f : S ⟶ T) : IsMappingSpaceProduct q (pairArrows r s) f x y
      (pairSlots a m) (pairProjections e d) := by
  refine operationProduct hq hc hb hx hy hn ?_ ?_ f
  · rintro ⟨i⟩
    fin_cases i
    · exact he
    · exact hd
  · rintro ⟨i⟩
    fin_cases i
    · exact h₀
    · exact h₁

private theorem pairOperation {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {S T A M : B} {x y a m : C _⦋0⦌}
    {r : T ⟶ A} {s : T ⟶ M} {e : Edge y a} {d : Edge y m} {f : S ⟶ T}
    (h : IsMappingSpaceProduct q (pairArrows r s) f x y (pairSlots a m) (pairProjections e d))
    {l : Edge x a} {k : Edge x m} (hl : EdgeOver q l (f ≫ r)) (hk : EdgeOver q k (f ≫ s)) :
    ∃ g : Edge x y, EdgeOver q g f ∧ homMk g ≫ homMk e = homMk l ∧
      homMk g ≫ homMk d = homMk k := by
  obtain ⟨g, hg, t⟩ := h.exists_edge (pairProjections l k) (by
    rintro ⟨i⟩
    fin_cases i
    · exact hl
    · exact hk)
  exact ⟨g, hg, homMk_comp_homMk (t ⟨0⟩).some, homMk_comp_homMk (t ⟨1⟩).some⟩

/-- Contract the unit and module slots and leave the algebra slot unchanged.
The composites are checked on both inert projections. -/
private theorem contractUnit {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {S T A M : B} {x y a m z : C _⦋0⦌}
    {r : S ⟶ A} {s : S ⟶ M} {e : Edge x a} {d : Edge x m}
    {f : T ⟶ S} {g : S ⟶ T} {l : T ⟶ S} {act : S ⟶ M}
    (w : g ≫ f = 𝟙 S) (v : l ≫ act = f ≫ s)
    (h : IsMappingSpaceProduct q (pairArrows r s) f y x (pairSlots a m) (pairProjections e d))
    (hid : IsMappingSpaceProduct q (pairArrows r s) (𝟙 S) x x (pairSlots a m) (pairProjections e d))
    {p : Edge y a} {b : Edge y z} {i : Edge m z} {u : Edge z m} {j : Edge x y}
    (hp : EdgeOver q p (f ≫ r)) (hb : EdgeOver q b l) (hu : EdgeOver q u act)
    (hi : homMk i ≫ homMk u = 𝟙 _) (hj : EdgeOver q j g)
    (hjp : homMk j ≫ homMk p = homMk e)
    (hjb : homMk j ≫ homMk b = homMk d ≫ homMk i) :
    ∃ k : Edge y x, EdgeOver q k f ∧ homMk j ≫ homMk k = 𝟙 _ ∧ homMk k ≫ homMk e = homMk p := by
  obtain ⟨t, ⟨τ⟩⟩ := exists_compStruct b u
  have ht := hb.comp τ hu
  rw [v] at ht
  obtain ⟨k, hk, hke, hkd⟩ := pairOperation h hp ht
  refine ⟨k, hk, ?_, hke⟩
  obtain ⟨c, ⟨σ⟩⟩ := exists_compStruct j k
  have hc := hj.comp σ hk
  rw [w] at hc
  rw [homMk_comp_homMk σ, ← homMk_id]
  refine hid.homMk_eq hc (EdgeOver.id hj.source) ?_
  rintro ⟨t⟩
  fin_cases t
  · change homMk c ≫ homMk e = homMk (Edge.id _) ≫ homMk e
    rw [← homMk_comp_homMk σ, Category.assoc, hke, hjp, homMk_id, Category.id_comp]
  · change homMk c ≫ homMk d = homMk (Edge.id _) ≫ homMk d
    rw [← homMk_comp_homMk σ, Category.assoc, hkd, ← homMk_comp_homMk τ, ← Category.assoc,
      hjb, Category.assoc, hi, Category.comp_id, homMk_id, Category.id_comp]

private abbrev tripleSlots {D : Type u} (a b c : D) (i : ULift.{u} (Fin 3)) : D :=
  Fin.cases a (fun j ↦ pairSlots b c ⟨j⟩) i.down

private abbrev tripleEdges {C : SSet.{u}} {x a b c : C _⦋0⦌}
    (e : Edge x a) (d : Edge x b) (m : Edge x c) (i : ULift.{u} (Fin 3)) :
    Edge x (tripleSlots a b c i) :=
  Fin.cases (motive := fun j ↦ Edge x (tripleSlots a b c ⟨j⟩))
    e (fun k ↦ pairProjections d m ⟨k⟩) i.down

private theorem insertAtMiddle {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hc : Operad.HasSegalMappingSpaces p)
    {x y z a b m : C _⦋0⦌} {e : Edge y a} {d : Edge y b} {t : Edge y m}
    {f : Edge z b} {g : Edge z m} {l : Edge y z} {h : Edge x z} {v : Edge x a}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 2))
    (hy : Operad.IsDirectSum p (N := FinitePointed.obj 3) (tripleSlots a b m) y (tripleEdges e d t))
    (hz : Operad.IsDirectSum p (N := FinitePointed.obj 2) (pairSlots b m) z (pairProjections f g))
    (lf : homMk l ≫ homMk f = homMk d) (lg : homMk l ≫ homMk g = homMk t)
    {s : FinitePointed.obj 2 ⟶ FinitePointed.obj 3} {r : FinitePointed.obj 3 ⟶ FinitePointed.obj 2}
    (hl : EdgeOver p l r) (hh : EdgeOver p h (s ≫ r))
    (hv : EdgeOver p v (s ≫ FinitePointed.ρ _ ⟨0⟩))
    (w₁ : r ≫ FinitePointed.ρ _ ⟨0⟩ = FinitePointed.ρ _ ⟨1⟩)
    (w₂ : r ≫ FinitePointed.ρ _ ⟨1⟩ = FinitePointed.ρ _ ⟨2⟩) :
    ∃ j : Edge x y, EdgeOver p j s ∧ homMk j ≫ homMk e = homMk v ∧
      homMk j ≫ homMk l = homMk h := by
  obtain ⟨a', ⟨ta⟩⟩ := exists_compStruct h f
  obtain ⟨m', ⟨tm⟩⟩ := exists_compStruct h g
  have ha := hh.comp ta (hz.2 ⟨0⟩).1
  have hm := hh.comp tm (hz.2 ⟨1⟩).1
  rw [Category.assoc, w₁] at ha
  rw [Category.assoc, w₂] at hm
  obtain ⟨j, hj, τ⟩ := (hc _ _ s x y hx hy.1 _ _ hy.2).exists_edge (tripleEdges v a' m') (by
    rintro ⟨k⟩
    fin_cases k
    · exact hv
    · exact ha
    · exact hm)
  refine ⟨j, hj, homMk_comp_homMk (τ ⟨0⟩).some, ?_⟩
  obtain ⟨u, ⟨σ⟩⟩ := exists_compStruct j l
  rw [homMk_comp_homMk σ]
  refine (hc _ _ (s ≫ r) x z hx hz.1 _ _ hz.2).homMk_eq (hj.comp σ hl) hh ?_
  rintro ⟨k⟩
  fin_cases k
  · change homMk u ≫ homMk f = homMk h ≫ homMk f
    rw [← homMk_comp_homMk σ, Category.assoc, lf, homMk_comp_homMk ta]
    exact homMk_comp_homMk (τ ⟨1⟩).some
  · change homMk u ≫ homMk g = homMk h ≫ homMk g
    rw [← homMk_comp_homMk σ, Category.assoc, lg, homMk_comp_homMk tm]
    exact homMk_comp_homMk (τ ⟨2⟩).some

private theorem projected {B : Type u} [SmallCategory B] {C : SSet.{u}}
    {q : C ⟶ nerve B} (F : B ⥤ FinitePointed.{u}) {x y : C _⦋0⦌}
    {e : Edge x y} {S T : B} {f : S ⟶ T} (he : EdgeOver q e f) :
    EdgeOver (q ≫ nerveMap.{u,u} F) e (F.map f) :=
  (congrArg ((nerveMap.{u,u} F).app _) he).trans (nerveMap_app_mk₁ F f)

private theorem assembleSection {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} (F : B ⥤ FinitePointed.{u})
    (hq : Operad.IsOperadFibration (q ≫ nerveMap.{u,u} F) (nerveMap.{u,u} F) q)
    (hc : Operad.IsInfinityOperad (q ≫ nerveMap.{u,u} F)) (hb : Operad.IsInfinityOperad (nerveMap.{u,u} F))
    {S T A M : B} (r : S ⟶ A) (s act : S ⟶ M) (l f : T ⟶ S)
    {x y z a b m : C _⦋0⦌} {e : Edge x a} {d : Edge x m}
    {e' : Edge y a} {d' : Edge y b} {m' : Edge y m} {a₀ : Edge z b} {m₀ : Edge z m}
    (he : EdgeOver q e r) (hd : EdgeOver q d s)
    (he' : EdgeOver q e' (f ≫ r)) (hd' : EdgeOver q d' (l ≫ r)) (hm' : EdgeOver q m' (l ≫ s))
    (ha₀ : EdgeOver q a₀ r) (hm₀ : EdgeOver q m₀ s)
    (hx : Operad.IsDirectSum (q ≫ nerveMap.{u,u} F) (N := FinitePointed.obj 2)
      (pairSlots a m) x (pairProjections e d))
    (hy : Operad.IsDirectSum (q ≫ nerveMap.{u,u} F) (N := FinitePointed.obj 3)
      (tripleSlots a b m) y (tripleEdges e' d' m'))
    (hz : Operad.IsDirectSum (q ≫ nerveMap.{u,u} F) (N := FinitePointed.obj 2)
      (pairSlots b m) z (pairProjections a₀ m₀))
    {i : Edge m z} {u : Edge z m}
    (hu : EdgeOver q u act) (hi : homMk i ≫ homMk u = 𝟙 _)
    (v : l ≫ act = f ≫ s)
    (ins : FinitePointed.obj 2 ⟶ FinitePointed.obj 3)
    (ds : EdgeOver (q ≫ nerveMap.{u,u} F) e (ins ≫ FinitePointed.ρ _ ⟨0⟩))
    (w₁ : ∀ t : FinitePointed.obj 3 ⟶ FinitePointed.obj 2,
      ComposableArrows.mk₁ t = ComposableArrows.mk₁ (F.map l) →
      t ≫ FinitePointed.ρ _ ⟨0⟩ = FinitePointed.ρ _ ⟨1⟩ ∧
      t ≫ FinitePointed.ρ _ ⟨1⟩ = FinitePointed.ρ _ ⟨2⟩ ∧
      ∀ h : Edge x z, Edge.CompStruct d i h → EdgeOver (q ≫ nerveMap.{u,u} F) h (ins ≫ t))
    (split : ∀ g : S ⟶ T, ComposableArrows.mk₁ (F.map g) = ComposableArrows.mk₁ ins →
      g ≫ f = 𝟙 S) :
    ∃ (g : S ⟶ T) (j : Edge x y) (k : Edge y x), g ≫ f = 𝟙 S ∧ EdgeOver q j g ∧
      EdgeOver q k f ∧ homMk j ≫ homMk k = 𝟙 _ ∧ homMk k ≫ homMk e = homMk e' := by
  have H := pairProduct hq hc hb he'.source ha₀.source hz.1 ha₀ hm₀ (hz.2 ⟨0⟩) (hz.2 ⟨1⟩) l
  obtain ⟨p, hp, pa, pm⟩ := pairOperation H hd' hm'
  obtain ⟨t, ht⟩ := exists_edgeOver p hy.1 hz.1
  obtain ⟨w, w', dh⟩ := w₁ t (ht.symm.trans (projected F hp))
  obtain ⟨h, ⟨τ⟩⟩ := exists_compStruct d i
  obtain ⟨j, hj, hj₁, hj₂⟩ := insertAtMiddle hc.2.1 hx.1 hy hz pa pm ht
    (dh h τ) ds w w'
  obtain ⟨g, hg⟩ := exists_edgeOver j he.source he'.source
  have eq := split g ((projected F hg).symm.trans hj)
  obtain ⟨k, hk, jk, ke⟩ := contractUnit eq v
    (pairProduct hq hc hb he'.source he.source hx.1 he hd (hx.2 ⟨0⟩) (hx.2 ⟨1⟩) f)
    (pairProduct hq hc hb he.source he.source hx.1 he hd (hx.2 ⟨0⟩) (hx.2 ⟨1⟩) (𝟙 S))
    he' hp hu hi hg hj₁ (hj₂.trans (homMk_comp_homMk τ).symm)
  exact ⟨g, j, k, eq, hg, hk, jk, ke⟩

/-- The colors of the chosen slots determine the target. The Segal comparison
in the base constructs an edge over the identity to the image of the sum. -/
private theorem coloredSum {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} (F : B ⥤ FinitePointed.{u})
    (hq : Operad.IsOperadMap (q ≫ nerveMap.{u,u} F) (nerveMap.{u,u} F) q)
    (hc : Operad.HasSegalObjects (q ≫ nerveMap.{u,u} F))
    (hb : Operad.HasSegalMappingSpaces (nerveMap.{u,u} F))
    (unique : ∀ {S T U : B} (f : S ⟶ T), FinitePointed.IsInert (F.map f) →
      ∀ g : S ⟶ U, ComposableArrows.mk₁ (F.map g) = ComposableArrows.mk₁ (F.map f) →
        ComposableArrows.mk₁ g = ComposableArrows.mk₁ f)
    (T : B) {R : ULift.{u} (Fin (F.obj T).arity) → B} (r : ∀ j, T ⟶ R j)
    (hr : ∀ j, ComposableArrows.mk₁ (F.map (r j)) =
      ComposableArrows.mk₁ (FinitePointed.ρ (F.obj T) j))
    (z : ULift.{u} (Fin (F.obj T).arity) → C _⦋0⦌)
    (hz : ∀ j, q.app (op ⦋0⦌) (z j) = ComposableArrows.mk₀ (R j)) :
    ∃ (y : C _⦋0⦌) (e : ∀ j, Edge y (z j)), q.app (op ⦋0⦌) y = ComposableArrows.mk₀ T ∧
      Operad.IsDirectSum (q ≫ nerveMap.{u,u} F) z y e ∧ ∀ j, EdgeOver q (e j) (r j) := by
  have inv {M N : FinitePointed.{u}} (f : M ⟶ N) (k : ULift.{u} (Fin M.arity))
      (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ (FinitePointed.ρ M k)) :
      FinitePointed.IsInert f := by
    obtain rfl : N = FinitePointed.obj 1 :=
      congrArg (fun a : ComposableArrows FinitePointed.{u} 1 ↦ a.obj 1) h
    rw [mk₁_injective h]
    exact FinitePointed.isInert_ρ _ _
  let a (j) : Edge (ComposableArrows.mk₀ T : (nerve B) _⦋0⦌) (q.app _ (z j)) :=
    Edge.mk (ComposableArrows.mk₁ (r j)) (nerve.edgeMk (r j)).src_eq
      ((nerve.edgeMk (r j)).tgt_eq.trans (hz j).symm)
  have ha (j) : EdgeOver (nerveMap.{u,u} F) (a j) (FinitePointed.ρ (F.obj T) j) :=
    (nerveMap_app_mk₁ F (r j)).trans (hr j)
  obtain ⟨y, e, H⟩ := hc (F.obj T) z (fun j ↦ (ha j).target)
  have hy := hq.isDirectSum_map (show Operad.IsDirectSum _ z y e from H)
  obtain ⟨v, hv, _⟩ := (hb _ _ (𝟙 (F.obj T)) _ _ (nerveMap_app_mk₀ F T) hy.1 _ _ hy.2).exists_edge
    a (fun j ↦ by rw [Category.id_comp]; exact ha j)
  obtain ⟨U, hU⟩ := ComposableArrows.mk₀_surjective (q.app _ y)
  obtain ⟨g, hg⟩ := exists_edgeOver (p := 𝟙 (nerve B)) v (M := T) rfl hU
  have eq : ComposableArrows.mk₁ (F.map g) = ComposableArrows.mk₁ (F.map (𝟙 T)) := by
    rw [F.map_id]
    exact (nerveMap_app_mk₁ F g).symm.trans ((congrArg ((nerveMap F).app _) hg.symm).trans hv)
  have ht : q.app (op ⦋0⦌) y = ComposableArrows.mk₀ T :=
    hU.trans (congrArg (fun c : ComposableArrows B 1 ↦ ComposableArrows.mk₀ (c.obj 1))
      (unique (𝟙 T) (by rw [F.map_id]; exact fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩) g eq))
  refine ⟨y, e, ht, H, fun j ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_edgeOver (e j) ht (hz j)
  exact hk.trans (unique _ (inv _ j (hr j)) k ((projected F hk).symm.trans
    ((H.2 j).1.trans (hr j).symm)))

private abbrev tripleArrows {B : Type u} [SmallCategory B] {T A M : B}
    (a b : T ⟶ A) (m : T ⟶ M) (i : ULift.{u} (Fin 3)) : T ⟶ tripleSlots A A M i :=
  Fin.cases (motive := fun j ↦ T ⟶ tripleSlots A A M (ULift.up j))
    a (fun k ↦ pairArrows b m ⟨k⟩) i.down

open HigherAlgebra.FinitePointed (ρ)

private def atSlots {m n : ℕ} (f : Fin m → Option (Fin n)) :
    FinitePointed.obj.{u} m ⟶ FinitePointed.obj n :=
  ⟨fun i ↦ i.bind (fun j ↦ (f j.down).map ULift.up), rfl⟩

private def insertSlot : FinitePointed.obj.{u} 2 ⟶ FinitePointed.obj 3 :=
  atSlots fun i ↦ some (if i.val = 0 then 0 else 2)

private def omitSlot : FinitePointed.obj.{u} 3 ⟶ FinitePointed.obj 2 :=
  atSlots fun i ↦ if i.val = 0 then none else if i.val = 1 then some 0 else some 1

private def actSlots : FinitePointed.obj.{u} 3 ⟶ FinitePointed.obj 2 :=
  atSlots fun i ↦ some (if i.val = 0 then 0 else 1)

private def moduleSlot : FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj 2 :=
  atSlots fun _ ↦ some 1

private def allSlots (n : ℕ) : FinitePointed.obj.{u} n ⟶ FinitePointed.obj 1 :=
  atSlots fun _ ↦ some 0

private theorem slotLaws :
    insertSlot.{u} ≫ actSlots = 𝟙 _ ∧
    insertSlot.{u} ≫ ρ _ ⟨0⟩ = ρ _ ⟨0⟩ ∧
    insertSlot.{u} ≫ omitSlot = ρ _ ⟨1⟩ ≫ moduleSlot ∧
    omitSlot.{u} ≫ ρ _ ⟨0⟩ = ρ _ ⟨1⟩ ∧
    omitSlot.{u} ≫ ρ _ ⟨1⟩ = ρ _ ⟨2⟩ ∧
    actSlots.{u} ≫ ρ _ ⟨0⟩ = ρ _ ⟨0⟩ ∧
    omitSlot.{u} ≫ allSlots 2 = actSlots ≫ ρ _ ⟨1⟩ ∧
    actSlots.{u} ≫ allSlots 2 = allSlots 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply Pointed.Hom.ext
    funext k
    cases k with
    | none => rfl
    | some k => rcases k with ⟨i⟩; fin_cases i <;> rfl

private theorem slotOrder (p : FinitePointed.obj.{u} 3 ⟶ FinitePointed.obj 2)
    (h : p = omitSlot ∨ p = actSlots) :
    ∀ (i k : ULift.{u} (Fin 3)) (a b : ULift.{u} (Fin 2)),
      p.toFun (some i) = some a → p.toFun (some k) = some b →
      i.down ≤ k.down → a.down ≤ b.down := by
  rcases h with rfl | rfl <;> decide

private theorem omitInert : FinitePointed.IsInert omitSlot.{u} := by
  intro k
  rcases k with ⟨k⟩
  fin_cases k
  · refine ⟨some ⟨1⟩, rfl, ?_⟩
    rintro (_ | i) h
    · cases h
    rcases i with ⟨i⟩
    fin_cases i <;> first | rfl | cases h
  · refine ⟨some ⟨2⟩, rfl, ?_⟩
    rintro (_ | i) h
    · cases h
    rcases i with ⟨i⟩
    fin_cases i <;> first | rfl | cases h

private theorem pointExt {m n : ℕ} {f g : FinitePointed.obj.{u} m ⟶ FinitePointed.obj n}
    (h : ∀ i, f.toFun (some i) = g.toFun (some i)) : f = g := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact f.map_point.trans g.map_point.symm
  | some i => exact h i

private theorem rhoCoords {n : ℕ} (f : FinitePointed.obj.{u} n ⟶ FinitePointed.obj 1)
    (j : Fin n) (hf : ∀ i, f.toFun (some i) =
      if i.down.val = j.val then some ⟨0⟩ else none) : f = ρ _ ⟨j⟩ := by
  apply pointExt
  intro i
  rw [hf, FinitePointed.ρ_toFun]
  simp only [Option.some.injEq, ← ULift.down_inj, Fin.ext_iff]

private theorem omitCoords (f : FinitePointed.obj.{u} 3 ⟶ FinitePointed.obj 2)
    (hf : ∀ i, f.toFun (some i) =
      if i.down.val = 0 then none else if i.down.val = 1 then some ⟨0⟩ else some ⟨1⟩) :
    f = omitSlot := by
  apply pointExt
  rintro ⟨i⟩
  rw [hf]
  fin_cases i <;> rfl

private theorem actCoords (f : FinitePointed.obj.{u} 3 ⟶ FinitePointed.obj 2)
    (hf : ∀ i, f.toFun (some i) = if i.down.val = 0 then some ⟨0⟩ else some ⟨1⟩) :
    f = actSlots := by
  apply pointExt
  rintro ⟨i⟩
  rw [hf]
  fin_cases i <;> rfl

private theorem unitCoords (f : FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj 2)
    (hf : ∀ i, f.toFun (some i) = if i.down.val < 0 then some ⟨0⟩ else some ⟨1⟩) :
    f = moduleSlot := by
  apply pointExt
  intro i
  rw [hf, ite_eq_right (Nat.not_lt_zero _)]
  rfl

private noncomputable def twoSlotIso (D : ULift.{u} (Fin 2) → SSet.{u}) :
    (∏ᶜ D) ≅ D ⟨0⟩ ⊗ D ⟨1⟩ where
  hom := lift (Pi.π D ⟨0⟩) (Pi.π D ⟨1⟩)
  inv := Pi.lift fun i ↦ Fin.cases (motive := fun j ↦ D ⟨0⟩ ⊗ D ⟨1⟩ ⟶ D ⟨j⟩)
    (fst _ _) (fun k ↦ by rw [Fin.eq_zero k]; exact snd _ _) i.down
  hom_inv_id := by
    apply Pi.hom_ext
    rintro ⟨i⟩
    fin_cases i
    · erw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      exact CartesianMonoidalCategory.lift_fst _ _
    · erw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      exact CartesianMonoidalCategory.lift_snd _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp, Pi.lift_comp_π]
      rfl
    · erw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp, Pi.lift_comp_π]
      rfl

private theorem postIso {P D W : SSet.{u}} {φ : P ⟶ D} (h : HasSimplicialHomotopyInverse φ)
    (t : D ≅ W) : HasSimplicialHomotopyInverse (φ ≫ t.hom) := by
  obtain ⟨σ, h₁, h₂⟩ := h
  refine ⟨t.inv ≫ σ, ?_, ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact h₁
  · refine ⟨LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
      (t.inv ▷ Δ[1] ≫ h₂.some.h ≫ t.hom) ?_ ?_⟩
    · rw [← Category.assoc, show ι₀ ≫ t.inv ▷ Δ[1] = t.inv ≫ ι₀ from rfl,
        Category.assoc, SSet.Homotopy.h₀_assoc, Category.assoc σ, Category.assoc t.inv]
    · rw [← Category.assoc, show ι₁ ≫ t.inv ▷ Δ[1] = t.inv ≫ ι₁ from rfl,
        Category.assoc, SSet.Homotopy.h₁_assoc, Category.id_comp, Iso.inv_hom_id]

private theorem pairSegal {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {S T A M : B} {x y a m : C _⦋0⦌}
    {r : T ⟶ A} {s : T ⟶ M} {e : Edge y a} {d : Edge y m} {f : S ⟶ T}
    (h : IsMappingSpaceProduct q (pairArrows r s) f x y (pairSlots a m) (pairProjections e d))
    {g : S ⟶ A} {l : S ⟶ M} (w : f ≫ r = g) (v : f ≫ s = l) :
    ∃ π : (mappingSpaceOver q x y f : SSet.{u}) ⟶
        (mappingSpaceOver q x a g : SSet.{u}) ⊗ (mappingSpaceOver q x m l : SSet.{u}),
      π ≫ fst _ _ ≫ (mappingSpaceOver q x a g).ι =
        (mappingSpaceOver q x y f).ι ≫ rightMappingSpacePostcompose x e ∧
      π ≫ snd _ _ ≫ (mappingSpaceOver q x m l).ι =
        (mappingSpaceOver q x y f).ι ≫ rightMappingSpacePostcompose x d ∧
      HasSimplicialHomotopyInverse π := by
  subst g l
  obtain ⟨φ, hφ, hi⟩ := h
  let D := fun i ↦ (mappingSpaceOver q x (pairSlots a m i) (f ≫ pairArrows r s i) : SSet.{u})
  let t := twoSlotIso D
  refine ⟨φ ≫ t.hom, ?_, ?_, postIso hi t⟩
  · erw [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc]
    exact hφ ⟨0⟩
  · erw [Category.assoc, CartesianMonoidalCategory.lift_snd_assoc]
    exact hφ ⟨1⟩

open HigherToposTheory (rightMappingSpaceHomotopyIso_postcompose rightMappingSpaceHomotopyIso_postcompose_assoc)
local notation "K" => toKanHomotopyCategory

private def OverPre {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    (q : C ⟶ nerve B) {L M N : B} {x y : C _⦋0⦌} (e : Edge x y) (z : C _⦋0⦌)
    {f : M ⟶ N} {g : L ⟶ N}
    (θ : (mappingSpaceOver q y z f : SSet.{u}) ⟶ (mappingSpaceOver q x z g : SSet.{u})) : Prop :=
  (G).map θ ≫ (G).map (mappingSpaceOver q x z g).ι ≫ (rightMappingSpaceHomotopyIso x z).hom =
    (G).map (mappingSpaceOver q y z f).ι ≫ (rightMappingSpaceHomotopyIso y z).hom ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge e) (enrV C z)

/-- Interchange applies even when the composites have already been rewritten
to the chosen ordered action maps. -/
private theorem OverPre.square {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {L M N P : B} {x y z t : C _⦋0⦌} {e : Edge x y}
    {f : M ⟶ N} {g : L ⟶ N} {r : M ⟶ P} {s : L ⟶ P}
    {θ : (mappingSpaceOver q y z f : SSet.{u}) ⟶ (mappingSpaceOver q x z g : SSet.{u})}
    {φ : (mappingSpaceOver q y t r : SSet.{u}) ⟶ (mappingSpaceOver q x t s : SSet.{u})}
    (hθ : OverPre q e z θ) (hφ : OverPre q e t φ) (d : Edge z t)
    {p : (mappingSpaceOver q y z f : SSet.{u}) ⟶ (mappingSpaceOver q y t r : SSet.{u})}
    {p' : (mappingSpaceOver q x z g : SSet.{u}) ⟶ (mappingSpaceOver q x t s : SSet.{u})}
    (hp : p ≫ (mappingSpaceOver q y t r).ι = (mappingSpaceOver q y z f).ι ≫ rightMappingSpacePostcompose y d)
    (hp' : p' ≫ (mappingSpaceOver q x t s).ι = (mappingSpaceOver q x z g).ι ≫ rightMappingSpacePostcompose x d) :
    (K).map θ ≫ (K).map p' = (K).map p ≫ (K).map φ := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x t
  unfold OverPre at hθ hφ
  rw [← Functor.map_comp, ← Functor.map_comp, toKanHomotopyCategory_map_eq_iff_homotopy]
  apply nonempty_homotopy_of_comp_ι
  rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G,
    ← cancel_mono (rightMappingSpaceHomotopyIso x t).hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [hφ, ← (G).map_comp_assoc p, hp, Functor.map_comp, Category.assoc,
    rightMappingSpaceHomotopyIso_postcompose_assoc, ← (G).map_comp_assoc p', hp',
    Functor.map_comp, Category.assoc, rightMappingSpaceHomotopyIso_postcompose, reassoc_of% hθ]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eHom_whisker_exchange _ _ _).symm)

open HigherToposTheory (rightMappingSpacePostcompose_comp_in_homotopyCategory
  rightMappingSpacePostcompose_id_in_homotopyCategory)

/-- A retraction in the total homotopy category induces a retraction on
operation spaces, with the prescribed operation indices at both ends. -/
private theorem OverPre.retract {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {L M N : B} {x y z : C _⦋0⦌} {j : Edge x y} {k : Edge y x}
    {f : L ⟶ N} {g : M ⟶ N}
    {θ : (mappingSpaceOver q x z f : SSet.{u}) ⟶ (mappingSpaceOver q y z g : SSet.{u})}
    {φ : (mappingSpaceOver q y z g : SSet.{u}) ⟶ (mappingSpaceOver q x z f : SSet.{u})}
    (hθ : OverPre q k z θ) (hφ : OverPre q j z φ) (w : homMk j ≫ homMk k = 𝟙 _) :
    (K).map θ ≫ (K).map φ = 𝟙 _ := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have τ := HigherToposTheory.opTriangle
    (nonempty_compStruct_iff.2 (w.trans (homMk_id _).symm)).some
  let a := opObjEquiv.symm z
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a (opObjEquiv.symm x)
  have h := rightMappingSpacePostcompose_comp_in_homotopyCategory a τ
  rw [HigherToposTheory.opEdge_id, rightMappingSpacePostcompose_id_in_homotopyCategory,
    ← CategoryTheory.Functor.map_id, ← Functor.map_comp, toKanHomotopyCategory_map_eq_iff_homotopy] at h
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (opObjEquiv.symm z) (opObjEquiv.symm x)
  have hh := (map_into_kan_eq_iff_homotopy_of_geometric_localization G _ _).2 h
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at hh
  have eq : homotopyHomPrecompose (homotopyEnrichmentEdge k) (enrV C z) ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge j) (enrV C z) = 𝟙 _ := by
    apply (cancel_epi ((reversalIso x z).hom ≫ (rightMappingSpaceHomotopyIso x z).hom)).1
    rw [Category.comp_id, ← Category.assoc, Category.assoc _ (rightMappingSpaceHomotopyIso x z).hom,
      ← reversal_postcompose, Category.assoc, Category.assoc, ← reversal_postcompose,
      ← Category.assoc, hh, Category.id_comp]
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x z
  unfold OverPre at hθ hφ
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_comp, toKanHomotopyCategory_map_eq_iff_homotopy]
  apply nonempty_homotopy_of_comp_ι
  rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G,
    ← cancel_mono (rightMappingSpaceHomotopyIso x z).hom, Category.id_comp,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hφ, reassoc_of% hθ,
    eq, Category.comp_id]

private theorem iso_of_test_retract {D : Type*} [Category* D] {A B X Y : D}
    (f : A ⟶ B) (p : X ⟶ Y) (i : A ⟶ X) (r : X ⟶ A) (s : B ⟶ Y) (t : Y ⟶ B)
    (hi : i ≫ r = 𝟙 _) (hs : s ≫ t = 𝟙 _) (u : f ≫ s = i ≫ p) (v : p ≫ t = r ≫ f)
    [IsIso p] : IsIso f := by
  refine ⟨s ≫ inv p ≫ r, ?_, ?_⟩
  · rw [← Category.assoc, u, Category.assoc, IsIso.hom_inv_id_assoc, hi]
  · rw [Category.assoc, Category.assoc, ← v, IsIso.inv_hom_id_assoc, hs]

private theorem overHomMk {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    EdgeOver (nerveAdjunction.unit.app C) e (homMk e) := by
  rcases e with ⟨e, rfl, rfl⟩
  exact HigherAlgebra.nerveAdjunction_unit_app_edge e

private theorem OverPre.point {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {L M N : B} {x y z : C _⦋0⦌} {e : Edge x y}
    {f : M ⟶ N} {g : L ⟶ N}
    {θ : (mappingSpaceOver q y z f : SSet.{u}) ⟶ (mappingSpaceOver q x z g : SSet.{u})}
    (hθ : OverPre q e z θ)
    (a : (mappingSpaceOver q y z f : SSet.{u}) _⦋0⦌)
    (b : (mappingSpaceOver q x z g : SSet.{u}) _⦋0⦌)
    (w : homMk e ≫ homMk (rightMappingSpaceVertexEquiv _ _ a.1) =
      homMk (rightMappingSpaceVertexEquiv _ _ b.1)) (D : SSet.{u}) [D.KanComplex] :
    (K).map (SSet.const (X := D) a) ≫ (K).map θ = (K).map (SSet.const b) := by
  let p : C ⟶ nerve C.HomotopyCategory := nerveAdjunction.unit.app C
  let r := homMk (rightMappingSpaceVertexEquiv _ _ a.1)
  let a' : (mappingSpaceOver p y z r : SSet.{u}) _⦋0⦌ :=
    ⟨a.1, mem_mappingSpaceOver_zero.2 (overHomMk _)⟩
  obtain ⟨φ, hφ, _⟩ := OppositeMappingSpaceReversal.exists_ordinary_comparison (C := C) (q := p) (overHomMk e) r z
  let c := φ.app (op ⦋0⦌) a'
  have hc := mem_mappingSpaceOver_zero.1 c.2
  have eq : homMk (rightMappingSpaceVertexEquiv _ _ c.1) = homMk (rightMappingSpaceVertexEquiv _ _ b.1) :=
    (mk₁_injective ((overHomMk _).symm.trans hc)).trans w
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x z
  have ec := (HigherToposTheory.piZero_mk_eq_iff_nonempty_edge c.1 b.1).1
    ((sharedRightMappingComponentsEquiv x z).injective
      ((sharedRightMappingComponentsEquiv_mk c.1).trans (eq.trans (sharedRightMappingComponentsEquiv_mk b.1).symm)))
  have he : Nonempty (SSet.Homotopy (SSet.const (X := D) c.1) (SSet.const b.1)) := by
    refine ⟨LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
      (snd _ _ ≫ SSet.yonedaEquiv.symm ec.some.edge) ?_ ?_⟩
    · rw [← Category.assoc, ι₀_snd, SSet.const_comp]
      exact congrArg SSet.const (HigherToposTheory.edgeYoneda_source ec.some)
    · rw [← Category.assoc, ι₁_snd, SSet.const_comp]
      exact congrArg SSet.const (HigherToposTheory.edgeYoneda_target ec.some)
  rw [← Functor.map_comp, toKanHomotopyCategory_map_eq_iff_homotopy]
  apply nonempty_homotopy_of_comp_ι
  unfold OverPre at hθ
  rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G,
    ← cancel_mono (rightMappingSpaceHomotopyIso x z).hom]
  have en := (map_into_kan_eq_iff_homotopy_of_geometric_localization G _ _).2 he
  rw [Category.assoc, SSet.const_comp b, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    hθ, ← (G).map_comp_assoc, SSet.const_comp]
  change _ = (G).map (SSet.const (X := D) b.1) ≫ (rightMappingSpaceHomotopyIso x z).hom
  rw [← en]
  have hc' : SSet.const (X := D) c.1 =
      SSet.const a' ≫ φ ≫ (mappingSpaceOver p x z (homMk e ≫ r)).ι := by
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
    rfl
  rw [hc', Functor.map_comp, Functor.map_comp, Category.assoc ((G).map (SSet.const a')), Category.assoc ((G).map φ), hφ,
    ← (G).map_comp_assoc, SSet.const_comp]
  rfl
attribute [local instance] HigherAlgebra.Operad.SmallOperad.kanComplex_tensor

/-- The two projections detect equality after localization. -/
private theorem segal_ext {D P A B : SSet.{u}} [D.KanComplex] [P.KanComplex]
    [A.KanComplex] [B.KanComplex] (π : P ⟶ A ⊗ B)
    (hπ : HasSimplicialHomotopyInverse π) {f g : D ⟶ P}
    (ha : (K).map f ≫ (K).map (π ≫ fst _ _) = (K).map g ≫ (K).map (π ≫ fst _ _))
    (hb : (K).map f ≫ (K).map (π ≫ snd _ _) = (K).map g ≫ (K).map (π ≫ snd _ _)) :
    (K).map f = (K).map g := by
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hπ
  rw [← cancel_mono ((K).map π), ← Functor.map_comp, ← Functor.map_comp,
    toKanHomotopyCategory_map_eq_iff_homotopy]
  rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, ← Category.assoc g,
    toKanHomotopyCategory_map_eq_iff_homotopy] at ha hb
  refine ⟨LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
    (lift ha.some.h hb.some.h) ?_ ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ha.some.h₀]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hb.some.h₀]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ha.some.h₁]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hb.some.h₁]

/-- Evaluate with the first coordinate fixed. Transport of the fixed vertex
and the three postcomposition squares determine the evaluation square. -/
private theorem fixedEvaluationSquare
    {A B P V A' B' P' V' : SSet.{u}} [A.KanComplex] [B.KanComplex] [P.KanComplex]
    [A'.KanComplex] [B'.KanComplex] [P'.KanComplex] [V.KanComplex] [V'.KanComplex]
    {π : P ⟶ A ⊗ B} {σ : A ⊗ B ⟶ P} {π' : P' ⟶ A' ⊗ B'} {σ' : A' ⊗ B' ⟶ P'}
    {p : P ⟶ V} {p' : P' ⟶ V'} {a : A ⟶ A'} {b : B ⟶ B'} {t : P ⟶ P'} {v : V ⟶ V'}
    {x : A _⦋0⦌} {y : A' _⦋0⦌}
    (hσ : Nonempty (SSet.Homotopy (σ ≫ π) (𝟙 _)))
    (hπ' : HasSimplicialHomotopyInverse π')
    (hσ' : Nonempty (SSet.Homotopy (σ' ≫ π') (𝟙 _)))
    (hx : (K).map (SSet.const (X := B) x) ≫ (K).map a = (K).map (SSet.const y))
    (ha : (K).map t ≫ (K).map (π' ≫ fst _ _) = (K).map (π ≫ fst _ _) ≫ (K).map a)
    (hb : (K).map t ≫ (K).map (π' ≫ snd _ _) = (K).map (π ≫ snd _ _) ≫ (K).map b)
    (hv : (K).map t ≫ (K).map p' = (K).map p ≫ (K).map v) :
    (K).map (lift (SSet.const x) (𝟙 B) ≫ σ ≫ p) ≫ (K).map v =
      (K).map b ≫ (K).map (lift (SSet.const y) (𝟙 B') ≫ σ' ≫ p') := by
  have h₁ := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hσ
  have h₂ := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hσ'
  let i := lift (SSet.const x) (𝟙 B)
  let j := lift (SSet.const y) (𝟙 B')
  have he : (K).map (i ≫ σ ≫ t) = (K).map (b ≫ j ≫ σ') := by
    apply segal_ext π' hπ'
    · rw [(K).map_comp i, (K).map_comp σ, Category.assoc, Category.assoc, ha,
        (K).map_comp b, (K).map_comp j, Category.assoc, Category.assoc,
        (K).map_comp π', ← (K).map_comp_assoc σ', h₂, CategoryTheory.Functor.map_id,
        Category.id_comp, (K).map_comp π, Category.assoc, ← (K).map_comp_assoc σ, h₁,
        CategoryTheory.Functor.map_id, Category.id_comp, ← (K).map_comp_assoc i, ← (K).map_comp j]
      simp only [i, j, CartesianMonoidalCategory.lift_fst]
      rw [hx, ← Functor.map_comp, SSet.comp_const]
    · rw [(K).map_comp i, (K).map_comp σ, Category.assoc, Category.assoc, hb,
        (K).map_comp b, (K).map_comp j, Category.assoc, Category.assoc,
        (K).map_comp π', ← (K).map_comp_assoc σ', h₂, CategoryTheory.Functor.map_id,
        Category.id_comp, (K).map_comp π, Category.assoc, ← (K).map_comp_assoc σ, h₁,
        CategoryTheory.Functor.map_id, Category.id_comp, ← (K).map_comp_assoc i, ← (K).map_comp j]
      simp only [i, j, CartesianMonoidalCategory.lift_snd, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]
  simp only [Functor.map_comp, Category.assoc] at he ⊢
  rw [← hv, ← Category.assoc ((K).map σ), ← Category.assoc, he]
  simp only [Category.assoc, j]
/-- An operation map obtained by filling the first slot with the prescribed
projection and composing with the evaluation edge. -/
private def FixedTest {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    (q : C ⟶ nerve B) {S T A M N : B} {x y a m n : C _⦋0⦌}
    (e : Edge y a) (d : Edge y m) (β : Edge y n) (f : S ⟶ T)
    {g : S ⟶ A} {l : S ⟶ M} {h : S ⟶ N} (v : (mappingSpaceOver q x a g : SSet.{u}) _⦋0⦌)
    (t : (mappingSpaceOver q x m l : SSet.{u}) ⟶ (mappingSpaceOver q x n h : SSet.{u})) : Prop :=
  ∃ (π : (mappingSpaceOver q x y f : SSet.{u}) ⟶
        (mappingSpaceOver q x a g : SSet.{u}) ⊗ (mappingSpaceOver q x m l : SSet.{u}))
    (σ : (mappingSpaceOver q x a g : SSet.{u}) ⊗ (mappingSpaceOver q x m l : SSet.{u}) ⟶
      (mappingSpaceOver q x y f : SSet.{u}))
    (p : (mappingSpaceOver q x y f : SSet.{u}) ⟶ (mappingSpaceOver q x n h : SSet.{u})),
    π ≫ fst _ _ ≫ (mappingSpaceOver q x a g).ι =
      (mappingSpaceOver q x y f).ι ≫ rightMappingSpacePostcompose x e ∧
    π ≫ snd _ _ ≫ (mappingSpaceOver q x m l).ι =
      (mappingSpaceOver q x y f).ι ≫ rightMappingSpacePostcompose x d ∧
    (Nonempty (SSet.Homotopy (π ≫ σ) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (σ ≫ π) (𝟙 _))) ∧
    p ≫ (mappingSpaceOver q x n h).ι =
      (mappingSpaceOver q x y f).ι ≫ rightMappingSpacePostcompose x β ∧
    t = lift (SSet.const v) (𝟙 _) ≫ σ ≫ p

private theorem exists_fixedTest {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {S T A M N : B} {x y a m n : C _⦋0⦌}
    {r : T ⟶ A} {s : T ⟶ M} {act : T ⟶ N} {e : Edge y a} {d : Edge y m} {β : Edge y n} {f : S ⟶ T}
    (h : IsMappingSpaceProduct q (pairArrows r s) f x y (pairSlots a m) (pairProjections e d))
    (hβ : EdgeOver q β act) {g : S ⟶ A} {l : S ⟶ M} {k : S ⟶ N}
    (w : f ≫ r = g) (u : f ≫ s = l) (b : f ≫ act = k)
    (v : (mappingSpaceOver q x a g : SSet.{u}) _⦋0⦌) :
    ∃ t : (mappingSpaceOver q x m l : SSet.{u}) ⟶ (mappingSpaceOver q x n k : SSet.{u}),
      FixedTest q e d β f v t := by
  obtain ⟨π, ha, hm, σ, hσ, hπ⟩ := pairSegal h w u
  exact ⟨_, π, σ, _, ha, hm, ⟨hσ, hπ⟩, mappingSpaceOverPostcompose_ι x β hβ b, rfl⟩

private theorem FixedTest.square {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {S S' T A M N : B} {x x' y a m n : C _⦋0⦌}
    {e : Edge y a} {d : Edge y m} {β : Edge y n} {f : S ⟶ T} {f' : S' ⟶ T}
    {g : S ⟶ A} {l : S ⟶ M} {h : S ⟶ N} {g' : S' ⟶ A} {l' : S' ⟶ M} {h' : S' ⟶ N}
    {v : (mappingSpaceOver q x a g : SSet.{u}) _⦋0⦌}
    {v' : (mappingSpaceOver q x' a g' : SSet.{u}) _⦋0⦌}
    {t : (mappingSpaceOver q x m l : SSet.{u}) ⟶ (mappingSpaceOver q x n h : SSet.{u})}
    {t' : (mappingSpaceOver q x' m l' : SSet.{u}) ⟶ (mappingSpaceOver q x' n h' : SSet.{u})}
    (ht : FixedTest q e d β f v t) (ht' : FixedTest q e d β f' v' t')
    {k : Edge x' x} {r : S' ⟶ S} (hk : EdgeOver q k r)
    (wf : r ≫ f = f') (wg : r ≫ g = g')
    (w : homMk k ≫ homMk (rightMappingSpaceVertexEquiv _ _ v.1) =
      homMk (rightMappingSpaceVertexEquiv _ _ v'.1))
    {b : (mappingSpaceOver q x m l : SSet.{u}) ⟶ (mappingSpaceOver q x' m l' : SSet.{u})}
    {o : (mappingSpaceOver q x n h : SSet.{u}) ⟶ (mappingSpaceOver q x' n h' : SSet.{u})}
    (hb : OverPre q k m b) (ho : OverPre q k n o) :
    (K).map t ≫ (K).map o = (K).map b ≫ (K).map t' := by
  subst f' g'
  obtain ⟨α, hα, _⟩ := exists_ordinary_comparison hk g a
  obtain ⟨θ, hθ, _⟩ := exists_ordinary_comparison hk f y
  obtain ⟨π, σ, p, ha, hm, ⟨_, hs⟩, hp, rfl⟩ := ht
  obtain ⟨π', σ', p', ha', hm', ⟨hi', hs'⟩, hp', rfl⟩ := ht'
  have H : OverPre q k y θ := hθ
  have A' : OverPre q k a α := hα
  refine fixedEvaluationSquare (π := π) (π' := π') (t := θ) (a := α) hs ⟨σ', hi', hs'⟩ hs'
    (A'.point v v' w _) ?_ ?_ (H.square ho β hp hp')
  · exact H.square A' e (by rw [Category.assoc, ha]) (by rw [Category.assoc, ha'])
  · exact H.square hb d (by rw [Category.assoc, hm]) (by rw [Category.assoc, hm'])

private theorem overPre_of_index {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {L M N : B} {x y : C _⦋0⦌} {e : Edge x y} {r : L ⟶ M}
    (he : EdgeOver q e r) (z : C _⦋0⦌) {f : M ⟶ N} {g : L ⟶ N} (w : r ≫ f = g) :
    ∃ θ : (mappingSpaceOver q y z f : SSet.{u}) ⟶ (mappingSpaceOver q x z g : SSet.{u}),
      OverPre q e z θ := by
  subst g
  obtain ⟨θ, h, _⟩ := exists_ordinary_comparison he f z
  exact ⟨θ, h⟩

private theorem FixedTest.retract {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {S S' T A M N : B} {x x' y a m n : C _⦋0⦌}
    {e : Edge y a} {d : Edge y m} {β : Edge y n} {f : S ⟶ T} {f' : S' ⟶ T}
    {g : S ⟶ A} {l : S ⟶ M} {h : S ⟶ N} {g' : S' ⟶ A} {l' : S' ⟶ M} {h' : S' ⟶ N}
    {v : (mappingSpaceOver q x a g : SSet.{u}) _⦋0⦌}
    {v' : (mappingSpaceOver q x' a g' : SSet.{u}) _⦋0⦌}
    {t : (mappingSpaceOver q x m l : SSet.{u}) ⟶ (mappingSpaceOver q x n h : SSet.{u})}
    {t' : (mappingSpaceOver q x' m l' : SSet.{u}) ⟶ (mappingSpaceOver q x' n h' : SSet.{u})}
    (ht : FixedTest q e d β f v t) (ht' : FixedTest q e d β f' v' t')
    {k : Edge x' x} {r : S' ⟶ S} (hk : EdgeOver q k r)
    {j : Edge x x'} {s : S ⟶ S'} (hj : EdgeOver q j s) (ws : s ≫ r = 𝟙 _)
    (jk : homMk j ≫ homMk k = 𝟙 _)
    (wf : r ≫ f = f') (wg : r ≫ g = g') (wl : r ≫ l = l') (wh : r ≫ h = h')
    (w : homMk k ≫ homMk (rightMappingSpaceVertexEquiv _ _ v.1) =
      homMk (rightMappingSpaceVertexEquiv _ _ v'.1))
    (hi : HasSimplicialHomotopyInverse t') : HasSimplicialHomotopyInverse t := by
  have rev {U : B} {b : S ⟶ U} {b' : S' ⟶ U} (eq : r ≫ b = b') : s ≫ b' = b := by
    rw [← eq, ← Category.assoc, ws, Category.id_comp]
  obtain ⟨i, hi₁⟩ := overPre_of_index hk m wl
  obtain ⟨p, hp⟩ := overPre_of_index hj m (rev wl)
  obtain ⟨u, hu⟩ := overPre_of_index hk n wh
  obtain ⟨o, ho⟩ := overPre_of_index hj n (rev wh)
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hi
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (iso_of_test_retract _ _ _ _ _ _ (hi₁.retract hp jk) (hu.retract ho jk)
      (ht.square ht' hk wf wg w hi₁ hu)
      (ht'.square ht hj (rev wf) (rev wg) (by rw [← w, ← Category.assoc, jk, Category.id_comp]) hp ho))
private theorem FixedTest.transport {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {S S' T A M N : B} {x x' y a m n : C _⦋0⦌}
    {e : Edge y a} {d : Edge y m} {β : Edge y n} {f : S ⟶ T} {f' : S' ⟶ T}
    {g : S ⟶ A} {l : S ⟶ M} {h : S ⟶ N} {g' : S' ⟶ A} {l' : S' ⟶ M} {h' : S' ⟶ N}
    {v : (mappingSpaceOver q x a g : SSet.{u}) _⦋0⦌}
    {v' : (mappingSpaceOver q x' a g' : SSet.{u}) _⦋0⦌}
    {t : (mappingSpaceOver q x m l : SSet.{u}) ⟶ (mappingSpaceOver q x n h : SSet.{u})}
    {t' : (mappingSpaceOver q x' m l' : SSet.{u}) ⟶ (mappingSpaceOver q x' n h' : SSet.{u})}
    (ht : FixedTest q e d β f v t) (ht' : FixedTest q e d β f' v' t')
    {k : Edge x' x} {r : S' ⟶ S} (hk : EdgeOver q k r)
    (hc : IsCocartesianEdge q (SSet.yonedaEquiv.symm k.edge))
    (hm : q.app (op ⦋0⦌) m = ComposableArrows.mk₀ M)
    (hn : q.app (op ⦋0⦌) n = ComposableArrows.mk₀ N)
    (wf : r ≫ f = f') (wg : r ≫ g = g') (wl : r ≫ l = l') (wh : r ≫ h = h')
    (w : homMk k ≫ homMk (rightMappingSpaceVertexEquiv _ _ v.1) =
      homMk (rightMappingSpaceVertexEquiv _ _ v'.1))
    (hi : HasSimplicialHomotopyInverse t) : HasSimplicialHomotopyInverse t' := by
  subst l' h'
  obtain ⟨b, hb, ib⟩ := exists_cocartesianPrecomposition hk l hm hc
  obtain ⟨o, ho, io⟩ := exists_cocartesianPrecomposition hk h hn hc
  have eq := ht.square ht' hk wf wg w (b := b) (o := o) hb ho
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hi
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 ib
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 io
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [← isIso_comp_left_iff ((K).map b), ← eq]
  infer_instance
/-- Use the equivalence of fibers to choose the input pair simultaneously
on a diagram. The three endpoint identifications use the specified action. -/
private theorem actionSection {X O D : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {q : X ⟶ O}
    (hr : Operad.IsInfinityOperad r) (hq : IsCocartesianFibration q)
    (hqr : Operad.IsInfinityOperad (q ≫ r)) {S A M : O _⦋0⦌}
    {πA : Edge S A} {πM : Edge S M}
    (hS : Operad.IsDirectSum r (pairSlots A M) S (pairProjections πA πM))
    {T : strictFiber q A ⊗ strictFiber q M ⟶ strictFiber q M}
    {FA : strictFiber q S ⟶ strictFiber q A} {FM L : strictFiber q S ⟶ strictFiber q M}
    (hA : ∃ H, IsEdgeTransport q πA FA H) (hM : ∃ H, IsEdgeTransport q πM FM H)
    (hT : AreHomotopic (lift FA FM ≫ T) L) (a : D ⟶ strictFiber q A) (m : D ⟶ strictFiber q M) :
    ∃ b : D ⟶ strictFiber q S, AreHomotopic (b ≫ FA) a ∧ AreHomotopic (b ≫ FM) m ∧
      AreHomotopic (b ≫ L) (lift a m ≫ T) := by
  have : InnerFibration q := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let F (i : ULift.{u} (Fin 2)) : strictFiber q S ⟶ strictFiber q (pairSlots A M i) :=
    Fin.cases (motive := fun j ↦ strictFiber q S ⟶ strictFiber q (pairSlots A M ⟨j⟩)) FA (fun _ ↦ FM) i.down
  have ht : ∀ i, ∃ H, IsEdgeTransport q (pairProjections πA πM i) (F i) H := by
    rintro ⟨i⟩
    fin_cases i
    · exact hA
    · exact hM
  have eq := hr.categoricalEquivalences_lift hq hqr hS ht
  let e := pairFiberIso q A M
  have he : Pi.lift F ≫ e.hom = lift FA FM := by
    dsimp only [e, pairFiberIso]
    apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
        Pi.lift_comp_π]
      rfl
    · erw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        Pi.lift_comp_π]
      rfl
  have qf := quasicategory_strictFiber (p := q)
  have : (∏ᶜ fun i ↦ strictFiber q (pairSlots A M i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  obtain ⟨E, _, hE⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 eq
  let b := lift a m ≫ e.inv ≫ E
  have hb : AreHomotopic (b ≫ lift FA FM) (lift a m) := by
    have h := (((HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hE).comp_right
      e.hom).comp_left (lift a m ≫ e.inv)
    simpa only [b, ← he, Category.assoc, Category.id_comp, Iso.inv_hom_id, Category.comp_id] using h
  refine ⟨b, ?_, ?_, (hT.symm.comp_left b).trans ?_⟩
  · simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst] using hb.comp_right (fst _ _)
  · simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd] using hb.comp_right (snd _ _)
  · simpa only [Category.assoc] using hb.comp_right T

/-- An equivalence of diagrams in a strict fiber gives a vertical
coCartesian cylinder with the specified endpoints. -/
private theorem verticalCylinder {B : Type u} [SmallCategory B]
    {C D : SSet.{u}} [C.Quasicategory] (q : C ⟶ nerve B) {M : B}
    {F targetFun : D ⟶ nerveFiber q M} (h : AreHomotopic F targetFun) :
    ∃ H : D ⊗ Δ[1] ⟶ C, ι₀ ≫ H = F ≫ nerveFiberι q M ∧ ι₁ ≫ H = targetFun ≫ nerveFiberι q M ∧
      H ≫ q = SSet.const (ComposableArrows.mk₀ M) ∧
      ∀ x : D _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ H) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨P, h₀, h₁⟩ := LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq F targetFun).1 h)
  let j := SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge
  refine ⟨D ◁ j ≫ P ≫ nerveFiberι q M, ?_, ?_, ?_, ?_⟩
  · dsimp only [j]
    rw [← Category.assoc, SSet.ι₀, CartesianMonoidalCategory.lift_whiskerLeft,
      const_zero_comp_edge, ← Category.assoc, h₀]
  · dsimp only [j]
    rw [← Category.assoc, SSet.ι₁, CartesianMonoidalCategory.lift_whiskerLeft,
      const_one_comp_edge, ← Category.assoc, h₁]
  · have hp : nerveFiberι q M ≫ q = SSet.const (ComposableArrows.mk₀ M) :=
      pullback.condition.trans (SSet.comp_const _ _)
    rw [Category.assoc, Category.assoc, hp]
    rw [← Category.assoc]
    exact SSet.comp_const _ _
  · intro x
    let p := lift (SSet.const x) (𝟙 coherentIso.{u}) ≫ P ≫ nerveFiberι q M
    have eq : lift (SSet.const x) (𝟙 Δ[1]) ≫ D ◁ j = j ≫ lift (SSet.const x) (𝟙 _) := by
      rw [CartesianMonoidalCategory.lift_whiskerLeft, CartesianMonoidalCategory.comp_lift,
        SSet.comp_const, Category.id_comp, Category.comp_id]
    rw [← Category.assoc, eq, Category.assoc]
    change IsCocartesianEdge q (j ≫ p)
    have hi := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (coherentIso.hom.map p)).2
      ⟨coherentIso.invStructHom.map p⟩
    have hc := isCocartesianEdge_of_isIso_homMk q (coherentIso.hom.map p)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at hc
    exact hc

/-- Restrict the given transport along a diagram, then replace its endpoint
by a specified equivalent diagram without changing the base operation. -/
private theorem adjustedTransport {B : Type u} [SmallCategory B]
    {C D : SSet.{u}} [C.Quasicategory] {q : C ⟶ nerve B} {S M : B} {f : S ⟶ M}
    (b : D ⟶ nerveFiber q S) {F : nerveFiber q S ⟶ nerveFiber q M}
    {H : nerveFiber q S ⊗ Δ[1] ⟶ C} (hF : IsEdgeTransport q (nerve.edgeMk f) F H)
    {targetFun : D ⟶ nerveFiber q M} (h : AreHomotopic (b ≫ F) targetFun) :
    ∃ L : D ⊗ Δ[1] ⟶ C, ι₀ ≫ L = b ≫ nerveFiberι q S ∧ ι₁ ≫ L = targetFun ≫ nerveFiberι q M ∧
      IsCocartesianFamily q (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)) L := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨P, hp₀, hp₁, hpq, hpc⟩ := verticalCylinder q h
  have hk : IsCocartesianFamily q (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) H :=
    ⟨hF.comp_eq, hF.isCocartesianEdge⟩
  have hk' := hk.whiskerRight_comp b
  let τ := Edge.CompStruct.compId (nerve.edgeMk f)
  have h₀ : ι₀ ≫ b ▷ Δ[1] ≫ H = b ≫ nerveFiberι q S := by
    erw [← Category.assoc, show ι₀ ≫ b ▷ Δ[1] = b ≫ ι₀ from rfl, Category.assoc, hF.ι₀_comp]
    rfl
  have h₁ : ι₁ ≫ b ▷ Δ[1] ≫ H = ι₀ ≫ P := by
    erw [← Category.assoc, show ι₁ ≫ b ▷ Δ[1] = b ≫ ι₁ from rfl, Category.assoc,
      hF.ι₁_comp, hp₀, Category.assoc]
    rfl
  obtain ⟨L, hL, a, d, hc⟩ :=
    HigherToposTheory.IntervalCorrespondence.exists_cocartesianCylinder_comp q
      (SSet.yonedaEquiv.symm τ.simplex) _ _ h₁
      (by rw [hk'.comp_eq, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂])
      (by erw [hpq, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀, Edge.id_edge,
        ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        SSet.comp_const]; rfl)
      hk'.isCocartesianEdge hpc
  exact ⟨L, a.trans h₀, d.trans hp₁, by rw [hL, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁]; rfl, hc⟩

open LeanFormalizations.Quasicategories (rightMappingSpaceMap_homEquiv rightMappingSpaceHomEquiv)
open HigherToposTheory (homotopyHomPostcompose homotopyHomMap)
private theorem cylinderEquation {D C : SSet.{u}} [D.Quasicategory] [C.Quasicategory]
    {b F : D ⟶ C} (H : D ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = b) (h₁ : ι₁ ≫ H = F)
    (x y : D _⦋0⦌) (d : ∀ a, Edge (b.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) a))
    (hd : ∀ a, SSet.yonedaEquiv.symm (d a).edge = lift (SSet.const a) (𝟙 _) ≫ H) :
    (G).map (rightMappingSpaceMap b x y) ≫ (G).map (rightMappingSpacePostcompose _ (d y)) ≫
        (rightMappingSpaceHomotopyIso _ _).hom =
      (G).map (rightMappingSpaceMap F x y) ≫ (rightMappingSpaceHomotopyIso _ _).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (d x)) (enrV C (F.app _ y)) := by
  have h := HigherToposTheory.homotopyEnrichment_cylinder_naturality H b F x y h₀ h₁ (d x) (d y)
    (hd x).symm (hd y).symm
  change homotopyHomMap b (x := x) (y := y) rfl rfl ≫ homotopyHomPostcompose _
      (homotopyEnrichmentEdge (d y)) = homotopyHomMap F (x := x) (y := y) rfl rfl ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge (d x)) _ at h
  rw [HigherToposTheory.rightMappingSpaceHomotopyIso_postcompose,
    HigherToposTheory.rightMappingSpaceHomotopyIso_naturality_assoc,
    HigherToposTheory.rightMappingSpaceHomotopyIso_naturality_assoc, h]

open LeanFormalizations.Quasicategories (rightMappingSpaceMapTo rightMappingSpaceMapTo_homEquiv)

private theorem mapToRefl {D C : SSet.{u}} (b : D ⟶ C) (x y : D _⦋0⦌) :
    rightMappingSpaceMapTo b x y rfl rfl = rightMappingSpaceMap b x y := by
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [← Category.id_comp (rightMappingSpaceMapTo b x y rfl rfl),
    ← Category.id_comp (rightMappingSpaceMap b x y), rightMappingSpaceMap_homEquiv]
  exact rightMappingSpaceMapTo_homEquiv b x y rfl rfl _

private theorem cylinderTo {D C : SSet.{u}} [D.Quasicategory] [C.Quasicategory]
    {b F : D ⟶ C} (H : D ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = b) (h₁ : ι₁ ≫ H = F)
    (x y : D _⦋0⦌) {a a' c c' : C _⦋0⦌}
    (u : b.app (op ⦋0⦌) x = a) (v : b.app (op ⦋0⦌) y = a')
    (u' : F.app (op ⦋0⦌) x = c) (v' : F.app (op ⦋0⦌) y = c')
    (d : Edge a c) (e : Edge a' c')
    (hd : SSet.yonedaEquiv.symm d.edge = lift (SSet.const x) (𝟙 _) ≫ H)
    (he : SSet.yonedaEquiv.symm e.edge = lift (SSet.const y) (𝟙 _) ≫ H) :
    (G).map (rightMappingSpaceMapTo b x y u v) ≫ (G).map (rightMappingSpacePostcompose _ e) ≫
        (rightMappingSpaceHomotopyIso _ _).hom =
      (G).map (rightMappingSpaceMapTo F x y u' v') ≫ (rightMappingSpaceHomotopyIso _ _).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge d) (enrV C c') := by
  subst a a' c c'
  rw [mapToRefl, mapToRefl]
  choose d' hd' using exists_edge_of_cylinder H h₀ h₁
  have ed : d = d' x := Edge.ext (SSet.yonedaEquiv.symm.injective (hd.trans (hd' x).symm))
  have ee : e = d' y := Edge.ext (SSet.yonedaEquiv.symm.injective (he.trans (hd' y).symm))
  rw [ed, ee]
  exact cylinderEquation H h₀ h₁ x y d' hd'

private theorem constApp {D C : SSet.{u}} (a : C _⦋0⦌) (x : D _⦋0⦌) :
    (SSet.const a).app (op ⦋0⦌) x = a := by
  change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
  rw [SimplexCategory.const_eq_id, op_id, C.map_id_apply]

private theorem mappingConstant {D C : SSet.{u}} (x y : D _⦋0⦌) (a : C _⦋0⦌) :
    rightMappingSpaceMapTo (SSet.const a) x y (constApp a x) (constApp a y) =
      SSet.const ((rightMappingSpaceVertexEquiv a a).symm (Edge.id a)) := by
  let v := (rightMappingSpaceVertexEquiv a a).symm (Edge.id a)
  have h : rightMappingSpaceMapTo (SSet.const a) x y (constApp a x) (constApp a y) =
      SSet.const (X := rightMappingSpace x y) v ≫
        rightMappingSpaceMapTo (SSet.const a) a a (constApp a a) (constApp a a) := by
    refine (rightMappingSpaceHomEquiv _ _ _).injective (Subtype.ext ?_)
    rw [← Category.id_comp (rightMappingSpaceMapTo (SSet.const a) x y _ _),
      rightMappingSpaceMapTo_homEquiv, rightMappingSpaceMapTo_homEquiv, SSet.comp_const, SSet.comp_const]
  refine h.trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
  apply (rightMappingSpaceVertexEquiv a a).injective
  rw [Equiv.apply_symm_apply]
  apply Edge.ext
  have key {X Y : SSet.{u}} (p : X ⟶ Y) {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
      (hx : p.app (op ⦋0⦌) x = x') (hy : p.app (op ⦋0⦌) y = y')
      (s : (rightMappingSpace x y) _⦋0⦌) :
      (rightMappingSpaceVertexEquiv _ _ ((rightMappingSpaceMapTo p x y hx hy).app _ s)).edge =
        p.app _ (rightMappingSpaceVertexEquiv x y s).edge := by
    subst x' y'
    rw [mapToRefl]
    exact congrArg Edge.edge (HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map p x y s)
  rw [key]
  change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a = _
  have eq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := Subsingleton.elim _ _
  rw [eq]; rfl

private theorem constantLeg {D C : SSet.{u}} [D.Quasicategory] [C.Quasicategory]
    {b : D ⟶ C} {a : C _⦋0⦌} (H : D ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = b) (h₁ : ι₁ ≫ H = SSet.const a)
    (x y : D _⦋0⦌) (d : ∀ t, Edge (b.app (op ⦋0⦌) t) a)
    (hd : ∀ t, SSet.yonedaEquiv.symm (d t).edge = lift (SSet.const t) (𝟙 _) ≫ H) :
    (G).map (rightMappingSpaceMap b x y) ≫ (G).map (rightMappingSpacePostcompose _ (d y)) =
      (G).map (SSet.const ((rightMappingSpaceVertexEquiv _ _).symm (d x))) := by
  let e := d x
  let p := b.app (op ⦋0⦌) x
  let L := snd D Δ[1] ≫ SSet.yonedaEquiv.symm e.edge
  have l₀ : ι₀ ≫ L = SSet.const p := by
    dsimp only [L]; rw [← Category.assoc, ι₀_snd, const_zero_comp_edge]
  have l₁ : ι₁ ≫ L = SSet.const a := by
    dsimp only [L]; rw [← Category.assoc, ι₁_snd, const_one_comp_edge]
  have h := cylinderTo H h₀ h₁ x y rfl rfl (constApp a x) (constApp a y) (d x) (d y) (hd x) (hd y)
  rw [mapToRefl] at h
  have h' := cylinderTo L l₀ l₁ x y (constApp p x) (constApp p y) (constApp a x) (constApp a y) e e
    (by dsimp only [L]; rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp])
    (by dsimp only [L]; rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp])
  have hh := h.trans h'.symm
  rw [← Category.assoc, ← Category.assoc ((G).map (rightMappingSpaceMapTo _ _ _ _ _))] at hh
  have t := (cancel_mono (rightMappingSpaceHomotopyIso p a).hom).1 hh
  refine t.trans ?_
  rw [mappingConstant, ← Functor.map_comp, SSet.const_comp]
  let v := (rightMappingSpaceVertexEquiv p p).symm (Edge.id p)
  let w := (rightMappingSpacePostcompose p e).app (op ⦋0⦌) v
  let u := (rightMappingSpaceVertexEquiv p a).symm e
  have h₁ : π₀.mk w = π₀.mk u := by
    apply (sharedRightMappingComponentsEquiv p a).injective
    rw [sharedRightMappingComponentsEquiv_mk, sharedRightMappingComponentsEquiv_mk,
      ← homMk_comp_homMk (rightMappingSpacePostcompose_triangle p e v)]
    simp only [u, v, p, Equiv.apply_symm_apply, homMk_id, Category.id_comp]
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex p a
  obtain ⟨r⟩ := (HigherToposTheory.piZero_mk_eq_iff_nonempty_edge w u).1 h₁
  change (G).map (SSet.const (X := rightMappingSpace x y) w) = (G).map (SSet.const u)
  rw [map_into_kan_eq_iff_homotopy_of_geometric_localization G]
  refine ⟨LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
    (snd _ _ ≫ SSet.yonedaEquiv.symm r.edge) ?_ ?_⟩
  · rw [← Category.assoc, ι₀_snd, const_zero_comp_edge]
  · rw [← Category.assoc, ι₁_snd, const_one_comp_edge]

end HABook

namespace HABook
open HigherAlgebra
open LeanFormalizations.Quasicategories (rightMappingSpace rightMappingSpaceMap rightMappingSpacePostcompose
  rightMappingSpaceVertexEquiv rightMappingSpaceMap_comp toKanHomotopyCategory HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan)
open HigherToposTheory (rightMappingSpaceHomotopyIso homotopyHomPrecompose homotopyHomPostcompose
  homotopyEnrichmentEdge homotopyHomMap map_into_kan_eq_iff_homotopy_of_geometric_localization
  toKanHomotopyCategory_map_eq_iff_homotopy IsUniversalArrowTo universalArrowComparison
  rightMappingSpaceHomotopyIso_postcompose rightMappingSpaceHomotopyIso_postcompose_assoc)
local notation "G" => HigherToposTheory.toSimplicialGeometricHomotopyCategory
local notation "enrV" => HigherToposTheory.SimplicialMap.homotopyEnrichmentVertex
local notation "K" => toKanHomotopyCategory
attribute [local instance] HigherAlgebra.Operad.SmallOperad.kanComplex_tensor

private theorem detectOver {B : Type u} [SmallCategory B] {C X : SSet.{u}} [C.Quasicategory]
    [X.KanComplex] {q : C ⟶ nerve B} {S A : B} {x y : C _⦋0⦌} {r : S ⟶ A}
    {f g : X ⟶ (mappingSpaceOver q x y r : SSet.{u})}
    (h : (G).map f ≫ (G).map (mappingSpaceOver q x y r).ι =
      (G).map g ≫ (G).map (mappingSpaceOver q x y r).ι) : (K).map f = (K).map g := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  rw [toKanHomotopyCategory_map_eq_iff_homotopy]
  apply HigherAlgebra.SimplicialSet.nonempty_homotopy_of_comp_ι
  rw [← map_into_kan_eq_iff_homotopy_of_geometric_localization G,
    Functor.map_comp, Functor.map_comp, h]

private theorem liftFixed {X P A D : SSet.{u}} [X.KanComplex] [P.KanComplex] [A.KanComplex]
    [D.KanComplex] {π : P ⟶ A ⊗ D} {σ : A ⊗ D ⟶ P} (hπ : HasSimplicialHomotopyInverse π)
    (hs : Nonempty (SSet.Homotopy (σ ≫ π) (𝟙 _))) (i : X ⟶ D) (v : A _⦋0⦌) (j : X ⟶ P)
    (ha : (K).map (j ≫ π ≫ fst _ _) = (K).map (SSet.const v))
    (hd : (K).map (j ≫ π ≫ snd _ _) = (K).map i) :
    (K).map (i ≫ lift (SSet.const v) (𝟙 _) ≫ σ) = (K).map j := by
  have h := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hs
  apply segal_ext π hπ
  · rw [← Functor.map_comp, ← Functor.map_comp, ha]
    simp only [Category.assoc, Functor.map_comp]
    rw [← (K).map_comp_assoc σ, h, CategoryTheory.Functor.map_id, Category.id_comp,
      ← (K).map_comp (lift _ _), CartesianMonoidalCategory.lift_fst,
      ← Functor.map_comp, SSet.comp_const]
  · rw [← Functor.map_comp, ← Functor.map_comp, hd]
    simp only [Category.assoc, Functor.map_comp]
    rw [← (K).map_comp_assoc σ, h, CategoryTheory.Functor.map_id, Category.id_comp,
      ← (K).map_comp (lift _ _), CartesianMonoidalCategory.lift_snd,
      CategoryTheory.Functor.map_id, Category.comp_id]

private theorem geomPostComp {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌)
    {a b c : C _⦋0⦌} {e : Edge a b} {d : Edge b c} {t : Edge a c}
    (h : homMk e ≫ homMk d = homMk t) :
    (G).map (rightMappingSpacePostcompose x e) ≫ (G).map (rightMappingSpacePostcompose x d) =
      (G).map (rightMappingSpacePostcompose x t) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x c
  rw [← Functor.map_comp, map_into_kan_eq_iff_homotopy_of_geometric_localization G]
  exact nonempty_homotopy_postcompose_comp x (nonempty_compStruct_iff.2 h).some

private theorem geomPostNat {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (F : D ⟶ C)
    (x : D _⦋0⦌) {a b : D _⦋0⦌} (s : Edge a b) :
    (G).map (rightMappingSpaceMap F x a) ≫
        (G).map (rightMappingSpacePostcompose (F.app _ x) (s.map F)) =
      (G).map (rightMappingSpacePostcompose x s) ≫ (G).map (rightMappingSpaceMap F x b) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (F.app _ x) (F.app _ b)
  have h := HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory F x s
  rw [← Functor.map_comp, ← Functor.map_comp, toKanHomotopyCategory_map_eq_iff_homotopy] at h
  rw [← Functor.map_comp, ← Functor.map_comp, map_into_kan_eq_iff_homotopy_of_geometric_localization G]
  exact h

private theorem outputEquation {D C E : SSet.{u}} [D.Quasicategory] [C.Quasicategory]
    [E.Quasicategory] {b : D ⟶ C} {F : D ⟶ E} {l : E ⟶ C}
    (H : D ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = b) (h₁ : ι₁ ≫ H = F ≫ l)
    (x y : D _⦋0⦌) (d : ∀ a, Edge (b.app (op ⦋0⦌) a) (l.app (op ⦋0⦌) (F.app (op ⦋0⦌) a)))
    (hd : ∀ a, SSet.yonedaEquiv.symm (d a).edge = lift (SSet.const a) (𝟙 _) ≫ H)
    {n : E _⦋0⦌} (s : Edge (F.app (op ⦋0⦌) y) n) :
    (G).map (rightMappingSpaceMap b x y) ≫ (G).map (rightMappingSpacePostcompose _ (d y)) ≫
      (G).map (rightMappingSpacePostcompose _ (s.map l)) ≫ (rightMappingSpaceHomotopyIso _ _).hom =
    (G).map (universalArrowComparison F s x) ≫
        (G).map (rightMappingSpaceMap l (F.app (op ⦋0⦌) x) n) ≫
        (rightMappingSpaceHomotopyIso _ _).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (d x)) (enrV C (l.app _ n)) := by
  have h := cylinderEquation H h₀ h₁ x y d hd
  rw [rightMappingSpaceMap_comp, Functor.map_comp, Category.assoc] at h
  have hs : universalArrowComparison F s x = rightMappingSpaceMap F x y ≫
      rightMappingSpacePostcompose _ s := rfl
  have h' : (G).map (rightMappingSpaceMap b x y) ≫ (G).map (rightMappingSpacePostcompose (b.app _ x) (d y)) ≫
      (rightMappingSpaceHomotopyIso (b.app _ x) (l.app _ (F.app _ y))).hom =
      (G).map (rightMappingSpaceMap F x y) ≫ (G).map (rightMappingSpaceMap l (F.app _ x) (F.app _ y)) ≫
      (rightMappingSpaceHomotopyIso (l.app _ (F.app _ x)) (l.app _ (F.app _ y))).hom ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge (d x)) (enrV C (l.app _ (F.app _ y))) := h
  rw [rightMappingSpaceHomotopyIso_postcompose, reassoc_of% h', hs, Functor.map_comp,
    Category.assoc, ← reassoc_of% (geomPostNat l (F.app _ x) s), rightMappingSpaceHomotopyIso_postcompose_assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eHom_whisker_exchange _ _ _).symm))

private theorem comparisonInput {B : Type u} [SmallCategory B] {C D : SSet.{u}}
    [C.Quasicategory] {q : C ⟶ nerve B} {S : B}
    (b : D ⟶ nerveFiber q S) (x y : D _⦋0⦌) {z : C _⦋0⦌}
    {k : Edge ((b ≫ nerveFiberι q S).app (op ⦋0⦌) y) z} (hk : EdgeOver q k (𝟙 S)) :
    ∃ j : rightMappingSpace x y ⟶
        (mappingSpaceOver q ((b ≫ nerveFiberι q S).app (op ⦋0⦌) x) z (𝟙 S) : SSet.{u}),
      j ≫ (mappingSpaceOver q _ z (𝟙 S)).ι =
        rightMappingSpaceMap (b ≫ nerveFiberι q S) x y ≫ rightMappingSpacePostcompose _ k := by
  obtain ⟨l, hl, _⟩ := exists_isIso_mappingSpaceOver_nerveFiber (b.app _ x) (b.app _ y)
  refine ⟨rightMappingSpaceMap b x y ≫ l ≫ mappingSpaceOverPostcompose _ k hk (Category.id_comp _), ?_⟩
  rw [rightMappingSpaceMap_comp]
  change (rightMappingSpaceMap b x y ≫ l ≫ mappingSpaceOverPostcompose _ k hk (Category.id_comp _)) ≫
    (mappingSpaceOver q ((nerveFiberι q S).app _ (b.app _ x)) z (𝟙 S)).ι =
    (rightMappingSpaceMap b x y ≫ rightMappingSpaceMap (nerveFiberι q S) (b.app _ x) (b.app _ y)) ≫
      rightMappingSpacePostcompose ((nerveFiberι q S).app _ (b.app _ x)) k
  rw [Category.assoc, Category.assoc, mappingSpaceOverPostcompose_ι,
    ← Category.assoc l, hl, Category.assoc]

private theorem FixedTest.compute {B : Type u} [SmallCategory B] {C X : SSet.{u}}
    [C.Quasicategory] [X.KanComplex] {q : C ⟶ nerve B} {S T A M N : B}
    {x y a m n : C _⦋0⦌} {e : Edge y a} {d : Edge y m} {β : Edge y n} {f : S ⟶ T}
    {g : S ⟶ A} {l : S ⟶ M} {h : S ⟶ N} {v : (mappingSpaceOver q x a g : SSet.{u}) _⦋0⦌}
    {test : (mappingSpaceOver q x m l : SSet.{u}) ⟶ (mappingSpaceOver q x n h : SSet.{u})}
    (ht : FixedTest q e d β f v test)
    (i : X ⟶ (mappingSpaceOver q x m l : SSet.{u})) (j : X ⟶ (mappingSpaceOver q x y f : SSet.{u}))
    (ha : (G).map j ≫ (G).map (mappingSpaceOver q x y f).ι ≫ (G).map (rightMappingSpacePostcompose x e) =
      (G).map (SSet.const (X := X) v.1))
    (hd : (G).map j ≫ (G).map (mappingSpaceOver q x y f).ι ≫ (G).map (rightMappingSpacePostcompose x d) =
      (G).map i ≫ (G).map (mappingSpaceOver q x m l).ι) :
    (G).map i ≫ (G).map test ≫ (G).map (mappingSpaceOver q x n h).ι =
      (G).map j ≫ (G).map (mappingSpaceOver q x y f).ι ≫ (G).map (rightMappingSpacePostcompose x β) := by
  obtain ⟨π, σ, p, h₁, h₂, ⟨hi, hs⟩, hp, rfl⟩ := ht
  have H := liftFixed (π := π) ⟨σ, hi, hs⟩ hs i v j (by
    apply detectOver
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      ← (G).map_comp_assoc π, ← (G).map_comp, Category.assoc, h₁, Functor.map_comp, ha,
      ← (G).map_comp, SSet.const_comp]
    rfl) (by
    apply detectOver
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      ← (G).map_comp_assoc π, ← (G).map_comp, Category.assoc, h₂, Functor.map_comp, hd])
  have H' := (map_into_kan_eq_iff_homotopy_of_geometric_localization G _ _).2
    ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 H)
  rw [Functor.map_comp, Functor.map_comp] at H'
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% H',
    ← (G).map_comp p, hp, Functor.map_comp]

/-- A parameterized action with the chosen input, fixed leg, and output. -/
private structure SliceData {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    (q : C ⟶ nerve B) {S A D M : B} (r : S ⟶ A) (l : S ⟶ D) (act : S ⟶ M)
    (a : C _⦋0⦌) (F : nerveFiber q D ⟶ nerveFiber q M) where
  b : nerveFiber q D ⟶ nerveFiber q S
  e : ∀ x, Edge ((b ≫ nerveFiberι q S).app (op ⦋0⦌) x) a
  d : ∀ x, Edge ((b ≫ nerveFiberι q S).app (op ⦋0⦌) x) ((nerveFiberι q D).app (op ⦋0⦌) x)
  t : ∀ x, Edge ((b ≫ nerveFiberι q S).app (op ⦋0⦌) x) ((F ≫ nerveFiberι q M).app (op ⦋0⦌) x)
  he : ∀ x, IsCocartesianLift q (e x) r
  hd : ∀ x, IsCocartesianLift q (d x) l
  ht : ∀ x, IsCocartesianLift q (t x) act
  fixed : ∃ H : nerveFiber q D ⊗ Δ[1] ⟶ C,
    ι₀ ≫ H = b ≫ nerveFiberι q S ∧ ι₁ ≫ H = SSet.const a ∧
    ∀ x, SSet.yonedaEquiv.symm (e x).edge = lift (SSet.const x) (𝟙 _) ≫ H
  moving : ∃ H : nerveFiber q D ⊗ Δ[1] ⟶ C,
    ι₀ ≫ H = b ≫ nerveFiberι q S ∧ ι₁ ≫ H = nerveFiberι q D ∧
    ∀ x, SSet.yonedaEquiv.symm (d x).edge = lift (SSet.const x) (𝟙 _) ≫ H
  output : ∃ H : nerveFiber q D ⊗ Δ[1] ⟶ C,
    ι₀ ≫ H = b ≫ nerveFiberι q S ∧ ι₁ ≫ H = F ≫ nerveFiberι q M ∧
    ∀ x, SSet.yonedaEquiv.symm (t x).edge = lift (SSet.const x) (𝟙 _) ≫ H

private noncomputable def opPoint {B : Type u} [SmallCategory B] {C : SSet.{u}} {q : C ⟶ nerve B}
    {S T : B} {x y : C _⦋0⦌} {f : S ⟶ T} (e : Edge x y) (h : EdgeOver q e f) :
    (mappingSpaceOver q x y f : SSet.{u}) _⦋0⦌ :=
  ⟨(rightMappingSpaceVertexEquiv x y).symm e, mem_mappingSpaceOver_zero.2 (by simpa using h)⟩

private theorem familyEdges {B : Type u} [SmallCategory B] {C X : SSet.{u}}
    {q : C ⟶ nerve B} {S M : B} {f : S ⟶ M}
    {b P : X ⟶ C} {H : X ⊗ Δ[1] ⟶ C}
    (h₀ : ι₀ ≫ H = b) (h₁ : ι₁ ≫ H = P)
    (hc : IsCocartesianFamily q (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)) H)
    (x : X _⦋0⦌) {a : C _⦋0⦌} (h : P.app (op ⦋0⦌) x = a) :
    ∃ e : Edge (b.app (op ⦋0⦌) x) a, IsCocartesianLift q e f ∧
      SSet.yonedaEquiv.symm e.edge = lift (SSet.const x) (𝟙 _) ≫ H := by
  subst a
  obtain ⟨e, he⟩ := exists_edge_of_cylinder H h₀ h₁ x
  exact ⟨e, ⟨edgeOver_of_cylinder hc.comp_eq he, by rw [he]; exact hc.isCocartesianEdge x⟩, he⟩

private theorem makeSlice {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {S A D M : B} {r : S ⟶ A} {l : S ⟶ D} {act : S ⟶ M}
    {a : (nerveFiber q A) _⦋0⦌} {F : nerveFiber q D ⟶ nerveFiber q M}
    {P : nerveFiber q S ⟶ nerveFiber q A} {Q : nerveFiber q S ⟶ nerveFiber q D}
    {U : nerveFiber q S ⟶ nerveFiber q M}
    (b : nerveFiber q D ⟶ nerveFiber q S)
    (hP : ∃ H, IsEdgeTransport q (nerve.edgeMk r) P H)
    (hQ : ∃ H, IsEdgeTransport q (nerve.edgeMk l) Q H)
    (hU : ∃ H, IsEdgeTransport q (nerve.edgeMk act) U H)
    (ha : AreHomotopic (b ≫ P) (SSet.const a))
    (hi : AreHomotopic (b ≫ Q) (𝟙 _)) (hf : AreHomotopic (b ≫ U) F) :
    Nonempty (SliceData q r l act ((nerveFiberι q A).app (op ⦋0⦌) a) F) := by
  obtain ⟨E, e₀, e₁, hE⟩ := adjustedTransport b hP.choose_spec ha
  obtain ⟨L, l₀, l₁, hL⟩ := adjustedTransport b hQ.choose_spec hi
  obtain ⟨H, t₀, t₁, hH⟩ := adjustedTransport b hU.choose_spec hf
  rw [SSet.const_comp] at e₁
  rw [Category.id_comp] at l₁
  choose e he ke using fun x ↦ familyEdges e₀ e₁ hE x (constApp _ x)
  choose d hd kd using fun x ↦ familyEdges l₀ l₁ hL x rfl
  choose t ht kt using fun x ↦ familyEdges t₀ t₁ hH x rfl
  exact ⟨⟨b, e, d, t, he, hd, ht, ⟨E, e₀, e₁, ke⟩, ⟨L, l₀, l₁, kd⟩, ⟨H, t₀, t₁, kt⟩⟩⟩

/-- The comparison of a counit with evaluation uses all three transport cylinders.
The fixed input gives a constant map, and the other two give the vertical comparisons. -/
private theorem SliceData.universal {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {S A D M : B} {r : S ⟶ A} {l : S ⟶ D} {act : S ⟶ M}
    {a : C _⦋0⦌} {F : nerveFiber q D ⟶ nerveFiber q M}
    (c : SliceData q r l act a F)
    {R : (nerveFiber q D) _⦋0⦌} {N : (nerveFiber q M) _⦋0⦌}
    {Y : C _⦋0⦌} {e : Edge Y a} {d : Edge Y ((nerveFiberι q D).app (op ⦋0⦌) R)}
    {β : Edge Y ((nerveFiberι q M).app (op ⦋0⦌) N)}
    {k : Edge ((c.b ≫ nerveFiberι q S).app (op ⦋0⦌) R) Y}
    (hk : EdgeOver q k (𝟙 S)) (ke : homMk k ≫ homMk e = homMk (c.e R))
    (kd : homMk k ≫ homMk d = homMk (c.d R))
    {s : Edge (F.app (op ⦋0⦌) R) N}
    (ks : homMk k ≫ homMk β = homMk (c.t R) ≫ homMk (s.map (nerveFiberι q M)))
    {test : ∀ x, (mappingSpaceOver q ((c.b ≫ nerveFiberι q S).app (op ⦋0⦌) x)
        ((nerveFiberι q D).app (op ⦋0⦌) R) l : SSet.{u}) ⟶
      (mappingSpaceOver q ((c.b ≫ nerveFiberι q S).app (op ⦋0⦌) x)
        ((nerveFiberι q M).app (op ⦋0⦌) N) act : SSet.{u})}
    (ht : ∀ x, FixedTest q e d β (𝟙 S) (opPoint (c.e x) (c.he x).1) (test x)) :
    IsUniversalArrowTo F s ↔ ∀ x, HasSimplicialHomotopyInverse (test x) := by
  refine strictEvaluation q F l act R N s (fun x ↦ (c.b ≫ nerveFiberι q S).app _ x)
    test c.d c.t c.hd c.ht ?_
  intro x i hi
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x R
  obtain ⟨j, hj⟩ := comparisonInput c.b x R hk
  obtain ⟨H, h₀, h₁, he⟩ := c.fixed
  obtain ⟨L, l₀, l₁, hd⟩ := c.moving
  obtain ⟨P, p₀, p₁, hp⟩ := c.output
  have eq := (ht x).compute i j (by
    rw [← (G).map_comp_assoc j, hj, Functor.map_comp, Category.assoc, geomPostComp _ ke]
    exact constantLeg H h₀ h₁ x R c.e he) (by
    rw [← (G).map_comp_assoc j, hj, Functor.map_comp, Category.assoc, geomPostComp _ kd,
      ← cancel_mono (rightMappingSpaceHomotopyIso _ _).hom, Category.assoc, Category.assoc, hi]
    exact cylinderEquation L l₀ l₁ x R c.d hd)
  obtain ⟨u, ⟨τ⟩⟩ := exists_compStruct (c.t R) (s.map (nerveFiberι q M))
  rw [← (G).map_comp_assoc j, hj, Functor.map_comp, Category.assoc,
    geomPostComp _ (ks.trans (homMk_comp_homMk τ)), ← geomPostComp _ (homMk_comp_homMk τ)] at eq
  rw [reassoc_of% eq]
  exact outputEquation P p₀ p₁ x R c.t hp s

section SliceCriterion
variable {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {S A D M : B} {r : S ⟶ A} {l : S ⟶ D} {act : S ⟶ M}

private def PairTheory (q : C ⟶ nerve B) (r : S ⟶ A) (l : S ⟶ D) : Prop :=
  ∀ {x y a m : C _⦋0⦌} {e : Edge y a} {d : Edge y m},
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ S →
    IsCocartesianLift q e r → IsCocartesianLift q d l →
    IsMappingSpaceProduct q (pairArrows r l) (𝟙 S) x y (pairSlots a m) (pairProjections e d)

private theorem PairTheory.reverse (h : PairTheory q r l) : PairTheory q l r := by
  intro x y a m e d hx he hd
  let ε : ULift.{u} (Fin 2) ≃ ULift.{u} (Fin 2) := Equiv.swap ⟨0⟩ ⟨1⟩
  apply IsMappingSpaceProduct.of_equiv ε
  have ext {P Q : ULift.{u} (Fin 2) → Type u} {f : ∀ i, P i} {g : ∀ i, Q i}
      (w : ∀ i, P i = Q i) (z : ∀ i, HEq (f i) (g i)) : HEq f g := by
    cases funext w
    exact heq_of_eq (funext fun i ↦ eq_of_heq (z i))
  convert h hx hd he using 1
  all_goals try (funext i; rcases i with ⟨i⟩; fin_cases i <;> rfl)
  all_goals apply ext <;> rintro ⟨i⟩ <;> fin_cases i <;> rfl

private def RepresentsSlice (q : C ⟶ nerve B) (r : S ⟶ A) (l : S ⟶ D) (act : S ⟶ M)
    (a : C _⦋0⦌) (N : (nerveFiber q M) _⦋0⦌) : Prop :=
  ∃ (R : (nerveFiber q D) _⦋0⦌) (Y : C _⦋0⦌) (e : Edge Y a)
      (d : Edge Y ((nerveFiberι q D).app (op ⦋0⦌) R))
      (β : Edge Y ((nerveFiberι q M).app (op ⦋0⦌) N)),
    IsCocartesianLift q e r ∧ IsCocartesianLift q d l ∧ EdgeOver q β act ∧
      ∀ (x : (nerveFiber q D) _⦋0⦌) (X : C _⦋0⦌) (p : Edge X a)
        (u : Edge X ((nerveFiberι q D).app (op ⦋0⦌) x)) (hp : IsCocartesianLift q p r),
        IsCocartesianLift q u l → ∃ test, FixedTest (l := l) (h := act) q e d β (𝟙 S) (opPoint p hp.1) test ∧
          HasSimplicialHomotopyInverse test

/-- Factor the representing operation through the action lift to get the counit.
Conversely, compare any pair of projections with the chosen slice by the Segal product. -/
private theorem SliceData.criterion {a : C _⦋0⦌} {F : nerveFiber q D ⟶ nerveFiber q M}
    (c : SliceData q r l act a F) (prod : PairTheory q r l) :
    (∀ N, RepresentsSlice q r l act a N) ↔
      ∃ V, HigherToposTheory.IsQuasicategoryLeftAdjoint F V := by
  rw [exists_rightAdjoint_iff_universal_evaluations]
  constructor
  · intro h N
    obtain ⟨R, Y, e, d, β, he, hd, hb, H⟩ := h N
    obtain ⟨k, hk, ke, kd⟩ := pairOperation (prod (c.he R).1.source he hd)
      (by rw [Category.id_comp]; exact (c.he R).1) (by rw [Category.id_comp]; exact (c.hd R).1)
    obtain ⟨t, ⟨τ⟩⟩ := exists_compStruct k β
    have ht := hk.comp τ hb
    rw [Category.id_comp] at ht
    obtain ⟨w, hw, ⟨κ⟩⟩ := exists_edge_of_compStruct (c.ht R).2 t
      (Edge.CompStruct.compId (nerve.edgeMk act)) (c.ht R).1 ht
    have hw' : EdgeOver q w (𝟙 M) := hw.trans (congrArg Edge.edge (nerve.edgeMk_id M)).symm
    obtain ⟨s, hs⟩ := exists_nerveFiber_edge (a := F.app (op ⦋0⦌) R) (b := N) w hw'
    have eq : s.map (nerveFiberι q M) = w := Edge.ext hs
    choose test ht hi using fun x ↦ H x _ (c.e x) (c.d x) (c.he x) (c.hd x)
    exact ⟨R, s, (c.universal hk ke kd (s := s)
      (by rw [eq, homMk_comp_homMk τ, homMk_comp_homMk κ]) ht).2 hi⟩
  · intro h N
    obtain ⟨R, s, hs⟩ := h N
    obtain ⟨β, ⟨τ⟩⟩ := exists_compStruct (c.t R) (s.map (nerveFiberι q M))
    have hb := (c.ht R).1.comp τ (edgeOver_map_nerveFiberι s)
    rw [Category.comp_id] at hb
    choose test ht using fun x ↦ exists_fixedTest (prod (c.he x).1.source (c.he R) (c.hd R))
      hb (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (opPoint (c.e x) (c.he x).1)
    have hi := (c.universal (EdgeOver.id (c.he R).1.source)
      (by rw [homMk_id, Category.id_comp]) (by rw [homMk_id, Category.id_comp])
      (s := s) (by rw [homMk_id, Category.id_comp, homMk_comp_homMk τ]) ht).1 hs
    refine ⟨R, _, c.e R, c.d R, β, c.he R, c.hd R, hb, ?_⟩
    intro x X p u hp hu
    obtain ⟨v, hv⟩ := exists_fixedTest (prod hp.1.source (c.he R) (c.hd R))
      hb (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (opPoint p hp.1)
    obtain ⟨k, hk, ke, kd⟩ := pairOperation (prod (c.he x).1.source hp hu)
      (by rw [Category.id_comp]; exact (c.he x).1) (by rw [Category.id_comp]; exact (c.hd x).1)
    obtain ⟨j, hj, je, jd⟩ := pairOperation (prod hp.1.source (c.he x) (c.hd x))
      (by rw [Category.id_comp]; exact hp.1) (by rw [Category.id_comp]; exact hu.1)
    refine ⟨v, hv, hv.retract (ht x) hk hj (Category.id_comp _) ?_ (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) ?_ (hi x)⟩
    · obtain ⟨g, ⟨σ⟩⟩ := exists_compStruct j k
      have hg := hj.comp σ hk
      rw [Category.id_comp] at hg
      rw [homMk_comp_homMk σ, ← homMk_id]
      refine (prod hp.1.source hp hu).homMk_eq hg (EdgeOver.id hp.1.source) ?_
      rintro ⟨i⟩
      fin_cases i
      · change homMk g ≫ homMk p = homMk (Edge.id _) ≫ homMk p
        rw [← homMk_comp_homMk σ, Category.assoc, ke, je, homMk_id, Category.id_comp]
      · change homMk g ≫ homMk u = homMk (Edge.id _) ≫ homMk u
        rw [← homMk_comp_homMk σ, Category.assoc, kd, jd, homMk_id, Category.id_comp]
    · simpa [opPoint] using ke
end SliceCriterion

end HABook

namespace HABook
open HigherToposTheory (IsQuasicategoryLeftAdjoint nerveEdge opEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (quasicategory_op)
open HigherAlgebra

private theorem exchangeInputs {A B P U W V : SSet.{u}} (π : P ⟶ A ⊗ B) (σ : A ⊗ B ⟶ P)
    (p : P ⟶ V) (v : B _⦋0⦌) {i : A ⟶ U} {j : B ⟶ W} {d : P ⟶ U} {e : P ⟶ W}
    (hi : π ≫ fst _ _ ≫ i = d) (hj : π ≫ snd _ _ ≫ j = e)
    (hs : Nonempty (SSet.Homotopy (π ≫ σ) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (σ ≫ π) (𝟙 _)))
    (ht : HasSimplicialHomotopyInverse (lift (𝟙 A) (SSet.const v) ≫ σ ≫ p)) :
    ∃ (π' : P ⟶ B ⊗ A) (σ' : B ⊗ A ⟶ P), π' ≫ fst _ _ ≫ j = e ∧ π' ≫ snd _ _ ≫ i = d ∧
      (Nonempty (SSet.Homotopy (π' ≫ σ') (𝟙 _)) ∧ Nonempty (SSet.Homotopy (σ' ≫ π') (𝟙 _))) ∧
      HasSimplicialHomotopyInverse (lift (SSet.const v) (𝟙 A) ≫ σ' ≫ p) :=
  ⟨π ≫ (β_ A B).hom, (β_ B A).hom ≫ σ, hj, hi, ⟨hs.1, braidedInverse π σ hs.2⟩, ht⟩

private theorem exchangeBack {A B P U W V : SSet.{u}} (π : P ⟶ A ⊗ B) (σ : A ⊗ B ⟶ P)
    (p : P ⟶ V) (v : A _⦋0⦌) {i : A ⟶ U} {j : B ⟶ W} {d : P ⟶ U} {e : P ⟶ W}
    (hi : π ≫ fst _ _ ≫ i = d) (hj : π ≫ snd _ _ ≫ j = e)
    (hs : Nonempty (SSet.Homotopy (π ≫ σ) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (σ ≫ π) (𝟙 _)))
    (ht : HasSimplicialHomotopyInverse (lift (SSet.const v) (𝟙 B) ≫ σ ≫ p)) :
    ∃ (π' : P ⟶ B ⊗ A) (σ' : B ⊗ A ⟶ P), π' ≫ fst _ _ ≫ j = e ∧ π' ≫ snd _ _ ≫ i = d ∧
      (Nonempty (SSet.Homotopy (π' ≫ σ') (𝟙 _)) ∧ Nonempty (SSet.Homotopy (σ' ≫ π') (𝟙 _))) ∧
      HasSimplicialHomotopyInverse (lift (𝟙 B) (SSet.const v) ≫ σ' ≫ p) :=
  ⟨π ≫ (β_ A B).hom, (β_ B A).hom ≫ σ, hj, hi, ⟨hs.1, braidedInverse π σ hs.2⟩, ht⟩

set_option maxHeartbeats 1000000 in
/-- Identify the two orders of the fixed-input criterion with the two evaluations.
The comparison of coCartesian edges is only needed over the two inert projections. -/
private theorem actionCriteria {B : Type u} [SmallCategory B] {C : SSet.{u}} [C.Quasicategory]
    {q : C ⟶ nerve B} {lmMap : nerve B ⟶ FinitePointed.nerve.{u}}
    {S objA objM : B} {r : S ⟶ objA} {l act : S ⟶ objM}
    (base : Operad.IsInfinityOperad lmMap) (hq : IsCocartesianFibration q)
    (hCOp : Operad.IsInfinityOperad (q ≫ lmMap))
    (hd : Operad.IsDirectSum lmMap (pairSlots (ComposableArrows.mk₀ objA) (ComposableArrows.mk₀ objM))
      (ComposableArrows.mk₀ S) (pairProjections (nerve.edgeMk r) (nerve.edgeMk l)))
    {T : nerveFiber q objA ⊗ nerveFiber q objM ⟶ nerveFiber q objM}
    {FA : nerveFiber q S ⟶ nerveFiber q objA} {FM L : nerveFiber q S ⟶ nerveFiber q objM}
    (hFA : ∃ H, IsEdgeTransport q (nerve.edgeMk r) FA H)
    (hFM : ∃ H, IsEdgeTransport q (nerve.edgeMk l) FM H)
    (hL : ∃ H, IsEdgeTransport q (nerve.edgeMk act) L H)
    (ht : AreHomotopic (lift FA FM ≫ T) L) (prod : PairTheory q r l)
    (cocartLM : {x y : C _⦋0⦌} → Edge x y → Prop)
    (relA : ∀ {x y : C _⦋0⦌} {e : Edge x y}, EdgeOver q e r →
      (cocartLM e ↔ IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)))
    (relM : ∀ {x y : C _⦋0⦌} {e : Edge x y}, EdgeOver q e l →
      (cocartLM e ↔ IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge))) :
  let Ca := nerveFiber q objA
  let Cm := nerveFiber q objM
  let cA (c : Ca _⦋0⦌) := (nerveFiberι q objA).app (op ⦋0⦌) c
  let cM (m : Cm _⦋0⦌) := (nerveFiberι q objM).app (op ⦋0⦌) m
  let overLM (x : C _⦋0⦌) (U : B) := q.app (op ⦋0⦌) x = ComposableArrows.mk₀ U
  ∀ (IsExponentialObject : ∀ (c : Ca _⦋0⦌) (N Exp : Cm _⦋0⦌) (X : C _⦋0⦌),
    Edge X (cA c) → Edge X (cM Exp) → Edge X (cM N) → Prop),
  let IsHomotopyInverse {A B : SSet.{u}} (f : A ⟶ B) (g : B ⟶ A) : Prop :=
    Nonempty (SSet.Homotopy (f ≫ g) (𝟙 A)) ∧ Nonempty (SSet.Homotopy (g ≫ f) (𝟙 B))
  let IsMorphismObject (M N : Cm _⦋0⦌) (Mor : Ca _⦋0⦌) (XMor : C _⦋0⦌)
      (eAMor : Edge XMor (cA Mor)) (eMMor : Edge XMor (cM M))
      (α : Edge XMor (cM N)) : Prop :=
    overLM XMor S ∧
    EdgeOver q eAMor r ∧ cocartLM eAMor ∧
    EdgeOver q eMMor l ∧ cocartLM eMMor ∧
    EdgeOver q α act ∧
    ∀ (c : Ca _⦋0⦌) (Xc : C _⦋0⦌) (eAc : Edge Xc (cA c)) (eMc : Edge Xc (cM M))
      (heMc : EdgeOver q eMc l),
      overLM Xc S →
      EdgeOver q eAc r → cocartLM eAc → cocartLM eMc →
      ∃ (π : (mappingSpaceOver q Xc XMor (𝟙 S) : SSet.{u}) ⟶
          (mappingSpaceOver q Xc (cA Mor) r : SSet.{u}) ⊗
            (mappingSpaceOver q Xc (cM M) l : SSet.{u}))
        (σ : (mappingSpaceOver q Xc (cA Mor) r : SSet.{u}) ⊗
            (mappingSpaceOver q Xc (cM M) l : SSet.{u}) ⟶
          (mappingSpaceOver q Xc XMor (𝟙 S) : SSet.{u}))
        (postα : (mappingSpaceOver q Xc XMor (𝟙 S) : SSet.{u}) ⟶
          (mappingSpaceOver q Xc (cM N) act : SSet.{u})),
        π ≫ fst _ _ ≫ (mappingSpaceOver q Xc (cA Mor) r).ι =
          (mappingSpaceOver q Xc XMor (𝟙 S)).ι ≫ rightMappingSpacePostcompose Xc eAMor ∧
        π ≫ snd _ _ ≫ (mappingSpaceOver q Xc (cM M) l).ι =
          (mappingSpaceOver q Xc XMor (𝟙 S)).ι ≫ rightMappingSpacePostcompose Xc eMMor ∧
        IsHomotopyInverse π σ ∧
        postα ≫ (mappingSpaceOver q Xc (cM N) act).ι =
          (mappingSpaceOver q Xc XMor (𝟙 S)).ι ≫ rightMappingSpacePostcompose Xc α ∧
        HasSimplicialHomotopyInverse
          (lift (𝟙 _) (SSet.const (opPoint eMc heMc)) ≫ σ ≫ postα)
  let IsUnaryExponentialObject (c : Ca _⦋0⦌) (N Exp : Cm _⦋0⦌) (XExp : C _⦋0⦌)
      (eAExp : Edge XExp (cA c)) (eMExp : Edge XExp (cM Exp))
      (β : Edge XExp (cM N)) : Prop :=
    overLM XExp S ∧
    EdgeOver q eAExp r ∧ cocartLM eAExp ∧
    EdgeOver q eMExp l ∧ cocartLM eMExp ∧
    EdgeOver q β act ∧
    ∀ (M : Cm _⦋0⦌) (XM : C _⦋0⦌)
      (eAM : Edge XM (cA c)) (heAM : EdgeOver q eAM r) (eMM : Edge XM (cM M)),
      overLM XM S → cocartLM eAM →
      EdgeOver q eMM l → cocartLM eMM →
      ∃ (π : (mappingSpaceOver q XM XExp (𝟙 S) : SSet.{u}) ⟶
          (mappingSpaceOver q XM (cA c) r : SSet.{u}) ⊗
            (mappingSpaceOver q XM (cM Exp) l : SSet.{u}))
        (σ : (mappingSpaceOver q XM (cA c) r : SSet.{u}) ⊗
            (mappingSpaceOver q XM (cM Exp) l : SSet.{u}) ⟶
          (mappingSpaceOver q XM XExp (𝟙 S) : SSet.{u}))
        (postβ : (mappingSpaceOver q XM XExp (𝟙 S) : SSet.{u}) ⟶
          (mappingSpaceOver q XM (cM N) act : SSet.{u})),
        π ≫ fst _ _ ≫ (mappingSpaceOver q XM (cA c) r).ι =
          (mappingSpaceOver q XM XExp (𝟙 S)).ι ≫ rightMappingSpacePostcompose XM eAExp ∧
        π ≫ snd _ _ ≫ (mappingSpaceOver q XM (cM Exp) l).ι =
          (mappingSpaceOver q XM XExp (𝟙 S)).ι ≫ rightMappingSpacePostcompose XM eMExp ∧
        IsHomotopyInverse π σ ∧
        postβ ≫ (mappingSpaceOver q XM (cM N) act).ι =
          (mappingSpaceOver q XM XExp (𝟙 S)).ι ≫ rightMappingSpacePostcompose XM β ∧
        HasSimplicialHomotopyInverse
          (lift (SSet.const (opPoint eAM heAM)) (𝟙 _) ≫ σ ≫ postβ)
  let IsEnriched : Prop :=
    ∀ M N : Cm _⦋0⦌, ∃ (Mor : Ca _⦋0⦌) (XMor : C _⦋0⦌)
      (eAMor : Edge XMor (cA Mor)) (eMMor : Edge XMor (cM M)) (α : Edge XMor (cM N)),
      IsMorphismObject M N Mor XMor eAMor eMMor α
  let IsCotensored : Prop :=
    ∀ (c : Ca _⦋0⦌) (N : Cm _⦋0⦌), ∃ (Exp : Cm _⦋0⦌) (XExp : C _⦋0⦌)
      (eAExp : Edge XExp (cA c)) (eMExp : Edge XExp (cM Exp)) (β : Edge XExp (cM N)),
      IsExponentialObject c N Exp XExp eAExp eMExp β
  (∀ (c : Ca _⦋0⦌) (N Exp : Cm _⦋0⦌) (XExp : C _⦋0⦌)
    (eAExp : Edge XExp (cA c)) (eMExp : Edge XExp (cM Exp)) (β : Edge XExp (cM N)),
    IsExponentialObject c N Exp XExp eAExp eMExp β ↔
      IsUnaryExponentialObject c N Exp XExp eAExp eMExp β) →
  (IsEnriched ↔
    ∀ M : Cm _⦋0⦌, ∃ G : Cm ⟶ Ca,
      IsQuasicategoryLeftAdjoint (lift (𝟙 Ca) (SSet.const M) ≫ T) G) ∧
  (IsCotensored ↔
    ∀ c : Ca _⦋0⦌, ∃ G : Cm ⟶ Cm,
      IsQuasicategoryLeftAdjoint (lift (SSet.const c) (𝟙 Cm) ≫ T) G) := by
  intro Ca Cm cA cM overLM IsExponentialObject IsHomotopyInverse IsMorphismObject
    IsUnaryExponentialObject IsEnriched IsCotensored unary
  constructor
  · unfold IsEnriched
    apply forall_congr'
    intro m
    obtain ⟨b, ba, bm, bl⟩ := HABook.actionSection base hq hCOp hd hFA hFM
      (T := T) ht (𝟙 Ca) (SSet.const m)
    obtain ⟨c⟩ := HABook.makeSlice b hFM hFA hL bm ba bl
    refine Iff.trans ?_ (c.criterion prod.reverse)
    apply forall_congr'
    intro n
    constructor
    · rintro ⟨R, Y, e, d, α, _, he, ec, hd', dc, hα, H⟩
      refine ⟨R, Y, d, e, α, ⟨hd', (relM hd').1 dc⟩,
        ⟨he, (relA he).1 ec⟩, hα, ?_⟩
      intro x X p u hp hu
      obtain ⟨π, σ, f, h₁, h₂, h₃, h₄, h₅⟩ := H x X u p hp.1 hp.1.source hu.1
        ((relA hu.1).2 hu.2) ((relM hp.1).2 hp.2)
      obtain ⟨π', σ', a', b', inv', t'⟩ :=
        exchangeInputs π σ f (opPoint p hp.1) h₁ h₂ h₃ h₅
      exact ⟨_, ⟨π', σ', f, a', b', inv', h₄, rfl⟩, t'⟩
    · rintro ⟨R, Y, d, e, α, hd', he, hα, H⟩
      refine ⟨R, Y, e, d, α, he.1.source, he.1, (relA he.1).2 he.2,
        hd'.1, (relM hd'.1).2 hd'.2, hα, ?_⟩
      intro x X u p hp _ hu uc pc
      obtain ⟨_, ⟨π, σ, f, h₁, h₂, h₃, h₄, rfl⟩, h₅⟩ := H x X p u
        ⟨hp, (relM hp).1 pc⟩ ⟨hu, (relA hu).1 uc⟩
      obtain ⟨π', σ', a', b', inv', t'⟩ :=
        exchangeBack π σ f (opPoint p hp) h₁ h₂ h₃ h₅
      exact ⟨π', σ', f, a', b', inv', h₄, t'⟩
  · unfold IsCotensored
    apply forall_congr'
    intro a
    obtain ⟨b, ba, bm, bl⟩ := HABook.actionSection base hq hCOp hd hFA hFM
      (T := T) ht (SSet.const a) (𝟙 Cm)
    obtain ⟨c⟩ := HABook.makeSlice b hFA hFM hL ba bm bl
    refine Iff.trans ?_ (c.criterion prod)
    apply forall_congr'
    intro n
    constructor
    · rintro ⟨R, Y, e, d, β, h⟩
      obtain ⟨_, he, ec, hd', dc, hβ, H⟩ := (unary a n R Y e d β).1 h
      refine ⟨R, Y, e, d, β, ⟨he, (relA he).1 ec⟩,
        ⟨hd', (relM hd').1 dc⟩, hβ, ?_⟩
      intro x X p u hp hu
      obtain ⟨π, σ, f, h₁, h₂, h₃, h₄, h₅⟩ := H x X p hp.1 u hp.1.source
        ((relA hp.1).2 hp.2) hu.1 ((relM hu.1).2 hu.2)
      exact ⟨_, ⟨π, σ, f, h₁, h₂, h₃, h₄, rfl⟩, h₅⟩
    · rintro ⟨R, Y, e, d, β, he, hd', hβ, H⟩
      refine ⟨R, Y, e, d, β, (unary a n R Y e d β).2 ?_⟩
      refine ⟨he.1.source, he.1, (relA he.1).2 he.2,
        hd'.1, (relM hd'.1).2 hd'.2, hβ, ?_⟩
      intro x X p hp u _ pc hu uc
      obtain ⟨_, ⟨π, σ, f, h₁, h₂, h₃, h₄, rfl⟩, h₅⟩ := H x X p u
        ⟨hp, (relA hp).1 pc⟩ ⟨hu, (relM hu).1 uc⟩
      exact ⟨π, σ, f, h₁, h₂, h₃, h₄, h₅⟩

set_option maxHeartbeats 12000000 in
/-- Higher Algebra 4.2.1.28–30. Uniqueness of representing objects, unary evaluation,
and the two right-adjoint criteria for enrichment and cotensoring. -/
public theorem enrichedAndCotensored : HASpec.enrichedAndCotensored.{u} := by
  unfold HASpec.enrichedAndCotensored
  intro IsLinOrd LinOrd fiber compRel hasLift compLinOrd AssocObj toFP assocCat assocProj AssocNerve
    LMObj objA objM lmSeq isLMMor lmCat lmToAssoc lmProj assocToLM LMNerve lmMap assocInc isStdOrd
    isRhoSeqA isRhoSeqM isActSeq isDropM isMuA isTensorPrefix isDropFirst isIdActR
    inert ρ isInfinityOperad inertEdge isOperadMap isOperadFibration IsHomotopyInverse
  obtain ⟨ρSeqA, ρSeqM, actSeq, dropM, μA, tensorPrefix, dropFirst, idActR,
      hA, hM, hAct, hDrop, hMu, hT, hD, hR, _⟩ := HABook.leftTensoredCriterion.{u}
  refine ⟨ρSeqA, ρSeqM, actSeq, dropM, μA, tensorPrefix, dropFirst, idActR,
    hA, hM, hAct, hDrop, hMu, hT, hD, hR, ?_⟩
  intro C hC q hOperad hFib CaOp qa fiberOf Ca Cm cA cM overLM edgeOverLM cocartLM opV mapOverOp
    mapOverLM mkVertex IsPseudoEnriched IsMorphismObject IsExponentialObject IsUnaryExponentialObject
    IsEnriched IsCotensored induced isActionFunctor hp
  let := hC
  let : C.op.Quasicategory := quasicategory_op
  refine ⟨?_, ?_⟩
  · intro M N Mor₁ Mor₂ X₁ X₂ eA₁ eM₁ α₁ eA₂ eM₂ α₂ h₁ h₂
    have reflectId (j : objA ⟶ objA) (hj : lmProj.map j = 𝟙 _) : j = 𝟙 objA := by
      rcases j with ⟨⟨g, r⟩, hj'⟩
      change g = 𝟙 (toFP objA.1) at hj
      subst g
      apply Subtype.ext
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext k
      apply Subtype.ext
      funext a b
      have eq : a = b := Subtype.ext (Option.some.inj (a.2.trans b.2.symm))
      subst b
      exact propext ⟨fun _ ↦ trivial, fun _ ↦ (r k).2.1 a⟩
    have compare (U V : Ca _⦋0⦌) {X Y : C _⦋0⦌}
        {eAX : Edge X (cA U)} {eMX : Edge X (cM M)} {αX : Edge X (cM N)}
        {eAY : Edge Y (cA V)} {eMY : Edge Y (cM M)} {αY : Edge Y (cM N)}
        (hX : IsMorphismObject M N U X eAX eMX αX)
        (hY : IsMorphismObject M N V Y eAY eMY αY) :
        HABook.EvaluationComparisons (q := q) (f := 𝟙 (lmSeq 1)) eMX eMY αX αY := by
      obtain ⟨Xover, hax, haxc, hmx, hmxc, hαx, _⟩ := hX
      obtain ⟨_, _, _, _, _, _, htest⟩ := hY
      obtain ⟨π, σ, post, _, hs, ⟨hπσ, hσπ⟩, hp, huv⟩ :=
        htest U X eAX eMX hmx Xover hax haxc hmxc
      apply HABook.exists_unique_comparison_class (ρSeqA 1 0) (ρSeqM 1) (actSeq 1)
        eMY αY eMX (mkVertex eMX hmx) (Equiv.apply_symm_apply _ _) hs hπσ hσπ hp huv αX hαx
    obtain ⟨g, hg, hi⟩ := HABook.isIso_evaluationComparison
      (compare Mor₁ Mor₁ h₁ h₁) (compare Mor₁ Mor₂ h₁ h₂)
      (compare Mor₂ Mor₁ h₂ h₁) (compare Mor₂ Mor₂ h₂ h₂)
    exact HABook.iso_of_inert_projections lmProj (ρSeqA 1 0) reflectId Mor₁ Mor₂
      eA₁ eA₂ h₁.2.1 h₂.2.1 h₁.2.2.1 h₂.2.2.1 g hg hi

  have ext {A B : LMObj} (f g : A ⟶ B) (e : f.1.1 = g.1.1)
      (hf : isStdOrd f) (hg : isStdOrd g) : f = g := by
    rcases f with ⟨⟨a,r⟩,fa⟩
    rcases g with ⟨⟨b,s⟩,gb⟩
    change a = b at e
    subst b
    have hrs : r = s := by
      funext j
      exact Subtype.ext (funext fun x ↦ funext fun y ↦ propext
        ((hf j x y).trans (hg j x y).symm))
    subst s
    rfl
  have std {A B : LMObj} (f : A ⟶ B) (h : FinitePointed.IsInert f.1.1) : isStdOrd f := by
    intro j a b
    obtain rfl : a = b := Subtype.ext (Option.some.inj ((h j).unique a.2 b.2))
    exact iff_of_true ((f.1.2 j).2.1 _) le_rfl
  have inertExt {A B : LMObj} (f g : A ⟶ B) (e : f.1.1 = g.1.1)
      (h : FinitePointed.IsInert g.1.1) : f = g :=
    ext f g e (std f (e.symm ▸ h)) (std g h)
  have pa (n) (i : Fin n) : lmProj.map (ρSeqA n i) =
      FinitePointed.ρ (FinitePointed.obj (n+1)) ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩ :=
    HABook.rhoCoords _ _ (hA n i)
  have pm (n) : lmProj.map (ρSeqM n) =
      FinitePointed.ρ (FinitePointed.obj (n+1)) ⟨⟨n, Nat.lt_succ_self n⟩⟩ :=
    HABook.rhoCoords _ _ (hM n)
  have ia (n) (j : Fin n) : FinitePointed.IsInert (ρSeqA n j).1.1 := by
    change FinitePointed.IsInert (lmProj.map (ρSeqA n j))
    rw [pa]
    exact FinitePointed.isInert_ρ _ _
  have im (n) : FinitePointed.IsInert (ρSeqM n).1.1 := by
    change FinitePointed.IsInert (lmProj.map (ρSeqM n))
    rw [pm]
    exact FinitePointed.isInert_ρ _ _
  have omitEq : lmProj.map dropFirst = HABook.omitSlot := HABook.omitCoords _ hD
  have actEq : lmProj.map idActR = HABook.actSlots := HABook.actCoords _ hR.1
  have unitEq : lmProj.map (tensorPrefix 0) = HABook.moduleSlot := HABook.unitCoords _ (hT 0).1
  have allEq (n) : lmProj.map (actSeq n) = HABook.allSlots (n+1) :=
    HABook.pointExt (fun i ↦ (hAct n).1 i)
  have idrop : FinitePointed.IsInert dropFirst.1.1 := by
    change FinitePointed.IsInert (lmProj.map dropFirst)
    rw [omitEq]
    exact HABook.omitInert
  have sorted (f : lmSeq 2 ⟶ lmSeq 1) (hf : isStdOrd f)
      (mon : ∀ (i k : ULift.{u} (Fin 3)) (a b : ULift.{u} (Fin 2)),
        f.1.1.toFun (some i) = some a → f.1.1.toFun (some k) = some b →
        i.down ≤ k.down → a.down ≤ b.down)
      {B : LMObj} (g : lmSeq 1 ⟶ B) (hg : isStdOrd g) : isStdOrd (f ≫ g) := by
    intro j
    have forward (i k : fiber (f ≫ g).1.1 j)
        (hik : i.1.down ≤ k.1.down) : ((f ≫ g).1.2 j).1 i k := by
      intro a b ha hb
      exact ⟨(hg j a b).2 (mon _ _ _ _ ha hb hik), fun _ ↦ (hf b.1 _ _).2 hik⟩
    intro i k
    refine ⟨fun hik ↦ ?_, forward i k⟩
    rcases le_total i.1.down k.1.down with h|h
    · exact h
    · exact le_of_eq (congrArg (fun j ↦ j.val.down)
        (((f ≫ g).1.2 _).2.2.2.1 i k hik (forward k i h)))
  have sr : ∀ {B : LMObj} (g : lmSeq 1 ⟶ B), isStdOrd g → isStdOrd (idActR ≫ g) :=
    sorted idActR hR.2 (HABook.slotOrder _ (.inr actEq))
  have sd : ∀ {B : LMObj} (g : lmSeq 1 ⟶ B), isStdOrd g → isStdOrd (dropFirst ≫ g) :=
    sorted dropFirst (std _ idrop) (HABook.slotOrder _ (.inl omitEq))
  obtain ⟨wIns, wFst, wInsDrop, wD₁, wD₂, wR, wM, wAct⟩ := HABook.slotLaws.{u}
  have w : idActR ≫ actSeq 1 = actSeq 2 := by
    refine ext _ _ ?_ (sr _ (hAct 1).2) (hAct 2).2
    change lmProj.map (idActR ≫ actSeq 1) = lmProj.map (actSeq 2)
    rw [Functor.map_comp, actEq, allEq, allEq]
    exact wAct
  have wRight : dropFirst ≫ actSeq 1 = idActR ≫ ρSeqM 1 := by
    refine ext _ _ ?_ (sd _ (hAct 1).2) (sr _ (std _ (im 1)))
    change lmProj.map (dropFirst ≫ actSeq 1) = lmProj.map (idActR ≫ ρSeqM 1)
    rw [Functor.map_comp, Functor.map_comp, omitEq, actEq, allEq, pm]
    exact wM
  have wRho : idActR ≫ ρSeqA 1 0 = ρSeqA 2 0 := by
    refine inertExt _ _ ?_ (ia 2 0)
    change lmProj.map (idActR ≫ ρSeqA 1 0) = lmProj.map (ρSeqA 2 0)
    rw [Functor.map_comp, actEq, pa, pa]
    exact wR
  have wDropA : dropFirst ≫ ρSeqA 1 0 = ρSeqA 2 1 := by
    refine inertExt _ _ ?_ (ia 2 1)
    change lmProj.map (dropFirst ≫ ρSeqA 1 0) = lmProj.map (ρSeqA 2 1)
    rw [Functor.map_comp, omitEq, pa, pa]
    exact wD₁
  have wDropM : dropFirst ≫ ρSeqM 1 = ρSeqM 2 := by
    refine inertExt _ _ ?_ (im 2)
    change lmProj.map (dropFirst ≫ ρSeqM 1) = lmProj.map (ρSeqM 2)
    rw [Functor.map_comp, omitEq, pm, pm]
    exact wD₂
  have hCOp : Operad.IsInfinityOperad (q ≫ lmMap) := hOperad
  have hQ : Operad.IsOperadFibration (q ≫ lmMap) lmMap q := hFib
  have base : Operad.IsInfinityOperad lmMap := HABook.leftModuleOperad.{u}.2.2.1
  have uniqueImage {S T U : LMObj} (f : S ⟶ T) (hf : inert (lmProj.map f))
      (g : S ⟶ U) (hg : ComposableArrows.mk₁ (lmProj.map g) =
        ComposableArrows.mk₁ (lmProj.map f)) : ComposableArrows.mk₁ g = ComposableArrows.mk₁ f := by
    rcases T with ⟨⟨n⟩, t⟩
    rcases U with ⟨⟨k⟩, v⟩
    obtain rfl : k = n := congrArg (fun a : ComposableArrows FinitePointed.{u} 1 ↦
      (a.obj 1).arity) hg
    have hfg : g.1.1 = f.1.1 := mk₁_injective hg
    have hvt : v = t := by
      funext j
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hj
        obtain ⟨a, ha, -⟩ := g.2.2 j hj
        exact f.2.1 a.1 ha j (by rw [← hfg]; exact a.2)
      · intro hj
        obtain ⟨a, ha, -⟩ := f.2.2 j hj
        exact g.2.1 a.1 ha j (by rw [hfg]; exact a.2)
    subst v
    have eq : g = f := by
      rcases g with ⟨⟨g, s⟩, hgColor⟩
      rcases f with ⟨⟨f, r⟩, hfColor⟩
      change g = f at hfg
      subst g
      apply Subtype.ext
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext j
      apply Subtype.ext
      funext a b
      have eq : a = b := Subtype.ext (Option.some.inj ((hf j).unique a.2 b.2))
      subst b
      exact propext (iff_of_true ((s j).2.1 a) ((r j).2.1 a))
    exact congrArg ComposableArrows.mk₁ eq
  have chooseInert {S T : LMObj} (f : S ⟶ T) (hf : FinitePointed.IsInert (lmProj.map f))
      {x : C _⦋0⦌} (hx : overLM x S) :
      ∃ (y : C _⦋0⦌) (e : Edge x y), EdgeOver q e f ∧ cocartLM e := by
    have h : (q ≫ lmMap).app (op ⦋0⦌) x = ComposableArrows.mk₀ (lmProj.obj S) :=
      (congrArg (lmMap.app _) hx).trans (nerveMap_app_mk₀ lmProj _)
    obtain ⟨y, e, he, hc⟩ := hCOp.1 _ _ _ hf x h
    obtain ⟨U, hU⟩ := ComposableArrows.mk₀_surjective (q.app _ y)
    obtain ⟨g, hg⟩ := exists_edgeOver (p := q) e hx hU
    exact ⟨y, e, hg.trans (uniqueImage f hf g ((HABook.projected lmProj hg).symm.trans he)), hc⟩
  have colorPair (c : Ca _⦋0⦌) (m : Cm _⦋0⦌) :=
    HABook.coloredSum lmProj hQ.1 hCOp.2.2 base.2.1 uniqueImage (lmSeq 1)
      (R := HABook.pairSlots objA objM) (HABook.pairArrows (ρSeqA 1 0) (ρSeqM 1)) (by
        rintro ⟨i⟩
        change Fin 2 at i
        fin_cases i
        · exact congrArg ComposableArrows.mk₁ (pa 1 0)
        · exact congrArg ComposableArrows.mk₁ (pm 1))
      (HABook.pairSlots (cA c) (cM m)) (by
        rintro ⟨i⟩
        change Fin 2 at i
        fin_cases i
        · exact nerveFiber_over (p := q) (M := objA) c
        · exact nerveFiber_over (p := q) (M := objM) m)
  have colorTriple (c b : Ca _⦋0⦌) (m : Cm _⦋0⦌) :=
    HABook.coloredSum lmProj hQ.1 hCOp.2.2 base.2.1 uniqueImage (lmSeq 2)
      (R := HABook.tripleSlots objA objA objM)
      (HABook.tripleArrows (ρSeqA 2 0) (ρSeqA 2 1) (ρSeqM 2)) (by
        rintro ⟨i⟩
        change Fin 3 at i
        fin_cases i
        · exact congrArg ComposableArrows.mk₁ (pa 2 0)
        · exact congrArg ComposableArrows.mk₁ (pa 2 1)
        · exact congrArg ComposableArrows.mk₁ (pm 2))
      (HABook.tripleSlots (cA c) (cA b) (cM m)) (by
        rintro ⟨i⟩
        change Fin 3 at i
        fin_cases i
        · exact nerveFiber_over (p := q) (M := objA) c
        · exact nerveFiber_over (p := q) (M := objA) b
        · exact nerveFiber_over (p := q) (M := objM) m)
  have emptyInput :
        ∀ M : Cm _⦋0⦌, ∃ (I : Ca _⦋0⦌) (Z : C _⦋0⦌) (a : Edge Z (cA I)) (b : Edge Z (cM M))
          (i : Edge (cM M) Z) (u : Edge Z (cM M)),
          overLM Z (lmSeq 1) ∧ edgeOverLM a (ρSeqA 1 0) ∧ cocartLM a ∧
          edgeOverLM b (ρSeqM 1) ∧ cocartLM b ∧ edgeOverLM i (tensorPrefix 0) ∧
          edgeOverLM u (actSeq 1) ∧ homMk i ≫ homMk u = 𝟙 _ := by
    intro M
    have h0 : lmSeq 0 = objM := by
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext i
      change decide (i.down.val = 0) = true
      exact decide_eq_true (congrArg Fin.val (Fin.eq_zero i.down))
    have hx : overLM (cM M) (lmSeq 0) := by
      rw [h0]
      exact nerveFiber_over (p := q) (M := objM) M
    have hnil : FinitePointed.IsInert (lmProj.map (dropM 0)) := fun i ↦ Fin.elim0 i.down
    obtain ⟨Xa, d, hd, hdc⟩ := chooseInert (dropM 0) hnil hx
    let f : (⟨0⟩ : AssocObj) ⟶ ⟨1⟩ := (μA 0).1
    obtain ⟨I, α, ⟨ha, _⟩, ea, heq, hc⟩ := HABook.algebraInput assocToLM lmToAssoc rfl
      (by
        rintro X ⟨Y, t⟩ g
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext i
        change false = t i
        cases hi : t i with
        | false => rfl
        | true =>
          obtain ⟨_, h, _⟩ := g.2.2 i hi
          exact False.elim (Bool.false_ne_true h))
      (fun _ _ _ ↦ HEq.rfl) q hp.1 f hd.target
    obtain ⟨Z, e, hz, hs, hze⟩ := colorPair I M
    have a₀ : EdgeOver q (e ⟨(0 : Fin 2)⟩) (ρSeqA 1 0) := hze ⟨(0 : Fin 2)⟩
    have m₀ : EdgeOver q (e ⟨(1 : Fin 2)⟩) (ρSeqM 1) := hze ⟨(1 : Fin 2)⟩
    have wM : tensorPrefix 0 ≫ ρSeqM 1 = ρSeqM 0 := by
      apply inertExt _ _ _ (im 0)
      apply Pointed.Hom.ext
      funext k
      cases k with
      | none => exact (tensorPrefix 0 ≫ ρSeqM 1).1.1.map_point.trans (ρSeqM 0).1.1.map_point.symm
      | some k =>
        change (ρSeqM 1).1.1.toFun ((tensorPrefix 0).1.1.toFun (some k)) = _
        rw [(hT 0).1, hM, ite_eq_right (Nat.not_lt_zero _), hM]
        rw [ite_eq_left (show k.down.val = 0 from congrArg Fin.val (Fin.eq_zero k.down))]
        rfl
    have wA : tensorPrefix 0 ≫ ρSeqA 1 0 = dropM 0 ≫ μA 0 := by
      have empty (g : lmSeq 0 ⟶ objA) (h : ∀ k, g.1.1.toFun (some k) = none) : isStdOrd g := by
        intro j i
        have hi := i.2
        rw [h] at hi
        cases hi
      have l (k) : (tensorPrefix 0 ≫ ρSeqA 1 0).1.1.toFun (some k) = none := by
        change (ρSeqA 1 0).1.1.toFun ((tensorPrefix 0).1.1.toFun (some k)) = _
        rw [(hT 0).1, ite_eq_right (Nat.not_lt_zero _), hA]
        rfl
      have r (k) : (dropM 0 ≫ μA 0).1.1.toFun (some k) = none := by
        change (μA 0).1.1.toFun ((dropM 0).1.1.toFun (some k)) = _
        rw [hDrop, dite_eq_right (Nat.not_lt_zero _)]
        exact (μA 0).1.1.map_point
      refine ext _ _ ?_ (empty _ l) (empty _ r)
      apply Pointed.Hom.ext
      funext k
      cases k with
      | none => exact (tensorPrefix 0 ≫ ρSeqA 1 0).1.1.map_point.trans (dropM 0 ≫ μA 0).1.1.map_point.symm
      | some k => exact (l k).trans (r k).symm
    have idOver (g : lmSeq 0 ⟶ objM) (hg : ∀ k, g.1.1.toFun (some k) = some ⟨0⟩) :
        EdgeOver q (Edge.id (cM M)) g := by
      have eq : lmProj.map g = 𝟙 (FinitePointed.obj 1) := by
        apply Pointed.Hom.ext
        funext k
        cases k with
        | none => exact g.1.1.map_point
        | some k => exact (hg k).trans (congrArg some (Subsingleton.elim _ _))
      obtain ⟨b, hb⟩ := exists_edgeOver (p := q) (Edge.id (cM M)) hx
        (nerveFiber_over (p := q) (M := objM) M)
      have hr : EdgeOver (q ≫ lmMap) (Edge.id (cM M)) (lmProj.map g) := by
        rw [eq]
        exact EdgeOver.id ((congrArg (lmMap.app _) hx).trans (nerveMap_app_mk₀ lmProj _))
      exact hb.trans (uniqueImage g (by rw [eq]; exact fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩)
        b ((HABook.projected lmProj hb).symm.trans hr))
    have hm := idOver (ρSeqM 0) (fun k ↦ by
      rw [hM, ite_eq_left (show k.down.val = 0 from congrArg Fin.val (Fin.eq_zero k.down))])
    obtain ⟨δ, ⟨τ⟩⟩ := exists_compStruct d α
    have hδ : EdgeOver q δ (tensorPrefix 0 ≫ ρSeqA 1 0) := by rw [wA]; exact hd.comp τ ha
    have hh := HABook.pairProduct hQ hCOp base hx hz hs.1 a₀ m₀ (hs.2 ⟨(0 : Fin 2)⟩) (hs.2 ⟨(1 : Fin 2)⟩) (tensorPrefix 0)
    obtain ⟨i, hi, ia', im'⟩ := HABook.pairOperation hh hδ (show
      EdgeOver q (Edge.id (cM M)) (tensorPrefix 0 ≫ ρSeqM 1) by rw [wM]; exact hm)
    have : InnerFibration (q ≫ lmMap) :=
      (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 hC
    have : IsIso (homMk (Edge.id (cM M))) := by rw [SSet.HomotopyCategory.homMk_id]; infer_instance
    have h := hp.2 0 (cM M) Xa Z (cA I) M M d α (e ⟨(0 : Fin 2)⟩) (Edge.id _) (e ⟨(1 : Fin 2)⟩) i hx hd.target
      hz ha.target hd hdc ha ⟨ea, heq, hc⟩ a₀ (hs.2 ⟨(0 : Fin 2)⟩).2 hm
      (isCocartesianEdge_of_isIso_homMk _ _) m₀ (hs.2 ⟨(1 : Fin 2)⟩).2 hi
      ⟨δ, ⟨τ⟩, nonempty_compStruct_iff.2 ia'⟩ (nonempty_compStruct_iff.2 im')
    obtain ⟨u, hu, hiu⟩ := HABook.unitSection (i := i) (a := actSeq 1) (idOver _ (hAct 0).1) h
    exact ⟨I, Z, e ⟨(0 : Fin 2)⟩, e ⟨(1 : Fin 2)⟩, i, u, hz, a₀, (hs.2 ⟨(0 : Fin 2)⟩).2, m₀, (hs.2 ⟨(1 : Fin 2)⟩).2, hi, hu, hiu⟩
  have unit :
        ∀ (c : Ca _⦋0⦌) (U : Cm _⦋0⦌) (X : C _⦋0⦌)
          (d : Edge X (cA c)) (m : Edge X (cM U)), overLM X (lmSeq 1) →
          edgeOverLM d (ρSeqA 1 0) → cocartLM d → edgeOverLM m (ρSeqM 1) → cocartLM m →
          ∃ (c' : Ca _⦋0⦌) (Y : C _⦋0⦌) (e : Edge Y (cA c)) (a : Edge Y (cA c'))
            (b : Edge Y (cM U)) (s : lmSeq 1 ⟶ lmSeq 2) (j : Edge X Y) (k : Edge Y X),
            overLM Y (lmSeq 2) ∧ edgeOverLM e (ρSeqA 2 0) ∧ cocartLM e ∧
            edgeOverLM a (ρSeqA 2 1) ∧ cocartLM a ∧ edgeOverLM b (ρSeqM 2) ∧ cocartLM b ∧
            s ≫ idActR = 𝟙 _ ∧ edgeOverLM j s ∧ edgeOverLM k idActR ∧
            homMk j ≫ homMk k = 𝟙 _ ∧ homMk k ≫ homMk d = homMk e := by
    intro c M X e d hx he hec hd hdc
    obtain ⟨I, Z, a, b, i, u, hz, ha, hac, hm, hmc, hi, hu, hiu⟩ := emptyInput M
    obtain ⟨Y, E, hy, hY, hE⟩ := colorTriple c I M
    have trip : Operad.IsDirectSum (q ≫ lmMap) (N := FinitePointed.obj 3)
        (HABook.tripleSlots (cA c) (cA I) (cM M)) Y
        (HABook.tripleEdges (E ⟨(0 : Fin 3)⟩) (E ⟨(1 : Fin 3)⟩) (E ⟨(2 : Fin 3)⟩)) := by
      refine ⟨hY.1, ?_⟩
      rintro ⟨k⟩
      fin_cases k
      · exact hY.2 ⟨(0 : Fin 3)⟩
      · exact hY.2 ⟨(1 : Fin 3)⟩
      · exact hY.2 ⟨(2 : Fin 3)⟩
    have pair {a : Ca _⦋0⦌} {x : C _⦋0⦌} {p : Edge x (cA a)} {m : Edge x (cM M)}
        (hp : EdgeOver q p (ρSeqA 1 0)) (cp : cocartLM p)
        (hm : EdgeOver q m (ρSeqM 1)) (cm : cocartLM m) :
        Operad.IsDirectSum (q ≫ lmMap) (N := FinitePointed.obj 2)
          (HABook.pairSlots (cA a) (cM M)) x (HABook.pairProjections p m) := by
      have h₁ := HABook.projected lmProj hp
      have h₂ := HABook.projected lmProj hm
      rw [pa] at h₁
      rw [pm] at h₂
      refine ⟨h₁.source, ?_⟩
      rintro ⟨k⟩
      fin_cases k
      · exact ⟨h₁, cp⟩
      · exact ⟨h₂, cm⟩
    have hX := pair (a := c) (p := e) (m := d) he hec hd hdc
    have hZ := pair (a := I) (p := a) (m := b) ha hac hm hmc
    have ds : EdgeOver (q ≫ lmMap) e (HABook.insertSlot ≫ FinitePointed.ρ _ ⟨0⟩) := by
      rw [wFst]
      exact (hX.2 ⟨0⟩).1
    obtain ⟨g, j, k, wg, hj, hk, jk, ke⟩ :=
      HABook.assembleSection (i := i) (u := u) (e := e) (d := d)
        (e' := E ⟨(0 : Fin 3)⟩) (d' := E ⟨(1 : Fin 3)⟩) (m' := E ⟨(2 : Fin 3)⟩) (a₀ := a) (m₀ := b)
        lmProj hQ hCOp base (ρSeqA 1 0) (ρSeqM 1) (actSeq 1) dropFirst idActR he hd
        (by rw [wRho]; exact hE ⟨(0 : Fin 3)⟩) (by rw [wDropA]; exact hE ⟨(1 : Fin 3)⟩)
        (by rw [wDropM]; exact hE ⟨(2 : Fin 3)⟩) ha hm hX trip hZ hu hiu wRight HABook.insertSlot ds
        (by
          intro t ht
          have eq : t = HABook.omitSlot := (mk₁_injective ht).trans omitEq
          subst t
          refine ⟨wD₁, wD₂, ?_⟩
          intro h τ
          rw [wInsDrop]
          have hi' := HABook.projected lmProj (show EdgeOver q i (tensorPrefix 0) from hi)
          rw [unitEq] at hi'
          exact (hX.2 ⟨1⟩).1.comp τ hi')
        (by
          intro g hg
          apply inertExt
          · change lmProj.map (g ≫ idActR) = lmProj.map (𝟙 (lmSeq 1))
            rw [Functor.map_comp, CategoryTheory.Functor.map_id, actEq, mk₁_injective hg]
            exact wIns
          · exact fun k ↦ ⟨some k, rfl, fun _ h ↦ h⟩)
    exact ⟨I, Y, E ⟨(0 : Fin 3)⟩, E ⟨(1 : Fin 3)⟩, E ⟨(2 : Fin 3)⟩, g, j, k, hy, hE ⟨(0 : Fin 3)⟩, (hY.2 ⟨(0 : Fin 3)⟩).2,
      hE ⟨(1 : Fin 3)⟩, (hY.2 ⟨(1 : Fin 3)⟩).2, hE ⟨(2 : Fin 3)⟩, (hY.2 ⟨(2 : Fin 3)⟩).2, wg, hj, hk, jk, ke⟩
  constructor
  · intro c N Exp₁ Exp₂ X₁ X₂ eA₁ eM₁ β₁ eA₂ eM₂ β₂ h₁ h₂
    have reflectId (j : objM ⟶ objM) (hj : lmProj.map j = 𝟙 _) : j = 𝟙 objM := by
      rcases j with ⟨⟨g, r⟩, hj'⟩
      change g = 𝟙 (toFP objM.1) at hj
      subst g
      apply Subtype.ext
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext k
      apply Subtype.ext
      funext a b
      have eq : a = b := Subtype.ext (Option.some.inj (a.2.trans b.2.symm))
      subst b
      exact propext ⟨fun _ ↦ trivial, fun _ ↦ (r k).2.1 a⟩

    have compare (U V : Cm _⦋0⦌) {X Y : C _⦋0⦌}
        {eAX : Edge X (cA c)} {eMX : Edge X (cM U)} {βX : Edge X (cM N)}
        {eAY : Edge Y (cA c)} {eMY : Edge Y (cM V)} {βY : Edge Y (cM N)}
        (hX : IsExponentialObject c N U X eAX eMX βX)
        (hY : IsExponentialObject c N V Y eAY eMY βY) :
        HABook.EvaluationComparisons (q := q) (f := 𝟙 (lmSeq 1)) eAX eAY βX βY := by
      obtain ⟨hx, ha, hac, hm, hmc, hb, _⟩ := hX
      obtain ⟨_, _, _, _, _, _, htest⟩ := hY
      obtain ⟨c', W, e, a, b, s, j, k, hw, he, hec, ha', ha'c, hb', hb'c, ws, hj, hk, hjk, hke⟩ :=
        unit c U X eAX eMX hx ha hac hm hmc
      refine HABook.evaluationComparisons_of_section (q := q) (j := j) (k := k) ws hj hk hjk hke
        (act := actSeq 1) hb ?_
      intro γ hγ
      rw [w] at hγ
      obtain ⟨π, σ, post, hf, _, ⟨h₁, h₂⟩, hp, huv⟩ :=
        htest c' U W e he a b hw hec ha' ha'c hb' hb'c
      obtain ⟨p, t, ht, hpt, htp, hv⟩ := HABook.swapEvaluation π σ post (mkVertex e he)
        (mapOverLM W (cA c) (ρSeqA 2 0)).ι _ hf h₁ h₂ huv
      exact HABook.exists_unique_comparison_class (dropFirst ≫ actSeq 1) (ρSeqA 2 0) (actSeq 2)
        eAY βY e (mkVertex e he) (Equiv.apply_symm_apply _ _)
        (π := p) (σ := t) ht hpt htp hp hv γ hγ
    obtain ⟨g, hg, hi⟩ := HABook.isIso_evaluationComparison
      (compare Exp₁ Exp₁ h₁ h₁) (compare Exp₁ Exp₂ h₁ h₂)
      (compare Exp₂ Exp₁ h₂ h₁) (compare Exp₂ Exp₂ h₂ h₂)
    exact HABook.iso_of_inert_projections lmProj (ρSeqM 1) reflectId Exp₁ Exp₂
      eM₁ eM₂ h₁.2.2.2.1 h₂.2.2.2.1 h₁.2.2.2.2.1 h₂.2.2.2.2.1 g hg hi

  intro hq
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 hC
  have inertRel {S T : LMObj} {x y : C _⦋0⦌} {e : Edge x y} {f : S ⟶ T}
      (he : EdgeOver q e f) (hf : FinitePointed.IsInert (lmProj.map f)) :
      cocartLM e ↔ IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge) := by
    constructor
    · intro hc
      exact ((hQ.isInertEdge_iff _).1 (Operad.isInertEdge_iff.2
        ⟨_, _, _, hf, HABook.projected lmProj he, hc⟩)).1
    · intro hc
      obtain ⟨_, d, hd, hdc⟩ := chooseInert f hf he.source
      have h := hQ.1.2 _ (Operad.isInertEdge_iff.2
        ⟨_, _, _, hf, HABook.projected lmProj hd, hdc⟩)
      apply ((hQ.isInertEdge_iff _).2 ⟨hc, ?_⟩).2
      rwa [SSet.yonedaEquiv_symm_comp, show q.app _ e.edge = _ from he.trans (Eq.symm hd),
        ← SSet.yonedaEquiv_symm_comp]
  -- With coCartesian transport the unit insertion and contraction compare both tests.
  have unary : ∀ (c : Ca _⦋0⦌) (N Exp : Cm _⦋0⦌) (XExp : C _⦋0⦌)
      (eAExp : Edge XExp (cA c)) (eMExp : Edge XExp (cM Exp)) (β : Edge XExp (cM N)),
      IsExponentialObject c N Exp XExp eAExp eMExp β ↔
        IsUnaryExponentialObject c N Exp XExp eAExp eMExp β := by
    intro c N Exp X e d β
    have prod (hx : overLM X (lmSeq 1)) (he : EdgeOver q e (ρSeqA 1 0)) (hc : cocartLM e)
        (hd : EdgeOver q d (ρSeqM 1)) (hD : cocartLM d)
        {S : LMObj} {Y : C _⦋0⦌} (hy : overLM Y S) (f : S ⟶ lmSeq 1) :=
      HABook.pairProduct hQ hCOp base hy hx
        ((congrArg (lmMap.app _) hx).trans (nerveMap_app_mk₀ lmProj _)) he hd
        ⟨by have h := HABook.projected lmProj he; rw [pa] at h; exact h, hc⟩
        ⟨by have h := HABook.projected lmProj hd; rw [pm] at h; exact h, hD⟩ f
    constructor
    · rintro ⟨hx, he, hc, hd, hdc, hβ, htest⟩
      refine ⟨hx, he, hc, hd, hdc, hβ, ?_⟩
      intro M Y a ha b hy hac hb hbc
      obtain ⟨I, Z, a', i, m, s, j, k, hz, ha', hac', hi, hic, hm, hmc, ws, hj, hk, jk, ka⟩ :=
        unit c M Y a b hy ha hac hb hbc
      obtain ⟨π', σ', p', h₁, h₂, h₃, h₄, h₅⟩ := htest I M Z a' ha' i m hz hac' hi hic hm hmc
      obtain ⟨t, ht⟩ := HABook.exists_fixedTest (prod hx he hc hd hdc hy (𝟙 _))
        (show EdgeOver q β (actSeq 1) from hβ) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _) (mkVertex a ha)
      have ht' : HABook.FixedTest q e d β idActR (mkVertex a' ha')
          (lift (SSet.const (mkVertex a' ha')) (𝟙 _) ≫ σ' ≫ p') :=
        ⟨π', σ', p', h₁, h₂, h₃, h₄, rfl⟩
      have ht₀ := ht.retract ht' (k := k) (j := j) hk hj ws jk (Category.comp_id _)
        wRho wRight.symm w (by
          change homMk k ≫ homMk ((rightMappingSpaceVertexEquiv _ _) ((rightMappingSpaceVertexEquiv _ _).symm a)) =
            homMk ((rightMappingSpaceVertexEquiv _ _) ((rightMappingSpaceVertexEquiv _ _).symm a'))
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ka]) h₅
      obtain ⟨π, σ, p, h₁, h₂, h₃, h₄, rfl⟩ := ht
      exact ⟨π, σ, p, h₁, h₂, h₃, h₄, ht₀⟩
    · rintro ⟨hx, he, hc, hd, hdc, hβ, htest⟩
      refine ⟨hx, he, hc, hd, hdc, hβ, ?_⟩
      intro I M Z a' ha' i m hz hac' hi hic hm hmc
      obtain ⟨Y, k, hk, hkc⟩ := exists_cocartesian_edge hq (nerve.edgeMk idActR) hz
      have hk' : EdgeOver q k idActR := hk
      obtain ⟨a, ha, ⟨τ⟩⟩ := exists_edge_of_compStruct hkc a'
        ((nerve.nonempty_compStruct_iff idActR (ρSeqA 1 0) (ρSeqA 2 0)).2 wRho).some hk ha'
      have ha₀ : EdgeOver q a (ρSeqA 1 0) := ha
      have hac := (inertRel ha₀ (ia 1 0)).2 ((isCocartesianEdge_iff_of_compStruct τ hkc).2
        ((inertRel (show EdgeOver q a' (ρSeqA 2 0) from ha') (ia 2 0)).1 hac'))
      obtain ⟨m₀, b, hb, hbc⟩ := chooseInert (ρSeqM 1) (im 1) hk'.target
      obtain ⟨U, hU⟩ := exists_nerveFiber_vertex hb.target
      let b' : Edge Y (cM U) := Edge.mk b.edge b.src_eq (b.tgt_eq.trans hU.symm)
      obtain ⟨π, σ, p, h₁, h₂, h₃, h₄, h₅⟩ := htest U Y a ha₀ b' hk'.target hac hb hbc
      have ht : HABook.FixedTest q e d β (𝟙 (lmSeq 1)) (mkVertex a ha₀)
          (lift (SSet.const (mkVertex a ha₀)) (𝟙 _) ≫ σ ≫ p) :=
        ⟨π, σ, p, h₁, h₂, h₃, h₄, rfl⟩
      obtain ⟨t', ht'⟩ := HABook.exists_fixedTest (prod hx he hc hd hdc hz idActR)
        (show EdgeOver q β (actSeq 1) from hβ) wRho wRight.symm w (mkVertex a' ha')
      have ht₀ := ht.transport ht' hk' hkc (nerveFiber_over Exp) (nerveFiber_over N)
        (Category.comp_id _) wRho wRight.symm w (by
          change homMk k ≫ homMk ((rightMappingSpaceVertexEquiv _ _) ((rightMappingSpaceVertexEquiv _ _).symm a)) =
            homMk ((rightMappingSpaceVertexEquiv _ _) ((rightMappingSpaceVertexEquiv _ _).symm a'))
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, homMk_comp_homMk τ]) h₅
      obtain ⟨π', σ', p', h₁', h₂', h₃', h₄', rfl⟩ := ht'
      exact ⟨π', σ', p', h₁', h₂', h₃', h₄', ht₀⟩
  refine ⟨unary, ?_⟩
  have baseProjection {T : LMObj} (f : lmSeq 1 ⟶ T)
      (hi : FinitePointed.IsInert (lmProj.map f)) :
      IsCocartesianLift lmMap (nerve.edgeMk f) (lmProj.map f) := by
    obtain ⟨y, e, he, hc⟩ := base.1 _ _ (lmProj.map f) hi
      (ComposableArrows.mk₀ (lmSeq 1)) (nerveMap_app_mk₀ lmProj _)
    obtain ⟨U, rfl⟩ := ComposableArrows.mk₀_surjective y
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    have eq : (nerve.edgeMk g).edge = (nerve.edgeMk f).edge :=
      uniqueImage f hi g ((nerveMap_app_mk₁ lmProj g).symm.trans he)
    exact ⟨nerveMap_app_mk₁ lmProj f, eq ▸ hc⟩
  let A := nerve.edgeMk (ρSeqA 1 0)
  let M := nerve.edgeMk (ρSeqM 1)
  have hd : Operad.IsDirectSum lmMap
      (HABook.pairSlots (ComposableArrows.mk₀ objA) (ComposableArrows.mk₀ objM))
      (ComposableArrows.mk₀ (lmSeq 1)) (HABook.pairProjections A M) := by
    refine ⟨nerveMap_app_mk₀ lmProj _, ?_⟩
    rintro ⟨i⟩
    fin_cases i
    · exact (pa 1 0) ▸ baseProjection _ ((pa 1 0).symm ▸ FinitePointed.isInert_ρ _ _)
    · exact (pm 1) ▸ baseProjection _ ((pm 1).symm ▸ FinitePointed.isInert_ρ _ _)
  constructor
  · obtain ⟨T, FA, FM, L, ⟨HA, hHA⟩, ⟨HM, hHM⟩, ⟨HL, hHL⟩, hT⟩ :=
      HABook.exists_binaryAction base hq hCOp A M (nerve.edgeMk (actSeq 1)) hd
    exact ⟨T, FA, FM, L, ⟨HA, hHA.1, hHA.2, hHA.3, hHA.4⟩, ⟨HM, hHM.1, hHM.2, hHM.3, hHM.4⟩,
      ⟨HL, hHL.1, hHL.2, hHL.3, hHL.4⟩, hT⟩

  -- The criterion must work for every action and its given homotopy.
  intro T hAction
  obtain ⟨FA, FM, L, ⟨HA, a₀, a₁, aq, ac⟩, ⟨HM, m₀, m₁, mq, mc⟩,
    ⟨HL, l₀, l₁, lq, lc⟩, ht⟩ := hAction
  have hFA : ∃ H, IsEdgeTransport q A FA H := ⟨HA, a₀, a₁, aq, ac⟩
  have hFM : ∃ H, IsEdgeTransport q M FM H := ⟨HM, m₀, m₁, mq, mc⟩
  have hL : ∃ H, IsEdgeTransport q (nerve.edgeMk (actSeq 1)) L H := ⟨HL, l₀, l₁, lq, lc⟩
  have prod : HABook.PairTheory q (ρSeqA 1 0) (ρSeqM 1) := by
    intro x y a m e d hx he hd'
    exact HABook.pairProduct hQ hCOp base hx he.1.source
      ((congrArg (lmMap.app _) he.1.source).trans (nerveMap_app_mk₀ lmProj _)) he.1 hd'.1
      ⟨by have h := HABook.projected lmProj he.1; rw [pa] at h; exact h,
        (inertRel he.1 (ia 1 0)).2 he.2⟩
      ⟨by have h := HABook.projected lmProj hd'.1; rw [pm] at h; exact h,
        (inertRel hd'.1 (im 1)).2 hd'.2⟩ _
  exact HABook.actionCriteria base hq hCOp hd hFA hFM hL (T := T) ht prod
    (@cocartLM) (fun h ↦ inertRel h (ia 1 0)) (fun h ↦ inertRel h (im 1))
    IsExponentialObject unary

end HABook
