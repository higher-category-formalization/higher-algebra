module

public import HigherAlgebra.Quasicategory.FiberwiseRightAdjoints
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import HigherAlgebra.Fibrations.ClassifiedColimits
import HigherAlgebra.Fibrations.FiberMaps
import HigherAlgebra.Fibrations.InvertedCocartesianEdges
import HigherAlgebra.Quasicategory.CocartesianFamilies
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.OvercategoryBaseChange
import HigherAlgebra.Quasicategory.TransportNaturality
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter5.BicartesianClassificationDuality
import HigherToposTheory.Chapter6.AdjunctionCounits
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# CoCartesian pushforward along homotopies

Let `q : Y ⟶ S` be a coCartesian fibration. A map `X ⟶ Y` can be pushed forward along every homotopy
`X ⊗ Δ[1] ⟶ S`. We use this to turn a natural transformation between the classifying functors of two
coCartesian fibrations into a map between the fibrations.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd lift_whiskerRight whiskerRight_fst
  whiskerRight_fst_assoc)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom uliftStdIso)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open HigherToposTheory.CocartesianSliceExponentials (isCocartesianEdge_iff_of_isPullback)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v

namespace HigherAlgebra.Fibrations

noncomputable section

variable {X Y S : SSet.{v}}

/-- A map to the total space of a coCartesian fibration can be pushed forward along a homotopy in
the base. -/
private theorem exists_cocartesian_pushforward {q : Y ⟶ S} (hq : IsCocartesianFibration q)
    (a : X ⟶ Y) (b : X ⊗ Δ[1] ⟶ S) (h : a ≫ q = ι₀ ≫ b) :
    ∃ H : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = a ∧ H ≫ q = b ∧
      ∀ x : X _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ H) := by
  obtain ⟨c, h₀, hc, hE⟩ :=
    MarkedSSet.exists_cocartesian_lift_leftCylinder hq a ((β_ _ _).hom ≫ b) (by
    rw [h, ← Category.assoc]
    congr 1)
  refine ⟨(β_ _ _).hom ≫ c, ?_, ?_, fun x ↦ ?_⟩
  · rw [← h₀, ← Category.assoc]
    congr 1
  · rw [Category.assoc, hc, SymmetricCategory.symmetry_assoc]
  · convert hE x using 1
    rw [← Category.assoc]
    congr 1

/-- If the pushforward of a map along a homotopy is given by coCartesian edges, then the edges that
are coCartesian at the start of the homotopy are coCartesian at the end. -/
private theorem isCocartesianEdge_of_pushforward [S.Quasicategory] {q : Y ⟶ S}
    (hq : IsCocartesianFibration q) {H : X ⊗ Δ[1] ⟶ Y}
    (hH : ∀ x : X _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ H))
    {e : (Δ[1] : SSet.{v}) ⟶ X} (he : IsCocartesianEdge q (e ≫ ι₀ ≫ H)) :
    IsCocartesianEdge q (e ≫ ι₁ ≫ H) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  have := quasicategory_of_innerFibration q
  let T : SSet.Homotopy (ι₀ ≫ H) (ι₁ ≫ H) :=
    { h := H
      rel := by
        ext _ ⟨x, _⟩
        exact x.property.elim }
  let e' := Edge.mk' (SSet.yonedaEquiv e)
  have hT (x) := (homEdge_yoneda T x).symm ▸ hH x
  have h (i : X ⟶ Y) : SSet.yonedaEquiv.symm (e'.map i).edge = e ≫ i :=
    (SSet.yonedaEquiv_symm_comp _ _).symm.trans
      (congrArg (· ≫ i) (Equiv.symm_apply_apply SSet.yonedaEquiv e))
  obtain ⟨g, hg⟩ :=
    exists_edge_of_homotopyCategory_hom (homMk (homEdge T _) ≫ homMk (e'.map (ι₁ ≫ H)))
  obtain ⟨t₁⟩ := compStruct_of_homMk_comp_eq hg.symm
  obtain ⟨t₂⟩ := compStruct_of_homMk_comp_eq ((homEdge_naturality T e').trans hg.symm)
  rw [← h] at he ⊢
  exact (isCocartesianEdge_iff_of_compStruct t₁ (hT _)).2
    ((isCocartesianEdge_iff_of_compStruct t₂ he).1 (hT _))

/-- CoCartesian fibrations with the same classifying functor are equivalent. -/
theorem exists_equiv_of_classifiesCocartesianFibration {p : X ⟶ S} {q : Y ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hp : ClassifiesCocartesianFibration p χ) (hq : ClassifiesCocartesianFibration q χ) :
    ∃ (f : X ⟶ Y) (hf : f ≫ q = p), (∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ f)) ∧
      ∀ s, categoricalEquivalences (mapOnFibers hf s) := by
  obtain ⟨f, hf, he, hE⟩ :=
    exists_equivalence_over_of_op (hp.cartesianFibrationsEquivalent_op hq)
  exact ⟨f, hf, hE, fun s ↦ categoricalEquivalences_baseChangeMap hf
    hp.1.categoricalFibrations_of_arbitrary_base hq.1.categoricalFibrations_of_arbitrary_base he _⟩

/-- Let `χ` classify the coCartesian fibration `p`, and let `H` be a natural transformation from the
identity of `Cat_∞` to a functor `T`. Then there is a map over `S` from `p` to a fibration
classified by the composition of `χ` with `T` whose maps between the fibers are the components of
`H`. -/
theorem exists_fibration_of_transformation [S.Quasicategory] {p : X ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hp : ClassifiesCocartesianFibration p χ) {H : catInfinity.{v} ⊗ Δ[1] ⟶ catInfinity.{v}}
    (hH : ι₀ ≫ H = 𝟙 _) :
    ∃ (Y : SSet.{v}) (q : Y ⟶ S) (y : X ⟶ Y) (hy : y ≫ q = p),
      ClassifiesCocartesianFibration q (χ ≫ ι₁ ≫ H) ∧
      (∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ y)) ∧
      ∀ (s : S _⦋0⦌) (C D : SmallQuasicategory.{v}) (f : C.1 ⟶ D.1),
        lift (SSet.const (χ.app (op ⦋0⦌) (ULift.up s))) (𝟙 _) ≫ H = catInfinityEdgeOf f →
          AreEquivalentFunctors (mapOnFibers hy s) f := by
  let L := SSet.uliftFunctor.{v + 1, v}
  have : (S ⊗ (Δ[1] : SSet.{v})).Quasicategory := quasicategory_of_innerFibration (snd S Δ[1])
  let κ : L.obj (S ⊗ Δ[1]) ⟶ catInfinity.{v} :=
    lift (L.map (fst _ _) ≫ χ) (L.map (snd _ _) ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).hom) ≫ H
  obtain ⟨Z, r, hr⟩ := exists_small_classifiesCocartesianFibration κ
  have hrI := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hr.1).1
  have hpI := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp.1).1
  have sq₀ := IsPullback.of_hasPullback r (ι₀ : S ⟶ S ⊗ Δ[1])
  have sq₁ := IsPullback.of_hasPullback r (ι₁ : S ⟶ S ⊗ Δ[1])
  have hκ₀ : L.map ι₀ ≫ κ = χ := by
    trans χ ≫ ι₀ ≫ H
    · simp only [κ, ← Category.assoc]
      congr 1
    · rw [hH, Category.comp_id]
  have hκ₁ : L.map ι₁ ≫ κ = χ ≫ ι₁ ≫ H := by
    simp only [κ, ← Category.assoc]
    congr 1
  obtain ⟨θ, hθ, hθE, hθs⟩ := exists_equiv_of_classifiesCocartesianFibration hp
    (hκ₀ ▸ hr.of_isPullback sq₀)
  obtain ⟨K, hK₀, hKr, hK⟩ := exists_cocartesian_pushforward hr.1 (θ ≫ pullback.fst _ _)
    (p ▷ Δ[1]) (by
      rw [Category.assoc, pullback.condition, reassoc_of% hθ]
      rfl)
  have hK₁ : (ι₁ ≫ K) ≫ r = p ≫ ι₁ := by
    rw [Category.assoc, hKr]
    rfl
  refine ⟨_, _, pullback.lift (ι₁ ≫ K) p hK₁, pullback.lift_snd _ _ _,
    hκ₁ ▸ hr.of_isPullback sq₁, fun e he ↦ ?_, fun s C D f hf ↦ ?_⟩
  · refine (isCocartesianEdge_iff_of_isPullback hr.1 sq₁ _).2 ?_
    rw [Category.assoc, pullback.lift_fst]
    refine isCocartesianEdge_of_pushforward hr.1 hK ?_
    rw [hK₀, ← Category.assoc]
    exact (isCocartesianEdge_iff_of_isPullback hr.1 sq₀ _).1 (hθE e he)
  · have hq₀ :=
      ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 (hr.of_isPullback sq₀).1).1
    have hq₁ :=
      ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 (hr.of_isPullback sq₁).1).1
    have := quasicategory_strictFiber (p := p)
    have := quasicategory_strictFiber (p := r)
    have := quasicategory_strictFiber (p := pullback.snd r (ι₀ : S ⟶ S ⊗ Δ[1]))
    have := quasicategory_strictFiber (p := pullback.snd r (ι₁ : S ⟶ S ⊗ Δ[1]))
    obtain ⟨g, hg⟩ := exists_edge_of_cylinder (𝟙 (S ⊗ (Δ[1] : SSet.{v}))) (Category.comp_id ι₀)
      (Category.comp_id ι₁) s
    obtain ⟨T, HT, hT⟩ := exists_isEdgeTransport hr.1 g
    have hTf : AreEquivalentFunctors T f := by
      refine areEquivalentFunctors_of_classifiesCocartesianFibration hr hT (Eq.trans ?_ hf)
      rw [hg, Category.comp_id]
      simp only [κ, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, ← SSet.const_comp
          (Y := L.obj S) (ULift.up s) χ]
        rfl
      · rw [Category.assoc, lift_snd, lift_snd]
        rfl
    let a : strictFiber p s ⟶ strictFiber r ((ι₀ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) s) :=
      mapOnFibers hθ s ≫ fiberMapOfEq sq₀.w (s := s) rfl
    have := isIso_fiberMapOfEq sq₀ (s := s) rfl
    have := isIso_fiberMapOfEq sq₁ (s := s) rfl
    refine .trans ⟨a, fiberMapOfEq sq₁.w (s := s) rfl, categoricalEquivalences.comp_mem _ _ (hθs s)
      (categoricalEquivalences.of_isIso _), categoricalEquivalences.of_isIso _, ?_⟩ hTf
    have ha : a ≫ pullback.fst _ _ = pullback.fst _ _ ≫ θ ≫ pullback.fst _ _ := by
      simp only [a, Category.assoc, fiberMapOfEq_fst, baseChangeMap_fst_assoc]
    refine areHomotopic_of_isCocartesianEdge hr.1 (H := pullback.fst p (SSet.const s) ▷ Δ[1] ≫ K)
      (H' := a ▷ Δ[1] ≫ HT) ?_ ?_ ?_ ?_ (fun c ↦ ?_) (fun c ↦ ?_)
    · change pullback.fst p (SSet.const s) ≫ ι₀ ≫ K = a ≫ ι₀ ≫ HT
      rw [hK₀, hT.ι₀_comp, ha]
    · change pullback.fst p (SSet.const s) ≫ ι₁ ≫ K = _
      rw [Category.assoc, fiberMapOfEq_fst, baseChangeMap_fst_assoc, pullback.lift_fst]
    · change a ≫ ι₁ ≫ HT = _
      rw [hT.ι₁_comp, ← Category.assoc]
    · rw [Category.assoc, Category.assoc, hKr, hT.comp_eq, hg, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc, whiskerRight_fst,
          whiskerRight_fst_assoc, lift_fst, SSet.comp_const, SSet.comp_const, pullback.condition,
          SSet.comp_const, SSet.comp_const]
      · simp
    · rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
      exact hK ((pullback.fst p (SSet.const s)).app (op ⦋0⦌) c)
    · rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
      exact hT.isCocartesianEdge (a.app (op ⦋0⦌) c)

end

end HigherAlgebra.Fibrations
