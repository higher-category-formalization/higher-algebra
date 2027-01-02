module

public import HigherAlgebra.Operad.WreathCorrespondence
-- `isBifibration_id` states that the identity of a product is a bifibration.
import all HigherAlgebra.Quasicategories.LocalizationFamilies
import HigherAlgebra.MarkedSimplicialSet.DiscreteConeEdges
import HigherAlgebra.Module.PushforwardRestriction
import HigherAlgebra.Operad.InertEdgeTriangles
import HigherAlgebra.Quasicategory.ProductProjection
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter5.CocartesianParametrizedOvercategories
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Constant diagrams in an ∞-operad

Let `q : Y ⟶ N(Fin⁎)` be an ∞-operad. An object `y` of `Y` and a finite pointed set `N` give the
constant diagram with value `y` on the inputs of `N`. This is a map from `Y × N(Fin⁎)` to the family
of diagrams in `Y`. It gives a second correspondence, for which the pullback of an ∞-preoperad `X`
is the product of `X` and `Y`. We show that its right adjoint also sends ∞-operads to ∞-operads
(`isMarkedOperad_constantRightFunctor`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits MonoidalCategory
  Opposite SSet
open HigherAlgebra.MarkedOver HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherAlgebra.Quasicategories (isBifibration_id)
open HigherToposTheory.CocartesianParametrizedOvercategories
  (isCocartesianFibration_productProjection)
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (isInertEdge_of_isEquivalenceEdge)
open HigherToposTheory (IsBifibration IsCartesianEdge IsCartesianFibration IsCocartesianEdge
  IsCocartesianFibration IsEquivalenceEdge MarkedSSet MarkedSSetOver)
open HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge (comp_functor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed (ChosenInput IsInert)
open FinitePointed.ChosenInput

section

variable (Y : SSet.{u})

/-- The map that sends an object of `Y` and a finite pointed set to a constant diagram. -/
noncomputable def constant : Y ⊗ FinitePointed.nerve.{u} ⟶ (family Y).left :=
  ((classify (snd Y _) Y).symm (pullback.fst _ _ ≫ fst Y _)).left

/-- The projection of the family of constant diagrams is the second projection. -/
@[reassoc]
theorem constant_comp_hom : constant Y ≫ (family Y).hom = snd Y _ :=
  Over.w ((classify (snd Y _) Y).symm _)

variable {Y}

/-- The components of a constant diagram. -/
theorem component_constant {K : SSet.{u}} (k : K ⟶ Y ⊗ FinitePointed.nerve.{u})
    (g : K ⟶ nerve ChosenInput.{u})
    (h : (k ≫ constant Y) ≫ (family Y).hom = g ≫ nerveMap projection) :
    component (k ≫ constant Y) g h = k ≫ fst Y _ := by
  have h' : k ≫ snd Y _ = g ≫ nerveMap projection := by
    rw [← h, Category.assoc, constant_comp_hom]
  exact (component_classify_symm _ _ k g h').trans (by rw [pullback.lift_fst_assoc])

end

variable {Y : SSet.{u}} [Y.Quasicategory] (q : Y ⟶ FinitePointed.nerve.{u})

/-- The product of an ∞-operad `Y`, with the inert edges marked, and of `N(Fin⁎)`, with the inert
edges marked. -/
@[expose] noncomputable def constantFamily : MarkedSSet.{u} :=
  (naturalPreoperad q).obj.left ⊗ inertBase

/-- An edge is marked if its image in `Y` is an inert edge and its image in `N(Fin⁎)` is inert. -/
theorem mem_constantFamily_marked_iff (e : (Δ[1] : SSet.{u}) ⟶ Y ⊗ FinitePointed.nerve.{u}) :
    e ∈ (constantFamily q).marked ↔ IsInertEdge q (e ≫ fst _ _) ∧ e ≫ snd _ _ ∈ inertEdges := by
  refine (MarkedSSet.mem_tensorObj_marked_iff _ _ _).trans ?_
  rw [marked_naturalPreoperad]
  rfl

/-- The projection to `N(Fin⁎)`. -/
@[expose] noncomputable def constantFamilyProjection : constantFamily q ⟶ inertBase.{u} :=
  snd _ _

/-- The constant diagrams as a map of marked simplicial sets. -/
@[expose] noncomputable def constantFamilyMap : constantFamily q ⟶ inertFamily q :=
  ⟨constant Y, fun {e} he ↦ by
    obtain ⟨h₁, h₂⟩ := (mem_constantFamily_marked_iff q e).1 he
    have h : (e ≫ constant Y) ≫ (family Y).hom = e ≫ snd Y _ :=
      (Category.assoc _ _ _).trans (congrArg (e ≫ ·) (constant_comp_hom Y))
    exact ⟨h ▸ h₂, fun g hg ↦ (component_constant e g hg).symm ▸ h₁⟩⟩

/-- The map that forms constant diagrams is compatible with the projections to `N(Fin⁎)`. -/
theorem constantFamilyMap_comp_projection :
    constantFamilyMap q ≫ inertFamilyProjection q = constantFamilyProjection q :=
  MarkedSSet.hom_ext (constant_comp_hom Y)

variable {q}

private theorem isCartesianFibration_snd (S : SSet.{u}) : IsCartesianFibration (snd Y S) := by
  simpa only [Category.id_comp] using (isBifibration_id Y S).isCartesianFibration_snd

private theorem isEquivalenceEdge_fst {S : SSet.{u}} {e : (Δ[1] : SSet.{u}) ⟶ Y ⊗ S}
    (h : IsCartesianEdge (snd Y S) e) : IsEquivalenceEdge (e ≫ fst Y S) := by
  have h' := (isBifibration_id Y S).isCartesianEdge_snd_iff e
  simp only [Category.id_comp] at h'
  exact h'.1 h

private theorem isInertEdge_id_iff {e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}} :
    IsInertEdge (𝟙 _) e ↔ e ∈ inertEdges := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rw [HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn]
  exact fun n f b sq _ ↦ ⟨⟨⟨b, sq.w.symm.trans (Category.comp_id f), Category.comp_id b⟩⟩⟩

/-- The marked edges of `constantFamily q`. -/
private def IsInertPair (q : Y ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ Y ⊗ FinitePointed.nerve.{u}) : Prop :=
  IsInertEdge q (e ≫ fst _ _) ∧ IsInertEdge (𝟙 _) (e ≫ snd _ _)

private theorem mem_marked_iff (e : (Δ[1] : SSet.{u}) ⟶ Y ⊗ FinitePointed.nerve.{u}) :
    e ∈ (constantFamily q).marked ↔ IsInertPair q e := by
  rw [mem_constantFamily_marked_iff, IsInertPair, isInertEdge_id_iff]

private theorem isInertPair_last_iff_long (σ : (Δ[2] : SSet.{u}) ⟶ Y ⊗ FinitePointed.nerve.{u})
    (h : IsInertPair q (stdSimplex.δ 2 ≫ σ)) :
    IsInertPair q (stdSimplex.δ 0 ≫ σ) ↔ IsInertPair q (stdSimplex.δ 1 ≫ σ) := by
  simp only [IsInertPair, Category.assoc] at h ⊢
  rw [isInertEdge_last_iff_long _ h.1, isInertEdge_last_iff_long _ h.2]

private theorem isInertPair_first_iff_long (σ : (Δ[2] : SSet.{u}) ⟶ Y ⊗ FinitePointed.nerve.{u})
    (h : IsEquivalenceEdge ((stdSimplex.δ 0 ≫ σ) ≫ fst _ _))
    (h₀ : IsInertEdge (𝟙 _) ((stdSimplex.δ 0 ≫ σ) ≫ snd _ _))
    (h₂ : IsInertEdge (𝟙 _) ((stdSimplex.δ 2 ≫ σ) ≫ snd _ _)) :
    IsInertPair q (stdSimplex.δ 2 ≫ σ) ↔ IsInertPair q (stdSimplex.δ 1 ≫ σ) := by
  have h₁ : IsInertEdge (𝟙 _) ((stdSimplex.δ 1 ≫ σ) ≫ snd _ _) := by
    rw [Category.assoc] at h₀ h₂ ⊢
    exact (isInertEdge_last_iff_long _ h₂).1 h₀
  simp only [IsInertPair, h₁, h₂, and_true]
  rw [Category.assoc] at h ⊢
  rw [Category.assoc]
  exact isInertEdge_first_iff_long _ h

private theorem isEquivalenceEdge_pullback {T : SSet.{u}} (t : T ⟶ FinitePointed.nerve.{u})
    {e : (Δ[1] : SSet.{u}) ⟶ pullback (snd Y _) t} (he : IsCocartesianEdge (pullback.snd _ _) e) :
    IsEquivalenceEdge ((e ≫ pullback.fst _ _) ≫ fst Y _) :=
  (isCocartesianEdge_snd_iff _).1
    ((HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
      (isCocartesianFibration_productProjection _ _) (IsPullback.of_hasPullback (snd Y _) t)
        e).1 he)

private theorem isInertPair_pullback (N : FinitePointed.{u})
    (σ : (Δ[2] : SSet.{u}) ⟶ pullback (snd Y _) (inertCone N))
    (h : IsCocartesianEdge (pullback.snd _ _) (stdSimplex.δ 2 ≫ σ)) :
    IsInertPair q ((stdSimplex.δ 0 ≫ σ) ≫ pullback.fst _ _) ↔
      IsInertPair q ((stdSimplex.δ 1 ≫ σ) ≫ pullback.fst _ _) := by
  have h₂ : IsInertPair q ((stdSimplex.δ 2 ≫ σ) ≫ pullback.fst _ _) := by
    refine ⟨isInertEdge_of_isEquivalenceEdge (isEquivalenceEdge_pullback _ h), ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact isInertEdge_id_iff.2 (forall_edge_of_discreteConeLeg (X := inertBase)
      (leg_inertCone_mem N) _)
  rw [Category.assoc] at h₂ ⊢
  rw [Category.assoc]
  exact isInertPair_last_iff_long _ h₂

private theorem specifiedCone_constant
    {Φ : (family FinitePointed.nerve.{u}).left ⟶ FinitePointed.nerve.{u}} (S : BlockSum Φ)
    (N : FinitePointed.{u})
    (s : SmashPattern.shape (ULift.{u} (Fin N.arity)) ⟶ pullback (snd Y _) (inertCone N))
    (hs : s ≫ pullback.snd _ _ = 𝟙 _)
    (hs' : ∀ e, IsCocartesianEdge (pullback.snd (snd Y _) (inertCone N)) (e ≫ s)) :
    SmashPattern.SpecifiedCone (s ≫ pullback.fst _ _ ≫ constant Y ≫ (map q).left ≫ Φ) := by
  let c := s ≫ pullback.fst _ _ ≫ constant Y
  have hc : c ≫ (family Y).hom = inertCone N := by
    rw [Category.assoc, Category.assoc, constant_comp_hom, pullback.condition, reassoc_of% hs]
  have h := S.specifiedCone q N c hc fun i ↦ ?_
  · simpa only [c, Category.assoc] using h
  obtain ⟨M, N', α, hα, hi⟩ := leg_inertCone_mem N i
  have he : (discreteConeLeg i ≫ c) ≫ (family Y).hom =
      HigherToposTheory.NerveSimplices.edge α := by
    rw [Category.assoc, hc, hα]
    rfl
  refine ⟨⟨M, N', α, he, hi⟩, isCocartesianEdge_of_components hi _ he fun g hg ↦ ?_⟩
  have hk : discreteConeLeg i ≫ c = ((discreteConeLeg i ≫ s) ≫ pullback.fst _ _) ≫ constant Y := by
    simp only [c, Category.assoc]
  rw [component_congr hk rfl, component_constant]
  exact isEquivalenceEdge_pullback _ (hs' _)

/-- The right adjoint of the functor that sends an ∞-preoperad to its product with an ∞-operad `Y`,
formed over a block sum `Φ`, sends ∞-operads to ∞-operads. -/
theorem isMarkedOperad_constantRightFunctor
    {Φ : (family FinitePointed.nerve.{u}).left ⟶ FinitePointed.nerve.{u}} (S : BlockSum Φ)
    {O : MarkedOver inertEdges.{u}} (hO : IsMarkedOperad O) :
    IsMarkedOperad ((correspondenceRightFunctor (constantFamilyProjection q)
      (constantFamilyMap q ≫ inertFamilySum q S)).obj O) := by
  have : (naturalPreoperad q).obj.left.obj.Quasicategory := ‹Y.Quasicategory›
  have hπ : IsCartesianFibration (constantFamilyProjection q).hom := isCartesianFibration_snd _
  have hm := mem_marked_iff (q := q)
  refine isMarkedOperad_correspondenceRightFunctor _ _ hπ.isCategoricalFibration
    (HigherAlgebra.Module.isFlat_of_isCartesianFibration hπ) (fun e he ↦ ?_) (fun σ h₂ h₀ ↦ ?_)
    (fun e _ ↦ ?_) (fun N ↦ ?_) (fun N s hs hs' ↦ ?_) (fun σ h h₀ h₂ ↦ ?_) (fun N σ h₂ h₀ ↦ ?_) hO
  · exact (hm e).2 ⟨isInertEdge_of_isEquivalenceEdge (comp_functor he (fst Y _)),
      isInertEdge_of_isEquivalenceEdge (comp_functor he (snd Y _))⟩
  · exact (hm _).2 ((isInertPair_last_iff_long σ ((hm _).1 h₂)).1 ((hm _).1 h₀))
  · exact HigherToposTheory.isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hπ
  · exact (HigherToposTheory.isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback (snd Y _) (inertCone N))
        ((HigherToposTheory.isCocartesianFibration_iff_shared _).1
          (isCocartesianFibration_productProjection _ _)))
  · exact specifiedCone_constant S N s hs hs'
  · exact (hm _).trans ((isInertPair_first_iff_long σ
      (isEquivalenceEdge_fst (hπ.isCartesianEdge_of_isLocallyCartesianEdge h))
      (isInertEdge_id_iff.2 h₀) (isInertEdge_of_isEquivalenceEdge h₂)).trans (hm _).symm)
  · exact (hm _).trans ((isInertPair_pullback N σ h₂).trans (hm _).symm)

end HigherAlgebra.Operad.CoproductDiagrams
