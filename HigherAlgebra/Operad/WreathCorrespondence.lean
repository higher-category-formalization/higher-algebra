module

public import HigherAlgebra.Operad.BlockSum
public import HigherAlgebra.Operad.OperadCorrespondence
import HigherAlgebra.Fibrations.CocartesianEdgesOver
import HigherAlgebra.MarkedSimplicialSet.DiscreteConeEdges
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import HigherAlgebra.Module.PushforwardRestriction
import HigherAlgebra.Operad.FinalObjects
import HigherToposTheory.Chapter2.FibrationClasses

/-!
# The correspondence of a wreath product

Let `q : Y ⟶ N(Fin⁎)` be an ∞-operad and let `Φ` be a map from the family of diagrams in `N(Fin⁎)`
to `N(Fin⁎)` that is given by block sums. The family of diagrams in `Y`, with the edges with inert
components marked, has two maps to `N(Fin⁎)`: the projection, and the map that sends a diagram to
the block sum of its images in `N(Fin⁎)`. Pullback along the first and composition with the second
map is the functor that sends an ∞-preoperad `X` to the wreath product of `X` and `Y`. We show that
its right adjoint sends ∞-operads to ∞-operads (`isMarkedOperad_wreathRightFunctor`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherAlgebra.MarkedOver HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherAlgebra.Module.OperadicModuleTildeAlgebras (isInertEdge_of_isEquivalenceEdge)
open HigherToposTheory (IsCartesianFibration IsCocartesianEdge IsCocartesianFibration
  IsEquivalenceEdge MarkedSSet MarkedSSetOver)
open HigherToposTheory.NerveSimplices (point edge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed (ChosenInput IsInert)
open FinitePointed.ChosenInput

variable {Y : SSet.{u}} [Y.Quasicategory] (q : Y ⟶ FinitePointed.nerve.{u})

/-- Constant edges have inert components. -/
theorem hasInertComponents_const (x : (family Y).left _⦋0⦌) : HasInertComponents q (SSet.const x) :=
  hasInertComponents_of_isInertEdge
    (isInertEdge_of_isEquivalenceEdge (HigherToposTheory.isEquivalenceEdge_const x))

/-- The family of diagrams in `Y`, where the edges with inert components are marked. -/
@[expose] noncomputable def inertFamily : MarkedSSet.{u} where
  obj := (family Y).left
  marked := {e | HasInertComponents q e}
  const_mem := hasInertComponents_const q

/-- The projection of the family of diagrams. -/
@[expose] noncomputable def inertFamilyProjection : inertFamily q ⟶ inertBase.{u} :=
  ⟨(family Y).hom, fun he ↦ he.1⟩

variable {Φ : (family FinitePointed.nerve.{u}).left ⟶ FinitePointed.nerve.{u}} (S : BlockSum Φ)

/-- The map that sends a diagram in `Y` to the block sum of its image in `N(Fin⁎)`. -/
@[expose] noncomputable def inertFamilySum : inertFamily q ⟶ inertBase.{u} :=
  ⟨(map q).left ≫ Φ, fun he ↦ S.comp_mem_inertEdges q he⟩

variable {q}

private theorem hasCocartesianMarking_family :
    HasCocartesianMarking inertEdges Set.univ (MarkedSSetOver.mk
      (⟨(family Y).left, {e | IsInertEdge (family Y).hom e}, fun x ↦
        isInertEdge_of_isEquivalenceEdge (HigherToposTheory.isEquivalenceEdge_const x)⟩ :
          MarkedSSet.{u}) (family Y).hom) := by
  have : InnerFibration (family Y).hom :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
  refine hasCocartesianMarking_univ _ (fun e ↦ Iff.rfl) fun x e ⟨M, N, α, he, hα⟩ hx ↦ ?_
  subst he
  obtain ⟨e', he', h, hc, -⟩ := exists_inert_lift hα x
    (hx.symm.trans (HigherToposTheory.NerveSimplices.edge_source α))
  exact ⟨e', ⟨⟨_, _, _, he', hα⟩, hc⟩, h, he'⟩

/-- A coCartesian edge of a base change of the family along a map `b` that sends edges to inert
edges is an inert edge of the family. -/
private theorem isInertEdge_of_pullback {B : SSet.{u}}
    (b : B ⟶ FinitePointed.nerve.{u}) {e : (Δ[1] : SSet.{u}) ⟶ pullback (family Y).hom b}
    (hb : (e ≫ pullback.snd _ _) ≫ b ∈ inertEdges)
    (he : IsCocartesianEdge (pullback.snd (family Y).hom b) e) :
    IsInertEdge (family Y).hom (e ≫ pullback.fst _ _) := by
  refine (hasCocartesianMarking_family.2.2.1 _).2 ⟨?_, (isCocartesianEdgeOver_id_iff _ _).2
    ((isCocartesianEdgeOver_fst_snd_iff _ _ _).2 he).isLocallyCocartesianEdge⟩
  change (e ≫ pullback.fst _ _) ≫ (family Y).hom ∈ inertEdges
  rwa [Category.assoc, pullback.condition, ← Category.assoc]

private instance (J : Type u) : (SmashPattern.shape J).Quasicategory :=
  LeanFormalizations.Quasicategories.quasicategory_simplicialJoin Δ[0] (nerve (Discrete J))

private theorem comp_inertCone_mem (N : FinitePointed.{u}) (e : (Δ[1] : SSet.{u}) ⟶
    SmashPattern.shape (ULift.{u} (Fin N.arity))) : e ≫ inertCone N ∈ inertEdges.{u} :=
  forall_edge_of_discreteConeLeg (X := inertBase) (leg_inertCone_mem N) e

include S in
private theorem specifiedCone_of_section (N : FinitePointed.{u})
    (s : SmashPattern.shape (ULift.{u} (Fin N.arity)) ⟶ pullback (family Y).hom (inertCone N))
    (hs : s ≫ pullback.snd _ _ = 𝟙 _)
    (hs' : ∀ e, IsCocartesianEdge (pullback.snd (family Y).hom (inertCone N)) (e ≫ s)) :
    SmashPattern.SpecifiedCone (s ≫ pullback.fst _ _ ≫ (map q).left ≫ Φ) := by
  rw [← Category.assoc]
  refine S.specifiedCone q N (s ≫ pullback.fst _ _) ?_ fun i ↦ ?_
  · rw [Category.assoc, pullback.condition, reassoc_of% hs]
  · rw [← Category.assoc]
    exact isInertEdge_of_pullback (inertCone N) (comp_inertCone_mem N _) (hs' _)

private theorem hasInertComponents_iff_of_cone (N : FinitePointed.{u})
    (σ : (Δ[2] : SSet.{u}) ⟶ pullback (family Y).hom (inertCone N))
    (h : IsCocartesianEdge (pullback.snd (family Y).hom (inertCone N)) (stdSimplex.δ 2 ≫ σ)) :
    HasInertComponents q ((stdSimplex.δ 0 ≫ σ) ≫ pullback.fst _ _) ↔
      HasInertComponents q ((stdSimplex.δ 1 ≫ σ) ≫ pullback.fst _ _) := by
  have h' := hasInertComponents_of_isInertEdge (q := q)
    (isInertEdge_of_pullback (inertCone N) (comp_inertCone_mem N _) h)
  rw [Category.assoc] at h' ⊢
  rw [Category.assoc]
  exact hasInertComponents_last_iff_long _ h'

/-- The right adjoint of the functor that sends an ∞-preoperad to its wreath product with an
∞-operad `Y` sends ∞-operads to ∞-operads. -/
theorem isMarkedOperad_wreathRightFunctor (hq : IsInfinityOperad q)
    {O : MarkedOver inertEdges.{u}} (hO : IsMarkedOperad O) :
    IsMarkedOperad ((correspondenceRightFunctor (inertFamilyProjection q)
      (inertFamilySum q S)).obj O) := by
  obtain ⟨c, -, hc⟩ := (finalObjectsOfOperad Y q hq).2
  have hπ : IsCartesianFibration (inertFamilyProjection q).hom := isCartesianFibration_family hc
  refine isMarkedOperad_correspondenceRightFunctor _ _ hπ.isCategoricalFibration
    (HigherAlgebra.Module.isFlat_of_isCartesianFibration hπ) (fun e he ↦ ?_) (fun σ h₂ h₀ ↦ ?_)
    (fun e _ ↦ ?_) (fun N ↦ ?_) (fun N s hs hs' ↦ ?_) (fun σ h h₀ h₂ ↦ ?_) (fun N σ h₂ h₀ ↦ ?_) hO
  · exact hasInertComponents_of_isInertEdge (isInertEdge_of_isEquivalenceEdge he)
  · exact (hasInertComponents_last_iff_long σ h₂).1 h₀
  · exact HigherToposTheory.isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hπ
  · exact hasCocartesianMarking_family.isCocartesianFibration_pullback_snd (inertCone N)
      (forall_edge_of_discreteConeLeg (X := inertBase) (leg_inertCone_mem N)) fun _ ↦ trivial
  · exact specifiedCone_of_section S N s hs hs'
  · refine hasInertComponents_first_iff_long hq σ (hπ.isCartesianEdge_of_isLocallyCartesianEdge h)
      h₀ ?_
    exact (isInertEdge_of_isEquivalenceEdge (p := 𝟙 _) h₂).1
  · exact hasInertComponents_iff_of_cone N σ h₂

end HigherAlgebra.Operad.CoproductDiagrams
