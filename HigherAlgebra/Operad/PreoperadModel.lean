module

public import HigherAlgebra.MarkedSimplicialSet.TensorCotensor
public import HigherAlgebra.Operad.InertCones
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Appendix.TerminalExtension
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.SimplicialCategory.Recognition
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# The model structure for ∞-operads

The category `MarkedOver inertEdges` consists of the marked simplicial sets over `N(Fin∗)` whose
marked edges have inert image. Every ∞-operad gives an object, in which the marked edges are the
inert edges, that is, the coCartesian edges over inert morphisms. The predicate `IsMarkedOperad`
describes these objects.

The main result `exists_modelCategory` is a left proper combinatorial simplicial model structure
with the following properties.

* The cofibrations are the monomorphisms of simplicial sets.
* The weak equivalences are the maps that induce weak homotopy equivalences on the mapping spaces
  into all ∞-operads.
* The fibrant objects are the ∞-operads, and a map from `X` to an ∞-operad is a fibration if and
  only if `X` is an ∞-operad and the map is a categorical fibration.

We apply the recognition theorem `LocalizationData.exists_modelCategory` to the following class of
maps. It consists of a set of left marked anodyne maps that detects lifting, and for each finite
pointed set `N` of the maps that express that marked cones over `inertCone N` are relative limits
and that they can be lifted. By the results on `inertCone N` the local objects are exactly the
∞-operads. It remains to show that the maps in the class are local equivalences. This means that
their pushout tensors with the inclusions `∂Δ[n] ⟶ Δ[n]` lift against all ∞-operads `Z`, or that the
maps themselves lift against `Z ^ Δ[n] ⟶ Z ^ ∂Δ[n]`. For the maps that lift marked cones this is
`liftsMarkedCones_inertCone_of_isLocal`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory (IsCombinatorialModelCategory IsLeftProper IsSimplicialModelCategory
  simplicialGeometricWeakEquivalences trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherToposTheory.TerminalExtension (hasLiftingProperty_iff_of_isTerminal)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Operad

/-- An object of `MarkedOver inertEdges` is a marked ∞-operad if its map to `N(Fin∗)` is an
∞-operad and its marked edges are the inert edges. -/
def IsMarkedOperad (Z : MarkedOver inertEdges.{u}) : Prop :=
  ∃ _ : Z.obj.left.obj.Quasicategory, IsInfinityOperad Z.obj.hom.hom ∧
    Z.obj.left.marked = {e | IsInertEdge Z.obj.hom.hom e}

/-! ### The maps that detect ∞-operads -/

/-- For each finite pointed set `N` the maps for relative limits and for the lifting of marked cones
over `inertCone N`. -/
private noncomputable def coneFamily (N : FinitePointed.{u}) :
    MorphismProperty (MarkedOver inertEdges.{u}) :=
  limitMaps (inertCone N) const_mem_inertEdges (leg_inertCone_mem N) ⊔
    coneMaps (inertCone N) const_mem_inertEdges (leg_inertCone_mem N)

private theorem isSmall_sup {C : Type*} [Category* C] (P Q : MorphismProperty C) [IsSmall.{u} P]
    [IsSmall.{u} Q] : IsSmall.{u} (P ⊔ Q) :=
  ⟨(inferInstance : Small.{u} (P.toSet ∪ Q.toSet : Set _))⟩

private theorem isSmall_coneFamily (N : FinitePointed.{u}) : IsSmall.{u} (coneFamily N) :=
  isSmall_sup _ _

private theorem coneFamily_le_cofibrations (N : FinitePointed.{u}) :
    coneFamily N ≤ MarkedOver.cofibrations inertEdges :=
  sup_le (limitMaps_le_cofibrations _ _ _) (coneMaps_le_cofibrations _ _ _)

private theorem iSup_coneFamily_rlp_iff {X Y : MarkedOver inertEdges.{u}} (F : X ⟶ Y) :
    (⨆ N, coneFamily N).rlp F ↔
      (∀ N, HasMarkedLimits (inertCone N) F) ∧ ∀ N, LiftsMarkedCones (inertCone N) F := by
  simp_rw [← limitMaps_rlp_iff _ const_mem_inertEdges (leg_inertCone_mem _),
    ← coneMaps_rlp_iff _ const_mem_inertEdges (leg_inertCone_mem _), ← forall_and]
  constructor
  · intro h N
    exact ⟨fun _ _ i hi ↦ h i ((le_iSup coneFamily N) _ (Or.inl hi)),
      fun _ _ i hi ↦ h i ((le_iSup coneFamily N) _ (Or.inr hi))⟩
  · intro h A B i hi
    obtain ⟨N, hi | hi⟩ := (iSup_iff _ _).1 hi
    · exact (h N).1 i hi
    · exact (h N).2 i hi

section

variable [HasTerminal (MarkedOver inertEdges.{u})]

/-- The local objects are the marked ∞-operads. -/
private theorem isMarkedOperad_iff {Z : MarkedOver inertEdges.{u}} : IsMarkedOperad Z ↔
    IsLocal (leftMarkedAnodyneOver inertEdges) Z ∧
      (∀ N, HasMarkedLimits (inertCone N) ((isTerminalBase const_mem_inertEdges).from Z)) ∧
        ∀ N, LiftsMarkedCones (inertCone N) ((isTerminalBase const_mem_inertEdges).from Z) := by
  rw [isLocal_leftMarkedAnodyneOver_iff_hasInertLifts]
  constructor
  · rintro ⟨_, ⟨h₁, h₂, h₃⟩, hm⟩
    have : InnerFibration Z.obj.hom.hom :=
      (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
    exact ⟨⟨this, hm, h₁⟩, (hasMarkedLimits_inertCone_iff hm).2 h₂,
      (liftsMarkedCones_inertCone_iff hm).2 h₃⟩
  · rintro ⟨⟨h, hm, h₁⟩, h₂, h₃⟩
    have := quasicategory_of_innerFibration Z.obj.hom.hom
    exact ⟨this, ⟨h₁, (hasMarkedLimits_inertCone_iff hm).1 h₂,
      (liftsMarkedCones_inertCone_iff hm).1 h₃⟩, hm⟩

variable {G : MorphismProperty (MarkedOver inertEdges.{u})}
  (hG : G.rlp = (leftMarkedAnodyneOver inertEdges).rlp)

include hG in
private theorem isLocal_iff {Z : MarkedOver inertEdges.{u}} :
    IsLocal (G ⊔ ⨆ N, coneFamily N) Z ↔ IsMarkedOperad Z := by
  rw [isMarkedOperad_iff, ← iSup_coneFamily_rlp_iff, IsLocal, IsLocal, ← hG]
  have h : (⨆ N, coneFamily N).rlp (terminal.from Z) ↔
      (⨆ N, coneFamily N).rlp ((isTerminalBase const_mem_inertEdges).from Z) :=
    forall₃_congr fun _ _ i ↦ imp_congr_right fun _ ↦
      hasLiftingProperty_iff_of_isTerminal i _ _ terminalIsTerminal
        (isTerminalBase const_mem_inertEdges)
  rw [← h]
  exact ⟨fun H ↦ ⟨fun _ _ i hi ↦ H i (Or.inl hi), fun _ _ i hi ↦ H i (Or.inr hi)⟩,
    fun H _ _ i hi ↦ hi.elim (H.1 i) (H.2 i)⟩

variable [HasFiniteColimits (MarkedOver inertEdges.{u})]
  [HasFiniteLimits (MarkedOver inertEdges.{u})]

/-- The pushout tensors of the maps in `coneFamily N` with the inclusions `∂Δ[n] ⟶ Δ[n]` lift
against marked ∞-operads. -/
private theorem hasLiftingProperty_pushoutTensor_coneFamily {Z : MarkedOver inertEdges.{u}}
    (hZ : IsMarkedOperad Z) (N : FinitePointed.{u}) (n : ℕ) {A B : MarkedOver inertEdges.{u}}
    (i : A ⟶ B) (hi : coneFamily N i) : HasLiftingProperty
      (pushoutTensor (tensorCotensor const_mem_inertEdges) i (boundary.{u} n).ι)
      (terminal.from Z) := by
  obtain ⟨h₁, h₂, h₃⟩ := isMarkedOperad_iff.1 hZ
  rcases hi with hi | hi
  · exact hasLiftingProperty_pushoutTensor_limitMaps _ _ (leg_inertCone_mem N) h₁ (h₂ N) n i hi
  · rw [hasLiftingProperty_pushoutTensor_iff]
    refine (coneMaps_rlp_iff _ const_mem_inertEdges (leg_inertCone_mem N) _).2 ?_ i hi
    have l₁ := isLocal_cotensor const_mem_inertEdges h₁ Δ[n]
    have l₂ := isLocal_cotensor const_mem_inertEdges h₁ (boundary.{u} n)
    obtain ⟨j₁, m₁, -⟩ := isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.1 l₁
    obtain ⟨j₂, m₂, -⟩ := isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.1 l₂
    have := quasicategory_of_innerFibration (cotensor const_mem_inertEdges Δ[n] Z).obj.hom.hom
    have := quasicategory_of_innerFibration
      (cotensor const_mem_inertEdges (boundary.{u} n) Z).obj.hom.hom
    refine liftsMarkedCones_inertCone_of_isLocal l₁ l₂ _
      (leftMarkedAnodyneOver_rlp_cotensorMap _ h₁ _)
      ((hasMarkedLimits_inertCone_iff m₂).1 fun M ↦ hasMarkedLimits_cotensor_boundary _ _
        (leg_inertCone_mem M) h₁ (h₂ M) n)
      ((liftsMarkedCones_inertCone_iff m₁).1 fun M ↦ ?_) N
    refine (coneMaps_rlp_iff _ const_mem_inertEdges (leg_inertCone_mem M) _).1 fun _ _ k hk ↦ ?_
    rw [← hasLiftingProperty_iff_of_isTerminal _ _ _ terminalIsTerminal
      (isTerminalBase const_mem_inertEdges)]
    refine hasLiftingProperty_cotensor_stdSimplex _ h₁ k (coneMaps_le_cofibrations _ _ _ k hk) ?_ n
    rw [hasLiftingProperty_iff_of_isTerminal _ _ _ terminalIsTerminal
      (isTerminalBase const_mem_inertEdges)]
    exact (coneMaps_rlp_iff _ const_mem_inertEdges (leg_inertCone_mem M) _).2 (h₃ M) k hk

include hG in
private theorem localizationData (hG' : G ≤ leftMarkedAnodyneOver inertEdges) :
    LocalizationData (tensorCotensor const_mem_inertEdges) (MarkedOver.cofibrations inertEdges)
      (G ⊔ ⨆ N, coneFamily N) where
  le := by
    refine le_inf (sup_le (hG'.trans leftMarkedAnodyneOver_le_cofibrations)
      (iSup_le coneFamily_le_cofibrations)) fun A B i hi Z hZ ↦ ?_
    rw [isLocal_iff hG] at hZ
    refine HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations ?_
    rintro _ _ _ ⟨n⟩
    rw [← pushoutTensor_hasLift_iff_precomp (tensorCotensor const_mem_inertEdges)]
    rcases hi with hi | hi
    · exact (isMarkedOperad_iff.1 hZ).1 _
        (leftMarkedAnodyneOver_pushoutObjObj const_mem_inertEdges (hG' i hi) _)
    · obtain ⟨N, hi⟩ := (iSup_iff _ _).1 hi
      exact hasLiftingProperty_pushoutTensor_coneFamily hZ N n i hi
  fibration_precomp i hi Z hZ := fibration_precomp const_mem_inertEdges
    (isMarkedOperad_iff.1 ((isLocal_iff hG).1 hZ)).1 i hi
  pushoutTensor_mem i j hi hj := cofibrations_pushoutObjObj const_mem_inertEdges hi _
  initial_mem := cofibrations_initial const_mem_inertEdges
  eq_rlp_llp := by
    have := isLocallyPresentable const_mem_inertEdges.{u}
    obtain ⟨I, _, hI⟩ := exists_cofibrations_eq_weakSaturation const_mem_inertEdges.{u}
    rw [hI, HigherToposTheory.rlp_weakSaturation,
      HigherToposTheory.weakSaturation_eq_llp_rlp_of_isLocallyPresentable]

end

/-- The category of marked simplicial sets over `N(Fin∗)` whose marked edges have inert image has a
left proper combinatorial simplicial model structure. The cofibrations are the monomorphisms of
simplicial sets, and the weak equivalences are the maps that induce weak homotopy equivalences on
the mapping spaces into all marked ∞-operads. The fibrant objects are the marked ∞-operads. A map
from `X` to a marked ∞-operad is a fibration if and only if `X` is a marked ∞-operad and the map is
a categorical fibration. -/
theorem exists_modelCategory : ∃ M : ModelCategory (MarkedOver inertEdges.{u}), letI := M
    cofibrations (MarkedOver inertEdges.{u}) = MarkedOver.cofibrations inertEdges ∧
      (∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
        ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z)) ∧
      IsLeftProper (MarkedOver inertEdges.{u}) ∧
      IsCombinatorialModelCategory.{u} (MarkedOver inertEdges.{u}) ∧
      IsSimplicialModelCategory.{u} (MarkedOver inertEdges.{u}) ∧
      (∀ Z : MarkedOver inertEdges.{u}, IsFibrant Z ↔ IsMarkedOperad Z) ∧
      ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (F : X ⟶ Y), IsMarkedOperad Y →
        (Fibration F ↔ IsMarkedOperad X ∧ IsCategoricalFibration F.hom.left.hom) := by
  have := isLocallyPresentable const_mem_inertEdges.{u}
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u}
    (C := MarkedOver inertEdges.{u})
  have : HasFiniteLimits (MarkedOver inertEdges.{u}) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (MarkedOver inertEdges.{u}) :=
    hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  obtain ⟨I, _, hI⟩ := exists_cofibrations_eq_weakSaturation const_mem_inertEdges.{u}
  obtain ⟨G, _, hG', hG⟩ := exists_generators_leftMarkedAnodyneOver inertEdges.{u}
  have := isSmall_coneFamily.{u}
  have := small_self.{u} FinitePointed.{u}
  have : IsSmall.{u} (G ⊔ ⨆ N, coneFamily N) := isSmall_sup _ _
  have H := localizationData hG hG'
  obtain ⟨M, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := H.exists_modelCategory I hI
  let := M
  have hf (Z : MarkedOver inertEdges.{u}) : IsFibrant Z ↔ IsMarkedOperad Z :=
    (h₇ Z).trans (isLocal_iff hG)
  refine ⟨M, h₂, fun X Y f ↦ ?_, h₁, h₅, ⟨_, h₆⟩, hf, fun X Y F hY ↦ ?_⟩
  · rw [weakEquivalence_iff, h₃]
    exact forall_congr' fun Z ↦ imp_congr_left (isLocal_iff hG)
  · have hl {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) := (isMarkedOperad_iff.1 hZ).1
    constructor
    · intro hF
      have : IsFibrant Y := (hf Y).2 hY
      have hX := (hf X).1 (isFibrant_of_fibration F)
      refine ⟨hX, (leftMarkedAnodyneOver_rlp_iff_isCategoricalFibration const_mem_inertEdges
        mem_inertEdges_of_invStruct (hl hX) (hl hY) F).1 ?_⟩
      rw [fibration_iff, h₄] at hF
      rw [← hG]
      exact fun _ _ i hi ↦ hF i (H.le i (Or.inl hi))
    · rintro ⟨hX, hF⟩
      rw [fibration_iff, h₄]
      exact H.rlp_of_isLocal ((isLocal_iff hG).2 hX) ((isLocal_iff hG).2 hY) F fun i j ↦
        hasLiftingProperty_pushoutTensor_of_anodyneExtensions const_mem_inertEdges (hl hX) (hl hY) F
          ((leftMarkedAnodyneOver_rlp_iff_isCategoricalFibration const_mem_inertEdges
            mem_inertEdges_of_invStruct (hl hX) (hl hY) F).2 hF) i j

end HigherAlgebra.Operad
