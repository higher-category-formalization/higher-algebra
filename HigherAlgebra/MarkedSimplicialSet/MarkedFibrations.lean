module

public import HigherAlgebra.MarkedSimplicialSet.TensorCotensor
public import HigherAlgebra.SimplicialCategory.LocalEquivalences
public import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
public import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyneOver
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
import HigherAlgebra.Presentable.CatInfinityPresentable
import HigherToposTheory.Chapter4.NecklaceColimit
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherAlgebra.MarkedSimplicialSet.ConstantCategoricalPattern
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.SimplicialCategory.Recognition

/-!
# A model structure on marked simplicial sets over a base

Let `T` be a set of edges of a simplicial set `S` that contains the degenerate edges. The category
`MarkedOver T` consists of the marked simplicial sets over `S` whose marked edges have image in `T`.
It has a combinatorial simplicial model structure in which the cofibrations are the monomorphisms of
simplicial sets and the fibrant objects are the objects that are local for the left marked anodyne
maps (`exists_modelCategory`). These are the inner fibrations with coCartesian lifts of the edges in
`T`, in which the marked edges are the coCartesian edges over `T`.

The model structure for ∞-preoperads (`HigherAlgebra.Operad.exists_modelCategory`) is constructed in
the same way for the inert edges of finite pointed sets, but it localizes also at a family of cones,
so it is not a special case of this one. If `T` consists of all edges, then the dual statement for
Cartesian fibrations is
`HigherToposTheory.MarkedSSet.exists_leftProper_combinatorialCartesianModelCategory`.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialCategory HomotopicalAlgebra
open Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsCombinatorialModelCategory
  IsLocallyCocartesianEdge IsSimplicialModelCategory
  bifibrantSimplicialCategory isCocartesianFibration_iff_exists_isCocartesianEdge
  isCocartesianFibration_of_isPullback simplicialGeometricWeakEquivalences simplicialNerveFunctor
  trivialKanFibrations)
open HigherAlgebra.Presentable HigherAlgebra.Quasicategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

private theorem isLocal_iff [HasTerminal (MarkedOver T)] {G : MorphismProperty (MarkedOver T)}
    (hG : G.rlp = (leftMarkedAnodyneOver T).rlp) {Z : MarkedOver T} :
    IsLocal G Z ↔ IsLocal (leftMarkedAnodyneOver T) Z := by
  rw [IsLocal, IsLocal, hG]

private theorem localizationData [HasTerminal (MarkedOver T)] [HasFiniteColimits (MarkedOver T)]
    [HasFiniteLimits (MarkedOver T)] (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T)
    {G : MorphismProperty (MarkedOver T)} (hG : G.rlp = (leftMarkedAnodyneOver T).rlp)
    (hG' : G ≤ leftMarkedAnodyneOver T) :
    LocalizationData (tensorCotensor hT) (MarkedOver.cofibrations T) G where
  le := by
    refine le_inf (hG'.trans leftMarkedAnodyneOver_le_cofibrations) fun A B i hi Z hZ ↦ ?_
    rw [isLocal_iff hG] at hZ
    refine HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations ?_
    rintro _ _ _ ⟨n⟩
    rw [← pushoutTensor_hasLift_iff_precomp (tensorCotensor hT)]
    exact hZ _ (leftMarkedAnodyneOver_pushoutObjObj hT (hG' i hi) _)
  fibration_precomp i hi Z hZ := fibration_precomp hT ((isLocal_iff hG).1 hZ) i hi
  pushoutTensor_mem i j hi hj := cofibrations_pushoutObjObj hT hi _
  initial_mem := cofibrations_initial hT
  eq_rlp_llp := by
    have := isLocallyPresentable hT
    obtain ⟨I, _, hI⟩ := exists_cofibrations_eq_weakSaturation hT
    rw [hI, HigherToposTheory.rlp_weakSaturation,
      HigherToposTheory.weakSaturation_eq_llp_rlp_of_isLocallyPresentable]

/-- An object of `MarkedOver T` is a marked fibration if its structure map is an inner fibration
that has coCartesian lifts of the edges in `T`, and its marked edges are the coCartesian edges over
the edges in `T`. If `T` consists of all edges, then this is the condition
`HigherAlgebra.HasCocartesianMarking` for all edges and all 2-simplices, see
`isMarkedFibration_univ_iff`. -/
@[expose]
def IsMarkedFibration (Z : MarkedOver T) : Prop :=
  InnerFibration Z.obj.hom.hom ∧
    Z.obj.left.marked = {e | e ≫ Z.obj.hom.hom ∈ T ∧ IsCocartesianEdge Z.obj.hom.hom e} ∧
    ∀ (x : (Δ[0] : SSet.{u}) ⟶ Z.obj.left.obj), ∀ e ∈ T,
      stdSimplex.δ 1 ≫ e = x ≫ Z.obj.hom.hom →
        ∃ e' ∈ Z.obj.left.marked, stdSimplex.δ 1 ≫ e' = x ∧ e' ≫ Z.obj.hom.hom = e

/-- If all edges of `S` are allowed, then the marked fibrations are the objects with a coCartesian
marking for all edges and all 2-simplices of `S`. -/
theorem isMarkedFibration_univ_iff {Z : MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))} :
    IsMarkedFibration Z ↔ HasCocartesianMarking Set.univ Set.univ Z.obj := by
  have key (hf : IsCocartesianFibration Z.obj.hom.hom) (e : (Δ[1] : SSet.{u}) ⟶ Z.obj.left.obj) :
      IsLocallyCocartesianEdge Z.obj.hom.hom e ↔ IsCocartesianEdge Z.obj.hom.hom e :=
    ⟨isCocartesianEdge_of_isLocallyCocartesianEdge hf, fun h ↦ h.isLocallyCocartesianEdge⟩
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hf := (isCocartesianFibration_iff_exists_isCocartesianEdge _).2 ⟨h₁, fun e x hx ↦
      have ⟨e', he, h⟩ := h₃ x e trivial hx.symm
      ⟨e', h.1, h.2, (h₂ ▸ he).2⟩⟩
    have hp {B : SSet.{u}} (b : B ⟶ S) : IsCocartesianFibration (pullback.snd Z.obj.hom.hom b) :=
      isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ b) hf
    refine ⟨h₁, fun e _ ↦ hp e, fun e ↦ ?_, fun e he σ _ w ↦
      .of_isLocallyCocartesianEdge (hp σ) w (h₂ ▸ he).2.isLocallyCocartesianEdge⟩
    rw [h₂, isCocartesianEdgeOver_id_iff, key hf]
    rfl
  · intro h
    have hf := h.isCocartesianFibration
    have hm : Z.obj.left.marked = _ := h.marked_eq
    simp only [key hf] at hm
    refine ⟨h.1, hm, fun x e _ hx ↦ ?_⟩
    obtain ⟨e', h₁, h₂, he⟩ :=
      ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hf).2 e x hx.symm
    exact ⟨e', hm ▸ ⟨trivial, he⟩, h₁, h₂⟩

/-- The marked fibrations are the objects that are local for the left marked anodyne maps. This is
`isLocal_leftMarkedAnodyneOver_iff_isCocartesianEdge` in terms of `IsMarkedFibration`. -/
theorem isMarkedFibration_iff_isLocal [HasTerminal (MarkedOver T)]
    (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) {Z : MarkedOver T} :
    IsMarkedFibration Z ↔ IsLocal (leftMarkedAnodyneOver T) Z :=
  (isLocal_leftMarkedAnodyneOver_iff_isCocartesianEdge hT).symm

/-- If `T` contains the degenerate edges, then `MarkedOver T` has a terminal object. -/
theorem hasTerminal_markedOver (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) :
    HasTerminal (MarkedOver T) :=
  (isTerminalBase hT).hasTerminal

/-- Let `T` contain the degenerate edges of `S`. The category of marked simplicial sets over `S`
whose marked edges have image in `T` has a combinatorial simplicial model structure. The
cofibrations are the monomorphisms of simplicial sets, the fibrant objects are the marked
fibrations, and the weak equivalences are the maps that induce weak homotopy equivalences on the
mapping spaces into all marked fibrations. -/
theorem exists_modelCategory (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) :
    ∃ M : ModelCategory (MarkedOver T), letI := M
      HomotopicalAlgebra.cofibrations (MarkedOver T) = MarkedOver.cofibrations T ∧
        IsCombinatorialModelCategory.{u} (MarkedOver T) ∧
        IsSimplicialModelCategory.{u} (MarkedOver T) ∧
        (∀ Z : MarkedOver T, IsFibrant Z ↔ IsMarkedFibration Z) ∧
        ∀ ⦃X Y : MarkedOver T⦄ (f : X ⟶ Y), WeakEquivalence f ↔
          ∀ Z, IsMarkedFibration Z → simplicialGeometricWeakEquivalences (precomp f Z) := by
  have := hasTerminal_markedOver hT
  have := isLocallyPresentable hT
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := MarkedOver T)
  have : HasFiniteLimits (MarkedOver T) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (MarkedOver T) := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  obtain ⟨I, _, hI⟩ := exists_cofibrations_eq_weakSaturation hT
  obtain ⟨G, _, hG', hG⟩ := exists_generators_leftMarkedAnodyneOver T
  obtain ⟨M, -, h₂, h₃, -, h₅, h₆, h₇⟩ := (localizationData hT hG hG').exists_modelCategory I hI
  have hl (Z : MarkedOver T) : IsLocal G Z ↔ IsMarkedFibration Z :=
    (isLocal_iff hG).trans (isMarkedFibration_iff_isLocal hT).symm
  refine ⟨M, h₂, h₅, ⟨_, h₆⟩, fun Z ↦ (h₇ Z).trans (hl Z), fun X Y f ↦ ?_⟩
  rw [weakEquivalence_iff, h₃]
  exact forall_congr' fun Z ↦ imp_congr_left (hl Z)

/-- Every object maps to a marked fibration by a monomorphism that induces weak homotopy
equivalences on the mapping spaces into all marked fibrations. -/
theorem exists_replacement (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) (X : MarkedOver T) :
    ∃ (Z : MarkedOver T) (i : X ⟶ Z), IsMarkedFibration Z ∧ Mono i.hom.left.hom ∧
      ∀ W, IsMarkedFibration W → simplicialGeometricWeakEquivalences (precomp i W) := by
  obtain ⟨M, hC, -, -, hF, hW⟩ := exists_modelCategory hT
  let F := MorphismProperty.factorizationData (trivialCofibrations (MarkedOver T))
    (fibrations (MarkedOver T)) (terminal.from X)
  have h₁ : WeakEquivalence F.i := (weakEquivalence_iff _).2 F.hi.2
  have h₂ : MarkedOver.cofibrations T F.i := hC ▸ F.hi.1
  refine ⟨F.Z, F.i, (hF _).1 ?_, h₂, (hW _).1 h₁⟩
  have : Fibration F.p := (fibration_iff _).2 F.hp
  exact (isFibrant_iff_of_isTerminal F.p terminalIsTerminal).2 this

variable (T) in
/-- The marked fibrations over `S` for the set `T` of edges. -/
abbrev MarkedFibration : Type (u + 1) := {Z : MarkedOver T // IsMarkedFibration Z}

namespace MarkedFibration

/-- The mapping spaces of marked fibrations are the mapping spaces of `MarkedOver T`. -/
noncomputable instance : EnrichedCategory SSet.{u} (MarkedFibration T) where
  Hom Z W := Z.1 ⟶[SSet.{u}] W.1
  id Z := eId SSet.{u} Z.1
  comp Z W V := eComp SSet.{u} Z.1 W.1 V.1
  id_comp Z W := e_id_comp SSet.{u} Z.1 W.1
  comp_id Z W := e_comp_id SSet.{u} Z.1 W.1
  assoc Z W V U := e_assoc SSet.{u} Z.1 W.1 V.1 U.1

variable (T) in
/-- The simplicial category of marked fibrations. Its mapping spaces are lifted to the universe of
its objects. -/
noncomputable abbrev simplicialCategory : HigherToposTheory.SmallSimplicialCategory.{u + 1} :=
  HigherToposTheory.simplicialEnrichmentULift.{u, u + 1} (MarkedFibration T)

/-- The mapping spaces into a marked fibration are Kan complexes. -/
theorem kanComplex_hom_markedOver (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) (X : MarkedOver T)
    (Z : MarkedFibration T) : (X ⟶[SSet.{u}] Z.1).KanComplex := by
  have := hasTerminal_markedOver hT
  have := isLocallyPresentable hT
  have := HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable.{u} (C := MarkedOver T)
  have : HasFiniteLimits (MarkedOver T) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (MarkedOver T) := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  exact kanComplex_mapping hT X ((isMarkedFibration_iff_isLocal hT).1 Z.2)

/-- The mapping spaces of the simplicial category of marked fibrations are Kan complexes. -/
theorem kanComplex_hom (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) (Z W : simplicialCategory T) :
    (Z ⟶[SSet.{u + 1}] W).KanComplex :=
  (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2
    (kanComplex_hom_markedOver hT (show MarkedFibration T from Z).1 W)

/-- The coherent nerve of the simplicial category of marked fibrations is an ∞-category. -/
theorem quasicategory_nerve (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) :
    (simplicialNerveFunctor.obj (simplicialCategory T)).Quasicategory :=
  @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (simplicialCategory T)) _ _
    (kanComplex_hom hT)

/-- The coherent nerve of the simplicial category of marked fibrations is presentable. -/
theorem isPresentableQuasicategory_nerve (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) :
    HigherToposTheory.IsPresentableQuasicategory.{u, u + 1}
      (simplicialNerveFunctor.obj (simplicialCategory T)) := by
  obtain ⟨M, hC, hcomb, hsimp, hF, -⟩ := exists_modelCategory hT
  have b (Z : MarkedFibration T) : IsCofibrant Z.1 ∧ IsFibrant Z.1 :=
    ⟨by rw [isCofibrant_iff, cofibration_iff, hC]; exact cofibrations_initial hT _, (hF _).2 Z.2⟩
  let F : simplicialCategory T ⟶ bifibrantSimplicialCategory.{u, u + 1, u, 0} (MarkedOver T) :=
    ⟨fun Z ↦ ⟨⟨Z.1, b Z⟩⟩, fun _ _ ↦ 𝟙 _, fun _ ↦ Category.comp_id _,
      fun _ _ _ ↦ (Category.comp_id _).trans
        ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm⟩
  have : ∀ Z W, IsIso (F.map Z W) := fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _))
  have : IsIso F := HigherToposTheory.isIso_of_bijective_obj F
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun Z ↦ Z.down.obj) h),
      fun Z ↦ ⟨⟨Z.down.obj, (hF _).1 Z.down.property.2⟩, rfl⟩⟩
  let e := simplicialNerveFunctor.mapIso (asIso F).symm
  have := quasicategory_nerve hT
  have := HigherToposTheory.quasicategory_of_iso e
  have h := isPresentableQuasicategory_nerve_bifibrantSimplicialCategory hcomb hsimp
  exact isPresentableQuasicategory_of_iso e h

end MarkedFibration

end HigherAlgebra.MarkedOver
