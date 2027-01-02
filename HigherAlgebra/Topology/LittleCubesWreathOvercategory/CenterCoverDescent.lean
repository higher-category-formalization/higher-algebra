module

public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.IntervalPartitionPoset
public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.SmallSimplicesEquiv
import all HigherAlgebra.FinitePointed.Active
import all HigherAlgebra.Nerve.PosetContractibility
import all HigherAlgebra.Quasicategory.OvercategoryPullback
import all HigherAlgebra.Quasicategory.SpannedCores
import all HigherAlgebra.SimplicialCategory.NerveLowSimplices
import all HigherAlgebra.SimplicialCategory.NerveMappingSpaces
import all HigherAlgebra.SimplicialSet.FibrationBaseChange
import all HigherAlgebra.Topology.ConfigurationSpace
import all HigherAlgebra.Topology.LittleCubesWreathOvercategory.RestrictedRepresentable
import all HigherAlgebra.Topology.LittleCubesWreathOvercategory.SingularRestriction
import all HigherAlgebra.Topology.LittleCubesWreathOvercategory.TopPresheafOver
import all HigherToposTheory.Chapter1.CoherentDiagramComparison
import all HigherToposTheory.Chapter1.CoherentSimplexHomSpaces
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.DiscreteNerves
import all HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter1.DiscreteTopologicalCategory
import all HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import all HigherToposTheory.Chapter1.NerveJoin
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter1.SimplicialOvercategories
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter1.StrictCoherentDiagrams
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.TopologicalNerve
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter2.CoherentNerveRightMapping
import all HigherToposTheory.Chapter2.NervePointSlicePostcomposition
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter2.OvercategoryRightFibration
import all HigherToposTheory.Chapter2.RelativeOvercategories
import all HigherToposTheory.Chapter4.FiberwiseLeftKanExtension
import all HigherToposTheory.Chapter4.TopologicalNerveUniverse
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all LeanFormalizations.Quasicategories.EnrichedOverNerve
import all LeanFormalizations.Quasicategories.NerveJoin
import all LeanFormalizations.Quasicategories.PointOvercategoryYoneda
import all LeanFormalizations.Quasicategories.SimplicialJoin
import all LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening
import all LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import HigherAlgebra.SimplicialCategory.TopologicalNerve
import HigherAlgebra.SimplicialSet.PresheafElements
import HigherAlgebra.Topology.LittleCubesWreathOvercategory.OpenCoverBorel
import HigherAlgebra.Topology.LittleCubesWreathOvercategory.RightFibrationGluing
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.EquivalenceCore
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter1.TopologicalEquivalences
import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter4.PointedMappingFibration
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter6.CartesianSectionColimitComparison
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.EdgeTransport
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Descent for open pieces of configuration spaces

For the interval-partition poset of Construction 5.1.2.15, a configuration
has heights and horizontal separation conditions. The open center pieces
satisfy the simplex-cover criterion for the Borel augmentation using the
minimum and maximum of each height on the whole simplex.
-/

@[expose] public section

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Topology.IntervalPartition

noncomputable section

/-- The center configurations whose heights lie in the chosen interval union and whose labels
in related components satisfy the horizontal condition. -/
def centerPiece {S X : Type u} (p : IntervalPartitionPoset.{u}) (height : S → X → ℝ)
    (allowed : S → S → Set X) : Set X :=
  Set.ofPred fun x ↦ ∃ h : ∀ i, height i x ∈ p.down.carrier.1,
    ∀ i j, p.down.rel (ConnectedComponents.mk ⟨height i x, h i⟩)
        (ConnectedComponents.mk ⟨height j x, h j⟩) → x ∈ allowed i j

private def componentImage (I : OpenIntervalUnion) (c : ConnectedComponents ↥I.1) : Set ℝ :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})

/-- Openness of `centerPiece p height allowed` when `S` is finite, each `height i` is continuous,
and each `allowed i j` is open. -/
theorem isOpen_centerPiece {S X : Type u} [Finite S] [TopologicalSpace X]
    (p : IntervalPartitionPoset.{u}) (height : S → X → ℝ) (allowed : S → S → Set X)
    (hh : ∀ i, Continuous (height i)) (ha : ∀ i j, IsOpen (allowed i j)) :
    IsOpen (centerPiece p height allowed) := by
  classical
  let I := p.down.carrier
  let C := ConnectedComponents ↥I.1
  let P (c : S → C) :=
    (⋂ i, height i ⁻¹' componentImage I (c i)) ∩
      ⋂ i, ⋂ j, if p.down.rel (c i) (c j) then allowed i j else Set.univ
  have hEq : centerPiece p height allowed = ⋃ c : S → C, P c := by
    ext x
    constructor
    · rintro ⟨h, hg⟩
      let c (i : S) := ConnectedComponents.mk (⟨height i x, h i⟩ : ↥I.1)
      refine Set.mem_iUnion.2 ⟨c, Set.mem_iInter.2 ?_, Set.mem_iInter.2 ?_⟩
      · intro i
        exact ⟨⟨height i x, h i⟩, rfl, rfl⟩
      · intro i
        apply Set.mem_iInter.2
        intro j
        split_ifs with hrel
        · exact hg i j hrel
        · exact Set.mem_univ x
    · intro hx
      obtain ⟨c, hpos, hgood⟩ := Set.mem_iUnion.1 hx
      have hm (i : S) : height i x ∈ I.1 ∧
          ∀ h : height i x ∈ I.1, ConnectedComponents.mk ⟨height i x, h⟩ = c i := by
        obtain ⟨y, hy, he⟩ := Set.mem_iInter.1 hpos i
        have hi : height i x ∈ I.1 := he ▸ y.property
        refine ⟨hi, fun h ↦ ?_⟩
        exact (congrArg ConnectedComponents.mk (Subtype.ext he.symm)).trans hy
      refine ⟨fun i ↦ (hm i).1, fun i j hr ↦ ?_⟩
      have hrel : p.down.rel (c i) (c j) := by
        rw [← (hm i).2 (hm i).1, ← (hm j).2 (hm j).1]
        exact hr
      have hj := Set.mem_iInter.1 (Set.mem_iInter.1 hgood i) j
      rwa [ite_eq_left hrel] at hj
  rw [hEq]
  apply isOpen_iUnion
  intro c
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    obtain ⟨lo, hi, _, _, _, he⟩ := I.exists_Ioo_of_connectedComponent (c i)
    have hopen : IsOpen (componentImage I (c i)) := by
      unfold componentImage
      rw [he]
      exact isOpen_Ioo
    exact hopen.preimage (hh i)
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    split_ifs
    · exact ha i j
    · exact isOpen_univ

/-- The interval-poset condition for the whole image of a connected parameter space. -/
private theorem range_subset_centerPiece_iff {S X D : Type u} [TopologicalSpace X] [TopologicalSpace D]
    [PreconnectedSpace D] (p : IntervalPartitionPoset.{u})
    (height : S → X → ℝ) (hh : ∀ i, Continuous (height i)) (allowed : S → S → Set X)
    (f : D → X) (hf : Continuous f) (lo hi : S → ℝ)
    (hlo : ∀ i, IsLeast (Set.range (height i ∘ f)) (lo i))
    (hhi : ∀ i, IsGreatest (Set.range (height i ∘ f)) (hi i)) :
    Set.range f ⊆ centerPiece p height allowed ↔
      (∀ i, Set.Icc (lo i) (hi i) ⊆ p.down.carrier.1) ∧
      ∀ (i j : S) (h₁ : lo i ∈ p.down.carrier.1) (h₂ : lo j ∈ p.down.carrier.1),
        p.down.rel (ConnectedComponents.mk ⟨lo i, h₁⟩) (ConnectedComponents.mk ⟨lo j, h₂⟩) →
        ¬ ∃ t, f t ∉ allowed i j := by
  have range_eq (i : S) : Set.range (height i ∘ f) = Set.Icc (lo i) (hi i) := by
    refine Set.Subset.antisymm (fun x hx ↦ ⟨(hlo i).2 hx, (hhi i).2 hx⟩) ?_
    exact (isPreconnected_range ((hh i).comp hf)).ordConnected.out (hlo i).1 (hhi i).1
  have within (i : S) (t : D) : height i (f t) ∈ Set.Icc (lo i) (hi i) :=
    (range_eq i) ▸ Set.mem_range_self t
  have hlo_mem (i : S) : lo i ∈ Set.Icc (lo i) (hi i) := (range_eq i) ▸ (hlo i).1
  have component_eq (hc : ∀ i, Set.Icc (lo i) (hi i) ⊆ p.down.carrier.1)
      (i : S) (t : D) (h₁ : lo i ∈ p.down.carrier.1) (h₂ : height i (f t) ∈ p.down.carrier.1) :
      ConnectedComponents.mk (⟨lo i, h₁⟩ : ↥p.down.carrier.1) =
        ConnectedComponents.mk (⟨height i (f t), h₂⟩ : ↥p.down.carrier.1) := by
    apply (p.down.carrier.connectedComponents_mk_eq_iff _ _).2
    exact (Set.ordConnected_Icc.uIcc_subset (hlo_mem i) (within i t)).trans (hc i)
  constructor
  · intro h
    have hCover (i : S) : Set.Icc (lo i) (hi i) ⊆ p.down.carrier.1 := by
      rw [← range_eq i]
      rintro _ ⟨t, rfl⟩
      exact (h (Set.mem_range_self t)).choose i
    refine ⟨hCover, fun i j h₁ h₂ hrel ⟨t, ht⟩ ↦ ?_⟩
    obtain ⟨hAt, hAllowed⟩ := h (Set.mem_range_self t)
    apply ht
    apply hAllowed
    rw [← component_eq hCover i t h₁ (hAt i), ← component_eq hCover j t h₂ (hAt j)]
    exact hrel
  · rintro ⟨hCover, hGood⟩ _ ⟨t, rfl⟩
    let hAt (i : S) := hCover i (within i t)
    refine ⟨hAt, fun i j hrel ↦ ?_⟩
    let h₁ := hCover i (hlo_mem i)
    let h₂ := hCover j (hlo_mem j)
    have hRelAtLo : p.down.rel (ConnectedComponents.mk ⟨lo i, h₁⟩)
        (ConnectedComponents.mk ⟨lo j, h₂⟩) := by
      rw [component_eq hCover i t h₁ (hAt i), component_eq hCover j t h₂ (hAt j)]
      exact hrel
    by_contra ht
    exact hGood i j h₁ h₂ hRelAtLo ⟨t, ht⟩

variable {S X : Type u} [Finite S] [TopologicalSpace X]
  (height : S → X → ℝ) (allowed : S → S → Set X)

omit [Finite S] [TopologicalSpace X] in
private theorem centerPiece_mono : Monotone (fun p ↦ centerPiece (S := S) (X := X) p height allowed) := by
  intro p q hpq x hx
  obtain ⟨hx, hsep⟩ := hx
  exact ⟨fun i ↦ hpq.1 (hx i), fun i j hr ↦ hsep i j
    (hpq.2 ⟨height i x, hx i⟩ ⟨height j x, hx j⟩ hr)⟩

omit [TopologicalSpace X] in
/-- Pointwise coverage of `X` by the open subsets `centerPiece p height allowed`. -/
theorem centerPiece_covers (hb : ∀ i x, height i x ∈ Set.Ioo (-1 : ℝ) 1)
    (hEq : ∀ i j x, height i x = height j x → x ∈ allowed i j) :
    ∀ x, ∃ p, x ∈ centerPiece p height allowed := by
  intro x
  obtain ⟨p, hp, h⟩ := exists_intervalPartition_point (fun i ↦ height i x) (fun i ↦ hb i x)
  exact ⟨p, hp, fun i j hr ↦ hEq i j x ((h i j).1 hr)⟩

/-- The indexing poset of the whole image of a covered compact connected parameter space. -/
theorem centerPiece_cover_contractible {D : Type u} [TopologicalSpace D] [Nonempty D]
    [CompactSpace D] [PreconnectedSpace D] (hh : ∀ i, Continuous (height i))
    (hb : ∀ i x, height i x ∈ Set.Ioo (-1 : ℝ) 1) (f : D → X) (hf : Continuous f)
    (h : ∃ p, Set.range f ⊆ centerPiece p height allowed) :
    IsWeaklyContractible (nerve {p : IntervalPartitionPoset.{u} // Set.range f ⊆ centerPiece p height allowed}) := by
  have hCp (i : S) := isCompact_range ((hh i).comp hf)
  choose lo hlo using fun i ↦ (hCp i).exists_isLeast (Set.range_nonempty ((height i) ∘ f))
  choose hi hhi using fun i ↦ (hCp i).exists_isGreatest (Set.range_nonempty ((height i) ∘ f))
  have loBound (i : S) : -1 < lo i := by
    obtain ⟨t, e⟩ := (hlo i).1
    exact e ▸ (hb i (f t)).1
  have hiBound (i : S) : hi i < 1 := by
    obtain ⟨t, e⟩ := (hhi i).1
    exact e ▸ (hb i (f t)).2
  let Conflict (i j : S) := ∃ t, f t ∉ allowed i j
  let Cond (p : IntervalPartitionPoset.{u}) :=
    (∀ i, Set.Icc (lo i) (hi i) ⊆ p.down.carrier.1) ∧
    ∀ (i j : S) (h₁ : lo i ∈ p.down.carrier.1) (h₂ : lo j ∈ p.down.carrier.1),
      p.down.rel (ConnectedComponents.mk ⟨lo i, h₁⟩) (ConnectedComponents.mk ⟨lo j, h₂⟩) →
      ¬ Conflict i j
  have hpred : (fun p ↦ Set.range f ⊆ centerPiece p height allowed) = Cond :=
    funext fun p ↦ propext (range_subset_centerPiece_iff p height hh allowed f hf lo hi hlo hhi)
  rw [hpred] at h ⊢
  exact isWeaklyContractible_nerve_intervalPartitionCover lo hi loBound (fun i ↦ (hlo i).2 (hhi i).1)
    hiBound Conflict (h.elim fun p hp ↦ ⟨⟨p, hp⟩⟩)

/-- Open subset `TopologicalSpace.Opens X` cut out by `centerPiece p height allowed`. -/
def centerPieceOpens (hh : ∀ i, Continuous (height i)) (ha : ∀ i j, IsOpen (allowed i j))
    (p : IntervalPartitionPoset.{u}) : TopologicalSpace.Opens X :=
  ⟨centerPiece p height allowed, isOpen_centerPiece p height allowed hh ha⟩

/-- Monotonicity of `centerPieceOpens height allowed hh ha` on `IntervalPartitionPoset`. -/
theorem centerPieceOpens_mono (hh : ∀ i, Continuous (height i)) (ha : ∀ i j, IsOpen (allowed i j)) :
    Monotone (centerPieceOpens height allowed hh ha) :=
  centerPiece_mono height allowed

/-- The Borel augmentation for the open center pieces. The cover check uses each whole singular
simplex, with its actual maximum and minimum heights and simultaneous horizontal conflicts. -/
theorem centerPiece_descent (hh : ∀ i, Continuous (height i))
    (ha : ∀ i j, IsOpen (allowed i j)) (hb : ∀ i x, height i x ∈ Set.Ioo (-1 : ℝ) 1)
    (hEq : ∀ i j x, height i x = height j x → x ∈ allowed i j) :
    simplicialGeometricWeakEquivalences
      (openCoverBorelToSmall (centerPieceOpens height allowed hh ha)
        (centerPieceOpens_mono height allowed hh ha) ≫ (smallSimplices _).ι) := by
  apply simplicialGeometricWeakEquivalences_openCoverBorelToSing
  · exact centerPiece_covers height allowed hb hEq
  · intro n s hs
    let D := (SimplexCategory.toTop.{u}.obj ⦋n⦌ : TopCat.{u})
    let : PathConnectedSpace D :=
      Homeomorph.ulift.symm.pathConnectedSpace (X := Convexity.StdSimplex ℝ (Fin (n + 1)))
    let : CompactSpace D := inferInstanceAs (CompactSpace (ULift.{u} (Convexity.StdSimplex ℝ (Fin (n + 1)))))
    let : Nonempty D := inferInstanceAs (Nonempty (SimplexCategory.toTop.{u}.obj ⦋n⦌))
    exact centerPiece_cover_contractible height allowed (D := D) hh hb
      s.down.hom s.down.hom.continuous hs

end

noncomputable section

open _root_.Topology

variable {A : Type u} {X : A → Type u} [∀ a, TopologicalSpace (X a)]

/-- A map from a nonempty preconnected space into a disjoint union factors continuously
through its unique summand. -/
theorem exists_sigmaFactor {D : Type u} [TopologicalSpace D] [Nonempty D] [PreconnectedSpace D]
    (f : C(D, Sigma X)) : ∃ a : A, ∃ g : C(D, X a), ∀ t, f t = ⟨a, g t⟩ := by
  have hLoc : IsLocallyConstant (fun x : Sigma X ↦ x.1) := by
    apply IsLocallyConstant.iff_isOpen_fiber.2
    intro a
    apply isOpen_sigma_iff.2
    intro b
    by_cases h : b = a
    · subst b
      change IsOpen (Set.ofPred (fun _ : X a ↦ a ∈ ({a} : Set A)))
      have hu : Set.ofPred (fun _ : X a ↦ a ∈ ({a} : Set A)) = Set.univ := by
        ext x
        exact iff_of_true rfl (Set.mem_univ x)
      rw [hu]
      exact isOpen_univ
    · change IsOpen (Set.ofPred (fun _ : X b ↦ b ∈ ({a} : Set A)))
      have he : Set.ofPred (fun _ : X b ↦ b ∈ ({a} : Set A)) = ∅ := by
        ext x
        exact iff_of_false h (Set.notMem_empty x)
      rw [he]
      exact isOpen_empty
  let t₀ : D := Classical.choice inferInstance
  let a := (f t₀).1
  have he (t : D) : (f t).1 = a :=
    (hLoc.comp_continuous f.continuous).apply_eq_of_preconnectedSpace t t₀
  let g (t : D) : X a := he t ▸ (f t).2
  have hfac (t : D) : f t = ⟨a, g t⟩ := by
    exact Sigma.ext (he t) (eqRec_heq _ _).symm
  have hg : Continuous g :=
    by
      apply IsEmbedding.sigmaMk.continuous_iff.2
      change Continuous (fun x ↦ (⟨a, g x⟩ : Sigma X))
      rw [← funext hfac]
      exact f.continuous
  exact ⟨a, ⟨g, hg⟩, hfac⟩

/-- Form the open pieces of a disjoint union from the open pieces in its summands. -/
def sigmaCover (χ : ∀ a, IntervalPartitionPoset.{u} → TopologicalSpace.Opens (X a))
    (p : IntervalPartitionPoset.{u}) : TopologicalSpace.Opens (Sigma X) :=
  ⟨Set.ofPred fun x ↦ x.2 ∈ χ x.1 p,
    isOpen_sigma_iff.2 fun a ↦ (χ a p).2⟩

/-- Monotonicity of `sigmaCover χ` across `IntervalPartitionPoset` from summandwise monotonicity. -/
theorem sigmaCover_mono (χ : ∀ a, IntervalPartitionPoset.{u} → TopologicalSpace.Opens (X a))
    (hχ : ∀ a, Monotone (χ a)) : Monotone (sigmaCover χ) :=
  fun _ _ h x hx ↦ hχ x.1 h hx

/-- Borel open-cover descent for a disjoint union `Sigma X` assembled from summandwise open covers. -/
theorem sigmaCover_descent (χ : ∀ a, IntervalPartitionPoset.{u} → TopologicalSpace.Opens (X a))
    (hχ : ∀ a, Monotone (χ a))
    (hpoint : ∀ a (x : X a), ∃ p, x ∈ χ a p)
    (himage : ∀ (a : A) {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of (X a))) _⦋n⦌),
      (∃ p, Set.range s.down.hom ⊆ (χ a p : Set (X a))) →
        IsWeaklyContractible (nerve {p // Set.range s.down.hom ⊆ (χ a p : Set (X a))})) :
    simplicialGeometricWeakEquivalences
      (openCoverBorelToSmall (sigmaCover χ) (sigmaCover_mono χ hχ) ≫ (smallSimplices _).ι) := by
  apply simplicialGeometricWeakEquivalences_openCoverBorelToSing
  · rintro ⟨a, x⟩
    exact hpoint a x
  · intro n s hs
    let D := (SimplexCategory.toTop.{u}.obj ⦋n⦌ : TopCat.{u})
    let : PathConnectedSpace D :=
      Homeomorph.ulift.symm.pathConnectedSpace (X := Convexity.StdSimplex ℝ (Fin (n + 1)))
    let : Nonempty D := inferInstanceAs (Nonempty (SimplexCategory.toTop.{u}.obj ⦋n⦌))
    obtain ⟨a, g, hg⟩ := exists_sigmaFactor (D := D) s.down.hom
    let t : (TopCat.toSSet.obj (TopCat.of (X a))) _⦋n⦌ := ⟨TopCat.ofHom g⟩
    have he : (fun p ↦ Set.range s.down.hom ⊆ (sigmaCover χ p : Set (Sigma X))) =
        (fun p ↦ Set.range t.down.hom ⊆ (χ a p : Set (X a))) := by
      funext p
      apply propext
      constructor
      · rintro h _ ⟨z, rfl⟩
        have h' := h (Set.mem_range_self z)
        change (s.down.hom z).2 ∈ χ (s.down.hom z).1 p at h'
        rw [hg z] at h'
        exact h'
      · rintro h _ ⟨z, rfl⟩
        change (s.down.hom z).2 ∈ χ (s.down.hom z).1 p
        rw [hg z]
        exact h (Set.mem_range_self z)
    rw [he] at hs ⊢
    exact himage a t hs

end

end HigherAlgebra.Topology.IntervalPartition

end

universe u

namespace HigherAlgebra.Topology

noncomputable section
open WideRestriction
  (category inclusion map restrictedRepresentable restrictedRepresentableMap
    evaluation evaluation_inclusion evaluation_map_mono evaluation_conePoint
    totalToSlice totalToSlice_projection evaluation_natural totalToSlice_natural)

section SliceIndicesSection

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial



private abbrev sliceOrdinal (n : ℕ) := SimplicialThickening (ULift.{u} (Fin (n + 2)))
private abbrev sliceTip (n : ℕ) : sliceOrdinal.{u} n := ⟨⟨Fin.last (n + 1)⟩⟩

theorem oldOrdinalIndex {n : ℕ} (a : sliceOrdinal.{u} n) (h : a ≠ sliceTip n) :
    ∃ i : Fin (n + 1), i.castSucc = a.as.down := by
  apply Fin.exists_castSucc_eq.2
  intro e
  apply h
  cases a
  exact congrArg SimplicialThickening.mk (ULift.down_injective e)

theorem baseEdgeEndpoint {n : ℕ} {a b : sliceOrdinal.{u} n} (ha : a ≠ sliceTip n)
    (hb : b ≠ sliceTip n) (hab : a.as ≤ b.as) :
    ∃ j : ⦋1⦌ ⟶ ⦋n⦌,
      (j ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom 0 = a.as.down ∧
      (j ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom 1 = b.as.down := by
  obtain ⟨a', ahe⟩ := oldOrdinalIndex a ha
  obtain ⟨b', bhe⟩ := oldOrdinalIndex b hb
  have hl : a' ≤ b' := by
    rw [← Fin.castSucc_le_castSucc_iff, ahe, bhe]
    exact hab
  let j := SimplexCategory.mkOfLe a' b' hl
  refine ⟨j, ?_, ?_⟩
  · change (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom a' = _
    apply Fin.ext
    exact (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ a')).trans
      (congrArg Fin.val ahe)
  · change (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom b' = _
    apply Fin.ext
    exact (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ b')).trans
      (congrArg Fin.val bhe)

theorem apexEdgeEndpoint {n : ℕ} {a : sliceOrdinal.{u} n} (ha : a ≠ sliceTip n) :
    ∃ i : ⦋0⦌ ⟶ ⦋n⦌,
      (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)).toOrderHom 0 = a.as.down ∧
      (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)).toOrderHom 1 = (sliceTip n).as.down := by
  obtain ⟨a', ahe⟩ := oldOrdinalIndex a ha
  let i := SimplexCategory.const ⦋0⦌ ⦋n⦌ a'
  exact ⟨i, (joinPointMap_castSucc i 0).trans ahe, joinPointMap_last i⟩

end SliceIndicesSection

section RestrictedSliceSection

open CategoryTheory HigherAlgebra.Quasicategory HigherToposTheory Limits Opposite SSet
open scoped Simplicial



noncomputable section

variable {S T : SSet.{u}} (z : (Δ[0] : SSet.{u}) ⟶ S)

private def edgeOfSlice (v : (simplicialOvercategory z) _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ S :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (simplicialOvercategoryStdHomEquiv z ⦋0⦌ (SSet.yonedaEquiv.symm v)).val

private theorem edgeOfSlice_map {z' : (Δ[0] : SSet.{u}) ⟶ T} {f : S ⟶ T}
    (h : z ≫ f = z') (v : (simplicialOvercategory z) _⦋0⦌) :
    edgeOfSlice z' ((overcategoryMap h).app _ v) = edgeOfSlice z v ≫ f := by
  unfold edgeOfSlice
  rw [← SSet.yonedaEquiv_symm_comp, ← simplicialOvercategoryHomEquiv_stdSimplex,
    overcategoryMap_extension, simplicialOvercategoryHomEquiv_stdSimplex]
  exact (Category.assoc _ _ _).symm

private theorem overcategoryMap_projection {z' : (Δ[0] : SSet.{u}) ⟶ T} {f : S ⟶ T}
    (h : z ≫ f = z') :
    overcategoryMap h ≫ simplicialOvercategoryProjection z' =
      simplicialOvercategoryProjection z ≫ f := by
  subst z'
  rw [overcategoryMap_eq_postcomp, simplicialOvercategoryPostcomp_projection]

/-- Restrict the slice by the pointed cone edges at the vertices and the ordinary base edges. -/
def restrictedSlice (P Q : ((Δ[1] : SSet.{u}) ⟶ S) → Prop) :
    (simplicialOvercategory z).Subcomplex where
  obj d := { σ |
    (∀ i : ⦋0⦌ ⟶ d.unop,
      P (edgeOfSlice z (SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)))) ∧
    (∀ j : ⦋1⦌ ⟶ d.unop,
      Q (SSet.stdSimplex.map j ≫ SSet.yonedaEquiv.symm σ ≫ simplicialOvercategoryProjection z)) }
  map {d₁ d₂} α σ hσ := by
    have hMap : ∀ (m : SimplexCategory) (β : m ⟶ d₂.unop),
        SSet.stdSimplex.map β ≫ SSet.yonedaEquiv.symm ((simplicialOvercategory z).map α σ) =
          SSet.stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
      intro m β
      have hα : SSet.yonedaEquiv.symm ((simplicialOvercategory z).map α σ) =
          SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ :=
        SSet.yonedaEquiv.injective (by
          rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl)
      rw [hα, ← Category.assoc, ← SSet.stdSimplex.map_comp]
    exact ⟨fun i ↦ by rw [hMap ⦋0⦌ i]; exact hσ.1 (i ≫ α.unop),
      fun j ↦ by rw [← Category.assoc, hMap ⦋1⦌ j, Category.assoc]; exact hσ.2 (j ≫ α.unop)⟩

/-- Pulling a restriction back along a slice map pulls back both edge conditions. -/
theorem restrictedSlice_preimage {z' : (Δ[0] : SSet.{u}) ⟶ T} {f : S ⟶ T}
    (h : z ≫ f = z') (P Q : ((Δ[1] : SSet.{u}) ⟶ T) → Prop) :
    (restrictedSlice z' P Q).preimage (overcategoryMap h) =
      restrictedSlice z (fun e ↦ P (e ≫ f)) (fun e ↦ Q (e ≫ f)) := by
  ext d σ
  change (∀ i : ⦋0⦌ ⟶ d.unop, P (edgeOfSlice z' (SSet.yonedaEquiv
      (SSet.stdSimplex.map i ≫ SSet.yonedaEquiv.symm ((overcategoryMap h).app d σ))))) ∧
    (∀ j : ⦋1⦌ ⟶ d.unop, Q (SSet.stdSimplex.map j ≫
      SSet.yonedaEquiv.symm ((overcategoryMap h).app d σ) ≫ simplicialOvercategoryProjection z')) ↔ _
  rw [← SSet.yonedaEquiv_symm_comp]
  constructor
  · intro H
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := H.1 i
      rw [← Category.assoc, SSet.yonedaEquiv_comp, edgeOfSlice_map] at hi
      exact hi
    · have hj := H.2 j
      rw [Category.assoc, overcategoryMap_projection, ← Category.assoc, ← Category.assoc] at hj
      exact hj
  · intro H
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← Category.assoc, SSet.yonedaEquiv_comp, edgeOfSlice_map]
      exact H.1 i
    · rw [Category.assoc, overcategoryMap_projection, ← Category.assoc, ← Category.assoc]
      exact H.2 j


end

end RestrictedSliceSection

section RestrictedRangeSection

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial



noncomputable section

theorem mem_restrictedSlice_iff_std {X : SSet.{u}} (z : (Δ[0] : SSet.{u}) ⟶ X)
    (P Q : ((Δ[1] : SSet.{u}) ⟶ X) → Prop)
    {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory z) :
    SSet.yonedaEquiv s ∈ (restrictedSlice z P Q).obj (op ⦋n⦌) ↔
      (∀ i : ⦋0⦌ ⟶ ⦋n⦌, P (sliceCone z (SSet.stdSimplex.map i ≫ s))) ∧
      (∀ j : ⦋1⦌ ⟶ ⦋n⦌, Q (SSet.stdSimplex.map j ≫ s ≫ simplicialOvercategoryProjection z)) := by
  change
    ((∀ i : ⦋0⦌ ⟶ ⦋n⦌, P (sliceCone z (SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv s)))))) ∧
      (∀ j : ⦋1⦌ ⟶ ⦋n⦌, Q (SSet.stdSimplex.map j ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv s) ≫
        simplicialOvercategoryProjection z))) ↔ _
  simp only [Equiv.symm_apply_apply]

theorem range_eq_of_std {X Y : SSet.{u}} (f : X ⟶ Y) (A : Y.Subcomplex)
    (hf : ∀ (n : ℕ) (p : (Δ[n] : SSet.{u}) ⟶ X),
      SSet.yonedaEquiv (p ≫ f) ∈ A.obj (op ⦋n⦌))
    (hA : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ Y), SSet.yonedaEquiv s ∈ A.obj (op ⦋n⦌) →
      ∃ p : (Δ[n] : SSet.{u}) ⟶ X, p ≫ f = s) :
    Subcomplex.range f = A := by
  ext d x
  obtain ⟨⟨n⟩⟩ := d
  constructor
  · rintro ⟨v, rfl⟩
    have hv := hf n (SSet.yonedaEquiv.symm v)
    erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hv
    exact hv
  · intro hx
    let s := SSet.yonedaEquiv.symm x
    have hs : SSet.yonedaEquiv s ∈ A.obj (op ⦋n⦌) :=
      (Equiv.apply_symm_apply _ _).symm ▸ hx
    obtain ⟨p, hp⟩ := hA n s hs
    refine ⟨SSet.yonedaEquiv p, ?_⟩
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hp).trans (Equiv.apply_symm_apply _ _))

def isoOfRange {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (A : Y.Subcomplex)
    (h : Subcomplex.range f = A) : X ≅ (A : SSet.{u}) :=
  asIso (Subcomplex.toRange f) ≪≫ Subcomplex.eqToIso h

@[reassoc] theorem isoOfRange_hom_ι {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    (A : Y.Subcomplex) (h : Subcomplex.range f = A) :
    (isoOfRange f A h).hom ≫ A.ι = f := by
  subst A
  change (Subcomplex.toRange f ≫ (Subcomplex.eqToIso rfl).hom) ≫ (Subcomplex.range f).ι = f
  rw [Category.assoc]
  change Subcomplex.toRange f ≫ 𝟙 _ ≫ (Subcomplex.range f).ι = f
  rw [Category.id_comp, Subcomplex.toRange_ι]


end

end RestrictedRangeSection

section StrictTotalEdgeSection
open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherToposTheory Limits Opposite SSet
open HigherToposTheory.CoherentDiagramComparison
open scoped Simplicial
noncomputable section
variable (C : TopologicalCategory.{u,u}) (F : TopPresheaf C)
abbrev totalCone {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ (overOfPresheaf C F).left) :=
  s ≫ pullback.fst (simplicialOvercategoryProjection
    (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ _)) (topologicalNerveMap (coneIncl C F))

def pointArrow {D : TopologicalCategory.{u,u}} {a b : D} (x : (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b).obj) :
    ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} a ⟶ ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} b :=
  ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u} (X := a) (Y := b) (cgHom (ContinuousMap.const _ x))

def strictConeTriangle {a b : C} (v : (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b).obj) (y : (F.obj b).obj) :
    thickenedSimplex.{u} 2 ⟶ Sing (ConeCat C F) :=
  (coherentDiagramOfFunctor (C := ConeCat C F) (𝟭 _)).app (op ⦋2⦌)
    (ComposableArrows.mk₂
      (pointArrow (D := ConeCat C F) (a := coneSome C F a) (b := coneSome C F b) v)
      (pointArrow (D := ConeCat C F) (a := coneSome C F b) (b := coneNone C F) y))

theorem exists_strictTotalEdge {a b : C} (v : (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b).obj) (y : (F.obj b).obj) :
    ∃ s : (Δ[1] : SSet.{u}) ⟶ (overOfPresheaf C F).left,
      chart (totalCone C F s) = strictConeTriangle C F (a := a) (b := b) v y := by
  let L := strictConeTriangle C F (a := a) (b := b) v y
  obtain ⟨d, hd⟩ := exists_chart (coneNone C F) 1 L rfl
  let i : thickenedSimplex.{u} 1 ⟶ thickenedSimplex.{u} 2 :=
    SimplicialThickening.functor (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌).toOrderHom.uliftMap
  have h : ∀ t : thickenedSimplex.{u} 1, ∃ z : Sing C,
      (cgSingularEnrichmentFunctor.map (coneIncl C F)).obj z = (i ≫ L).obj t := by
    rintro ⟨⟨j⟩⟩
    fin_cases j
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
  obtain ⟨M,hM⟩ := liftConePrefix C F (i ≫ L) h
  let m : (Δ[1] : SSet.{u}) ⟶ topologicalNerve C := SSet.yonedaEquiv.symm M
  have hf : d ≫ simplicialOvercategoryProjection _ = m ≫ topologicalNerveMap (coneIncl C F) := by
    apply SSet.yonedaEquiv.injective
    erw [chart_base, hd, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hM.symm
  refine ⟨pullback.lift d m hf, ?_⟩
  unfold totalCone
  erw [pullback.lift_fst]
  exact hd

end
end StrictTotalEdgeSection

section TotalEdgeDataSection
open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherToposTheory Limits Opposite SSet
open HigherToposTheory.CoherentDiagramComparison
open HigherAlgebra.SimplicialCategory
open scoped Simplicial
noncomputable section
abbrev ArrowData (D : TopologicalCategory.{u,u}) := Σ a b : D, (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b).obj
variable (D : TopologicalCategory.{u,u})
def edgeData (s : (Δ[1] : SSet.{u}) ⟶ topologicalNerve D) : ArrowData D :=
  let L : thickenedSimplex.{u} 1 ⟶ Sing D := SSet.yonedaEquiv s
  ⟨L.obj coherentIntervalSource,L.obj coherentIntervalTarget,
    singEval (endpointVertex L coherentIntervalSource coherentIntervalTarget (by decide))
      (simplexBasepoint ⦋0⦌)⟩

def arrowRealize (d : ArrowData D) : (Δ[1] : SSet.{u}) ⟶ topologicalNerve D :=
  ((coherentNerveEdgeEquiv (C := Sing D) d.1 d.2.1).symm
    (singMk (X := d.1 ⟶[CompactlyGeneratedWeakHausdorff.{u}] d.2.1) (ContinuousMap.const _ d.2.2))).val

theorem arrowRealize_edgeData (s : (Δ[1] : SSet.{u}) ⟶ topologicalNerve D) :
    arrowRealize D (edgeData D s) = s := by
  let L : thickenedSimplex.{u} 1 ⟶ Sing D := SSet.yonedaEquiv s
  obtain ⟨e,he,hm⟩ := exists_coherentNerveEdge_of_simplex L (𝟙 ⦋1⦌)
  rw [op_id,CategoryTheory.Functor.map_id] at he
  have he' : e.val = s := he.trans (Equiv.symm_apply_apply _ _)
  refine Eq.trans ?_ he'
  apply congrArg Subtype.val
  apply (coherentNerveEdgeEquiv _ _).injective
  erw [Equiv.apply_symm_apply,hm]
  apply singEval_ext
  intro t
  erw [singEval_singMk,simplexZero_eq_basepoint t]
  rfl

theorem edgeData_injective : Function.Injective (edgeData D) :=
  Function.LeftInverse.injective (arrowRealize_edgeData D)

theorem edgeData_coherent {a b : Sing D} (e : CoherentNerveEdge a b) :
    edgeData D e.val = ⟨a,b,singEval (coherentNerveEdgeEquiv _ _ e) (simplexBasepoint ⦋0⦌)⟩ := by
  rcases e with ⟨s,ha,hb⟩
  subst a b
  let L : thickenedSimplex.{u} 1 ⟶ Sing D := SSet.yonedaEquiv s
  obtain ⟨v,hv,hm⟩ := exists_coherentNerveEdge_of_simplex L (𝟙 ⦋1⦌)
  rw [op_id,CategoryTheory.Functor.map_id] at hv
  have hv' : v.val = s := hv.trans (Equiv.symm_apply_apply _ _)
  have aux {x y : Sing D} (d : CoherentNerveEdge x y) (hd : d.val = s) :
      (⟨x,y,singEval (coherentNerveEdgeEquiv _ _ d) (simplexBasepoint ⦋0⦌)⟩ : ArrowData D) =
      ⟨_,_,singEval (coherentNerveEdgeEquiv _ _ (⟨s,rfl,rfl⟩ : CoherentNerveEdge (C := Sing D)
        (coherentNerveVertexEquiv _ (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ s)))
        (coherentNerveVertexEquiv _ (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ s)))))
        (simplexBasepoint ⦋0⦌)⟩ := by
    rcases d with ⟨t,hx,hy⟩
    change t = s at hd
    subst t x y
    rfl
  refine Eq.trans ?_ (aux v hv')
  erw [hm]
  rfl

theorem edgeData_face {n : ℕ} (L : thickenedSimplex.{u} n ⟶ Sing D)
    (θ : ⦋1⦌ ⟶ ⦋n⦌) :
    edgeData D (SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm L) =
    ⟨L.obj (thickenedSimplexObj n ⟨θ.toOrderHom 0⟩),L.obj (thickenedSimplexObj n ⟨θ.toOrderHom 1⟩),
      singEval (endpointVertex L (thickenedSimplexObj n ⟨θ.toOrderHom 0⟩) (thickenedSimplexObj n ⟨θ.toOrderHom 1⟩) (θ.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)))
        (simplexBasepoint ⦋0⦌)⟩ := by
  obtain ⟨e,he,hm⟩ := exists_coherentNerveEdge_of_simplex L θ
  have he' : e.val = SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm L :=
    he.trans (SSet.yonedaEquiv.injective (by
      erw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]))
  erw [← he',edgeData_coherent,hm]

end
end TotalEdgeDataSection

section TotalFacesSection
open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherToposTheory Limits Opposite SSet
open HigherToposTheory.CoherentDiagramComparison
open HigherAlgebra.SimplicialCategory
open scoped Simplicial
noncomputable section
variable (C : TopologicalCategory.{u,u}) (F : TopPresheaf C)
abbrev coneData (z : (Δ[0] : SSet.{u}) ⟶ TotalAt C F) :=
  edgeData (ConeCat C F) (sliceCone _ (totalCone C F z))

def valueData (a : C) (x : (F.obj a).obj) : ArrowData (ConeCat C F) :=
  ⟨coneSome C F a,coneNone C F,x⟩

theorem coneData_injective : Function.Injective (coneData C F) := by
  intro z w h
  have he := sliceCone_injective (edgeData_injective _ h)
  apply pullback.hom_ext he
  apply SSet.yonedaEquiv.injective
  apply (coherentNerveVertexEquiv (Sing C)).injective
  have hc : (z ≫ (overOfPresheaf C F).hom) ≫ topologicalNerveMap (coneIncl C F) =
      (w ≫ (overOfPresheaf C F).hom) ≫ topologicalNerveMap (coneIncl C F) := by
    change (z ≫ pullback.snd _ _) ≫ _ = (w ≫ pullback.snd _ _) ≫ _
    unfold totalCone at he
    rw [Category.assoc,Category.assoc,pullback.condition.symm,← Category.assoc,← Category.assoc,he]
  have hd := congrArg SSet.yonedaEquiv hc
  erw [SSet.yonedaEquiv_comp (z ≫ (overOfPresheaf C F).hom), SSet.yonedaEquiv_comp (w ≫ (overOfPresheaf C F).hom)] at hd
  erw [coherentNerveVertexEquiv_eval,coherentNerveVertexEquiv_eval]
  exact Option.some.inj (congrArg (fun H : thickenedSimplex.{u} 0 ⟶ Sing (ConeCat C F) ↦
    H.obj (thickenedSimplexObj 0 ⟨0⟩)) hd)

theorem coneData_face (s : (Δ[1] : SSet.{u}) ⟶ TotalAt C F)
    (θ : ⦋0⦌ ⟶ ⦋1⦌) (L : thickenedSimplex.{u} 2 ⟶ Sing (ConeCat C F))
    (hs : chart (totalCone C F s) = L) :
    coneData C F (SSet.stdSimplex.map θ ≫ s) = edgeData (ConeCat C F)
      (SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)) ≫
        SSet.yonedaEquiv.symm L) := by
  have h : sliceCone _ (totalCone C F s) = SSet.yonedaEquiv.symm L :=
    (SSet.yonedaEquiv.eq_symm_apply).mpr hs
  unfold coneData totalCone
  erw [Category.assoc, sliceCone_naturality, h]

theorem strictTotalEdge_faces {a b : C} (v : (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b).obj) (y : (F.obj b).obj)
    (s : (Δ[1] : SSet.{u}) ⟶ TotalAt C F)
    (hs : chart (totalCone C F s) = strictConeTriangle C F (a := a) (b := b) v y) :
    coneData C F (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ s) =
      valueData C F a (cgUnderlyingMap (F.act a b) (v,y)) ∧
    coneData C F (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ s) =
      valueData C F b y := by
  constructor
  · erw [coneData_face C F s _ _ hs,edgeData_face]
    rfl
  · erw [coneData_face C F s _ _ hs,edgeData_face]
    rfl

end
end TotalFacesSection

section TotalValueSection
open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherToposTheory Limits Opposite SSet
open HigherToposTheory.CoherentDiagramComparison
open HigherAlgebra.SimplicialCategory
open scoped Simplicial
noncomputable section
private abbrev SingLocal (C : TopologicalCategory.{u, u}) := cgSingularEnrichmentFunctor.{u}.obj C
private abbrev zeroThickenedVertex : thickenedSimplex.{u} 0 := thickenedSimplexObj 0 ⟨0⟩
private abbrev leftThickenedVertex : thickenedSimplex.{u} 1 := thickenedSimplexObj 1 ⟨0⟩
private abbrev rightThickenedVertex : thickenedSimplex.{u} 1 := thickenedSimplexObj 1 ⟨1⟩

variable (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)

private abbrev TotalLocal := (overOfPresheaf C F).left
private abbrev coneApexPoint : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F) :=
  SSet.const (coneApex C F)
private abbrev coneInclNerveMap := topologicalNerveMap (coneIncl C F)
private abbrev vertexConeLocal (z : (TotalLocal C F) _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (coneApexPoint C F) :=
  SSet.yonedaEquiv.symm z ≫ pullback.fst (simplicialOvercategoryProjection (coneApexPoint C F)) (coneInclNerveMap C F)

private theorem vertexConeLocal_old (z : (TotalLocal C F) _⦋0⦌) :
    (chart (vertexConeLocal C F z)).obj leftThickenedVertex = (coneSome C F (presheafTotalVertexBase C F z) : SingLocal (ConeCat C F)) := by
  have h : vertexConeLocal C F z ≫ simplicialOvercategoryProjection (coneApexPoint C F) =
      (SSet.yonedaEquiv.symm z ≫ (overOfPresheaf C F).hom) ≫ coneInclNerveMap C F := by
    unfold vertexConeLocal
    change (SSet.yonedaEquiv.symm z ≫ pullback.fst _ _) ≫ _ =
      (SSet.yonedaEquiv.symm z ≫ pullback.snd _ _) ≫ _
    rw [Category.assoc, Category.assoc, pullback.condition]
  have he := congrArg SSet.yonedaEquiv h
  have ho := chart_base (C := ConeCat C F) (Z := coneNone C F) (vertexConeLocal C F z)
  have he' := ho.symm.trans he
  erw [SSet.yonedaEquiv_comp] at he'
  exact congrArg (fun q : thickenedSimplex.{u} 0 ⟶ SingLocal (ConeCat C F) ↦ q.obj zeroThickenedVertex) he'

private theorem vertexConeLocal_new (z : (TotalLocal C F) _⦋0⦌) :
    (chart (vertexConeLocal C F z)).obj rightThickenedVertex = (coneNone C F : SingLocal (ConeCat C F)) :=
  chart_last (coneNone C F) 0 (vertexConeLocal C F z)

private theorem data_transport {D : TopologicalCategory.{u,u}} {a b a' b' : D}
    (ha : a = a') (hb : b = b') (v : (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b).obj) :
    (⟨a,b,v⟩ : ArrowData D) = ⟨a',b',cast
      (congrArg₂ (fun x y : D ↦ ((x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y).obj : Type u)) ha hb) v⟩ := by
  subst a' b'
  rfl

theorem coneData_vertex (z : (TotalAt C F) _⦋0⦌) :
    coneData C F (SSet.yonedaEquiv.symm z) =
      valueData C F (presheafTotalVertexBase C F z) (presheafTotalVertexValue C F z) :=
  data_transport (D := ConeCat C F) (vertexConeLocal_old C F z) (vertexConeLocal_new C F z)
    (singEval (endpointVertex (chart (vertexConeLocal C F z)) leftThickenedVertex rightThickenedVertex (by decide)) (simplexBasepoint ⦋0⦌))

def mapArrowData {D E : TopologicalCategory.{u,u}} (G : D ⟶ E) (x : ArrowData D) : ArrowData E :=
  ⟨G.obj x.1,G.obj x.2.1,cgUnderlyingMap (G.map x.1 x.2.1) x.2.2⟩

theorem edgeData_map {D E : TopologicalCategory.{u,u}} (G : D ⟶ E)
    (s : (Δ[1] : SSet.{u}) ⟶ topologicalNerve D) :
    edgeData E (s ≫ topologicalNerveMap G) = mapArrowData G (edgeData D s) := by
  unfold edgeData
  erw [SSet.yonedaEquiv_comp]
  let L : thickenedSimplex.{u} 1 ⟶ Sing D := SSet.yonedaEquiv s
  exact congrArg (fun x ↦ (⟨G.obj (L.obj leftThickenedVertex),G.obj (L.obj rightThickenedVertex),x⟩ : ArrowData E))
    (singEval_map (G.map (L.obj leftThickenedVertex) (L.obj rightThickenedVertex)) (endpointVertex L leftThickenedVertex rightThickenedVertex (by decide))
      (simplexBasepoint ⦋0⦌))

private theorem coneMap_toOver_eq_overcategoryMap
    {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    overConeApexMap τ = HigherAlgebra.Quasicategory.overcategoryMap
      (show (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ _) ≫
          topologicalNerveMap (coneMap τ) = (SSet.const (coneApex D G) : (Δ[0] : SSet.{u}) ⟶ _) from
        (SSet.const_comp _ _).trans
          (congrArg SSet.const (topNerveMap_vertex (coneMap τ) (coneNone C F)))) := by
  unfold overConeApexMap
  let f := topologicalNerveMap (coneMap τ)
  let r : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F) := SSet.const (coneApex C F)
  have haux : ∀ (r' : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G)) (h : r ≫ f = r'),
      simplicialOvercategoryPostcomp r f ≫ (eqToIso (congrArg simplicialOvercategory h)).hom =
        HigherAlgebra.Quasicategory.overcategoryMap h := by
    rintro _ rfl
    rw [eqToIso_refl, Iso.refl_hom, Category.comp_id,
      HigherAlgebra.Quasicategory.overcategoryMap_eq_postcomp]
  exact haux _ _

theorem coneData_map {D : TopologicalCategory.{u,u}} {Φ : C ⟶ D} {G : TopPresheaf D}
    (τ : TopPresheafMap Φ F G) (z : (Δ[0] : SSet.{u}) ⟶ TotalAt C F) :
    coneData D G (z ≫ overOfPresheafMap τ) = mapArrowData (coneMap τ) (coneData C F z) := by
  unfold coneData totalCone
  rw [Category.assoc,overOfPresheafMap,pullback.lift_fst,← Category.assoc,
    coneMap_toOver_eq_overcategoryMap,sliceCone_map,edgeData_map]

end
end TotalValueSection

section RepresentedEvalSection
open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory MonoidalCategory
noncomputable section
variable (C : TopologicalCategory.{u,u}) (F : TopPresheaf C) (B : C)

def represented : TopPresheaf C where
  obj A := A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B
  act A D := eComp CompactlyGeneratedWeakHausdorff.{u} A D B
  id_act A := e_id_comp CompactlyGeneratedWeakHausdorff.{u} A B
  comp_act A D E := e_assoc CompactlyGeneratedWeakHausdorff.{u} A D E B

def representedEval (y : (F.obj B).obj) :
    TopPresheafMap (𝟙 C) (represented C B) F where
  app A := (ρ_ (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B)).inv ≫ ((A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) ◁
    (cgHom (ContinuousMap.const _ y) : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ F.obj B)) ≫ F.act A B
  naturality A D := by
    apply cgHom_ext
    intro z
    have e := congrArg (fun h ↦ cgUnderlyingMap h (z.1,z.2,y)) (F.comp_act A D B)
    exact e

end
end RepresentedEvalSection

section RepresentedFoldSection
open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherAlgebra.Quasicategory
  HigherToposTheory MonoidalCategory Limits SSet
open scoped Simplicial
noncomputable section
variable (C : TopologicalCategory.{u,u}) (B : C)

private def eliminateEmpty (X : CompactlyGeneratedWeakHausdorff.{u}) : emptyCG.{u} ⟶ X :=
  cgHom ⟨PEmpty.elim, by
    refine continuous_def.2 fun s _ ↦ ?_
    have h : (fun t : (emptyCG.{u}).obj ↦ PEmpty.elim t) ⁻¹' s = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ↦ PEmpty.elim t
    rw [h]
    exact isOpen_empty⟩

def representedFold : ConeCat C (represented C B) ⟶ C where
  obj x := x.elim B (fun a ↦ a)
  map x y := match x,y with
    | some A,some D => 𝟙 (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] D)
    | some A,none => 𝟙 (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B)
    | none,none => eId CompactlyGeneratedWeakHausdorff.{u} B
    | none,some _ => eliminateEmpty _
  map_id
    | some _ => Category.comp_id _
    | none => Category.id_comp _
  map_comp
    | some A,some D,some E => by
      change eComp CompactlyGeneratedWeakHausdorff.{u} A D E ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp CompactlyGeneratedWeakHausdorff.{u} A D E
      rw [Category.comp_id,id_tensorHom_id,Category.id_comp]
    | some A,some D,none => by
      change eComp CompactlyGeneratedWeakHausdorff.{u} A D B ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp CompactlyGeneratedWeakHausdorff.{u} A D B
      rw [Category.comp_id,id_tensorHom_id,Category.id_comp]
    | some A,none,none => by
      change (ρ_ (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B)).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ eId CompactlyGeneratedWeakHausdorff.{u} B) ≫ eComp CompactlyGeneratedWeakHausdorff.{u} A B B
      rw [id_tensorHom,← Iso.eq_inv_comp,e_comp_id]
    | none,none,none => by
      change (λ_ (𝟙_ CompactlyGeneratedWeakHausdorff.{u})).hom ≫ eId CompactlyGeneratedWeakHausdorff.{u} B = (eId CompactlyGeneratedWeakHausdorff.{u} B ⊗ₘ eId CompactlyGeneratedWeakHausdorff.{u} B) ≫ eComp CompactlyGeneratedWeakHausdorff.{u} B B B
      rw [tensorHom_def', Category.assoc, ← Iso.eq_inv_comp, ← leftUnitor_inv_naturality_assoc,
        e_id_comp, Category.comp_id]
    | some _,none,some _ => cgHom_ext fun p ↦ PEmpty.elim p.2
    | none,some _,_ => cgHom_ext fun p ↦ PEmpty.elim p.1
    | none,none,some _ => cgHom_ext fun p ↦ PEmpty.elim p.2

abbrev atVertex (A : C) := (SSet.const (topNerveVertex C A) : (Δ[0] : SSet.{u}) ⟶ _)
theorem fold_vertex : SSet.const (X := Δ[0]) (coneApex C (represented C B)) ≫
    topologicalNerveMap (representedFold C B) = atVertex C B := by
  rw [SSet.const_comp]
  exact congrArg SSet.const (topNerveMap_vertex (representedFold C B) (coneNone C (represented C B)))

def foldSlice : TotalAt C (represented C B) ⟶ simplicialOvercategory (atVertex C B) :=
  pullback.fst _ _ ≫ overcategoryMap (fold_vertex C B)

end
end RepresentedFoldSection

section FoldFactorSection
open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherAlgebra.Quasicategory
  HigherToposTheory MonoidalCategory Limits SSet
open scoped Simplicial
noncomputable section

variable {D : TopologicalCategory.{u,u}} (R : WideRestriction D) (Z : D)
abbrev reprValues (A : D) := R.arrows A Z
abbrev reprPre := fun (A B : D) ↦ R.comp_mem A B Z
theorem inclusion_vertex :
    atVertex (category R) Z ≫ topologicalNerveMap (inclusion R) = atVertex D Z := by
  rw [atVertex,SSet.const_comp]
  exact congrArg SSet.const (topNerveMap_vertex (inclusion R) Z)

theorem fold_inclusion :
    representedFold (category R) Z ≫ inclusion R =
      evaluation R Z (reprValues R Z) (reprPre R Z) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  intro a b
  erw [eqToHom_refl,Category.comp_id]
  cases a <;> cases b
  · exact cgHom_ext fun _ ↦ rfl
  · exact cgHom_ext fun t ↦ PEmpty.elim t
  · exact Category.id_comp _
  · exact Category.id_comp _

private theorem overFoldCongr {K X Y : SSet.{u}} {p : K ⟶ X} {q : K ⟶ Y}
    {f g : X ⟶ Y} (e : f = g) {hf : p ≫ f = q} {hg : p ≫ g = q} :
    HigherAlgebra.Quasicategory.overcategoryMap hf = HigherAlgebra.Quasicategory.overcategoryMap hg := by
  subst g
  rfl
theorem fold_factor :
    foldSlice (category R) Z ≫ overcategoryMap (inclusion_vertex R Z) =
      totalToSlice R Z (reprValues R Z) (reprPre R Z) := by
  have eq : topologicalNerveMap (representedFold (category R) Z) ≫
      topologicalNerveMap (inclusion R) =
      topologicalNerveMap (evaluation R Z (reprValues R Z) (reprPre R Z)) := by
    exact (topologicalNerveFunctor.map_comp _ _).symm.trans
      (congrArg topologicalNerveFunctor.map (fold_inclusion R Z))
  unfold foldSlice totalToSlice
  rw [Category.assoc,overcategoryMap_comp]
  congr 1
  exact overFoldCongr eq

end
end FoldFactorSection

section FoldRangeSection
open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherAlgebra.Quasicategory
  HigherToposTheory MonoidalCategory Limits SSet
open scoped Simplicial
noncomputable section

variable {D : TopologicalCategory.{u,u}} (R : WideRestriction D) (Z : D)
local notation "i" => cgSingularEnrichmentFunctor.map (inclusion R)
local notation "j" => overcategoryMap (inclusion_vertex R Z)

theorem inclusion_slice_inj {n : ℕ}
    {s t : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (atVertex (category R) Z)}
    (h : s ≫ j = t ≫ j) : s = t := by
  have e : chart s ≫ i = chart t ≫ i := (chart_map (inclusion_vertex R Z) s).symm.trans
    ((congrArg (fun x ↦ chart (C := D) (Z := Z) x) h).trans (chart_map (inclusion_vertex R Z) t))
  apply chart_injective
  exact enrichedComp_inj_of_obj_eq i
    (fun a b ↦ mono_cgSingular_subspaceInclusion (R.arrows a b))
    (congrArg (fun F ↦ F.obj) e) e

private theorem rangeComp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Subcomplex.range (f ≫ g) ≤ Subcomplex.range g := by
  rintro d _ ⟨x,rfl⟩
  exact ⟨f.app d x,rfl⟩

private theorem coneRange {X : SSet.{u}} (a b : Sing (category R))
    (v : X ⟶ (a ⟶[SSet.{u}] b)) (h : (i).obj b = (show Sing D from Z)) :
    Subcomplex.range ((v ≫ (i).map a b) ≫ eqToHom
      (congrArg (fun z : Sing D ↦ (i).obj a ⟶[SSet.{u}] z) h)) ≤
      Subcomplex.range (cgSingular.map (cgSubspaceInclusion _ (R.arrows a Z))) := by
  change (show D from b) = Z at h
  subst Z
  erw [eqToHom_refl,Category.comp_id]
  exact rangeComp _ _

theorem fold_surj {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (atVertex (category R) Z)) :
    ∃ x, x ≫ foldSlice (category R) Z = s := by
  obtain ⟨x,hx⟩ := exists_totalLift_of_ranges R Z (reprValues R Z) (reprPre R Z)
    (s ≫ j) (by
      intro a b _ _
      erw [chart_map]
      exact rangeComp ((chart s).map a b) ((i).map _ _)) (by
      intro a _
      let z : thickenedSimplex.{u} (n+1) := ⟨⟨Fin.last (n+1)⟩⟩
      have aux (H : thickenedSimplex.{u} (n+1) ⟶ Sing D)
          (e : H = chart s ≫ i) (h : H.obj z = (show Sing D from Z)) :
          Subcomplex.range (H.map a z ≫ eqToHom
            (congrArg (fun v : Sing D ↦ H.obj a ⟶[SSet.{u}] v) h)) ≤
          Subcomplex.range (cgSingular.map (cgSubspaceInclusion _ (R.arrows (H.obj a) Z))) := by
        subst H
        exact coneRange R Z _ _ ((chart s).map a z) h
      exact aux _ (chart_map (inclusion_vertex R Z) s) (chart_last Z n _))
  refine ⟨x,inclusion_slice_inj R Z ?_⟩
  erw [Category.assoc,fold_factor]
  exact hx

theorem isIso_foldSlice : IsIso (foldSlice (category R) Z) := by
  have m : Mono (foldSlice (category R) Z ≫ j) := by
    rw [fold_factor]
    exact mono_totalToSlice R Z (reprValues R Z) (reprPre R Z)
  have := mono_of_mono (foldSlice (category R) Z) j
  have : Epi (foldSlice (category R) Z) := by
    rw [NatTrans.epi_iff_epi_app]
    rintro ⟨⟨n⟩⟩
    rw [epi_iff_surjective]
    intro x
    obtain ⟨p,hp⟩ := fold_surj R Z (SSet.yonedaEquiv.symm x)
    refine ⟨SSet.yonedaEquiv p,?_⟩
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hp).trans (Equiv.apply_symm_apply _ _))
  exact isIso_of_mono_of_epi _

end
end FoldRangeSection

section FoldIdentitySection
open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherAlgebra.Quasicategory
  HigherToposTheory MonoidalCategory Limits SSet
open HigherAlgebra.SimplicialCategory
open scoped Simplicial
noncomputable section
variable (C : TopologicalCategory.{u,u}) (B : C)
def actualId := cgUnderlyingMap (eId CompactlyGeneratedWeakHausdorff.{u} B) PUnit.unit

theorem data_identity :
    edgeData C (sliceCone (atVertex C B) (actualPointOvercategoryIdentity (topNerveVertex C B))) =
      ⟨B,B,actualId C B⟩ := by
  have h : sliceCone (atVertex C B) (actualPointOvercategoryIdentity (topNerveVertex C B)) =
      SSet.const (topNerveVertex C B) := by
    unfold sliceCone atVertex
    rw [← simplicialOvercategoryHomEquiv_stdSimplex,actualPointOvercategoryIdentity_evaluation,
      SSet.comp_const]
  rw [h]
  refine (edgeData_coherent C (constantNerveEdge (C := Sing C) B)).trans ?_
  erw [coherentNerveEdgeEquiv_constantNerveEdge]
  rfl

local notation "R" => represented C B

theorem exists_identity_total :
    ∃ z : (Δ[0] : SSet.{u}) ⟶ TotalAt C R,
      coneData C R z = valueData C R B (actualId C B) ∧
      z ≫ foldSlice C B = actualPointOvercategoryIdentity (topNerveVertex C B) := by
  obtain ⟨s,hs⟩ := exists_strictTotalEdge C R (a := B) (b := B) (actualId C B) (actualId C B)
  have h := (strictTotalEdge_faces C R (a := B) (b := B) (actualId C B) (actualId C B) s hs).2
  refine ⟨_,h,?_⟩
  apply sliceCone_injective
  apply edgeData_injective
  rw [data_identity,foldSlice,← Category.assoc,sliceCone_map,edgeData_map]
  exact congrArg (mapArrowData (representedFold C B)) h

end
end FoldIdentitySection

section PointLiftSection
open CategoryTheory HigherToposTheory Limits SSet
open LeanFormalizations.Quasicategories (rightFibrations)
open scoped Simplicial
noncomputable section

theorem point_rightAnodyne {C X : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌)
    (f : X ⟶ simplicialOvercategory (SSet.const c : Δ[0] ⟶ C)) [IsIso f]
    (z : (Δ[0] : SSet.{u}) ⟶ X) (h : z ≫ f = actualPointOvercategoryIdentity c) :
    IsRightAnodyne z := by
  have ha := FiberwiseLeftKanExtension.identity_isRightAnodyne c
  rw [← h] at ha
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at ha ⊢
  exact (MorphismProperty.cancel_right_of_respectsIso rightFibrations.llp z f).mp ha


theorem pointedSliceLift {C X E : SSet.{u}} [E.Quasicategory] {p : X ⟶ C} {q : E ⟶ C}
    (hp : rightFibrations p) (hq : rightFibrations q)
    (v : X ⟶ E) (hv : v ≫ q = p) (y : E _⦋0⦌)
    (z : (Δ[0] : SSet.{u}) ⟶ X) (hz : IsRightAnodyne z) (he : z ≫ v = SSet.const y) :
    ∃ f : Over.mk p ⟶ Over.mk (simplicialOvercategoryProjection
        (SSet.const y : Δ[0] ⟶ E) ≫ q),
      f.left ≫ simplicialOvercategoryProjection _ = v ∧ RightFibrationPointwiseEquivalence f := by
  let a := actualPointOvercategoryIdentity y
  let t := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ E)
  have ht : rightFibrations t := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have : HasLiftingProperty z t := (isRightAnodyne_iff_rightAnodyneExtensions _).1 hz t ht
  have sq : CommSq a z t v := ⟨(actualPointOvercategoryIdentity_projection y).trans he.symm⟩
  let f : Over.mk p ⟶ Over.mk (t ≫ q) :=
    Over.homMk sq.lift (by change sq.lift ≫ t ≫ q = p; rw [← Category.assoc,sq.fac_right,hv])
  let i : Over.mk (z ≫ p) ⟶ Over.mk p := Over.homMk z rfl
  have hi := contravariantHEquivalences_of_isRightAnodyne i hz
  have hj : IsRightAnodyne (i ≫ f).left := by
    change IsRightAnodyne (z ≫ sq.lift)
    rw [sq.fac_left]
    exact FiberwiseLeftKanExtension.identity_isRightAnodyne y
  exact ⟨f,sq.fac_right,rightFibrationPointwiseEquivalence_of_contravariantHEquivalences f hp
    (rightFibrations.comp_mem _ _ ht hq) (contravariantHEquivalences_of_precomp hi
      (contravariantHEquivalences_of_isRightAnodyne _ hj))⟩

end
end PointLiftSection

section RepresentedPointSection
open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherAlgebra.Quasicategory
  HigherToposTheory MonoidalCategory Limits SSet
open LeanFormalizations.Quasicategories (rightFibrations)
open scoped Simplicial
noncomputable section
variable (C : TopologicalCategory.{u,u}) (F : TopPresheaf C) (B : C)
local notation "R" => represented C B

theorem represented_point [IsIso (foldSlice C B)] (y : (F.obj B).obj)
    (t : (Δ[0] : SSet.{u}) ⟶ TotalAt C F)
    (ht : coneData C F t = valueData C F B y) :
    ∃ z : (Δ[0] : SSet.{u}) ⟶ TotalAt C R, IsRightAnodyne z ∧
      z ≫ overOfPresheafMap (representedEval C F B y) = t := by
  have := topologicalNerve_quasicategory C
  obtain ⟨z,hz,he⟩ := exists_identity_total C B
  refine ⟨z,?_,?_⟩
  · exact point_rightAnodyne (topNerveVertex C B) (foldSlice C B) z he
  · apply coneData_injective
    rw [coneData_map,hz,ht]
    have hid : cgUnderlyingMap (F.act B B) (actualId C B,y) = y :=
      congrArg (fun h ↦ cgUnderlyingMap h y) (F.id_act B)
    exact congrArg (valueData C F B) hid

theorem represented_slice [IsIso (foldSlice C B)] (y : (F.obj B).obj)
    (t : (TotalAt C F) _⦋0⦌)
    (ht : coneData C F (SSet.yonedaEquiv.symm t) = valueData C F B y) :
    ∃ f : overOfPresheaf C R ⟶ Over.mk (simplicialOvercategoryProjection
        (SSet.const t : Δ[0] ⟶ TotalAt C F) ≫ (overOfPresheaf C F).hom),
      f.left ≫ simplicialOvercategoryProjection _ = overOfPresheafMap (representedEval C F B y) ∧
        RightFibrationPointwiseEquivalence f := by
  have := topologicalNerve_quasicategory C
  have hq := rightFibrations_overOfPresheaf C F
  have : InnerFibration (overOfPresheaf C F).hom :=
    (SSet.innerFibration_iff _).2 (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _ hq)
  have : (TotalAt C F).Quasicategory := quasicategory_of_innerFibration (overOfPresheaf C F).hom
  obtain ⟨z,hz,he⟩ := represented_point C F B y _ ht
  have e : SSet.yonedaEquiv.symm t = SSet.const t := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply,SSet.yonedaEquiv_const]
  refine pointedSliceLift (rightFibrations_overOfPresheaf C R) hq _ ?_ t z hz (he.trans e)
  rw [overOfPresheafMap_w]
  exact (congrArg ((overOfPresheaf C R).hom ≫ ·) (topologicalNerveFunctor.map_id C)).trans
    (Category.comp_id _)

end
end RepresentedPointSection

section ConstantFamiliesSection
open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherToposTheory MonoidalCategory
open HigherToposTheory.TopologicalCategory
noncomputable section
variable (C : TopologicalCategory.{u,u}) (F : TopPresheaf C) (B : C)

def constantValues (X : CompactlyGeneratedWeakHausdorff.{u}) : TopPresheaf C where
  obj _ := X
  act A D := CartesianMonoidalCategory.snd (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] D) X
  id_act _ := cgHom_ext fun _ ↦ rfl
  comp_act _ _ _ := cgHom_ext fun _ ↦ rfl

def constantValuesMap {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ Y) :
    TopPresheafMap (𝟙 C) (constantValues C X) (constantValues C Y) where
  app _ := f
  naturality _ _ := cgHom_ext fun _ ↦ rfl

abbrev sliceIndex := Over (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} (C := C) B)
abbrev sliceDiscrete := discreteTopologicalCategory (sliceIndex C B)
abbrev sliceForget : sliceDiscrete C B ⟶ C :=
  strictDiagramEnrichment (Over.forget (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} B))

def actAt {A D : C} (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] D).obj) : F.obj D ⟶ F.obj A :=
  (λ_ (F.obj D)).inv ≫ (cgHom (ContinuousMap.const _ v) ▷ F.obj D) ≫ F.act A D

def evaluationFamily :
    TopPresheafMap (sliceForget C B) (constantValues (sliceDiscrete C B) (F.obj B)) F where
  app A := actAt C F (A := (sliceForget C B).obj A) (D := B) (underlyingPoint A.hom)
  naturality A D := by
    change sliceIndex C B at A D
    apply cgHom_ext
    intro z
    let v : A ⟶ D := z.1
    have e := congrArg (fun h ↦ cgUnderlyingMap h
      (underlyingPoint v.left,underlyingPoint D.hom,z.2))
      (F.comp_act ((sliceForget C B).obj A) ((sliceForget C B).obj D) B)
    have w : underlyingPoint (v.left ≫ D.hom) = underlyingPoint A.hom := congrArg _ v.w
    exact (congrArg (fun t ↦ cgUnderlyingMap (F.act ((sliceForget C B).obj A) B)
      (t,z.2)) w.symm).trans e

end
end ConstantFamiliesSection

section FamilyNaturalSection
open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherToposTheory MonoidalCategory
open HigherToposTheory.TopologicalCategory
noncomputable section
variable (C : TopologicalCategory.{u,u}) (F : TopPresheaf C) (B : C)
open SSet
open scoped Simplicial
variable {A : C} (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj)

def sliceStart : sliceIndex C B := Over.mk (pointArrow (D := C) (a := A) (b := B) v)
def sliceEnd : sliceIndex C B := Over.mk (𝟙 (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} B))
def sliceStep : sliceStart C B (A := A) v ⟶ sliceEnd C B :=
  Over.homMk (pointArrow (D := C) (a := A) (b := B) v) (Category.comp_id _)

theorem family_start : (evaluationFamily C F B).app (sliceStart C B (A := A) v) =
    actAt C F (A := A) (D := B) v := rfl

theorem family_end : (evaluationFamily C F B).app (sliceEnd C B) = 𝟙 (F.obj B) := by
  apply cgHom_ext
  intro y
  exact congrArg (fun h ↦ cgUnderlyingMap h y) (F.id_act B)

theorem family_natural {G : TopPresheaf C} (τ : TopPresheafMap (𝟙 C) F G) :
    overOfPresheafMap (evaluationFamily C F B) ≫ overOfPresheafMap τ =
      overOfPresheafMap (constantValuesMap (sliceDiscrete C B) (τ.app B)) ≫
        overOfPresheafMap (evaluationFamily C G B) := by
  erw [← overOfPresheafMap_comp,← overOfPresheafMap_comp]
  apply overOfPresheafMap_congr _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
  intro a
  change sliceIndex C B at a
  change _ = _ ≫ eqToHom rfl
  apply cgHom_ext
  intro x
  exact congrArg (fun h ↦ cgUnderlyingMap h (underlyingPoint a.hom,x))
    (τ.naturality ((sliceForget C B).obj a) B)

end
end FamilyNaturalSection

section WreathReflectionEquivSection

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.TopologicalCategory (discreteSpace discreteTopologicalCategory)
open HigherAlgebra.SimplicialCategory (simplexBasepoint simplexZero_eq_basepoint singEval)
open HigherAlgebra.Topology
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial SSet.modelCategoryQuillen



noncomputable section

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance (X : TopCat.{u}) : (TopCat.toSSet.obj X).KanComplex :=
  singularSet_kanComplex X

private local instance : (Δ[0] : SSet.{u}).KanComplex :=
  kanComplex_standardPoint

/-! ### 1. Kan-complex weak-equivalence and homotopy-Cartesian helpers -/

private theorem we_iff_homotopyInverse {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (m : A ⟶ B) :
    simplicialGeometricWeakEquivalences m ↔ HasSimplicialHomotopyInverse m :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map m).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan m)

theorem isHomotopyCartesian_of_horizontal_homotopyInverse
    {P A B S : SSet.{u}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    (sq : CommSq fst snd f g)
    (hfst : HasSimplicialHomotopyInverse fst)
    (hg : HasSimplicialHomotopyInverse g) :
    IsHomotopyCartesian fst snd f g := by
  rw [← isHomotopyCartesian_flip_iff]
  let : Fibration (𝟙 S) := (fibration_iff _).2 ((fibrations SSet.{u}).id_mem S)
  rw [isHomotopyCartesian_iff_of_kanCospan sq.flip (f' := 𝟙 S) (g' := f)
    g (𝟙 A) (𝟙 S) rfl (by rw [Category.id_comp, Category.comp_id])
    hg (hasSimplicialHomotopyInverse_of_isIso _) (hasSimplicialHomotopyInverse_of_isIso _)]
  let isoId : pullback (𝟙 S) f ≅ A :=
    { hom := pullback.snd (𝟙 S) f
      inv := pullback.lift f (𝟙 A) (Category.comp_id f)
      hom_inv_id := pullback.hom_ext
        (by simp [← pullback.condition])
        (by simp)
      inv_hom_id := pullback.lift_snd _ _ _ }
  let : Fibration (pullback.snd (𝟙 S) f) := kanFibration_pullback_snd (𝟙 S) f
  let : (pullback (𝟙 S) f).KanComplex := isFibrant_of_fibration (pullback.snd (𝟙 S) f)
  let L : P ⟶ pullback (𝟙 S) f :=
    pullback.lift (snd ≫ g) (fst ≫ 𝟙 A)
      (by simp only [Category.comp_id]; exact sq.w.symm)
  have hL : L ≫ isoId.hom = fst := by
    change L ≫ pullback.snd (𝟙 S) f = fst
    rw [pullback.lift_snd, Category.comp_id]
  let K := toKanHomotopyCategory.{u}
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan]
  have : IsIso (K.map fst) := (isIso_toKanHomotopyCategory_map_iff_of_kan fst).2 hfst
  rw [← isIso_comp_right_iff _ (K.map isoId.hom), ← K.map_comp, hL]
  infer_instance

theorem isHomotopyCartesian_of_horizontal_we
    {P A B S : SSet.{u}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    (sq : CommSq fst snd f g)
    (hfst : simplicialGeometricWeakEquivalences fst)
    (hg : simplicialGeometricWeakEquivalences g) :
    IsHomotopyCartesian fst snd f g :=
  isHomotopyCartesian_of_horizontal_homotopyInverse sq
    ((we_iff_homotopyInverse fst).1 hfst) ((we_iff_homotopyInverse g).1 hg)

theorem isHomotopyCartesian_comp_of_spanGap
    {P Q X Y U V : SSet.{u}} [P.KanComplex] [Q.KanComplex]
    [X.KanComplex] [Y.KanComplex] [U.KanComplex] [V.KanComplex]
    {a : P ⟶ X} {b : Q ⟶ Y} {p : P ⟶ Q} {x : X ⟶ Y} {y : U ⟶ V}
    {l : X ⟶ U} {r : Y ⟶ V}
    (sq_lr : CommSq l x y r)
    (h1 : IsHomotopyCartesian a p x b)
    (R : KanFibrationReplacement x) (T : KanFibrationReplacement y)
    {m : R.obj ⟶ T.obj} (s : CommSq m R.p T.p r)
    (hm : R.i ≫ m = l ≫ T.i)
    (hspan : HasSimplicialHomotopyInverse (spanGap s b)) :
    IsHomotopyCartesian (a ≫ l) p y (b ≫ r) := by
  have sq_comp : CommSq (a ≫ l) p y (b ≫ r) :=
    ⟨by rw [Category.assoc, sq_lr.w, ← Category.assoc, h1.w, Category.assoc]⟩
  refine (isHomotopyCartesian_iff_exists sq_comp).2 ⟨T, ?_⟩
  have hgap1 : HasSimplicialHomotopyInverse (R.gap h1.toCommSq) :=
    h1.hasSimplicialHomotopyInverse_gap R
  have heq : R.gap h1.toCommSq ≫ spanGap s b = T.gap sq_comp := by
    apply pullback.hom_ext
    · dsimp only [KanFibrationReplacement.gap, spanGap]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc, hm,
        pullback.lift_fst, Category.assoc]
    · dsimp only [KanFibrationReplacement.gap, spanGap]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  let : Fibration R.p := R.fibration
  let : Fibration T.p := T.fibration
  let : R.obj.KanComplex := R.kanComplex_obj
  let : T.obj.KanComplex := T.kanComplex_obj
  let : Fibration (pullback.snd R.p b) := kanFibration_pullback_snd R.p b
  let : (pullback R.p b).KanComplex := isFibrant_of_fibration (pullback.snd R.p b)
  let : Fibration (pullback.snd T.p (b ≫ r)) := kanFibration_pullback_snd T.p (b ≫ r)
  let : (pullback T.p (b ≫ r)).KanComplex := isFibrant_of_fibration (pullback.snd T.p (b ≫ r))
  rw [← heq, ← isIso_toKanHomotopyCategory_map_iff_of_kan, Functor.map_comp]
  have : IsIso (toKanHomotopyCategory.map (R.gap h1.toCommSq)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hgap1
  have : IsIso (toKanHomotopyCategory.map (spanGap s b)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hspan
  infer_instance

theorem hasSimplicialHomotopyInverse_spanGap_of_precomp
    {K Q X Y U V : SSet.{u}} [K.KanComplex] [Q.KanComplex] [Y.KanComplex] [V.KanComplex]
    {x : X ⟶ Y} {y : U ⟶ V} {r : Y ⟶ V}
    (R : KanFibrationReplacement x) (T : KanFibrationReplacement y)
    {m : R.obj ⟶ T.obj} (s : CommSq m R.p T.p r)
    (b : Q ⟶ Y) (j : K ⟶ Q) (hj : HasSimplicialHomotopyInverse j)
    (hjb : HasSimplicialHomotopyInverse (spanGap s (j ≫ b))) :
    HasSimplicialHomotopyInverse (spanGap s b) := by
  let : Fibration R.p := R.fibration
  let : Fibration T.p := T.fibration
  let : R.obj.KanComplex := R.kanComplex_obj
  let : T.obj.KanComplex := T.kanComplex_obj
  let mL : pullback R.p (j ≫ b) ⟶ pullback R.p b :=
    pullback.map R.p (j ≫ b) R.p b (𝟙 R.obj) j (𝟙 Y)
      (by rw [Category.id_comp, Category.comp_id]) (Category.comp_id _).symm
  let mR : pullback T.p ((j ≫ b) ≫ r) ⟶ pullback T.p (b ≫ r) :=
    pullback.map T.p ((j ≫ b) ≫ r) T.p (b ≫ r) (𝟙 T.obj) j (𝟙 V)
      (by rw [Category.id_comp, Category.comp_id])
      (by rw [Category.comp_id, Category.assoc])
  have hmL : HasSimplicialHomotopyInverse mL :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (p := R.p) (t := j ≫ b)
      (p' := R.p) (t' := b) j (𝟙 R.obj) (𝟙 Y) (Category.comp_id _).symm
      (by rw [Category.id_comp, Category.comp_id])
      hj (hasSimplicialHomotopyInverse_of_isIso _) (hasSimplicialHomotopyInverse_of_isIso _)
  have hmR : HasSimplicialHomotopyInverse mR :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (p := T.p) (t := (j ≫ b) ≫ r)
      (p' := T.p) (t' := b ≫ r) j (𝟙 T.obj) (𝟙 V)
      (by rw [Category.comp_id, Category.assoc])
      (by rw [Category.id_comp, Category.comp_id])
      hj (hasSimplicialHomotopyInverse_of_isIso _) (hasSimplicialHomotopyInverse_of_isIso _)
  have hcomm : mL ≫ spanGap s b = spanGap s (j ≫ b) ≫ mR := by
    apply pullback.hom_ext
    · dsimp only [mL, mR, spanGap, pullback.map]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
        Category.assoc, pullback.lift_fst, Category.comp_id, pullback.lift_fst]
    · dsimp only [mL, mR, spanGap, pullback.map]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd,
        Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  let : Fibration (pullback.snd R.p (j ≫ b)) := kanFibration_pullback_snd R.p (j ≫ b)
  let : (pullback R.p (j ≫ b)).KanComplex :=
    isFibrant_of_fibration (pullback.snd R.p (j ≫ b))
  let : Fibration (pullback.snd R.p b) := kanFibration_pullback_snd R.p b
  let : (pullback R.p b).KanComplex := isFibrant_of_fibration (pullback.snd R.p b)
  let : Fibration (pullback.snd T.p ((j ≫ b) ≫ r)) :=
    kanFibration_pullback_snd T.p ((j ≫ b) ≫ r)
  let : (pullback T.p ((j ≫ b) ≫ r)).KanComplex :=
    isFibrant_of_fibration (pullback.snd T.p ((j ≫ b) ≫ r))
  let : Fibration (pullback.snd T.p (b ≫ r)) := kanFibration_pullback_snd T.p (b ≫ r)
  let : (pullback T.p (b ≫ r)).KanComplex := isFibrant_of_fibration (pullback.snd T.p (b ≫ r))
  let K_cat := toKanHomotopyCategory.{u}
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan]
  have : IsIso (K_cat.map mL) := (isIso_toKanHomotopyCategory_map_iff_of_kan mL).2 hmL
  have : IsIso (K_cat.map mR) := (isIso_toKanHomotopyCategory_map_iff_of_kan mR).2 hmR
  have : IsIso (K_cat.map (spanGap s (j ≫ b))) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hjb
  rw [← isIso_comp_left_iff (K_cat.map mL), ← K_cat.map_comp, hcomm, K_cat.map_comp]
  infer_instance

theorem isHomotopyCartesian_congr
    {P A B S : SSet.{u}} {fst fst' : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g g' : B ⟶ S}
    (h1 : fst = fst') (h2 : g = g') (h : IsHomotopyCartesian fst snd f g) :
    IsHomotopyCartesian fst' snd f g' := by
  subst h1
  subst h2
  exact h

theorem hasSimplicialHomotopyInverse_spanGap_congr
    {Q X Y U V : SSet.{u}}
    {x : X ⟶ Y} {y : U ⟶ V} {l : X ⟶ U} {r : Y ⟶ V}
    (s : CommSq l x y r) {b₁ b₂ : Q ⟶ Y} (hb : b₁ = b₂)
    (h : HasSimplicialHomotopyInverse (spanGap s b₁)) :
    HasSimplicialHomotopyInverse (spanGap s b₂) := by
  subst hb
  exact h

/-! ### 2. Discrete-slice constant-family sections and section/fiber comparison maps -/

private abbrev pointDiscreteCategory : TopologicalCategory.{u, u} :=
  discreteTopologicalCategory (Discrete PUnit.{u + 1})

private def collapseToPoint (D : TopologicalCategory.{u, u}) : D ⟶ pointDiscreteCategory.{u} where
  obj _ := ⟨PUnit.unit⟩
  map _ _ := cgHom (ContinuousMap.const _ (𝟙 (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1})))
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  map_comp _ _ _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    exact (Category.comp_id (𝟙 (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}))).symm

private def collapseConstantMap (D : TopologicalCategory.{u, u})
    (X : CompactlyGeneratedWeakHausdorff.{u}) :
    TopPresheafMap (collapseToPoint D) (constantValues D X)
      (constantValues pointDiscreteCategory.{u} X) where
  app _ := 𝟙 X
  naturality A B := by
    change CartesianMonoidalCategory.snd
        (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B) X ≫ 𝟙 X =
      ((collapseToPoint D).map A B ⊗ₘ 𝟙 X) ≫
        CartesianMonoidalCategory.snd _ X
    rw [Category.comp_id, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]

private def pointDiscreteNerveStdIso :
    topologicalNerve pointDiscreteCategory.{u} ≅ (Δ[0] : SSet.{u}) where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := SSet.const (topNerveVertex pointDiscreteCategory.{u} ⟨PUnit.unit⟩)
  hom_inv_id := by
    let e := discreteTopologicalNerveIso (Discrete PUnit.{u + 1})
    apply (cancel_mono e.inv).1
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    apply CategoryTheory.Functor.ext
    · intro i j f
      exact Subsingleton.elim _ _
    · intro i
      exact Discrete.ext (PUnit.ext _ _)
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem kanComplex_pointDiscreteNerve :
    (topologicalNerve pointDiscreteCategory.{u}).KanComplex := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : Fibration pointDiscreteNerveStdIso.{u}.hom :=
    (HomotopicalAlgebra.fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact HomotopicalAlgebra.isFibrant_of_fibration pointDiscreteNerveStdIso.{u}.hom

theorem functionSpaceDiagramPoint_post {T B B' : SSet.{u}}
    (g : T ⟶ B) (b : B ⟶ B') :
    functionSpaceDiagramPoint g ≫ (ihom T).map b = functionSpaceDiagramPoint (g ≫ b) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    functionSpaceVertexEquiv_post g b

def sectionMapOfCommSq {T E E' B B' : SSet.{u}}
    {a : E ⟶ E'} {p : E ⟶ B} {q : E' ⟶ B'} {b : B ⟶ B'}
    (sq : CommSq a p q b) {g : T ⟶ B} {g' : T ⟶ B'} (hg : g ≫ b = g') :
    sectionSpace p g ⟶ sectionSpace q g' :=
  pullback.lift (pullback.fst _ _ ≫ (ihom T).map a) (pullback.snd _ _)
    (by rw [Category.assoc, ← Functor.map_comp, sq.w, Functor.map_comp, ← Category.assoc,
      pullback.condition, Category.assoc, functionSpaceDiagramPoint_post, hg])

private theorem sectionMapOfCommSq_homEquiv {T E E' B B' K : SSet.{u}}
    {a : E ⟶ E'} {p : E ⟶ B} {q : E' ⟶ B'} {b : B ⟶ B'}
    (sq : CommSq a p q b) {g : T ⟶ B} {g' : T ⟶ B'} (hg : g ≫ b = g')
    (h : K ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv q g' K (h ≫ sectionMapOfCommSq sq hg)).val =
      (sectionSpaceHomEquiv p g K h).val ≫ a := by
  change uncurry ((h ≫ sectionMapOfCommSq sq hg) ≫ pullback.fst _ _) =
    uncurry (h ≫ pullback.fst _ _) ≫ a
  rw [Category.assoc, show sectionMapOfCommSq sq hg ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (ihom T).map a from pullback.lift_fst _ _ _,
    ← Category.assoc, uncurry_natural_right]

def fiberMapOfCommSq {E E' B B' : SSet.{u}}
    {a : E ⟶ E'} {p : E ⟶ B} {q : E' ⟶ B'} {b : B ⟶ B'}
    (sq : CommSq a p q b) {v : (Δ[0] : SSet.{u}) ⟶ B} {w : (Δ[0] : SSet.{u}) ⟶ B'}
    (h : v ≫ b = w) : pullback p v ⟶ pullback q w :=
  pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _)
    (by rw [Category.assoc, sq.w, ← Category.assoc, pullback.condition, Category.assoc, h])

theorem sectionMapOfCommSq_pointSectionEvaluation {T E E' B B' : SSet.{u}}
    {a : E ⟶ E'} {p : E ⟶ B} {q : E' ⟶ B'} {b : B ⟶ B'}
    (sq : CommSq a p q b) {g : T ⟶ B} {g' : T ⟶ B'} (hg : g ≫ b = g')
    (i : (Δ[0] : SSet.{u}) ⟶ T) :
    sectionMapOfCommSq sq hg ≫ pointSectionEvaluation q g' i =
      pointSectionEvaluation p g i ≫
        fiberMapOfCommSq sq ((Category.assoc i g b).trans (congrArg (i ≫ ·) hg)) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pointSectionEvaluation_fst_eq_family, Category.assoc,
      show fiberMapOfCommSq sq ((Category.assoc i g b).trans (congrArg (i ≫ ·) hg)) ≫
          pullback.fst _ _ = pullback.fst _ _ ≫ a
        from pullback.lift_fst _ _ _,
      ← Category.assoc (pointSectionEvaluation p g i)]
    have heval := pointSectionEvaluation_fst_eq_family p g i (𝟙 (sectionSpace p g))
    have hmap := sectionMapOfCommSq_homEquiv sq hg (𝟙 (sectionSpace p g))
    rw [Category.id_comp] at heval hmap
    rw [heval, hmap]
    simp only [Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem fiberMapOfCommSq_presheaf_comp {C D : TopologicalCategory.{u, u}}
    {Φ : C ⟶ D} {F : TopPresheaf C} {G : TopPresheaf D}
    (τ : TopPresheafMap Φ F G) (A : C)
    {v : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C}
    {w : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D}
    (hv : v = SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A))
    (hvw : v ≫ topologicalNerveMap Φ = w) :
    presheafFiberComparison C F A ≫
        eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C ↦
          pullback (overOfPresheaf C F).hom u) hv.symm) ≫
        fiberMapOfCommSq (CommSq.mk (overOfPresheafMap_w τ)) hvw =
      cgSingular.map (τ.app A) ≫
        presheafFiberComparison D G (Φ.obj A) ≫
        eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D ↦
          pullback (overOfPresheaf D G).hom u)
          (((SSet.const_comp _ _).trans (congrArg SSet.const (topNerveMap_vertex Φ A))).symm.trans
            ((congrArg (· ≫ topologicalNerveMap Φ) hv.symm).trans hvw))) := by
  subst hv
  subst hvw
  have hw : (SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A)) ≫
      topologicalNerveMap Φ = SSet.const (topNerveVertex D (Φ.obj A)) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (topNerveMap_vertex Φ A))
  have he_fst : ∀ {u₁ u₂ : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D} (hu : u₁ = u₂),
      eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D ↦
        pullback (overOfPresheaf D G).hom u) hu) ≫
        pullback.fst (overOfPresheaf D G).hom u₂ =
        pullback.fst (overOfPresheaf D G).hom u₁ := by
    rintro _ _ rfl; simp
  apply pullback.hom_ext
  · simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    rw [fiberMapOfCommSq, pullback.lift_fst, he_fst hw.symm]
    exact presheafFiberComparison_naturality_fst τ A
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem fiberMapOfCommSq_presheaf_we {C D : TopologicalCategory.{u, u}}
    {Φ : C ⟶ D} {F : TopPresheaf C} {G : TopPresheaf D}
    (τ : TopPresheafMap Φ F G) (A : C)
    {v : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C}
    {w : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D}
    (hv : v = SSet.const (X := (Δ[0] : SSet.{u})) (topNerveVertex C A))
    (hvw : v ≫ topologicalNerveMap Φ = w)
    (hτ : simplicialGeometricWeakEquivalences (cgSingular.map (τ.app A))) :
    simplicialGeometricWeakEquivalences
      (fiberMapOfCommSq (CommSq.mk (overOfPresheafMap_w τ)) hvw) := by
  have hcomm := fiberMapOfCommSq_presheaf_comp τ A hv hvw
  have hL : simplicialGeometricWeakEquivalences
      (presheafFiberComparison C F A ≫
        eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C ↦
          pullback (overOfPresheaf C F).hom u) hv.symm)) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_presheafFiberComparison C F A)
      (simplicialGeometricWeakEquivalences.of_isIso _)
  let hw_eq : SSet.const (topNerveVertex D (Φ.obj A)) = w :=
    (((SSet.const_comp _ _).trans (congrArg SSet.const (topNerveMap_vertex Φ A))).symm.trans
      ((congrArg (· ≫ topologicalNerveMap Φ) hv.symm).trans hvw))
  have hR : simplicialGeometricWeakEquivalences
      (cgSingular.map (τ.app A) ≫
        presheafFiberComparison D G (Φ.obj A) ≫
        eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D ↦
          pullback (overOfPresheaf D G).hom u) hw_eq)) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hτ
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences_presheafFiberComparison D G (Φ.obj A))
        (simplicialGeometricWeakEquivalences.of_isIso _))
  rw [← Category.assoc] at hcomm
  rw [← hcomm] at hR
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ hL hR

theorem constantValues_edgeSectionEvaluation_we
    (D : TopologicalCategory.{u, u}) (X : CompactlyGeneratedWeakHausdorff.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ topologicalNerve D)
    (h₀ : ∃ d₀ : D, stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (topNerveVertex D d₀))
    (h₁ : ∃ d₁ : D, stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (topNerveVertex D d₁))
    (i : Fin 2) :
    simplicialGeometricWeakEquivalences
      (edgeSectionEvaluation (overOfPresheaf D (constantValues D X)).hom e i) := by
  let pD := (overOfPresheaf D (constantValues D X)).hom
  have hpD : rightFibrations pD := rightFibrations_overOfPresheaf D (constantValues D X)
  fin_cases i
  · exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations pD hpD e))
  · let Pt := pointDiscreteCategory.{u}
    let pPt := (overOfPresheaf Pt (constantValues Pt X)).hom
    have hpPt_right : rightFibrations pPt := rightFibrations_overOfPresheaf Pt (constantValues Pt X)
    let : (topologicalNerve Pt).KanComplex := kanComplex_pointDiscreteNerve
    let : Fibration pPt := fibration_of_rightFibrations_of_kanComplex pPt hpPt_right
    have hpPt_kan := (HomotopicalAlgebra.fibration_iff pPt).1 inferInstance
    rw [kanFibrations_eq_left_inf_right] at hpPt_kan
    have hpPt_left : leftFibrations pPt := hpPt_kan.1
    let τ := collapseConstantMap D X
    let sq : CommSq (overOfPresheafMap τ) pD pPt (topologicalNerveMap (collapseToPoint D)) :=
      CommSq.mk (overOfPresheafMap_w τ)
    let ePt := e ≫ topologicalNerveMap (collapseToPoint D)
    have hev0_D : simplicialGeometricWeakEquivalences (edgeSectionEvaluation pD e 0) :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations pD hpD e))
    have hev0_Pt : simplicialGeometricWeakEquivalences (edgeSectionEvaluation pPt ePt 0) :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations pPt hpPt_right ePt))
    have hev1_Pt : simplicialGeometricWeakEquivalences (edgeSectionEvaluation pPt ePt 1) :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          (rlp_monomorphisms_edgeSectionEvaluation_source pPt hpPt_left ePt))
    obtain ⟨d₀, hd₀⟩ := h₀
    obtain ⟨d₁, hd₁⟩ := h₁
    have hfib0 : simplicialGeometricWeakEquivalences
        (fiberMapOfCommSq sq ((Category.assoc (stdSimplex.δ (0 : Fin 2)) e _).trans
          (congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) rfl))) := by
      apply fiberMapOfCommSq_presheaf_we τ d₀ hd₀
      change simplicialGeometricWeakEquivalences (cgSingular.map (𝟙 X))
      rw [CategoryTheory.Functor.map_id]
      exact MorphismProperty.id_mem _ _
    have hfib1 : simplicialGeometricWeakEquivalences
        (fiberMapOfCommSq sq ((Category.assoc (stdSimplex.δ (1 : Fin 2)) e _).trans
          (congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) rfl))) := by
      apply fiberMapOfCommSq_presheaf_we τ d₁ hd₁
      change simplicialGeometricWeakEquivalences (cgSingular.map (𝟙 X))
      rw [CategoryTheory.Functor.map_id]
      exact MorphismProperty.id_mem _ _
    have hsec_we : simplicialGeometricWeakEquivalences (sectionMapOfCommSq sq (g := e) rfl) := by
      have hcomm0 := sectionMapOfCommSq_pointSectionEvaluation sq (g := e) rfl
        (stdSimplex.δ (0 : Fin 2))
      have hrhs0 : simplicialGeometricWeakEquivalences
          (sectionMapOfCommSq sq (g := e) rfl ≫ edgeSectionEvaluation pPt ePt 0) := by
        change simplicialGeometricWeakEquivalences
          (sectionMapOfCommSq sq (g := e) rfl ≫ pointSectionEvaluation pPt ePt (stdSimplex.δ 0))
        rw [hcomm0]
        exact simplicialGeometricWeakEquivalences.comp_mem _ _ hev0_D hfib0
      exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hev0_Pt hrhs0
    have hcomm1 := sectionMapOfCommSq_pointSectionEvaluation sq (g := e) rfl
      (stdSimplex.δ (1 : Fin 2))
    have hlhs1 : simplicialGeometricWeakEquivalences
        (sectionMapOfCommSq sq (g := e) rfl ≫ edgeSectionEvaluation pPt ePt 1) :=
      simplicialGeometricWeakEquivalences.comp_mem _ _ hsec_we hev1_Pt
    change simplicialGeometricWeakEquivalences
      (sectionMapOfCommSq sq (g := e) rfl ≫ pointSectionEvaluation pPt ePt (stdSimplex.δ 1))
      at hlhs1
    rw [hcomm1] at hlhs1
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hfib1 hlhs1

private theorem mono_topologicalNerveMap_coneIncl (C : TopologicalCategory.{u, u})
    (F : TopPresheaf C) :
    Mono (topologicalNerveMap (coneIncl C F)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x₁ x₂ hx
  have hobj : ∀ a, x₁.obj a = x₂.obj a := fun a ↦
    Option.some.inj (congrArg (fun z ↦ z.obj a) hx)
  cases x₁ with
  | mk o₁ m₁ id₁ comp₁ =>
    cases x₂ with
    | mk o₂ m₂ id₂ comp₂ =>
      have ho : o₁ = o₂ := funext hobj
      subst ho
      refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
      rw [eqToHom_refl, Category.comp_id]
      have hmap : (fun a b ↦ m₁ a b ≫ 𝟙 (o₁ a ⟶[SSet.{u}] o₁ b)) =
          (fun a b ↦ m₂ a b ≫ 𝟙 (o₁ a ⟶[SSet.{u}] o₁ b)) :=
        eq_of_heq (EnrichedFunctor.mk.inj hx).2
      have hab := congrFun (congrFun hmap a) b
      simpa only [Category.comp_id] using hab

def sliceConstantSection (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (B : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj) (y : (F.obj B).obj) :
    (Δ[1] : SSet.{u}) ⟶
      TotalAt (sliceDiscrete C B) (constantValues (sliceDiscrete C B) (F.obj B)) :=
  (exists_strictTotalEdge (sliceDiscrete C B)
    (constantValues (sliceDiscrete C B) (F.obj B)) (sliceStep C B v) y).choose

theorem sliceConstantSection_chart (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (B : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj) (y : (F.obj B).obj) :
    chart (totalCone (sliceDiscrete C B)
      (constantValues (sliceDiscrete C B) (F.obj B)) (sliceConstantSection C F B v y)) =
      strictConeTriangle (sliceDiscrete C B)
        (constantValues (sliceDiscrete C B) (F.obj B)) (sliceStep C B v) y :=
  (exists_strictTotalEdge (sliceDiscrete C B)
    (constantValues (sliceDiscrete C B) (F.obj B)) (sliceStep C B v) y).choose_spec

set_option backward.isDefEq.respectTransparency false in
theorem sliceConstantSection_evaluationFamily_chart
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (B : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj) (y : (F.obj B).obj) :
    chart (totalCone C F
      (sliceConstantSection C F B v y ≫ overOfPresheafMap (evaluationFamily C F B))) =
      strictConeTriangle C F v y := by
  let D := sliceDiscrete C B
  let G := constantValues D (F.obj B)
  let τ := evaluationFamily C F B
  have hApex : (SSet.const (coneApex D G) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      topologicalNerveMap (coneMap τ) = SSet.const (coneApex C F) :=
    (SSet.const_comp _ _).trans
      (congrArg SSet.const (topNerveMap_vertex (coneMap τ) (coneNone D G)))
  have hCone : totalCone C F (sliceConstantSection C F B v y ≫ overOfPresheafMap τ) =
      totalCone D G (sliceConstantSection C F B v y) ≫
        HigherAlgebra.Quasicategory.overcategoryMap hApex := by
    unfold totalCone overOfPresheafMap
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
    congr 1
    unfold overConeApexMap
    have haux : ∀ (r' : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F))
        (hr : (SSet.const (coneApex D G) : (Δ[0] : SSet.{u}) ⟶ _) ≫
          topologicalNerveMap (coneMap τ) = r'),
        simplicialOvercategoryPostcomp (SSet.const (coneApex D G))
            (topologicalNerveMap (coneMap τ)) ≫
          (eqToIso (congrArg simplicialOvercategory hr)).hom =
        HigherAlgebra.Quasicategory.overcategoryMap hr := by
      rintro _ rfl
      rw [eqToIso_refl, Iso.refl_hom, Category.comp_id,
        HigherAlgebra.Quasicategory.overcategoryMap_eq_postcomp]
    exact haux _ hApex
  rw [hCone]
  erw [chart_map hApex, sliceConstantSection_chart]
  let c₁ := ComposableArrows.mk₂
    (pointArrow (D := ConeCat D G) (a := coneSome D G (sliceStart C B v))
      (b := coneSome D G (sliceEnd C B)) (sliceStep C B v))
    (pointArrow (D := ConeCat D G) (a := coneSome D G (sliceEnd C B))
      (b := coneNone D G) y)
  let c₂ := ComposableArrows.mk₂
    (pointArrow (D := ConeCat C F) (a := coneSome C F A) (b := coneSome C F B) v)
    (pointArrow (D := ConeCat C F) (a := coneSome C F B) (b := coneNone C F) y)
  change ((CoherentDiagramComparison.coherentDiagramOfFunctor (𝟭 _) ≫
      topologicalNerveFunctor.map (coneMap τ)).app (op ⦋2⦌)) c₁ =
    (CoherentDiagramComparison.coherentDiagramOfFunctor (𝟭 _)).app (op ⦋2⦌) c₂
  rw [CoherentDiagramComparison.coherentDiagramOfFunctor_comp_topologicalNerve]
  change (CoherentDiagramComparison.coherentDiagramOfFunctor (𝟭 _)).app (op ⦋2⦌)
      (c₁ ⋙ CoherentDiagramComparison.forgetEnrichmentFunctor (coneMap τ)) =
    (CoherentDiagramComparison.coherentDiagramOfFunctor (𝟭 _)).app (op ⦋2⦌) c₂
  congr 1
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    change ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
        (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} _) =
      ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
        (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} _)
    congr 1
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro u
    have he := family_end C F B
    dsimp [c₁, c₂, ComposableArrows.mk₂, ComposableArrows.mk₁, pointArrow, coneMap, τ,
      CoherentDiagramComparison.forgetEnrichmentFunctor]
    change cgUnderlyingMap ((evaluationFamily C F B).app (sliceEnd C B)) y = y
    rw [he]; rfl

abbrev sliceConstantBaseEdge (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (B : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj) (y : (F.obj B).obj) :
    (Δ[1] : SSet.{u}) ⟶ topologicalNerve (sliceDiscrete C B) :=
  sliceConstantSection C F B v y ≫
    (overOfPresheaf (sliceDiscrete C B)
      (constantValues (sliceDiscrete C B) (F.obj B))).hom

set_option backward.isDefEq.respectTransparency false in
theorem sliceConstantSection_base_endpoints
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (B : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj) (y : (F.obj B).obj) :
    stdSimplex.δ (1 : Fin 2) ≫ sliceConstantBaseEdge C F B v y =
        SSet.const (topNerveVertex (sliceDiscrete C B) (sliceStart C B v)) ∧
      stdSimplex.δ (0 : Fin 2) ≫ sliceConstantBaseEdge C F B v y =
        SSet.const (topNerveVertex (sliceDiscrete C B) (sliceEnd C B)) := by
  let e := sliceConstantBaseEdge C F B v y
  let D := sliceDiscrete C B
  let G := constantValues D (F.obj B)
  have : Mono (topologicalNerveMap (coneIncl D G)) := mono_topologicalNerveMap_coneIncl D G
  have hp : e ≫ topologicalNerveMap (coneIncl D G) =
      totalCone D G (sliceConstantSection C F B v y) ≫
        simplicialOvercategoryProjection (SSet.const (coneApex D G)) := by
    dsimp only [e, sliceConstantBaseEdge, totalCone, overOfPresheaf, D, G,
      CategoryTheory.Over.mk_hom]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  have hb := chart_base (totalCone D G (sliceConstantSection C F B v y))
  let SD := EnrichedCat.of SSet.{u} (singularEnrichment (ConeCat D G))
  constructor
  · apply (cancel_mono (topologicalNerveMap (coneIncl D G))).1
    rw [Category.assoc, hp, SSet.const_comp, topNerveMap_vertex]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ _) = _
    rw [← SSet.yonedaEquiv_naturality]
    apply (coherentNerveVertexEquiv SD).injective
    erw [topNerveVertex, Equiv.apply_symm_apply, hb, sliceConstantSection_chart,
      coherentNerveVertexEquiv_eval]
    rfl
  · apply (cancel_mono (topologicalNerveMap (coneIncl D G))).1
    rw [Category.assoc, hp, SSet.const_comp, topNerveMap_vertex]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ _) = _
    rw [← SSet.yonedaEquiv_naturality]
    apply (coherentNerveVertexEquiv SD).injective
    erw [topNerveVertex, Equiv.apply_symm_apply, hb, sliceConstantSection_chart,
      coherentNerveVertexEquiv_eval]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem sliceConstantBaseEdge_original
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (B : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj) (y : (F.obj B).obj) :
    sliceConstantBaseEdge C F B v y ≫ topologicalNerveMap (sliceForget C B) =
        (sliceConstantSection C F B v y ≫ overOfPresheafMap (evaluationFamily C F B)) ≫
          (overOfPresheaf C F).hom ∧
      stdSimplex.δ (1 : Fin 2) ≫
          ((sliceConstantSection C F B v y ≫ overOfPresheafMap (evaluationFamily C F B)) ≫
            (overOfPresheaf C F).hom) =
        SSet.const (topNerveVertex C A) ∧
      stdSimplex.δ (0 : Fin 2) ≫
          ((sliceConstantSection C F B v y ≫ overOfPresheafMap (evaluationFamily C F B)) ≫
            (overOfPresheaf C F).hom) =
        SSet.const (topNerveVertex C B) := by
  obtain ⟨h₁, h₀⟩ := sliceConstantSection_base_endpoints C F B v y
  have heq : sliceConstantBaseEdge C F B v y ≫ topologicalNerveMap (sliceForget C B) =
      (sliceConstantSection C F B v y ≫ overOfPresheafMap (evaluationFamily C F B)) ≫
        (overOfPresheaf C F).hom := by
    dsimp only [sliceConstantBaseEdge]
    rw [Category.assoc, ← overOfPresheafMap_w (evaluationFamily C F B), ← Category.assoc]
  refine ⟨heq, ?_, ?_⟩
  · rw [← heq, ← Category.assoc, h₁, SSet.const_comp]
    exact congrArg SSet.const (topNerveMap_vertex (sliceForget C B) (sliceStart C B v))
  · rw [← heq, ← Category.assoc, h₀, SSet.const_comp]
    exact congrArg SSet.const (topNerveMap_vertex (sliceForget C B) (sliceEnd C B))

/-! ### 3. Section-diagram points and overcategory slice replacements -/

def sectionDiagramPoint {T E B : SSet.{u}} (π : E ⟶ B) (g : T ⟶ E) :
    (Δ[0] : SSet.{u}) ⟶ sectionSpace π (g ≫ π) :=
  pullback.lift (functionSpaceDiagramPoint g) (𝟙 (Δ[0] : SSet.{u}))
    (by rw [Category.id_comp]; exact functionSpaceDiagramPoint_post g π)

def vertexDiagramPoint {E B : SSet.{u}} (π : E ⟶ B) (v : (Δ[0] : SSet.{u}) ⟶ E) :
    (Δ[0] : SSet.{u}) ⟶ pullback π (v ≫ π) :=
  pullback.lift v (𝟙 (Δ[0] : SSet.{u})) (Category.id_comp (v ≫ π)).symm

private theorem sectionDiagramPoint_homEquiv_val {T E B : SSet.{u}} (π : E ⟶ B) (g : T ⟶ E) :
    (sectionSpaceHomEquiv π (g ≫ π) (Δ[0] : SSet.{u}) (sectionDiagramPoint π g)).val =
      CartesianMonoidalCategory.fst T (Δ[0] : SSet.{u}) ≫ g := by
  change uncurry (sectionDiagramPoint π g ≫ pullback.fst _ _) = _
  rw [sectionDiagramPoint, pullback.lift_fst]
  have hid : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [hid, Category.id_comp] using uncurry_functionSpaceDiagramPoint g (Δ[0] : SSet.{u})

theorem sectionDiagramPoint_pointSectionEvaluation {T E B : SSet.{u}}
    (π : E ⟶ B) (g : T ⟶ E) (i : (Δ[0] : SSet.{u}) ⟶ T) :
    sectionDiagramPoint π g ≫ pointSectionEvaluation π (g ≫ π) i =
      vertexDiagramPoint π (i ≫ g) ≫
        eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ B ↦ pullback π u)
          (Category.assoc i g π)) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pointSectionEvaluation_fst_eq_family,
      sectionDiagramPoint_homEquiv_val, Category.assoc]
    erw [pullback_fst_after_point_cast π (Category.assoc i g π)]
    rw [vertexDiagramPoint, pullback.lift_fst,
      ← Category.assoc (i ▷ (Δ[0] : SSet.{u})),
      CartesianMonoidalCategory.whiskerRight_fst]
    simp only [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc]
    have hid : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hid, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem isPullback_sectionSpacePostcompose {T X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX) (e : T ⟶ B) :
    IsPullback (pullback.fst ((ihom T).map pX) (functionSpaceDiagramPoint e))
      (sectionSpacePostcompose pX π α hp e)
      ((ihom T).map α)
      (pullback.fst ((ihom T).map π) (functionSpaceDiagramPoint e)) := by
  refine IsPullback.of_bot ?_
    (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback ((ihom T).map π) (functionSpaceDiagramPoint e))
  rw [show sectionSpacePostcompose pX π α hp e ≫
      pullback.snd ((ihom T).map π) (functionSpaceDiagramPoint e) =
      pullback.snd ((ihom T).map pX) (functionSpaceDiagramPoint e) from pullback.lift_snd _ _ _,
    ← Functor.map_comp, hp]
  exact IsPullback.of_hasPullback ((ihom T).map pX) (functionSpaceDiagramPoint e)

private theorem isPullback_sectionSpace_over {T X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX) (g : T ⟶ E) :
    let liftToSec : sectionSpace α g ⟶ sectionSpace pX (g ≫ π) :=
      pullback.lift (pullback.fst ((ihom T).map α) (functionSpaceDiagramPoint g))
        (pullback.snd ((ihom T).map α) (functionSpaceDiagramPoint g))
        (by rw [← hp, Functor.map_comp, ← Category.assoc, pullback.condition,
          Category.assoc, functionSpaceDiagramPoint_post])
    IsPullback liftToSec (pullback.snd ((ihom T).map α) (functionSpaceDiagramPoint g))
      (sectionSpacePostcompose pX π α hp (g ≫ π)) (sectionDiagramPoint π g) := by
  intro liftToSec
  have hw : liftToSec ≫ sectionSpacePostcompose pX π α hp (g ≫ π) =
      pullback.snd ((ihom T).map α) (functionSpaceDiagramPoint g) ≫ sectionDiagramPoint π g := by
    apply pullback.hom_ext
    · dsimp only [liftToSec, sectionSpacePostcompose, sectionDiagramPoint]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, pullback.lift_fst, pullback.condition]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine IsPullback.of_right ?_ hw (isPullback_sectionSpacePostcompose pX π α hp (g ≫ π))
  rw [show liftToSec ≫ pullback.fst _ _ = pullback.fst ((ihom T).map α) (functionSpaceDiagramPoint g)
      from pullback.lift_fst _ _ _,
    show sectionDiagramPoint π g ≫ pullback.fst _ _ = functionSpaceDiagramPoint g
      from pullback.lift_fst _ _ _]
  exact IsPullback.of_hasPullback ((ihom T).map α) (functionSpaceDiagramPoint g)

private def sectionSpaceFiberIso {T X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX) (g : T ⟶ E) :
    sectionSpace α g ≅
      pullback (sectionSpacePostcompose pX π α hp (g ≫ π)) (sectionDiagramPoint π g) :=
  (isPullback_sectionSpace_over pX π α hp g).isoPullback

private theorem isPullback_strictVertexFiber {X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX) (w : (Δ[0] : SSet.{u}) ⟶ B) :
    IsPullback (pullback.fst pX w) (vertexFiberMap pX π α hp w) α (pullback.fst π w) := by
  refine IsPullback.of_bot ?_
    (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback π w)
  rw [show vertexFiberMap pX π α hp w ≫ pullback.snd π w = pullback.snd pX w
      from pullback.lift_snd _ _ _, hp]
  exact IsPullback.of_hasPullback pX w

private theorem isPullback_vertexFiber_over {X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX) (v : (Δ[0] : SSet.{u}) ⟶ E) :
    let liftToFib : pullback α v ⟶ pullback pX (v ≫ π) :=
      pullback.lift (pullback.fst α v) (pullback.snd α v)
        (by rw [← hp, ← Category.assoc, pullback.condition, Category.assoc])
    IsPullback liftToFib (pullback.snd α v)
      (vertexFiberMap pX π α hp (v ≫ π)) (vertexDiagramPoint π v) := by
  intro liftToFib
  have hw : liftToFib ≫ vertexFiberMap pX π α hp (v ≫ π) =
      pullback.snd α v ≫ vertexDiagramPoint π v := by
    apply pullback.hom_ext
    · dsimp only [liftToFib, vertexFiberMap, vertexDiagramPoint]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, pullback.lift_fst, pullback.condition]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine IsPullback.of_right ?_ hw (isPullback_strictVertexFiber pX π α hp (v ≫ π))
  rw [show liftToFib ≫ pullback.fst _ _ = pullback.fst α v from pullback.lift_fst _ _ _,
    show vertexDiagramPoint π v ≫ pullback.fst _ _ = v from pullback.lift_fst _ _ _]
  exact IsPullback.of_hasPullback α v

private def vertexFiberOfOverIso {X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX) (v : (Δ[0] : SSet.{u}) ⟶ E) :
    pullback α v ≅
      pullback (vertexFiberMap pX π α hp (v ≫ π)) (vertexDiagramPoint π v) :=
  (isPullback_vertexFiber_over pX π α hp v).isoPullback

private def vertexFiberCastAux {X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX)
    {v₁ v₂ : (Δ[0] : SSet.{u}) ⟶ B} (hv : v₁ = v₂)
    {q₁ : (Δ[0] : SSet.{u}) ⟶ pullback π v₁}
    {q₂ : (Δ[0] : SSet.{u}) ⟶ pullback π v₂}
    (hq : q₁ ≫ eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ B ↦ pullback π u) hv) = q₂) :
    pullback (vertexFiberMap pX π α hp v₁) q₁ ≅
      pullback (vertexFiberMap pX π α hp v₂) q₂ := by
  subst hv
  simp only [eqToHom_refl, Category.comp_id] at hq
  subst hq
  exact Iso.refl _

private theorem vertexFiberCastAux_hom_fst {X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX)
    {v₁ v₂ : (Δ[0] : SSet.{u}) ⟶ B} (hv : v₁ = v₂)
    {q₁ : (Δ[0] : SSet.{u}) ⟶ pullback π v₁}
    {q₂ : (Δ[0] : SSet.{u}) ⟶ pullback π v₂}
    (hq : q₁ ≫ eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ B ↦ pullback π u) hv) = q₂) :
    (vertexFiberCastAux pX π α hp hv hq).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫
        eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ B ↦ pullback pX u) hv) := by
  subst hv
  simp only [eqToHom_refl, Category.comp_id] at hq
  subst hq
  simp [vertexFiberCastAux]

private def vertexFiberCastIso {X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX)
    (s : (Δ[1] : SSet.{u}) ⟶ E) (i : Fin 2) :
    pullback (vertexFiberMap pX π α hp ((stdSimplex.δ i ≫ s) ≫ π))
        (vertexDiagramPoint π (stdSimplex.δ i ≫ s)) ≅
      pullback (vertexFiberMap pX π α hp (stdSimplex.δ i ≫ (s ≫ π)))
        (sectionDiagramPoint π s ≫ edgeSectionEvaluation π (s ≫ π) i) :=
  vertexFiberCastAux pX π α hp (Category.assoc (stdSimplex.δ i) s π)
    (sectionDiagramPoint_pointSectionEvaluation π s (stdSimplex.δ i)).symm

private theorem edgeSectionEvaluation_comp_spanGap {X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX)
    (s : (Δ[1] : SSet.{u}) ⟶ E) (i : Fin 2) :
    let sq : CommSq (edgeSectionEvaluation pX (s ≫ π) i)
        (sectionSpacePostcompose pX π α hp (s ≫ π))
        (vertexFiberMap pX π α hp (stdSimplex.δ i ≫ (s ≫ π)))
        (edgeSectionEvaluation π (s ≫ π) i) :=
      ⟨(sectionSpacePostcompose_edgeSectionEvaluation pX π α hp (s ≫ π) i).symm⟩
    edgeSectionEvaluation α s i ≫
        (vertexFiberOfOverIso pX π α hp (stdSimplex.δ i ≫ s)).hom ≫
        (vertexFiberCastIso pX π α hp s i).hom =
      (sectionSpaceFiberIso pX π α hp s).hom ≫ spanGap sq (sectionDiagramPoint π s) := by
  intro sq
  apply pullback.hom_ext
  · have hL : (edgeSectionEvaluation α s i ≫
        (vertexFiberOfOverIso pX π α hp (stdSimplex.δ i ≫ s)).hom ≫
        (vertexFiberCastIso pX π α hp s i).hom) ≫ pullback.fst _ _ =
        edgeSectionEvaluation α s i ≫
          ((vertexFiberOfOverIso pX π α hp (stdSimplex.δ i ≫ s)).hom ≫ pullback.fst _ _) ≫
          eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ B ↦ pullback pX u)
            (Category.assoc (stdSimplex.δ i) s π)) := by
      refine (Category.assoc _ _ _).trans ?_
      refine congrArg (edgeSectionEvaluation α s i ≫ ·) ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·)
        (vertexFiberCastAux_hom_fst pX π α hp (Category.assoc (stdSimplex.δ i) s π) _)).trans ?_
      exact (Category.assoc _ _ _).symm
    have hR : ((sectionSpaceFiberIso pX π α hp s).hom ≫ spanGap sq (sectionDiagramPoint π s)) ≫
        pullback.fst _ _ =
        ((sectionSpaceFiberIso pX π α hp s).hom ≫ pullback.fst _ _) ≫
          edgeSectionEvaluation pX (s ≫ π) i :=
      (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm)
    rw [hL]
    refine Eq.trans ?_ hR.symm
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      erw [pullback_fst_after_point_cast pX (Category.assoc (stdSimplex.δ i) s π)]
      dsimp only [vertexFiberOfOverIso, sectionSpaceFiberIso]
      rw [(isPullback_vertexFiber_over pX π α hp (stdSimplex.δ i ≫ s)).isoPullback_hom_fst,
        pullback.lift_fst, Category.assoc, edgeSectionEvaluation_fst_eq_family,
        ← Category.id_comp (edgeSectionEvaluation α s i), Category.assoc,
        edgeSectionEvaluation_fst_eq_family,
        (isPullback_sectionSpace_over pX π α hp s).isoPullback_hom_fst]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      exact congrArg uncurry ((Category.id_comp _).trans (pullback.lift_fst _ _ _).symm)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem fibration_sectionSpacePostcompose_of_rightFibrations {T X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX)
    (hα : rightFibrations α) (hπ : rightFibrations π) (e : T ⟶ B) :
    Fibration (sectionSpacePostcompose pX π α hp e) := by
  have hihom : rightFibrations ((ihom T).map α) :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_ihom_map T ((isRightFibration_iff_rightFibrations α).2 hα))
  have hpost : rightFibrations (sectionSpacePostcompose pX π α hp e) :=
    rightFibrations.of_isPullback (isPullback_sectionSpacePostcompose pX π α hp e) hihom
  let : (sectionSpace π e).KanComplex := sectionSpace_kanComplex_of_rightFibration π hπ e
  exact fibration_of_rightFibrations_of_kanComplex _ hpost

private theorem fibration_strictVertexFiberMap {X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX)
    (hα : rightFibrations α) (hπ : rightFibrations π) (w : (Δ[0] : SSet.{u}) ⟶ B) :
    Fibration (vertexFiberMap pX π α hp w) := by
  have hfib : rightFibrations (vertexFiberMap pX π α hp w) :=
    rightFibrations.of_isPullback (isPullback_strictVertexFiber pX π α hp w) hα
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback π w).KanComplex := kanComplex_pullback_of_rightFibrations π hπ w
  exact fibration_of_rightFibrations_of_kanComplex _ hfib

private theorem hasSimplicialHomotopyInverse_sectionSpacePostcompose_of_pointwise
    {X X' B : SSet.{u}} {p : X ⟶ B} {q : X' ⟶ B}
    (hp : rightFibrations p) (hq : rightFibrations q)
    (f : Over.mk p ⟶ Over.mk q)
    (hf : RightFibrationPointwiseEquivalence f)
    (e : (Δ[1] : SSet.{u}) ⟶ B) :
    HasSimplicialHomotopyInverse (sectionSpacePostcompose p q f.left f.w e) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (sectionSpace p e).KanComplex := sectionSpace_kanComplex_of_rightFibration p hp e
  let : (sectionSpace q e).KanComplex := sectionSpace_kanComplex_of_rightFibration q hq e
  let : (pullback p (stdSimplex.δ (0 : Fin 2) ≫ e)).KanComplex :=
    kanComplex_pullback_of_rightFibrations p hp _
  let : (pullback q (stdSimplex.δ (0 : Fin 2) ≫ e)).KanComplex :=
    kanComplex_pullback_of_rightFibrations q hq _
  have hev_p : HasSimplicialHomotopyInverse (edgeSectionEvaluation p e 0) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations p hp e)
  have hev_q : HasSimplicialHomotopyInverse (edgeSectionEvaluation q e 0) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations q hq e)
  have hfib : HasSimplicialHomotopyInverse
      (vertexFiberMap p q f.left f.w (stdSimplex.δ (0 : Fin 2) ≫ e)) :=
    hf (stdSimplex.δ (0 : Fin 2) ≫ e)
  have hcomm := sectionSpacePostcompose_edgeSectionEvaluation p q f.left f.w e 0
  let K := toKanHomotopyCategory.{u}
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan]
  have : IsIso (K.map (edgeSectionEvaluation p e 0)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hev_p
  have : IsIso (K.map (edgeSectionEvaluation q e 0)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hev_q
  have : IsIso (K.map (vertexFiberMap p q f.left f.w (stdSimplex.δ (0 : Fin 2) ≫ e))) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hfib
  rw [← isIso_comp_right_iff _ (K.map (edgeSectionEvaluation q e 0)),
    ← K.map_comp, hcomm, K.map_comp]
  infer_instance

theorem exists_represented_slice_replacements
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (B : C.Obj)
    [IsIso (foldSlice C B)]
    (y : (F.obj B).obj) (t : (TotalAt C F) _⦋0⦌)
    (ht : coneData C F (SSet.yonedaEquiv.symm t) = valueData C F B y)
    (s : (Δ[1] : SSet.{u}) ⟶ TotalAt C F) (i : Fin 2) :
    let R_B := represented C B
    let τ_y := representedEval C F B y
    let P_R := (overOfPresheaf C R_B).hom
    let π_F := (overOfPresheaf C F).hom
    let e_C := s ≫ π_F
    let x_sec := sectionSpacePostcompose P_R π_F (overOfPresheafMap τ_y)
      (overOfPresheafMap_w τ_y) e_C
    let y_fib := vertexFiberMap P_R π_F (overOfPresheafMap τ_y)
      (overOfPresheafMap_w τ_y) (stdSimplex.δ i ≫ e_C)
    ∃ (T_sec : KanFibrationReplacement x_sec)
      (T_fib : KanFibrationReplacement y_fib)
      (m : T_sec.obj ⟶ T_fib.obj)
      (sq : CommSq m T_sec.p T_fib.p (edgeSectionEvaluation π_F e_C i)),
      T_sec.i ≫ m = edgeSectionEvaluation P_R e_C i ≫ T_fib.i ∧
      (HasSimplicialHomotopyInverse
          (edgeSectionEvaluation
            (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ TotalAt C F))
            s i) ↔
        HasSimplicialHomotopyInverse (spanGap sq (sectionDiagramPoint π_F s))) := by
  intro R_B τ_y P_R π_F e_C x_sec y_fib
  obtain ⟨φ, hφ_proj, hφ_equiv⟩ := represented_slice C F B y t ht
  let q_t := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ TotalAt C F)
  let P_S := q_t ≫ π_F
  have hP_R : rightFibrations P_R := rightFibrations_overOfPresheaf C R_B
  have hπ_F : rightFibrations π_F := rightFibrations_overOfPresheaf C F
  have hE_qc : (TotalAt C F).Quasicategory := by
    let : (topologicalNerve C).Quasicategory := topologicalNerve_quasicategory C
    have hp_book : IsRightFibration π_F := (isRightFibration_iff_rightFibrations π_F).2 hπ_F
    let : InnerFibration π_F := ⟨by
      rintro _ _ _ @⟨n, j, hj, _⟩
      exact hp_book (n + 1) j hj⟩
    exact SSet.quasicategory_of_innerFibration π_F
  have hq_t : rightFibrations q_t :=
    (isRightFibration_iff_rightFibrations q_t).1
      (isRightFibration_simplicialOvercategoryProjection _)
  have hP_S : rightFibrations P_S := rightFibrations.comp_mem _ _ hq_t hπ_F
  have hsec_fac : sectionSpacePostcompose P_R P_S φ.left φ.w e_C ≫
      sectionSpacePostcompose P_S π_F q_t rfl e_C = x_sec := by
    apply pullback.hom_ext
    · dsimp only [x_sec, sectionSpacePostcompose]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, ← Functor.map_comp, hφ_proj, pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hfib_fac : vertexFiberMap P_R P_S φ.left φ.w (stdSimplex.δ i ≫ e_C) ≫
      vertexFiberMap P_S π_F q_t rfl (stdSimplex.δ i ≫ e_C) = y_fib := by
    refine (vertexFiberMap_comp P_R P_S π_F φ.left q_t φ.w rfl (stdSimplex.δ i ≫ e_C)).trans ?_
    apply pullback.hom_ext
    · rw [vertexFiberMap, pullback.lift_fst, show y_fib ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ overOfPresheafMap τ_y from pullback.lift_fst _ _ _,
        show φ.left ≫ q_t = overOfPresheafMap τ_y from hφ_proj]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let T_sec : KanFibrationReplacement x_sec :=
    { obj := sectionSpace P_S e_C
      i := sectionSpacePostcompose P_R P_S φ.left φ.w e_C
      p := sectionSpacePostcompose P_S π_F q_t rfl e_C
      fac := hsec_fac
      fibration := fibration_sectionSpacePostcompose_of_rightFibrations P_S π_F q_t rfl hq_t hπ_F e_C
      hasSimplicialHomotopyInverse :=
        hasSimplicialHomotopyInverse_sectionSpacePostcompose_of_pointwise hP_R hP_S φ hφ_equiv e_C }
  let T_fib : KanFibrationReplacement y_fib :=
    { obj := pullback P_S (stdSimplex.δ i ≫ e_C)
      i := vertexFiberMap P_R P_S φ.left φ.w (stdSimplex.δ i ≫ e_C)
      p := vertexFiberMap P_S π_F q_t rfl (stdSimplex.δ i ≫ e_C)
      fac := hfib_fac
      fibration :=
        fibration_strictVertexFiberMap P_S π_F q_t rfl hq_t hπ_F (stdSimplex.δ i ≫ e_C)
      hasSimplicialHomotopyInverse := hφ_equiv (stdSimplex.δ i ≫ e_C) }
  let m : T_sec.obj ⟶ T_fib.obj := edgeSectionEvaluation P_S e_C i
  let sq : CommSq m T_sec.p T_fib.p (edgeSectionEvaluation π_F e_C i) :=
    ⟨(sectionSpacePostcompose_edgeSectionEvaluation P_S π_F q_t rfl e_C i).symm⟩
  refine ⟨T_sec, T_fib, m, sq,
    sectionSpacePostcompose_edgeSectionEvaluation P_R P_S φ.left φ.w e_C i, ?_⟩
  have hspan := edgeSectionEvaluation_comp_spanGap P_S π_F q_t rfl s i
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (sectionSpace q_t s).KanComplex := sectionSpace_kanComplex_of_rightFibration q_t hq_t s
  let : (pullback q_t (stdSimplex.δ i ≫ s)).KanComplex :=
    kanComplex_pullback_of_rightFibrations q_t hq_t _
  let : Fibration T_sec.p := T_sec.fibration
  let : Fibration T_fib.p := T_fib.fibration
  let : Fibration (pullback.snd T_sec.p (sectionDiagramPoint π_F s)) :=
    kanFibration_pullback_snd T_sec.p (sectionDiagramPoint π_F s)
  let : (pullback T_sec.p (sectionDiagramPoint π_F s)).KanComplex :=
    isFibrant_of_fibration (pullback.snd T_sec.p (sectionDiagramPoint π_F s))
  let : Fibration (pullback.snd T_fib.p (sectionDiagramPoint π_F s ≫ edgeSectionEvaluation π_F e_C i)) :=
    kanFibration_pullback_snd T_fib.p (sectionDiagramPoint π_F s ≫ edgeSectionEvaluation π_F e_C i)
  let : (pullback T_fib.p (sectionDiagramPoint π_F s ≫ edgeSectionEvaluation π_F e_C i)).KanComplex :=
    isFibrant_of_fibration
      (pullback.snd T_fib.p (sectionDiagramPoint π_F s ≫ edgeSectionEvaluation π_F e_C i))
  let K := toKanHomotopyCategory.{u}
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_toKanHomotopyCategory_map_iff_of_kan]
  let isoL := sectionSpaceFiberIso P_S π_F q_t rfl s
  let isoR := vertexFiberOfOverIso P_S π_F q_t rfl (stdSimplex.δ i ≫ s) ≪≫
    vertexFiberCastIso P_S π_F q_t rfl s i
  have hiso : edgeSectionEvaluation q_t s i ≫ isoR.hom =
      isoL.hom ≫ spanGap sq (sectionDiagramPoint π_F s) :=
    (Category.assoc _ _ _).symm.trans hspan
  rw [← isIso_comp_right_iff _ (K.map isoR.hom), ← K.map_comp, hiso,
    K.map_comp, isIso_comp_left_iff]

end
end WreathReflectionEquivSection

section LocalIntervalFiberSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
  HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherAlgebra.SimplicialCategory (simplexBasepoint simplexZero_eq_basepoint singEval
  singEval_map)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial SSet.modelCategoryQuillen



noncomputable section

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance (X : TopCat.{u}) : (TopCat.toSSet.obj X).KanComplex :=
  singularSet_kanComplex X

private local instance : (Δ[0] : SSet.{u}).KanComplex :=
  kanComplex_standardPoint

/-! ### 1. Simplicial vertex-fiber and singular-fiber cospan comparison -/

abbrev ptConst {Y : SSet.{u}} (y : Y _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Y :=
  SSet.const (X := (Δ[0] : SSet.{u})) y

private theorem we_iff_homotopyInverse' {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (m : A ⟶ B) :
    simplicialGeometricWeakEquivalences m ↔ HasSimplicialHomotopyInverse m :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map m).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan m)

theorem yonedaEquiv_symm_eq_const {X : SSet.{u}} (z : X _⦋0⦌) :
    SSet.yonedaEquiv.symm z = ptConst z := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change z = X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun x ↦ Fin.ext (by change (0 : ℕ) = x.1; have hx : x.1 < 1 := x.2; omega)))
  rw [h0, op_id, X.map_id]
  rfl

private theorem isPullback_strictVertexFiber' {X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX) (w : (Δ[0] : SSet.{u}) ⟶ B) :
    IsPullback (pullback.fst pX w) (vertexFiberMap pX π α hp w) α (pullback.fst π w) := by
  refine IsPullback.of_bot ?_
    (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback π w)
  rw [show vertexFiberMap pX π α hp w ≫ pullback.snd π w = pullback.snd pX w
      from pullback.lift_snd _ _ _, hp]
  exact IsPullback.of_hasPullback pX w

private theorem fibration_strictVertexFiberMap' {X E B : SSet.{u}}
    (pX : X ⟶ B) (π : E ⟶ B) (α : X ⟶ E) (hp : α ≫ π = pX)
    (hα : rightFibrations α) (hπ : rightFibrations π) (w : (Δ[0] : SSet.{u}) ⟶ B) :
    Fibration (vertexFiberMap pX π α hp w) := by
  have hfib : rightFibrations (vertexFiberMap pX π α hp w) :=
    rightFibrations.of_isPullback (isPullback_strictVertexFiber' pX π α hp w) hα
  let : (pullback π w).KanComplex := kanComplex_pullback_of_rightFibrations π hπ w
  exact fibration_of_rightFibrations_of_kanComplex _ hfib

private theorem arrowData_eq_snd {D : TopologicalCategory.{u, u}}
    {a₁ a₂ b₁ b₂ : D.Obj}
    {v₁ : (a₁ ⟶[CompactlyGeneratedWeakHausdorff.{u}] b₁).obj}
    {v₂ : (a₂ ⟶[CompactlyGeneratedWeakHausdorff.{u}] b₂).obj}
    (h : (⟨a₁, ⟨b₁, v₁⟩⟩ : ArrowData D) = ⟨a₂, ⟨b₂, v₂⟩⟩) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ HEq v₁ v₂ := by
  cases h
  exact ⟨rfl, rfl, HEq.rfl⟩

private theorem eqToHom_app_heq' {X Y : SSet.{u}} (h : X = Y) (n : SimplexCategoryᵒᵖ)
    (x : X.obj n) : HEq ((eqToHom h).app n x) x := by
  cases h
  exact HEq.rfl

private theorem endpointVertex_heq.{u'} {D : TopologicalCategory.{u', u'}}
    (L : thickenedSimplex.{u'} 1 ⟶ EnrichedCat.of SSet.{u'} (singularEnrichment D))
    (a b : D.Obj)
    (ha : L.obj coherentIntervalSource.{u'} = a) (hb : L.obj coherentIntervalTarget.{u'} = b)
    (hab : coherentIntervalSource.{u'}.as ≤ coherentIntervalTarget.{u'}.as) :
    HEq (SSet.unitHomEquiv _ (coherentIntervalPathIso.{u'}.hom ≫ homMap L ha hb))
      (endpointVertex L coherentIntervalSource.{u'} coherentIntervalTarget.{u'} hab) := by
  cases ha
  cases hb
  have hsub_path : Subsingleton
      ((coherentIntervalSource.{u'} ⟶[SSet.{u'}] coherentIntervalTarget.{u'}) _⦋0⦌) :=
    ((coherentIntervalPathIso.{u'}.app (op ⦋0⦌)).toEquiv.symm).injective.subsingleton
      (β := PUnit.{u' + 1})
  change ((L.map coherentIntervalSource.{u'} coherentIntervalTarget.{u'}).app (op ⦋0⦌)
      (coherentIntervalPathIso.{u'}.hom.app (op ⦋0⦌) (PUnit.unit : (𝟙_ SSet.{u'}) _⦋0⦌))) ≍
    ((L.map coherentIntervalSource.{u'} coherentIntervalTarget.{u'}).app (op ⦋0⦌)
      (nerveEquiv.symm (thickeningEndpointPath coherentIntervalSource.{u'}.as
        coherentIntervalTarget.{u'}.as hab)))
  exact heq_of_eq (congrArg ((L.map coherentIntervalSource.{u'} coherentIntervalTarget.{u'}).app (op ⦋0⦌))
    (hsub_path.elim _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem coherentNerveEdge_toSliceCone
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A : C.Obj)
    (w : (Δ[0] : SSet.{u}) ⟶ TotalAt C F)
    (hw_base : w ≫ (overOfPresheaf C F).hom = ptConst (topNerveVertex C A)) :
    let SC := cgSingularEnrichmentFunctor.obj (ConeCat C F)
    let vSome : (simplicialNerveFunctor.obj SC) _⦋0⦌ := topNerveVertex (ConeCat C F) (coneSome C F A)
    let vNone : (simplicialNerveFunctor.obj SC) _⦋0⦌ := coneApex C F
    let p_target : pullback (overOfPresheaf C F).hom (ptConst (topNerveVertex C A)) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift w (𝟙 (Δ[0] : SSet.{u}))
        (by rw [Category.id_comp]; exact hw_base))
    let rm_v : (HigherToposTheory.rightMappingSpace vSome vNone) _⦋0⦌ :=
      (presheafFiberIsoApexFiber C F A).hom.app (op ⦋0⦌) p_target
    let e : Edge vSome vNone := rightMappingSpaceEdgeEquiv vSome vNone rm_v
    (SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) =
      sliceCone (ptConst (coneApex C F)) (totalCone C F w) := by
  intro SC vSome vNone p_target rm_v e
  have hv := rightMappingSpaceHomEquiv_vertex rm_v
  have hrm_eq : SSet.yonedaEquiv.symm rm_v =
      pullback.lift w (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.id_comp]; exact hw_base) ≫
        (presheafFiberIsoApexFiber C F A).hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hcone : ((rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) vSome vNone
      (SSet.yonedaEquiv.symm rm_v)).val) =
      ((simplicialOvercategoryStdHomEquiv (ptConst (coneApex C F)) ⦋0⦌)
        (totalCone C F w)).val := by
    rw [hrm_eq]
    change ((simplicialOvercategoryFiberHomEquiv (ptConst vNone) (ptConst vSome) _
      (pullback.lift w (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.id_comp]; exact hw_base) ≫
        (presheafFiberIsoApexFiber C F A).hom)).val) = _
    rw [simplicialOvercategoryFiberHomEquiv_val, simplicialOvercategoryHomEquiv_stdSimplex]
    dsimp only [presheafFiberIsoApexFiber, totalCone]
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
    rfl
  have hv' : ((simplicialOvercategoryStdHomEquiv (ptConst (coneApex C F)) ⦋0⦌)
      (totalCone C F w)).val =
      (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫
        (SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F)) :=
    hcone.symm.trans hv
  dsimp only [sliceCone]
  rw [hv', Iso.inv_hom_id_assoc]

theorem exists_singular_zero_lift_of_coneData
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A : C.Obj)
    (y : (F.obj A).obj)
    (w : (Δ[0] : SSet.{u}) ⟶ TotalAt C F)
    (hw_base : w ≫ (overOfPresheaf C F).hom = ptConst (topNerveVertex C A))
    (hw_data : coneData C F w = valueData C F A y) :
    ∃ σ₀ : (cgSingular.obj (F.obj A)) _⦋0⦌,
      (∀ u : SimplexCategory.toTop.{u}.obj ⦋0⦌, singEval σ₀ u = y) ∧
      SSet.yonedaEquiv.symm σ₀ ≫ presheafFiberComparison C F A =
        pullback.lift w (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.id_comp]; exact hw_base) := by
  let SC := cgSingularEnrichmentFunctor.obj (ConeCat C F)
  let vSome : (simplicialNerveFunctor.obj SC) _⦋0⦌ := topNerveVertex (ConeCat C F) (coneSome C F A)
  let vNone : (simplicialNerveFunctor.obj SC) _⦋0⦌ := coneApex C F
  let h1 : coherentNerveVertexEquiv SC vSome = coneSome C F A := Equiv.apply_symm_apply _ _
  let h2 : coherentNerveVertexEquiv SC vNone = coneNone C F := Equiv.apply_symm_apply _ _
  let eqHom : cgSingular.obj (F.obj A) ≅
      (coherentNerveVertexEquiv SC vSome ⟶[SSet.{u}] coherentNerveVertexEquiv SC vNone) :=
    eqToIso (by rw [h1, h2]; rfl)
  let p_target : pullback (overOfPresheaf C F).hom (ptConst (topNerveVertex C A)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift w (𝟙 (Δ[0] : SSet.{u}))
      (by rw [Category.id_comp]; exact hw_base))
  let rm_v : (HigherToposTheory.rightMappingSpace vSome vNone) _⦋0⦌ :=
    (presheafFiberIsoApexFiber C F A).hom.app (op ⦋0⦌) p_target
  let e : Edge vSome vNone := rightMappingSpaceEdgeEquiv vSome vNone rm_v
  let η₀ := coherentNerveEdgeEquiv _ _ e.toCoherentNerveEdge
  let σ₀ : (cgSingular.obj (F.obj A)) _⦋0⦌ := eqHom.inv.app (op ⦋0⦌) η₀
  have hcomp : SSet.yonedaEquiv.symm σ₀ ≫ presheafFiberComparison C F A =
      pullback.lift w (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.id_comp]; exact hw_base) := by
    apply SSet.yonedaEquiv.injective
    have hmap : SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ₀ ≫ presheafFiberComparison C F A) =
        (presheafFiberComparison C F A).app (op ⦋0⦌) σ₀ := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hmap]
    dsimp only [presheafFiberComparison]
    change (presheafFiberIsoApexFiber C F A).inv.app (op ⦋0⦌)
      ((homToRightMappingSpace vSome vNone).app (op ⦋0⦌)
        (eqHom.hom.app (op ⦋0⦌) (eqHom.inv.app (op ⦋0⦌) η₀))) = p_target
    have heq : eqHom.hom.app (op ⦋0⦌) (eqHom.inv.app (op ⦋0⦌) η₀) = η₀ := by
      change (eqHom.inv ≫ eqHom.hom).app (op ⦋0⦌) η₀ = η₀
      rw [Iso.inv_hom_id]; rfl
    rw [heq]
    have hrm : (homToRightMappingSpace vSome vNone).app (op ⦋0⦌) η₀ = rm_v := by
      apply (rightMappingSpaceEdgeEquiv vSome vNone).injective
      exact rightMappingSpaceEdgeEquiv_homToRightMappingSpace e
    rw [hrm]
    change ((presheafFiberIsoApexFiber C F A).hom ≫
      (presheafFiberIsoApexFiber C F A).inv).app (op ⦋0⦌) p_target = p_target
    rw [Iso.hom_inv_id]; rfl
  refine ⟨σ₀, ?_, hcomp⟩
  have hbase : singEval σ₀ (simplexBasepoint ⦋0⦌) = y := by
    have he_edge := coherentNerveEdge_toSliceCone C F A w hw_base
    have hdata : edgeData (ConeCat C F) e.toCoherentNerveEdge.val =
        valueData C F A y :=
      (congrArg (edgeData (ConeCat C F)) he_edge).trans hw_data
    obtain ⟨hsrc, hdst, hval_heq⟩ := arrowData_eq_snd hdata
    have hle01 : coherentIntervalSource.{u}.as ≤ coherentIntervalTarget.{u}.as := by decide
    have hη₁ : HEq σ₀ η₀ := eqToHom_app_heq' (by rw [h1, h2]; rfl) (op ⦋0⦌) η₀
    have hη₂ : HEq η₀ (endpointVertex (SSet.yonedaEquiv e.toCoherentNerveEdge.val)
        coherentIntervalSource.{u} coherentIntervalTarget.{u} hle01) := by
      dsimp only [η₀]
      rw [coherentNerveEdgeEquiv_apply]
      exact endpointVertex_heq (SSet.yonedaEquiv e.toCoherentNerveEdge.val) _ _
        ((coherentNerveEdge_source e.toCoherentNerveEdge.val).symm.trans
          e.toCoherentNerveEdge.property.1)
        ((coherentNerveEdge_target e.toCoherentNerveEdge.val).symm.trans
          e.toCoherentNerveEdge.property.2)
        hle01
    have hη : HEq σ₀ (endpointVertex (SSet.yonedaEquiv e.toCoherentNerveEdge.val)
        coherentIntervalSource.{u} coherentIntervalTarget.{u} hle01) := hη₁.trans hη₂
    have hObjEq : ((ConeCat C F).enrichment.Hom
        ((SSet.yonedaEquiv e.toCoherentNerveEdge.val).obj coherentIntervalSource)
        ((SSet.yonedaEquiv e.toCoherentNerveEdge.val).obj coherentIntervalTarget)) =
        F.obj A :=
      congrArg₂ (ConeCat C F).enrichment.Hom hsrc hdst
    have hsing2 : ∀ {Z₁ Z₂ : CompactlyGeneratedWeakHausdorff.{u}} (hZ : Z₁ = Z₂)
        (z₁ : (cgSingular.obj Z₁) _⦋0⦌) (z₂ : (cgSingular.obj Z₂) _⦋0⦌),
        HEq z₁ z₂ →
        HEq (singEval z₁ (simplexBasepoint ⦋0⦌)) (singEval z₂ (simplexBasepoint ⦋0⦌)) := by
      intro Z₁ Z₂ hZ z₁ z₂ hz
      cases hZ
      exact heq_of_eq (congrArg (fun q ↦ singEval q (simplexBasepoint ⦋0⦌)) (eq_of_heq hz))
    exact eq_of_heq ((hsing2 hObjEq.symm σ₀ _ hη).trans hval_heq)
  intro u
  rw [simplexZero_eq_basepoint u]
  exact hbase

private theorem overOfPresheaf_hom_app_zero
    (C : TopologicalCategory.{u, u}) (G : TopPresheaf C)
    (w : (overOfPresheaf C G).left _⦋0⦌) :
    (overOfPresheaf C G).hom.app (op ⦋0⦌) w =
      topNerveVertex C (presheafTotalVertexBase C G w) := by
  let SC := cgSingularEnrichmentFunctor.{u}.obj C
  apply (coherentNerveVertexEquiv SC).injective
  have hR : coherentNerveVertexEquiv SC (topNerveVertex C (presheafTotalVertexBase C G w)) =
      presheafTotalVertexBase C G w :=
    Equiv.apply_symm_apply (coherentNerveVertexEquiv SC) _
  have hy : SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫ (overOfPresheaf C G).hom) =
      (overOfPresheaf C G).hom.app (op ⦋0⦌) w := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  refine (coherentNerveVertexEquiv_eval (C := SC)
    ((overOfPresheaf C G).hom.app (op ⦋0⦌) w)).trans ?_
  exact (congrArg (fun q : thickenedSimplex.{u} 0 ⟶ SC ↦ q.obj (thickenedSimplexObj 0 ⟨0⟩))
    hy.symm).trans hR.symm

theorem const_comp_overOfPresheaf_hom
    (C : TopologicalCategory.{u, u}) (G : TopPresheaf C)
    (w : (overOfPresheaf C G).left _⦋0⦌) :
    ptConst w ≫ (overOfPresheaf C G).hom =
      ptConst (topNerveVertex C (presheafTotalVertexBase C G w)) :=
  (SSet.const_comp w (overOfPresheaf C G).hom).trans
    (congrArg ptConst (overOfPresheaf_hom_app_zero C G w))

def singularToTotalFiberMap
    {C : TopologicalCategory.{u, u}} {F G : TopPresheaf C}
    (τ : TopPresheafMap (𝟙 C) F G) (A : C)
    (w : (overOfPresheaf C G).left _⦋0⦌)
    (hw : ptConst w ≫ (overOfPresheaf C G).hom = ptConst (topNerveVertex C A))
    (σ : (cgSingular.obj (G.obj A)) _⦋0⦌)
    (hσ : ptConst σ ≫ presheafFiberComparison C G A =
      pullback.lift (ptConst w) (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.id_comp]; exact hw)) :
    pullback (cgSingular.map (τ.app A)) (ptConst σ) ⟶
      pullback (overOfPresheafMap τ) (ptConst w) :=
  pullback.lift
    (pullback.fst (cgSingular.map (τ.app A)) (ptConst σ) ≫
      presheafFiberComparison C F A ≫
      pullback.fst (overOfPresheaf C F).hom (ptConst (topNerveVertex C A)))
    (pullback.snd (cgSingular.map (τ.app A)) (ptConst σ))
    (by
      let tA : cgSingular.obj (F.obj A) ⟶ cgSingular.obj (G.obj A) := cgSingular.map (τ.app A)
      let pfF := presheafFiberComparison C F A ≫
        pullback.fst (overOfPresheaf C F).hom (ptConst (topNerveVertex C A))
      let pfG := presheafFiberComparison C G A ≫
        pullback.fst (overOfPresheaf C G).hom (ptConst (topNerveVertex C A))
      have hnat : pfF ≫ overOfPresheafMap τ = tA ≫ pfG :=
        presheafFiberComparison_naturality_fst τ A
      have hcond : pullback.fst (cgSingular.map (τ.app A)) (ptConst σ) ≫ tA =
          pullback.snd (cgSingular.map (τ.app A)) (ptConst σ) ≫ ptConst σ :=
        pullback.condition (f := cgSingular.map (τ.app A)) (g := ptConst σ)
      exact (Category.assoc _ pfF (overOfPresheafMap τ)).trans <|
        (congrArg (pullback.fst _ _ ≫ ·) hnat).trans <|
          (Category.assoc _ tA pfG).symm.trans <|
            (congrArg (· ≫ pfG) hcond).trans <|
              (Category.assoc _ (ptConst σ) pfG).trans <|
                congrArg (pullback.snd _ _ ≫ ·) <|
                  (Category.assoc (ptConst σ) (presheafFiberComparison C G A) _).symm.trans <|
                    (congrArg (· ≫ _) hσ).trans (pullback.lift_fst _ _ _))

theorem simplicialGeometricWeakEquivalences_singularToTotalFiberMap
    {C : TopologicalCategory.{u, u}} {F G : TopPresheaf C}
    (τ : TopPresheafMap (𝟙 C) F G)
    (hrf : rightFibrations (overOfPresheafMap τ))
    (A : C) (hfibA : Fibration (cgSingular.map (τ.app A)))
    (w : (overOfPresheaf C G).left _⦋0⦌)
    (hw : ptConst w ≫ (overOfPresheaf C G).hom = ptConst (topNerveVertex C A))
    (σ : (cgSingular.obj (G.obj A)) _⦋0⦌)
    (hσ : ptConst σ ≫ presheafFiberComparison C G A =
      pullback.lift (ptConst w) (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.id_comp]; exact hw)) :
    simplicialGeometricWeakEquivalences (singularToTotalFiberMap τ A w hw σ hσ) := by
  let vA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C := ptConst (topNerveVertex C A)
  let pF := (overOfPresheaf C F).hom
  let pG := (overOfPresheaf C G).hom
  let p' := vertexFiberMap pF pG (overOfPresheafHom τ).left (Over.w (overOfPresheafHom τ)) vA
  let w_fib : (Δ[0] : SSet.{u}) ⟶ pullback pG vA :=
    pullback.lift (ptConst w) (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.id_comp]; exact hw)
  have hpF_rf : rightFibrations pF := rightFibrations_overOfPresheaf C F
  have hpG_rf : rightFibrations pG := rightFibrations_overOfPresheaf C G
  let : (pullback pF vA).KanComplex := kanComplex_pullback_of_rightFibrations pF hpF_rf vA
  let : (pullback pG vA).KanComplex := kanComplex_pullback_of_rightFibrations pG hpG_rf vA
  let : (cgSingular.obj (F.obj A)).KanComplex :=
    singularEnrichmentHom_kanComplex (ConeCat C F) (coneSome C F A) (coneNone C F)
  let : (cgSingular.obj (G.obj A)).KanComplex :=
    singularEnrichmentHom_kanComplex (ConeCat C G) (coneSome C G A) (coneNone C G)
  let : (cgSingular.obj (G.obj (EnrichedFunctor.obj (𝟙 C) A))).KanComplex :=
    singularEnrichmentHom_kanComplex (ConeCat C G) (coneSome C G A) (coneNone C G)
  let : Fibration (cgSingular.map (τ.app A)) := hfibA
  let : Fibration p' :=
    fibration_strictVertexFiberMap' pF pG (overOfPresheafHom τ).left
      (Over.w (overOfPresheafHom τ)) hrf hpG_rf vA
  have ha_cospan : 𝟙 (Δ[0] : SSet.{u}) ≫ w_fib = ptConst σ ≫ presheafFiberComparison C G A :=
    (Category.id_comp w_fib).trans hσ.symm
  have hb_cospan : presheafFiberComparison C F A ≫ p' =
      cgSingular.map (τ.app A) ≫ presheafFiberComparison C G A :=
    presheafFiberComparison_naturality_overId τ A
  let cospanMap : pullback (cgSingular.map (τ.app A)) (ptConst σ) ⟶ pullback p' w_fib :=
    pullback.map (cgSingular.map (τ.app A)) (ptConst σ) p' w_fib
      (presheafFiberComparison C F A) (𝟙 (Δ[0] : SSet.{u})) (presheafFiberComparison C G A)
      hb_cospan.symm ha_cospan.symm
  have hcospan_inv : HasSimplicialHomotopyInverse cospanMap :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      (p := cgSingular.map (τ.app A)) (t := ptConst σ) (p' := p') (t' := w_fib)
      (𝟙 (Δ[0] : SSet.{u})) (presheafFiberComparison C F A) (presheafFiberComparison C G A)
      ha_cospan hb_cospan
      (hasSimplicialHomotopyInverse_of_isIso _)
      ((we_iff_homotopyInverse' _).1 (simplicialGeometricWeakEquivalences_presheafFiberComparison C F A))
      ((we_iff_homotopyInverse' _).1 (simplicialGeometricWeakEquivalences_presheafFiberComparison C G A))
  let : Fibration (pullback.snd (cgSingular.map (τ.app A)) (ptConst σ)) :=
    kanFibration_pullback_snd (cgSingular.map (τ.app A)) (ptConst σ)
  let : (pullback (cgSingular.map (τ.app A)) (ptConst σ)).KanComplex :=
    isFibrant_of_fibration (pullback.snd (cgSingular.map (τ.app A)) (ptConst σ))
  let : Fibration (pullback.snd p' w_fib) := kanFibration_pullback_snd p' w_fib
  let : (pullback p' w_fib).KanComplex :=
    isFibrant_of_fibration (pullback.snd p' w_fib)
  have hcospan_we : simplicialGeometricWeakEquivalences cospanMap :=
    (we_iff_homotopyInverse' cospanMap).2 hcospan_inv
  have hpaste : IsPullback
      (pullback.fst p' w_fib ≫ pullback.fst pF vA)
      (pullback.snd p' w_fib)
      (overOfPresheafMap τ) (ptConst w) := by
    have hp := (IsPullback.of_hasPullback p' w_fib).paste_horiz
      (isPullback_strictVertexFiber' pF pG (overOfPresheafHom τ).left
        (Over.w (overOfPresheafHom τ)) vA)
    rwa [show w_fib ≫ pullback.fst pG vA = ptConst w from pullback.lift_fst _ _ _] at hp
  let pasteIso : pullback p' w_fib ≅ pullback (overOfPresheafMap τ) (ptConst w) :=
    hpaste.isoPullback
  have hfac : cospanMap ≫ pasteIso.hom = singularToTotalFiberMap τ A w hw σ hσ := by
    apply pullback.hom_ext
    · dsimp only [cospanMap, pasteIso, singularToTotalFiberMap, pullback.map]
      rw [Category.assoc, hpaste.isoPullback_hom_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hfac]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hcospan_we
    (simplicialGeometricWeakEquivalences.of_isIso pasteIso.hom)

/-! ### 2. Topological pullback comparison for `TopCat.toSSet` -/

private theorem isPullback_topSingleton {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (y₀ : Y) :
    IsPullback
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of { x : X // g x = y₀ } ⟶ TopCat.of X)
      (TopCat.ofHom ⟨fun x ↦ ⟨g x.1, x.2⟩,
        (g.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
        TopCat.of { x : X // g x = y₀ } ⟶ TopCat.of ↥({y₀} : Set Y))
      (TopCat.ofHom g : TopCat.of X ⟶ TopCat.of Y)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ↥({y₀} : Set Y) ⟶ TopCat.of Y) := by
  let i : TopCat.of { x : X // g x = y₀ } ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let j : TopCat.of ↥({y₀} : Set Y) ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of { x : X // g x = y₀ } ⟶ TopCat.of ↥({y₀} : Set Y) :=
    TopCat.ofHom ⟨fun x ↦ ⟨g x.1, x.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have w : i ≫ TopCat.ofHom g = q ≫ j := rfl
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun c ↦ ?_) ?_ ?_ ?_⟩⟩
  · have hm (z : c.pt) : g (c.fst z) = y₀ :=
      (ConcreteCategory.congr_hom c.condition z).trans (c.snd z).2
    exact TopCat.ofHom ⟨fun z ↦ ⟨c.fst z, hm z⟩, c.fst.hom.continuous.subtype_mk hm⟩
  · intro _; rfl
  · intro c
    apply ConcreteCategory.hom_ext; intro z; apply Subtype.ext
    exact ConcreteCategory.congr_hom c.condition z
  · intro c a hi _
    apply ConcreteCategory.hom_ext; intro z; apply Subtype.ext
    exact ConcreteCategory.congr_hom hi z

private def singletonSingularIso {Y : Type u} [TopologicalSpace Y] (y₀ : Y) :
    (Δ[0] : SSet.{u}) ≅ TopCat.toSSet.obj (TopCat.of ↥({y₀} : Set Y)) where
  hom := ptConst ⟨TopCat.ofHom (ContinuousMap.const _ ⟨y₀, Set.mem_singleton y₀⟩)⟩
  inv := stdSimplex.isTerminalObj₀.from _
  hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
    apply ULift.ext; apply TopCat.hom_ext; apply ContinuousMap.ext; intro t
    apply Subtype.ext
    exact ((σ.down.hom t).2 : (σ.down.hom t).1 = y₀).symm

theorem mono_toSSet_subtypeVal {Y : Type u} [TopologicalSpace Y] (S : Set Y) :
    Mono (TopCat.toSSet.map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥S ⟶ TopCat.of Y)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro a b h
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  exact congrArg (fun σ : (TopCat.toSSet.obj (TopCat.of Y)).obj d ↦ σ.down.hom t) h

def singPullbackIsoTopFiber
    {S₁ S₂ : SSet.{u}} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : S₁ ⟶ S₂) (eX : S₁ ≅ TopCat.toSSet.obj (TopCat.of X))
    (eY : S₂ ≅ TopCat.toSSet.obj (TopCat.of Y))
    (g : C(X, Y))
    (hcomm : f ≫ eY.hom = eX.hom ≫ TopCat.toSSet.map (TopCat.ofHom g))
    (σ : S₂ _⦋0⦌) (y₀ : Y)
    (hσ : ∀ u : SimplexCategory.toTop.{u}.obj ⦋0⦌, (eY.hom.app (op ⦋0⦌) σ).down.hom u = y₀) :
    pullback f (ptConst σ) ≅ TopCat.toSSet.obj (TopCat.of { x : X // g x = y₀ }) := by
  let j_top : TopCat.of ↥({y₀} : Set Y) ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hpt : ptConst σ ≫ eY.hom = (singletonSingularIso y₀).hom ≫ TopCat.toSSet.map j_top := by
    let v₀ : (TopCat.toSSet.obj (TopCat.of ↥({y₀} : Set Y))) _⦋0⦌ :=
      ⟨TopCat.ofHom (ContinuousMap.const _ ⟨y₀, Set.mem_singleton y₀⟩)⟩
    refine (SSet.const_comp (X := (Δ[0] : SSet.{u})) σ eY.hom).trans
      ((congrArg ptConst ?_).trans
        (SSet.const_comp (X := (Δ[0] : SSet.{u})) v₀ (TopCat.toSSet.map j_top)).symm)
    apply ULift.ext; apply TopCat.hom_ext; apply ContinuousMap.ext; intro u
    exact hσ u
  let mapHom : pullback f (ptConst σ) ⟶
      pullback (TopCat.toSSet.map (TopCat.ofHom g)) (TopCat.toSSet.map j_top) :=
    pullback.map f (ptConst σ) (TopCat.toSSet.map (TopCat.ofHom g)) (TopCat.toSSet.map j_top)
      eX.hom (singletonSingularIso y₀).hom eY.hom hcomm hpt
  have hcomm_inv : TopCat.toSSet.map (TopCat.ofHom g) ≫ eY.inv = eX.inv ≫ f := by
    rw [Iso.comp_inv_eq, Category.assoc, hcomm, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hpt_inv : TopCat.toSSet.map j_top ≫ eY.inv =
      (singletonSingularIso y₀).inv ≫ ptConst σ := by
    rw [Iso.comp_inv_eq, Category.assoc, hpt, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  let mapInv : pullback (TopCat.toSSet.map (TopCat.ofHom g)) (TopCat.toSSet.map j_top) ⟶
      pullback f (ptConst σ) :=
    pullback.map (TopCat.toSSet.map (TopCat.ofHom g)) (TopCat.toSSet.map j_top) f (ptConst σ)
      eX.inv (singletonSingularIso y₀).inv eY.inv hcomm_inv hpt_inv
  let cospanIso : pullback f (ptConst σ) ≅
      pullback (TopCat.toSSet.map (TopCat.ofHom g)) (TopCat.toSSet.map j_top) :=
    { hom := mapHom
      inv := mapInv
      hom_inv_id := pullback.hom_ext
        (by
          dsimp only [mapHom, mapInv, pullback.map]
          rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
            Iso.hom_inv_id, Category.comp_id, Category.id_comp])
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
      inv_hom_id := pullback.hom_ext
        (by
          dsimp only [mapHom, mapInv, pullback.map]
          rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id, Category.id_comp])
        (by
          apply (cancel_mono (singletonSingularIso y₀).inv).1
          exact stdSimplex.isTerminalObj₀.hom_ext _ _) }
  exact cospanIso ≪≫ ((isPullback_topSingleton g y₀).map TopCat.toSSet).isoPullback.symm

theorem singPullbackIsoTopFiber_hom_incl
    {S₁ S₂ : SSet.{u}} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : S₁ ⟶ S₂) (eX : S₁ ≅ TopCat.toSSet.obj (TopCat.of X))
    (eY : S₂ ≅ TopCat.toSSet.obj (TopCat.of Y))
    (g : C(X, Y))
    (hcomm : f ≫ eY.hom = eX.hom ≫ TopCat.toSSet.map (TopCat.ofHom g))
    (σ : S₂ _⦋0⦌) (y₀ : Y)
    (hσ : ∀ u : SimplexCategory.toTop.{u}.obj ⦋0⦌, (eY.hom.app (op ⦋0⦌) σ).down.hom u = y₀) :
    (singPullbackIsoTopFiber f eX eY g hcomm σ y₀ hσ).hom ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of { x : X // g x = y₀ } ⟶ TopCat.of X) =
      pullback.fst f (ptConst σ) ≫ eX.hom := by
  dsimp only [singPullbackIsoTopFiber, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, ((isPullback_topSingleton g y₀).map TopCat.toSSet).isoPullback_inv_fst,
    pullback.lift_fst]

end
end LocalIntervalFiberSection

section BaseTupleEquivSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherToposTheory HomotopicalAlgebra Limits
  MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.TopologicalCategory (discreteSpace discreteTopologicalCategory
  discreteHomotopyFunctor)
open HigherAlgebra.SimplicialCategory (simplexBasepoint singEval singMk singEval_singMk
  singEval_discrete_const singEval_ext singEval_map singEval_simplicialMap
  topologicalToNerve_eq_toNerve singularToDiscrete singularToDiscrete_baseMap_apply)
open HigherAlgebra.Topology
open LeanFormalizations.Quasicategories (rightFibrations kanComplex_standardPoint
  fibration_of_rightFibrations_of_kanComplex kanComplex_pullback_of_rightFibrations
  vertexFiberMap)
open scoped Simplicial SSet.modelCategoryQuillen



noncomputable section

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : (Δ[0] : SSet.{u}).KanComplex :=
  kanComplex_standardPoint

def discreteTopologicalFunctor {C₁ C₂ : Type u} [SmallCategory C₁] [SmallCategory C₂]
    (Φ : C₁ ⥤ C₂) :
    discreteTopologicalCategory C₁ ⟶ discreteTopologicalCategory C₂ where
  obj x := Φ.obj x
  map x y := cgHom (X := discreteSpace ((show C₁ from x) ⟶ (show C₁ from y)))
    (Y := discreteSpace (Φ.obj x ⟶ Φ.obj y))
    ⟨fun f ↦ Φ.map f, continuous_of_discreteTopology⟩
  map_id x := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    exact Φ.map_id x
  map_comp x y z := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro p
    exact Φ.map_comp p.1 p.2

theorem discreteTopologicalNerveIso_naturality
    {C₁ C₂ : Type u} [SmallCategory C₁] [SmallCategory C₂] (Φ : C₁ ⥤ C₂) :
    (discreteTopologicalNerveIso C₁).hom ≫
        topologicalNerveMap (discreteTopologicalFunctor Φ) =
      nerveMap Φ ≫ (discreteTopologicalNerveIso C₂).hom := by
  rw [← Iso.comp_inv_eq, Category.assoc,
    topologicalToNerve_eq_toNerve (discreteTopologicalFunctor Φ)]
  apply HigherAlgebra.nerve_hom_ext_of_edges
  intro c
  let s : (simplicialNerveFunctor.obj
      (cgSingularEnrichmentFunctor.obj (discreteTopologicalCategory C₁))) _⦋1⦌ :=
    (discreteTopologicalNerveIso C₁).hom.app (op ⦋1⦌) c
  change (CoherentNerve.toNerve (singularToDiscrete (discreteTopologicalFunctor Φ))).app
      (op ⦋1⦌) s = (nerveMap Φ).app (op ⦋1⦌) c
  rw [CoherentNerve.toNerve_app_one]
  let m := CoherentNerve.arrow s 0 1 (by decide)
  have hm := singularToDiscrete_baseMap_apply (discreteTopologicalFunctor Φ) m
    (simplexBasepoint ⦋0⦌)
  rw [← hm]
  have hid := topologicalToNerve_eq_toNerve (𝟙 (discreteTopologicalCategory C₁))
  have hid_hom : (discreteTopologicalNerveIso C₁).hom ≫
      CoherentNerve.toNerve (singularToDiscrete (𝟙 (discreteTopologicalCategory C₁))) =
      𝟙 (nerve C₁) := by
    rw [← hid,
      show topologicalNerveMap (𝟙 (discreteTopologicalCategory C₁)) = 𝟙 _ from
        topologicalNerveFunctor.map_id _,
      Category.id_comp, Iso.hom_inv_id]
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app hid_hom (op ⦋1⦌)) c
  change (CoherentNerve.toNerve
      (singularToDiscrete (𝟙 (discreteTopologicalCategory C₁)))).app (op ⦋1⦌) s = c at hc
  rw [CoherentNerve.toNerve_app_one] at hc
  have hm_id := singularToDiscrete_baseMap_apply (𝟙 (discreteTopologicalCategory C₁)) m
    (simplexBasepoint ⦋0⦌)
  have hm_id' : singEval m (simplexBasepoint ⦋0⦌) =
      CoherentNerve.baseMap (singularToDiscrete (𝟙 (discreteTopologicalCategory C₁))) m :=
    hm_id
  have hmk : ComposableArrows.mk₁ (singEval m (simplexBasepoint ⦋0⦌)) = c := by
    rwa [← hm_id'] at hc
  rw [← hmk]
  let f : (show C₁ from _) ⟶ (show C₁ from _) := singEval m (simplexBasepoint ⦋0⦌)
  change ComposableArrows.mk₁ (Φ.map f) = ComposableArrows.mk₁ f ⋙ Φ
  refine ComposableArrows.ext₁ rfl rfl ?_
  dsimp [ComposableArrows.mk₁, ComposableArrows.mk₀, ComposableArrows.Precomp.map]
  simp

theorem discreteTopologicalNerveIso_vertex {C : Type u} [SmallCategory C] (A : C) :
    (discreteTopologicalNerveIso C).hom.app (op ⦋0⦌) (nerveEquiv.symm A) =
      topNerveVertex (discreteTopologicalCategory C) A := by
  let SC := EnrichedCat.of SSet.{u} (singularEnrichment (discreteTopologicalCategory C))
  apply (coherentNerveVertexEquiv SC).injective
  have hR : (coherentNerveVertexEquiv SC) (topNerveVertex (discreteTopologicalCategory C) A) = A :=
    Equiv.apply_symm_apply (coherentNerveVertexEquiv SC) A
  rw [hR, discreteTopologicalNerveIso_hom]
  change (coherentNerveVertexEquiv SC)
      ((simplicialNerveFunctor.map (discreteSingularComparison C)).app (op ⦋0⦌)
        ((nerveToDiscreteSimplicialNerve C).app (op ⦋0⦌) (nerveEquiv.symm A))) = A
  rw [coherentNerveVertexEquiv_naturality (discreteSingularComparison C)
    ((nerveToDiscreteSimplicialNerve C).app (op ⦋0⦌) (nerveEquiv.symm A)),
    coherentNerveVertexEquiv_eval]
  rfl

theorem isGeometricEquivalence_discreteTopologicalFunctor_of_isEquivalence
    {C₁ C₂ : Type u} [SmallCategory C₁] [SmallCategory C₂]
    (Φ : C₁ ⥤ C₂) [Φ.IsEquivalence] :
    TopologicalCategory.IsGeometricEquivalence (discreteTopologicalFunctor Φ) := by
  rw [TopologicalCategory.isGeometricEquivalence_iff_weakHomotopyEquivalence]
  refine ⟨fun x y ↦ ?_, fun d ↦ ?_⟩
  · rw [← cgWeakEquivalences_iff, ← cgSingular_weakEquivalence_iff]
    let eHom := (Functor.FullyFaithful.ofFullyFaithful Φ).homEquiv
      (X := (show C₁ from x)) (Y := (show C₁ from y))
    let invCG : ((discreteTopologicalFunctor Φ).obj x ⟶[CompactlyGeneratedWeakHausdorff.{u}]
        (discreteTopologicalFunctor Φ).obj y) ⟶
        (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) :=
      cgHom (X := discreteSpace (Φ.obj x ⟶ Φ.obj y))
        (Y := discreteSpace ((show C₁ from x) ⟶ (show C₁ from y)))
        ⟨eHom.symm, continuous_of_discreteTopology⟩
    have : IsIso ((discreteTopologicalFunctor Φ).map x y) :=
      ⟨⟨invCG,
        cgHom_ext fun f ↦ eHom.symm_apply_apply f,
        cgHom_ext fun g ↦ eHom.apply_symm_apply g⟩⟩
    exact simplicialGeometricWeakEquivalences.of_isIso _
  · exact ⟨Φ.objPreimage (show C₂ from d),
      ⟨(discreteHomotopyFunctor C₂).mapIso (Φ.objObjPreimageIso (show C₂ from d))⟩⟩

abbrev unitTopPresheaf (C : TopologicalCategory.{u, u}) : TopPresheaf C :=
  constantValues C (𝟙_ CompactlyGeneratedWeakHausdorff.{u})

def unitTopPresheafMap {C D : TopologicalCategory.{u, u}} (Φ : C ⟶ D) :
    TopPresheafMap Φ (unitTopPresheaf C) (unitTopPresheaf D) where
  app _ := 𝟙 (𝟙_ CompactlyGeneratedWeakHausdorff.{u})
  naturality A B := by
    change CartesianMonoidalCategory.snd _ _ ≫ 𝟙 _ =
      (Φ.map A B ⊗ₘ 𝟙 _) ≫ CartesianMonoidalCategory.snd _ _
    rw [Category.comp_id, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]

private def cgUnitSingularStdIso :
    cgSingular.obj (𝟙_ CompactlyGeneratedWeakHausdorff.{u}) ≅ (Δ[0] : SSet.{u}) where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := SSet.const (singMk (ContinuousMap.const _ PUnit.unit))
  hom_inv_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
    apply singEval_ext; intro u
    exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

private def unitPresheafSingularStdIso (C : TopologicalCategory.{u, u}) (A : C) :
    cgSingular.obj ((unitTopPresheaf C).obj A) ≅ (Δ[0] : SSet.{u}) :=
  cgUnitSingularStdIso.{u}

private theorem we_of_rightFibration_vertexFibers {K E₁ E₂ : SSet.{u}}
    {p₁ : E₁ ⟶ K} {p₂ : E₂ ⟶ K}
    (hp₁ : rightFibrations p₁) (hp₂ : rightFibrations p₂)
    (f : E₁ ⟶ E₂) (hf : f ≫ p₂ = p₁)
    (hfib : ∀ x : K _⦋0⦌, simplicialGeometricWeakEquivalences
      (vertexFiberMap p₁ p₂ f hf (SSet.const x))) :
    simplicialGeometricWeakEquivalences f := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  refine HigherToposTheory.GerbeCohomologyClassification.simplicialGeometricWeakEquivalences_of_rightFibration_fiberwise
    (S := K) (P := Over.mk p₁) (Q := Over.mk p₂) (Over.homMk f hf) hp₁ hp₂ fun v ↦ ?_
  let x : K _⦋0⦌ := SSet.yonedaEquiv v
  let cx : (Δ[0] : SSet.{u}) ⟶ K := SSet.const x
  have hv : v = cx := SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const x).symm
  rw [hv]
  change LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
    (vertexFiberMap p₁ p₂ f hf cx)
  have : (pullback p₁ cx).KanComplex := kanComplex_pullback_of_rightFibrations p₁ hp₁ cx
  have : (pullback p₂ cx).KanComplex := kanComplex_pullback_of_rightFibrations p₂ hp₂ cx
  exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hfib x))

theorem simplicialGeometricWeakEquivalences_unitTopPresheaf_hom
    (C : TopologicalCategory.{u, u}) :
    simplicialGeometricWeakEquivalences (overOfPresheaf C (unitTopPresheaf C)).hom := by
  let : (topologicalNerve C).Quasicategory := topologicalNerve_quasicategory C
  let p := (overOfPresheaf C (unitTopPresheaf C)).hom
  have hp : rightFibrations p := rightFibrations_overOfPresheaf C (unitTopPresheaf C)
  have hid : rightFibrations (𝟙 (topologicalNerve C)) := MorphismProperty.id_mem _ _
  refine we_of_rightFibration_vertexFibers hp hid p
    (Category.comp_id p) fun x ↦ ?_
  let A : C := coherentNerveVertexEquiv (cgSingularEnrichmentFunctor.obj C) x
  have hx : topNerveVertex C A = x := Equiv.symm_apply_apply _ x
  rw [← hx]
  let vA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C := SSet.const (topNerveVertex C A)
  have hcomp_we : simplicialGeometricWeakEquivalences
      ((unitPresheafSingularStdIso C A).inv ≫ presheafFiberComparison C (unitTopPresheaf C) A) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences_presheafFiberComparison C (unitTopPresheaf C) A)
  let projId : pullback (𝟙 (topologicalNerve C)) vA ⟶ (Δ[0] : SSet.{u}) :=
    pullback.snd (𝟙 (topologicalNerve C)) vA
  have : IsIso projId :=
    ⟨pullback.lift vA (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.comp_id, Category.id_comp]),
      pullback.hom_ext
        (by simp [projId, ← pullback.condition])
        (stdSimplex.isTerminalObj₀.hom_ext _ _),
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have htriv : ((unitPresheafSingularStdIso C A).inv ≫
        presheafFiberComparison C (unitTopPresheaf C) A) ≫
      vertexFiberMap p (𝟙 (topologicalNerve C)) p (Category.comp_id p) vA ≫ projId =
      𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hpost : simplicialGeometricWeakEquivalences
      (vertexFiberMap p (𝟙 (topologicalNerve C)) p (Category.comp_id p) vA ≫ projId) :=
    simplicialGeometricWeakEquivalences.of_precomp _ _ hcomp_we
      (htriv.symm ▸ MorphismProperty.id_mem _ _)
  exact simplicialGeometricWeakEquivalences.of_postcomp _ projId
    (simplicialGeometricWeakEquivalences.of_isIso projId) hpost

theorem simplicialGeometricWeakEquivalences_unitTopPresheafMap_of_base
    {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    (hΦ : simplicialGeometricWeakEquivalences (topologicalNerveMap Φ)) :
    simplicialGeometricWeakEquivalences (overOfPresheafMap (unitTopPresheafMap Φ)) := by
  have hw := overOfPresheafMap_w (unitTopPresheafMap Φ)
  have hR : simplicialGeometricWeakEquivalences
      ((overOfPresheaf C (unitTopPresheaf C)).hom ≫ topologicalNerveMap Φ) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_unitTopPresheaf_hom C) hΦ
  rw [← hw] at hR
  exact simplicialGeometricWeakEquivalences.of_postcomp _
    (overOfPresheaf D (unitTopPresheaf D)).hom
    (simplicialGeometricWeakEquivalences_unitTopPresheaf_hom D) hR

def discreteTopPresheaf {G : Type u} [SmallCategory G] (F : Gᵒᵖ ⥤ Type u) :
    TopPresheaf (discreteTopologicalCategory G) where
  obj A := discreteSpace (F.obj (op (show G from A)))
  act A B := by
    change G at A B
    refine cgHom (X := discreteSpace (A ⟶ B) ⊗ discreteSpace (F.obj (op B)))
      (Y := discreteSpace (F.obj (op A)))
      ⟨fun p ↦ F.map p.1.op p.2,
        continuous_le_dom (compactGeneration_refines _)
          (continuous_of_discreteTopology :
            Continuous (fun p : TopCat.discrete.obj (A ⟶ B) × TopCat.discrete.obj (F.obj (op B)) ↦
              (show TopCat.discrete.obj (F.obj (op A)) from F.map p.1.op p.2)))⟩
  id_act A := by
    change G at A
    apply cgHom_ext
    intro s
    change F.map (𝟙 A).op s = s
    rw [op_id, F.map_id]
    rfl
  comp_act A B D := by
    apply cgHom_ext
    intro p
    let g₁ : (show G from A) ⟶ (show G from B) := p.1
    let g₂ : (show G from B) ⟶ (show G from D) := p.2.1
    let z : F.obj (op (show G from D)) := p.2.2
    change F.map (g₁ ≫ g₂).op z = F.map g₁.op (F.map g₂.op z)
    rw [op_comp, F.map_comp]
    rfl

def elementsEvalTopPresheafMap {G : Type u} [SmallCategory G] (F : Gᵒᵖ ⥤ Type u) :
    TopPresheafMap (discreteTopologicalFunctor (Functor.Elements.π F).leftOp)
      (unitTopPresheaf (discreteTopologicalCategory F.Elementsᵒᵖ))
      (discreteTopPresheaf F) where
  app x := by
    change F.Elementsᵒᵖ at x
    exact cgHom (ContinuousMap.const _
      (show F.obj (op (((Functor.Elements.π F).leftOp).obj x)) from x.unop.val))
  naturality x y := by
    change F.Elementsᵒᵖ at x y
    apply cgHom_ext
    intro p
    change x.unop.val = F.map p.1.unop.hom y.unop.val
    exact p.1.unop.map_val.symm

private def nerveZeroObj {G : Type u} [SmallCategory G] (A : G) : (nerve G) _⦋0⦌ :=
  nerveEquiv.symm A

private theorem const_nerveZeroObj_app {G : Type u} [SmallCategory G] (A : G)
    (d : SimplexCategoryᵒᵖ) (u : (Δ[0] : SSet.{u}).obj d) :
    (SSet.const (X := (Δ[0] : SSet.{u})) (nerveZeroObj A)).app d u =
      (Functor.const (Fin (d.unop.len + 1))).obj A := by
  have h0 : (SSet.const (X := (Δ[0] : SSet.{u})) (nerveZeroObj A)).app (op ⦋0⦌)
      (stdZeroSimplex (op ⦋0⦌)) = nerveZeroObj A := by
    have h1 : stdZeroSimplex (op ⦋0⦌) = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
      Subsingleton.elim _ _
    rw [h1]
    exact SSet.yonedaEquiv_const (nerveZeroObj A)
  have hnat : (SSet.const (X := (Δ[0] : SSet.{u})) (nerveZeroObj A)).app d
      ((Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdZeroSimplex (op ⦋0⦌))) =
      (nerve G).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        ((SSet.const (X := (Δ[0] : SSet.{u})) (nerveZeroObj A)).app (op ⦋0⦌)
          (stdZeroSimplex (op ⦋0⦌))) :=
    ConcreteCategory.congr_hom
      ((SSet.const (X := (Δ[0] : SSet.{u})) (nerveZeroObj A)).naturality
        (SimplexCategory.const d.unop ⦋0⦌ 0).op)
      (stdZeroSimplex (op ⦋0⦌))
  have hu : (Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (stdZeroSimplex (op ⦋0⦌)) = u := Subsingleton.elim _ _
  rw [hu, h0] at hnat
  refine hnat.trans (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_)
  change 𝟙 A = eqToHom rfl ≫ 𝟙 A ≫ eqToHom rfl
  simp

private def elementsLeftOpInclusion {G : Type u} [SmallCategory G] (F : Gᵒᵖ ⥤ Type u) (A : G) :
    constSSet (F.obj (op A)) ⟶ nerve F.Elementsᵒᵖ :=
  constSSetDesc fun s ↦ SSet.const (nerveZeroObj (op (F.elementsMk (op A) s)))

private theorem elementsLeftOpSimplex_eq_const {G : Type u} [SmallCategory G]
    (F : Gᵒᵖ ⥤ Type u) {n : ℕ} {A : G}
    (c : ComposableArrows F.Elementsᵒᵖ n)
    (hc : c ⋙ (Functor.Elements.π F).leftOp = (Functor.const (Fin (n + 1))).obj A) :
    c = (Functor.const (Fin (n + 1))).obj
      (op (F.elementsMk (op A)
        (F.map (eqToHom (congrArg Opposite.op (Functor.congr_obj hc 0))) (c.obj 0).unop.val))) := by
  let hobj (i : Fin (n + 1)) : (c.obj i).unop.obj = op A :=
    congrArg Opposite.op (Functor.congr_obj hc i)
  let s₀ : F.obj (op A) := F.map (eqToHom (hobj 0)) (c.obj 0).unop.val
  have ho (i : Fin (n + 1)) : c.obj i = op (F.elementsMk (op A) s₀) := by
    apply Opposite.unop_injective
    refine Functor.Elements.ext _ _ (hobj i) ?_
    let α : (0 : Fin (n + 1)) ⟶ i := homOfLE (Fin.zero_le i)
    have hα : (c.map α).unop.hom = eqToHom (hobj i) ≫ eqToHom (hobj 0).symm := by
      have hm : (c.map α).unop.hom.unop =
          eqToHom (Functor.congr_obj hc 0) ≫ 𝟙 A ≫ eqToHom (Functor.congr_obj hc i).symm :=
        Functor.congr_hom hc α
      have hunop : ∀ {x y : Gᵒᵖ} (h : x = y),
          (eqToHom h).unop = eqToHom (congrArg Opposite.unop h).symm := by
        rintro x _ rfl; rfl
      apply Quiver.Hom.unop_inj
      refine hm.trans ?_
      dsimp only [Functor.const_obj_obj]
      change _ = (eqToHom (hobj 0).symm).unop ≫ (eqToHom (hobj i)).unop
      simp only [hunop, Category.id_comp, eqToHom_trans]
    have hval := (c.map α).unop.map_val
    rw [hα, F.map_comp, comp_apply] at hval
    have h1 := congrArg (fun z ↦ F.map (eqToHom (hobj 0)) z) hval.symm
    rw [← comp_apply, ← F.map_comp, eqToHom_trans, eqToHom_refl, F.map_id] at h1
    exact h1.symm
  refine CategoryTheory.Functor.ext ho fun i j α ↦ ?_
  apply Quiver.Hom.unop_inj
  apply Functor.Elements.hom_ext
  apply Quiver.Hom.unop_inj
  change ((Functor.Elements.π F).leftOp).map (c.map α) =
    ((Functor.Elements.π F).leftOp).map (eqToHom (ho i) ≫ 𝟙 _ ≫ eqToHom (ho j).symm)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map,
    CategoryTheory.Functor.map_id]
  exact Functor.congr_hom hc α

private theorem elementsLeftOp_isPullback {G : Type u} [SmallCategory G]
    (F : Gᵒᵖ ⥤ Type u) (A : G) :
    IsPullback (elementsLeftOpInclusion F A) (stdSimplex.isTerminalObj₀.from _)
      (nerveMap (Functor.Elements.π F).leftOp)
      (SSet.const (X := (Δ[0] : SSet.{u})) (nerveZeroObj A)) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro s
    exact (congrArg (fun q ↦ q ⋙ (Functor.Elements.π F).leftOp)
      (const_nerveZeroObj_app (op (F.elementsMk (op A) s)) d (stdZeroSimplex d))).trans
      (const_nerveZeroObj_app A d ((stdSimplex.isTerminalObj₀.from _).app d s)).symm
  · intro a b hab
    have h0 : op (F.elementsMk (op A) a) = op (F.elementsMk (op A) b) := by
      have ha := congrArg (fun q : (nerve F.Elementsᵒᵖ).obj d ↦ q.obj 0)
        (const_nerveZeroObj_app (op (F.elementsMk (op A) a)) d (stdZeroSimplex d))
      have hb := congrArg (fun q : (nerve F.Elementsᵒᵖ).obj d ↦ q.obj 0)
        (const_nerveZeroObj_app (op (F.elementsMk (op A) b)) d (stdZeroSimplex d))
      exact ha.symm.trans
        ((congrArg (fun q : (nerve F.Elementsᵒᵖ).obj d ↦ q.obj 0) hab.1).trans hb)
    exact eq_of_heq (congr_arg_heq (fun e : F.Elements ↦ e.val) (Opposite.op.inj h0))
  · intro c t h
    have hc : c ⋙ (Functor.Elements.π F).leftOp =
        (Functor.const (Fin (d.unop.len + 1))).obj A :=
      h.trans (const_nerveZeroObj_app A d t)
    let s : F.obj (op A) :=
      F.map (eqToHom (congrArg Opposite.op (Functor.congr_obj hc 0))) (c.obj 0).unop.val
    refine ⟨s, ?_, Subsingleton.elim _ _⟩
    exact (const_nerveZeroObj_app (op (F.elementsMk (op A) s)) d (stdZeroSimplex d)).trans
      (elementsLeftOpSimplex_eq_const F c hc).symm

private def elementsNerveFiberIso {G : Type u} [SmallCategory G] (F : Gᵒᵖ ⥤ Type u) (A : G) :
    pullback (nerveMap (Functor.Elements.π F).leftOp)
        (SSet.const (X := (Δ[0] : SSet.{u})) (nerveZeroObj A)) ≅
      constSSet (F.obj (op A)) :=
  (elementsLeftOp_isPullback F A).isoPullback.symm

theorem simplicialGeometricWeakEquivalences_elementsEvalTopPresheafMap
    {G : Type u} [SmallCategory G] (F : Gᵒᵖ ⥤ Type u) :
    simplicialGeometricWeakEquivalences
      (overOfPresheafMap (elementsEvalTopPresheafMap F)) := by
  let D_el := discreteTopologicalCategory F.Elementsᵒᵖ
  let D_G := discreteTopologicalCategory G
  let : (topologicalNerve D_G).Quasicategory := topologicalNerve_quasicategory D_G
  let Φ := discreteTopologicalFunctor (Functor.Elements.π F).leftOp
  let p₁ := (overOfPresheaf D_el (unitTopPresheaf D_el)).hom
  let p₂ := topologicalNerveMap Φ
  let q := (overOfPresheaf D_G (discreteTopPresheaf F)).hom
  have hp₁ : rightFibrations p₁ := rightFibrations_overOfPresheaf D_el (unitTopPresheaf D_el)
  have hp₂ : rightFibrations p₂ := by
    have hnat := discreteTopologicalNerveIso_naturality (Functor.Elements.π F).leftOp
    have hp₂_eq : p₂ = (discreteTopologicalNerveIso F.Elementsᵒᵖ).inv ≫
        nerveMap (Functor.Elements.π F).leftOp ≫ (discreteTopologicalNerveIso G).hom := by
      dsimp only [p₂, Φ]
      rw [Iso.eq_inv_comp]
      exact hnat
    rw [hp₂_eq]
    exact rightFibrations.comp_mem _ _
      (MorphismProperty.of_isIso _ _)
      (rightFibrations.comp_mem _ _
        (PresheafElements.rightFibrations_nerveMap_leftOp_π F)
        (MorphismProperty.of_isIso _ _))
  have hp₁₂ : rightFibrations (p₁ ≫ p₂) := rightFibrations.comp_mem _ _ hp₁ hp₂
  have hq : rightFibrations q := rightFibrations_overOfPresheaf D_G (discreteTopPresheaf F)
  have hw := overOfPresheafMap_w (elementsEvalTopPresheafMap F)
  refine we_of_rightFibration_vertexFibers hp₁₂ hq
    (overOfPresheafMap (elementsEvalTopPresheafMap F)) hw fun x ↦ ?_
  let A : G := coherentNerveVertexEquiv (cgSingularEnrichmentFunctor.obj D_G) x
  let A_G : D_G := A
  have hx : topNerveVertex D_G A_G = x := Equiv.symm_apply_apply _ x
  rw [← hx]
  let vA : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D_G := SSet.const (topNerveVertex D_G A_G)
  let K₁ := pullback (p₁ ≫ p₂) vA
  let K₂ := pullback q vA
  let B_A := pullback p₂ vA
  let π₁ : K₁ ⟶ B_A :=
    pullback.lift (pullback.fst (p₁ ≫ p₂) vA ≫ p₁) (pullback.snd (p₁ ≫ p₂) vA)
      (by rw [Category.assoc, pullback.condition])
  have hπ₁_pb : IsPullback (pullback.fst (p₁ ≫ p₂) vA) π₁ p₁ (pullback.fst p₂ vA) :=
    (IsPullback.of_right
      (by
        rw [show π₁ ≫ pullback.snd p₂ vA = pullback.snd (p₁ ≫ p₂) vA from
          pullback.lift_snd _ _ _]
        exact (IsPullback.of_hasPullback (p₁ ≫ p₂) vA).flip)
      (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback p₂ vA).flip).flip
  have hπ₁_rf : rightFibrations π₁ := rightFibrations.of_isPullback hπ₁_pb hp₁
  have hnat := discreteTopologicalNerveIso_naturality (Functor.Elements.π F).leftOp
  have hvA_nerve : SSet.const (nerveZeroObj A) ≫
      (discreteTopologicalNerveIso G).hom = vA := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (discreteTopologicalNerveIso_vertex A)
  let isoBA_nerve : pullback (nerveMap (Functor.Elements.π F).leftOp)
      (SSet.const (nerveZeroObj A)) ≅ B_A :=
    { hom := pullback.map _ _ p₂ vA (discreteTopologicalNerveIso F.Elementsᵒᵖ).hom
        (𝟙 (Δ[0] : SSet.{u})) (discreteTopologicalNerveIso G).hom
        hnat.symm (by rw [Category.id_comp]; exact hvA_nerve)
      inv := pullback.map p₂ vA _ _ (discreteTopologicalNerveIso F.Elementsᵒᵖ).inv
        (𝟙 (Δ[0] : SSet.{u})) (discreteTopologicalNerveIso G).inv
        (by dsimp only [p₂, Φ]; rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact hnat.symm)
        (by rw [Category.id_comp, ← hvA_nerve, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      hom_inv_id := pullback.hom_ext
        (by simp [pullback.map])
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
      inv_hom_id := pullback.hom_ext
        (by simp [pullback.map])
        (stdSimplex.isTerminalObj₀.hom_ext _ _) }
  let isoBA : B_A ≅ constSSet (F.obj (op A)) :=
    isoBA_nerve.symm ≪≫ elementsNerveFiberIso F A
  let : B_A.Quasicategory := by
    let : B_A.KanComplex := HigherToposTheory.CartesianSectionComparison.kanComplex_of_iso isoBA
    infer_instance
  let elemObj (s : F.obj (op A)) : D_el := op (F.elementsMk (op A) s)
  have hpt₁_cond (s : F.obj (op A)) :
      pullback.fst p₁ (SSet.const (topNerveVertex D_el (elemObj s))) ≫ p₁ ≫ p₂ =
        pullback.snd p₁ (SSet.const (topNerveVertex D_el (elemObj s))) ≫ vA := by
    rw [← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp, topNerveMap_vertex]
    rfl
  let pt₁ : F.obj (op A) → ((Δ[0] : SSet.{u}) ⟶ K₁) := fun s ↦
    (unitPresheafSingularStdIso D_el (elemObj s)).inv ≫
      presheafFiberComparison D_el (unitTopPresheaf D_el) (elemObj s) ≫
      pullback.lift
        (pullback.fst p₁ (SSet.const (topNerveVertex D_el (elemObj s))))
        (pullback.snd p₁ (SSet.const (topNerveVertex D_el (elemObj s))))
        (hpt₁_cond s)
  let β₁ : constSSet (F.obj (op A)) ⟶ K₁ := constSSetDesc pt₁
  have hβ₁_proj : β₁ ≫ π₁ = isoBA.inv := by
    rw [show isoBA.inv = (elementsNerveFiberIso F A).inv ≫ isoBA_nerve.hom from rfl,
      ← Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [show (elementsNerveFiberIso F A).inv ≫ pullback.fst _ _ = elementsLeftOpInclusion F A from
        (elementsLeftOp_isPullback F A).isoPullback_hom_fst]
      dsimp only [β₁, elementsLeftOpInclusion]
      rw [constSSetDesc_comp, constSSetDesc_comp, constSSetDesc_comp]
      congr 1; funext s
      dsimp only [pt₁, π₁, isoBA_nerve, pullback.map]
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      have h_snd : (unitPresheafSingularStdIso D_el (elemObj s)).inv ≫
          presheafFiberComparison D_el (unitTopPresheaf D_el) (elemObj s) ≫
          pullback.snd p₁ (SSet.const (topNerveVertex D_el (elemObj s))) =
          𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc (pullback.fst p₁ _), pullback.condition,
        show (unitPresheafSingularStdIso D_el (elemObj s)).inv ≫
          presheafFiberComparison D_el (unitTopPresheaf D_el) (elemObj s) ≫
            (pullback.snd p₁ (SSet.const (topNerveVertex D_el (elemObj s))) ≫
              SSet.const (topNerveVertex D_el (elemObj s))) ≫
            (discreteTopologicalNerveIso F.Elementsᵒᵖ).inv =
          ((unitPresheafSingularStdIso D_el (elemObj s)).inv ≫
            presheafFiberComparison D_el (unitTopPresheaf D_el) (elemObj s) ≫
            pullback.snd p₁ (SSet.const (topNerveVertex D_el (elemObj s)))) ≫
            SSet.const (topNerveVertex D_el (elemObj s)) ≫
            (discreteTopologicalNerveIso F.Elementsᵒᵖ).inv from by
          simp only [Category.assoc],
        h_snd, Category.id_comp, SSet.const_comp]
      congr 1
      have hv := discreteTopologicalNerveIso_vertex (op (F.elementsMk (op A) s))
      exact ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (discreteTopologicalNerveIso F.Elementsᵒᵖ).hom_inv_id (op ⦋0⦌))
        (nerveZeroObj (op (F.elementsMk (op A) s)))).symm.trans
        (congrArg ((discreteTopologicalNerveIso F.Elementsᵒᵖ).inv.app (op ⦋0⦌)) hv)).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hβ₁_we : simplicialGeometricWeakEquivalences β₁ := by
    have hrf_const : rightFibrations isoBA.inv := MorphismProperty.of_isIso _ _
    refine we_of_rightFibration_vertexFibers hrf_const hπ₁_rf
      β₁ hβ₁_proj fun b ↦ ?_
    let s : F.obj (op A) := isoBA.hom.app (op ⦋0⦌) b
    have hb : isoBA.inv.app (op ⦋0⦌) s = b :=
      ConcreteCategory.congr_hom (NatTrans.congr_app isoBA.hom_inv_id (op ⦋0⦌)) b
    rw [← hb]
    let cs : (Δ[0] : SSet.{u}) ⟶ constSSet (F.obj (op A)) :=
      SSet.const (s : (constSSet (F.obj (op A))) _⦋0⦌)
    let cb : (Δ[0] : SSet.{u}) ⟶ B_A := SSet.const (isoBA.inv.app (op ⦋0⦌) s)
    have hcs_inv : cs ≫ isoBA.inv = cb :=
      SSet.const_comp (s : (constSSet (F.obj (op A))) _⦋0⦌) isoBA.inv
    have hcb_fst : cb ≫ pullback.fst p₂ vA = SSet.const (topNerveVertex D_el (elemObj s)) := by
      rw [← hcs_inv, ← hβ₁_proj, ← Category.assoc]
      dsimp only [cs, β₁]
      rw [const_comp_constSSetDesc]
      dsimp only [pt₁, π₁]
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      have h_snd : (unitPresheafSingularStdIso D_el (elemObj s)).inv ≫
          presheafFiberComparison D_el (unitTopPresheaf D_el) (elemObj s) ≫
          pullback.snd p₁ (SSet.const (topNerveVertex D_el (elemObj s))) =
          𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [pullback.condition,
        show (unitPresheafSingularStdIso D_el (elemObj s)).inv ≫
          presheafFiberComparison D_el (unitTopPresheaf D_el) (elemObj s) ≫
          pullback.snd p₁ (SSet.const (topNerveVertex D_el (elemObj s))) ≫
          SSet.const (topNerveVertex D_el (elemObj s)) =
          ((unitPresheafSingularStdIso D_el (elemObj s)).inv ≫
            presheafFiberComparison D_el (unitTopPresheaf D_el) (elemObj s) ≫
            pullback.snd p₁ (SSet.const (topNerveVertex D_el (elemObj s)))) ≫
          SSet.const (topNerveVertex D_el (elemObj s)) from by simp only [Category.assoc],
        h_snd, Category.id_comp]
    let projDom : pullback isoBA.inv cb ⟶ (Δ[0] : SSet.{u}) := pullback.snd isoBA.inv cb
    have : IsIso projDom :=
      ⟨pullback.lift cs (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.id_comp]; exact hcs_inv),
        pullback.hom_ext
          (by
            apply (cancel_mono isoBA.inv).1
            simp [projDom, hcs_inv, ← pullback.condition])
          (stdSimplex.isTerminalObj₀.hom_ext _ _),
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have hpaste : IsPullback (pullback.fst π₁ cb ≫ pullback.fst (p₁ ≫ p₂) vA)
        (pullback.snd π₁ cb) p₁ (SSet.const (topNerveVertex D_el (elemObj s))) := by
      have hp := (IsPullback.of_hasPullback π₁ cb).paste_horiz hπ₁_pb
      rwa [hcb_fst] at hp
    let isoCod : pullback π₁ cb ≅ pullback p₁ (SSet.const (topNerveVertex D_el (elemObj s))) :=
      hpaste.isoPullback
    have hcomp_cod : projDom ≫ (unitPresheafSingularStdIso D_el (elemObj s)).inv ≫
        presheafFiberComparison D_el (unitTopPresheaf D_el) (elemObj s) ≫ isoCod.inv =
        vertexFiberMap isoBA.inv π₁ β₁ hβ₁_proj cb := by
      apply (cancel_mono isoCod.hom).1
      apply pullback.hom_ext
      · have hdom_cs : pullback.fst isoBA.inv cb = projDom ≫ cs := by
          apply (cancel_mono isoBA.inv).1
          rw [Category.assoc, hcs_inv, pullback.condition]
        have h_lhs : ((projDom ≫ (unitPresheafSingularStdIso D_el (elemObj s)).inv ≫
            presheafFiberComparison D_el (unitTopPresheaf D_el) (elemObj s) ≫ isoCod.inv) ≫
            isoCod.hom) ≫ pullback.fst p₁ (SSet.const (topNerveVertex D_el (elemObj s))) =
            projDom ≫ (unitPresheafSingularStdIso D_el (elemObj s)).inv ≫
              presheafFiberComparison D_el (unitTopPresheaf D_el) (elemObj s) ≫
              pullback.fst p₁ (SSet.const (topNerveVertex D_el (elemObj s))) := by
          rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
            isoCod.inv_hom_id_assoc]
        have h_rhs : (vertexFiberMap isoBA.inv π₁ β₁ hβ₁_proj cb ≫ isoCod.hom) ≫
            pullback.fst p₁ (SSet.const (topNerveVertex D_el (elemObj s))) =
            projDom ≫ (unitPresheafSingularStdIso D_el (elemObj s)).inv ≫
              presheafFiberComparison D_el (unitTopPresheaf D_el) (elemObj s) ≫
              pullback.fst p₁ (SSet.const (topNerveVertex D_el (elemObj s))) := by
          dsimp only [isoCod, vertexFiberMap]
          rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst_assoc,
            hdom_cs, Category.assoc projDom cs,
            show cs ≫ β₁ = pt₁ s from const_comp_constSSetDesc pt₁ s]
          dsimp only [pt₁]
          simp only [Category.assoc, pullback.lift_fst]
        exact h_lhs.trans h_rhs.symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hcomp_cod]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso projDom)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences_presheafFiberComparison D_el
            (unitTopPresheaf D_el) (elemObj s))
          (simplicialGeometricWeakEquivalences.of_isIso isoCod.inv)))
  let discreteSingIso : constSSet (F.obj (op A)) ≅
      cgSingular.obj ((discreteTopPresheaf F).obj A_G) :=
    constSSetSingIso (F.obj (op A))
  let β₂ : constSSet (F.obj (op A)) ⟶ K₂ :=
    discreteSingIso.hom ≫ presheafFiberComparison D_G (discreteTopPresheaf F) A_G
  have hβ₂_we : simplicialGeometricWeakEquivalences β₂ :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences_presheafFiberComparison D_G
        (discreteTopPresheaf F) A_G)
  have hcomm_fib : β₁ ≫ vertexFiberMap (p₁ ≫ p₂) q
      (overOfPresheafMap (elementsEvalTopPresheafMap F)) hw vA = β₂ := by
    have hRHS : β₂ = constSSetDesc fun s ↦
        (SSet.const (s : (constSSet (F.obj (op A))) _⦋0⦌) :
          (Δ[0] : SSet.{u}) ⟶ constSSet (F.obj (op A))) ≫ β₂ := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
      change β₂.app d s =
        ((SSet.const (s : (constSSet (F.obj (op A))) _⦋0⦌) :
          (Δ[0] : SSet.{u}) ⟶ constSSet _) ≫ β₂).app d (stdZeroSimplex d)
      rfl
    rw [constSSetDesc_comp, hRHS]
    congr 1; funext s
    apply pullback.hom_ext
    · dsimp only [pt₁, vertexFiberMap, β₂]
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [presheafFiberComparison_naturality_fst (elementsEvalTopPresheafMap F) (elemObj s)]
      rw [← Category.assoc (unitPresheafSingularStdIso D_el (elemObj s)).inv,
        ← Category.assoc (SSet.const (s : (constSSet (F.obj (op A))) _⦋0⦌) :
          (Δ[0] : SSet.{u}) ⟶ constSSet _)]
      congr 1
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hcomm_fib] at hβ₂_we
  exact simplicialGeometricWeakEquivalences.of_precomp β₁ _ hβ₁_we hβ₂_we

/-! ### 2. Functoriality on discrete presheaves and contractible-fiber CG subspace lemma -/

def discreteTopPresheafMap {G₁ G₂ : Type u} [SmallCategory G₁] [SmallCategory G₂]
    (Ψ : G₁ ⥤ G₂) (F₁ : G₁ᵒᵖ ⥤ Type u) (F₂ : G₂ᵒᵖ ⥤ Type u)
    (α : F₁ ⟶ Ψ.op ⋙ F₂) :
    TopPresheafMap (discreteTopologicalFunctor Ψ)
      (discreteTopPresheaf F₁) (discreteTopPresheaf F₂) where
  app A := cgHom (X := discreteSpace (F₁.obj (op (show G₁ from A))))
    (Y := discreteSpace (F₂.obj (op (Ψ.obj (show G₁ from A)))))
    ⟨α.app (op (show G₁ from A)), continuous_of_discreteTopology⟩
  naturality A B := by
    apply cgHom_ext
    intro p
    let f : (show G₁ from A) ⟶ (show G₁ from B) := p.1
    let s : F₁.obj (op (show G₁ from B)) := p.2
    exact ConcreteCategory.congr_hom (α.naturality f.op) s

def elementsOpMap {G₁ G₂ : Type u} [SmallCategory G₁] [SmallCategory G₂]
    (Ψ : G₁ ⥤ G₂) (F₁ : G₁ᵒᵖ ⥤ Type u) (F₂ : G₂ᵒᵖ ⥤ Type u)
    (α : F₁ ⟶ Ψ.op ⋙ F₂) :
    F₁.Elementsᵒᵖ ⥤ F₂.Elementsᵒᵖ where
  obj x := op (F₂.elementsMk (Ψ.op.obj x.unop.obj) (α.app x.unop.obj x.unop.val))
  map {x y} f :=
    (Functor.Elements.homMk
      (x := F₂.elementsMk (Ψ.op.obj y.unop.obj) (α.app y.unop.obj y.unop.val))
      (y := F₂.elementsMk (Ψ.op.obj x.unop.obj) (α.app x.unop.obj x.unop.val))
      (Ψ.op.map f.unop.hom)
      (by
        change (Ψ.op ⋙ F₂).map f.unop.hom (α.app y.unop.obj y.unop.val) =
          α.app x.unop.obj x.unop.val
        rw [← ConcreteCategory.comp_apply, ← α.naturality f.unop.hom,
          ConcreteCategory.comp_apply, f.unop.map_val])).op
  map_id x := by
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    exact Ψ.op.map_id x.unop.obj
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    exact Ψ.op.map_comp g.unop.hom f.unop.hom

theorem simplicialGeometricWeakEquivalences_discreteTopPresheafMap_of_elementsEquiv
    {G₁ G₂ : Type u} [SmallCategory G₁] [SmallCategory G₂]
    (Ψ : G₁ ⥤ G₂) (F₁ : G₁ᵒᵖ ⥤ Type u) (F₂ : G₂ᵒᵖ ⥤ Type u)
    (α : F₁ ⟶ Ψ.op ⋙ F₂)
    [(elementsOpMap Ψ F₁ F₂ α).IsEquivalence] :
    simplicialGeometricWeakEquivalences
      (overOfPresheafMap (discreteTopPresheafMap Ψ F₁ F₂ α)) := by
  let Φ_el := elementsOpMap Ψ F₁ F₂ α
  have hbase : discreteTopologicalFunctor Φ_el ≫
      discreteTopologicalFunctor (Functor.Elements.π F₂).leftOp =
      discreteTopologicalFunctor (Functor.Elements.π F₁).leftOp ≫
      discreteTopologicalFunctor Ψ := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
    apply cgHom_ext
    intro _
    rfl
  have hsq : overOfPresheafMap (unitTopPresheafMap (discreteTopologicalFunctor Φ_el)) ≫
      overOfPresheafMap (elementsEvalTopPresheafMap F₂) =
      overOfPresheafMap (elementsEvalTopPresheafMap F₁) ≫
      overOfPresheafMap (discreteTopPresheafMap Ψ F₁ F₂ α) := by
    rw [← overOfPresheafMap_comp, ← overOfPresheafMap_comp]
    refine overOfPresheafMap_congr _ _ hbase fun x ↦ ?_
    apply cgHom_ext
    intro _
    rfl
  have h_top : simplicialGeometricWeakEquivalences
      (overOfPresheafMap (unitTopPresheafMap (discreteTopologicalFunctor Φ_el))) :=
    simplicialGeometricWeakEquivalences_unitTopPresheafMap_of_base
      (simplicialGeometricWeakEquivalences_topologicalNerveMap_of_isGeometricEquivalence
        (isGeometricEquivalence_discreteTopologicalFunctor_of_isEquivalence Φ_el))
  have h_L : simplicialGeometricWeakEquivalences
      (overOfPresheafMap (elementsEvalTopPresheafMap F₁)) :=
    simplicialGeometricWeakEquivalences_elementsEvalTopPresheafMap F₁
  have h_R : simplicialGeometricWeakEquivalences
      (overOfPresheafMap (elementsEvalTopPresheafMap F₂)) :=
    simplicialGeometricWeakEquivalences_elementsEvalTopPresheafMap F₂
  have h_comp : simplicialGeometricWeakEquivalences
      (overOfPresheafMap (elementsEvalTopPresheafMap F₁) ≫
        overOfPresheafMap (discreteTopPresheafMap Ψ F₁ F₂ α)) := by
    rw [← hsq]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ h_top h_R
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ h_L h_comp

end
end BaseTupleEquivSection

end

end HigherAlgebra.Topology
