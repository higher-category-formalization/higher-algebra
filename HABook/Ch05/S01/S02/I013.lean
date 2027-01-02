module

public import HASpec.Ch05.S01.S02.I013
import all HigherAlgebra.FinitePointed.Active
import all HigherAlgebra.Nerve.PosetContractibility
import all HigherAlgebra.Quasicategory.OvercategoryPullback
import all HigherAlgebra.Quasicategory.SpannedCores
import all HigherAlgebra.SimplicialCategory.NerveLowSimplices
import all HigherAlgebra.SimplicialCategory.NerveMappingSpaces
import all HigherAlgebra.SimplicialSet.FibrationBaseChange
import all HigherAlgebra.Topology.ConfigurationSpace
import all HigherAlgebra.Topology.LittleCubesWreathOvercategory.CenterCoverDescent
import all HigherAlgebra.Topology.LittleCubesWreathOvercategory.GraphRectilinear
import all HigherAlgebra.Topology.LittleCubesWreathOvercategory.OpenCoverBorel
import all HigherAlgebra.Topology.LittleCubesWreathOvercategory.SingularRestriction
import all HigherAlgebra.Topology.LittleCubesWreathOvercategory.RestrictedRepresentable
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
import all HigherToposTheory.Chapter4.TopologicalNerveUniverse
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all LeanFormalizations.Quasicategories.EnrichedOverNerve
import all LeanFormalizations.Quasicategories.NerveJoin
import all LeanFormalizations.Quasicategories.PointOvercategoryYoneda
import all LeanFormalizations.Quasicategories.SimplicialJoin
import all LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening
import all LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import HigherAlgebra.FinitePointed.FiberList
import HigherAlgebra.Quasicategory.OvercategoryBaseChange
import HigherAlgebra.SimplicialCategory.TopologicalNerve
import HigherAlgebra.SimplicialSet.PresheafElements
import HigherAlgebra.Topology.LittleCubesWreathOvercategory.IntervalPartitionPoset
import HigherAlgebra.Topology.LittleCubesWreathOvercategory.RightFibrationGluing
import HigherAlgebra.Topology.LittleCubesWreathOvercategory.SmallSimplicesEquiv
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.EquivalenceCore
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter1.TopologicalEquivalenceCore
import HigherToposTheory.Chapter1.TopologicalEquivalences
import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening
import HigherToposTheory.Chapter2.SimplicialSubcategoryNerve
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter6.CartesianSectionColimitComparison
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.EdgeTransport
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks

universe u

namespace WreathRestriction

noncomputable section

open HigherAlgebra.Topology
open HigherAlgebra.Topology.WideRestriction
  (category inclusion map restrictedRepresentable restrictedRepresentableMap
    evaluation evaluation_inclusion evaluation_map_mono evaluation_conePoint
    totalToSlice totalToSlice_projection evaluation_natural totalToSlice_natural)
open HigherAlgebra.Topology.IntervalPartition
  (exists_sigmaFactor sigmaCover sigmaCover_mono sigmaCover_descent)

section EvaluationProjectionPropertiesSection
open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory Opposite
open scoped Simplicial
open HigherAlgebra.FinitePointed (active_comp active_iso)
open HASpec.WreathOvercategoryEquivSpec

private abbrev isActivePointed {A B : HigherAlgebra.FinitePointed.{u}} (f : A ⟶ B) : Prop :=
  f.toFun ⁻¹' {none} = {none}

def wreathArrows (k : ℕ) : WideRestriction (W.{u} k) where
  arrows A B := ⟨fun (f : WHomType k A B) ↦ isActivePointed f.1.1 ∧ IsIso (totalMap f)⟩
  id_mem A p := by
    change isActivePointed (wId k A).1.1 ∧ IsIso (totalMap (wId k A))
    erw [totalMap_id]
    exact ⟨rfl, inferInstance⟩
  comp_mem A B D f g hf hg := by
    change isActivePointed (f.1.1 ≫ g.1.1) ∧ IsIso (totalMap (wComp k (f, g)))
    erw [totalMap_comp]
    let : IsIso (totalMap f) := hf.2
    let : IsIso (totalMap g) := hg.2
    exact ⟨active_comp _ _ _ _ _ hf.1 hg.1, inferInstance⟩

def cubesArrows (k : ℕ) : WideRestriction (tE.{u} k) where
  arrows A B := ⟨fun (f : HomType k A B) ↦ IsIso f.1⟩
  id_mem A p := by
    change IsIso (𝟙 (show HigherAlgebra.FinitePointed from A))
    infer_instance
  comp_mem A B D f g hf hg := by
    change HigherAlgebra.FinitePointed at A B D
    change HomType k A B at f
    change HomType k B D at g
    let : IsIso f.1 := hf
    let : IsIso g.1 := hg
    change IsIso (f.1 ≫ g.1)
    infer_instance

abbrev W₀ (k : ℕ) := category (wreathArrows.{u} k)
abbrev E₀ (k : ℕ) := category (cubesArrows.{u} k)

abbrev wreathApex (n : ℕ) : WObj.{u} :=
  ⟨HigherAlgebra.FinitePointed.obj 1, fun _ ↦ HigherAlgebra.FinitePointed.obj n⟩

def wreathValue (k n : ℕ) (A : W.{u} k) :
    Set (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] (wreathApex n : W.{u} k)).obj :=
  ⟨fun (f : WHomType k A (wreathApex n)) ↦ isActivePointed f.1.1 ∧ isActivePointed (totalMap f)⟩

def cubesValue (k : ℕ) (Z A : tE.{u} k) : Set (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj :=
  ⟨fun (f : HomType k A Z) ↦ isActivePointed f.1⟩

theorem wreathValue_precomp {k n : ℕ} {A B : W.{u} k} (f : WHomType k A B)
    (g : WHomType k B (wreathApex n)) (hf : f ∈ (wreathArrows k).arrows A B)
    (hg : g ∈ wreathValue k n B) : wComp k (f, g) ∈ wreathValue k n A := by
  change isActivePointed (f.1.1 ≫ g.1.1) ∧ isActivePointed (totalMap (wComp k (f, g)))
  erw [totalMap_comp]
  let : IsIso (totalMap f) := hf.2
  exact ⟨active_comp _ _ _ _ _ hf.1 hg.1,
    active_comp _ _ _ _ _ (active_iso _ _ (asIso (totalMap f))) hg.2⟩

theorem cubesValue_precomp {k : ℕ} {A B Z : tE.{u} k} (f : HomType k A B)
    (g : HomType k B Z) (hf : f ∈ (cubesArrows k).arrows A B)
    (hg : g ∈ cubesValue k Z B) : compRect k (f, g) ∈ cubesValue k Z A := by
  let : IsIso f.1 := hf
  exact active_comp _ _ _ _ _ (active_iso _ _ (asIso f.1)) hg

theorem theta_wreathArrow {k : ℕ} {A B : W.{u} k} (f : WHomType k A B)
    (hf : f ∈ (wreathArrows k).arrows A B) :
    thetaRect k f ∈ (cubesArrows (k + 1)).arrows (totalObj A) (totalObj B) :=
  hf.2

theorem theta_wreathValue {k n : ℕ} {A : W.{u} k} (f : WHomType k A (wreathApex n))
    (hf : f ∈ wreathValue k n A) :
    thetaRect k f ∈ cubesValue (k + 1) (totalObj (wreathApex n)) (totalObj A) :=
  hf.2


def xi₀ (k : ℕ) : W₀.{u} k ⟶ E₀.{u} (k + 1) :=
  map (wreathArrows k) (cubesArrows (k + 1)) (tTheta k)
    fun _ _ f hf ↦ theta_wreathArrow f hf

def wreathPresheaf (k n : ℕ) : TopPresheaf (W₀.{u} k) :=
  restrictedRepresentable (wreathArrows k) (wreathApex n) (wreathValue k n)
    fun _ _ f g hf hg ↦ wreathValue_precomp f g hf hg

def cubesPresheaf (k : ℕ) (Z : tE.{u} k) : TopPresheaf (E₀.{u} k) :=
  restrictedRepresentable (cubesArrows k) Z (cubesValue k Z)
    fun _ _ f g hf hg ↦ cubesValue_precomp f g hf hg

def thetaPresheafMap (k n : ℕ) :
    TopPresheafMap (xi₀.{u} k) (wreathPresheaf.{u} k n) (cubesPresheaf (k + 1) (totalObj (wreathApex n))) :=
  restrictedRepresentableMap (wreathArrows k) (wreathApex n) (wreathValue k n)
    (fun _ _ f g hf hg ↦ wreathValue_precomp f g hf hg) (cubesArrows (k + 1)) (tTheta k)
    (fun _ _ f hf ↦ theta_wreathArrow f hf) (cubesValue (k + 1) (totalObj (wreathApex n)))
    (fun _ _ f g hf hg ↦ cubesValue_precomp f g hf hg) (fun _ f hf ↦ theta_wreathValue f hf)



end EvaluationProjectionPropertiesSection

section IntervalRestrictionsSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
open HASpec.WreathOvercategoryEquivSpec



noncomputable section

def evalCoordinate {d : ℕ} {S : Type u} (f : Rect d S) (i : S) (x : Cube d) (a : Fin d) : ℝ :=
  (f.1 i a).1 * (x a).1 + (f.1 i a).2

def zeroCube (d : ℕ) : Cube d :=
  fun _ ↦ ⟨0, by norm_num, by norm_num⟩

private theorem evalCoordinate_zero {d : ℕ} {S : Type u} (f : Rect d S) (i : S) (a : Fin d) :
    evalCoordinate f i (zeroCube d) a = (f.1 i a).2 := by
  change (f.1 i a).1 * 0 + (f.1 i a).2 = (f.1 i a).2
  rw [mul_zero, zero_add]

abbrev outerImageIn {d : ℕ} {S : Type u} (f : Rect (d + 1) S) (I : OpenIntervalUnion) :=
  ∀ (i : S) (x : Cube (d + 1)), evalCoordinate f i x 0 ∈ I.1

def outerComponent {d : ℕ} {S : Type u}
    (f : Rect (d + 1) S) (I : OpenIntervalUnion) (h : outerImageIn f I) (i : S) :
    ConnectedComponents ↥I.1 :=
  ConnectedComponents.mk ⟨(f.1 i 0).2, (evalCoordinate_zero f i 0) ▸ h i (zeroCube (d + 1))⟩

private def projectedDisjoint {d : ℕ} {S : Type u} (f : Rect (d + 1) S) (i j : S) : Prop :=
  ∀ x y : Cube (d + 1), (fun a : Fin d ↦ evalCoordinate f i x a.succ) ≠
    fun a : Fin d ↦ evalCoordinate f j y a.succ

/-- The full-image interval condition of Construction 5.1.2.15 on a cubes morphism.
The interval is coordinate zero in the accepted total-cube functor. -/
def cubesIntervalRestriction {d : ℕ} {M N : FinitePointed.{u}}
    (p : IntervalPartitionPoset.{u}) (f : HomType (d + 1) M N) : Prop :=
  ∀ b : idx N, ∃ h : outerImageIn (d := d) (f.2 b) p.down.carrier,
    ∀ i j : fiber f.1 b, p.down.rel
      (outerComponent (f.2 b) p.down.carrier h i) (outerComponent (f.2 b) p.down.carrier h j) →
      i = j ∨ projectedDisjoint (f.2 b) i j

def innerImagesDisjoint {k : ℕ} {A B : WObj.{u}} (f : WHomType k A B)
    (b : idx B.1) (i j : fiber f.1.1 b) : Prop :=
  ∀ (c : idx (B.2 b)) (a : fiber (f.1.2 b i) c) (a' : fiber (f.1.2 b j) c) (x y : Cube k),
    (fun t : Fin k ↦ evalCoordinate (f.2.2 b i c) a x t) ≠
    fun t : Fin k ↦ evalCoordinate (f.2.2 b j c) a' y t

/-- The full-image interval condition of Construction 5.1.2.15 on a wreath morphism into
the one-group apex used for T. -/
def wreathIntervalRestriction {k : ℕ} {A B : WObj.{u}}
    (p : IntervalPartitionPoset.{u}) (f : WHomType k A B) : Prop :=
  ∀ b : idx B.1, ∃ h : outerImageIn (d := 0) (f.2.1 b) p.down.carrier,
    ∀ i j : fiber f.1.1 b, p.down.rel
      (outerComponent (f.2.1 b) p.down.carrier h i) (outerComponent (f.2.1 b) p.down.carrier h j) →
      i = j ∨ innerImagesDisjoint f b i j

private theorem outerComponent_monotone {d : ℕ} {S : Type u}
    (f : Rect (d + 1) S) {p q : IntervalPartitionPoset.{u}} (hpq : p ≤ q)
    (h : outerImageIn f p.down.carrier) (i j : S)
    (hij : q.down.rel
      (outerComponent f q.down.carrier (fun a x ↦ hpq.1 (h a x)) i)
      (outerComponent f q.down.carrier (fun a x ↦ hpq.1 (h a x)) j)) :
    p.down.rel (outerComponent f p.down.carrier h i) (outerComponent f p.down.carrier h j) := by
  exact hpq.2 _ _ hij

theorem cubesIntervalRestriction_mono {d : ℕ} {M N : FinitePointed.{u}}
    {p q : IntervalPartitionPoset.{u}} (hpq : p ≤ q) {f : HomType (d + 1) M N}
    (hf : cubesIntervalRestriction p f) : cubesIntervalRestriction q f := by
  intro b
  obtain ⟨h, hh⟩ := hf b
  exact ⟨fun i x ↦ hpq.1 (h i x), fun i j hij ↦ hh i j (outerComponent_monotone _ hpq h i j hij)⟩

theorem wreathIntervalRestriction_mono {k : ℕ} {A B : WObj.{u}}
    {p q : IntervalPartitionPoset.{u}} (hpq : p ≤ q) {f : WHomType k A B}
    (hf : wreathIntervalRestriction p f) : wreathIntervalRestriction q f := by
  intro b
  obtain ⟨h, hh⟩ := hf b
  exact ⟨fun i x ↦ hpq.1 (h i x), fun i j hij ↦ hh i j (outerComponent_monotone _ hpq h i j hij)⟩

private theorem evalCoordinate_mem_interval {d : ℕ} {S : Type u}
    (f : Rect d S) (i : S) (x : Cube d) (a : Fin d) :
    evalCoordinate f i x a ∈ Set.Ioo ((f.1 i a).2 - (f.1 i a).1) ((f.1 i a).2 + (f.1 i a).1) := by
  have hr := (f.2.1 i a).1
  have hx := (x a).property
  constructor <;> unfold evalCoordinate <;> nlinarith [hx.1, hx.2]

def evaluatedCube {d : ℕ} {S : Type u} (f : Rect d S) (i : S) (x : Cube d) : Cube d :=
  fun a ↦ ⟨evalCoordinate f i x a, by
    have h := evalCoordinate_mem_interval f i x a
    exact ⟨(f.2.1 i a).2.1.trans_lt h.1, h.2.trans_le (f.2.1 i a).2.2⟩⟩

private theorem interval_subset_outerImage {d : ℕ} {S : Type u}
    (f : Rect (d + 1) S) (i : S) {I : OpenIntervalUnion} (h : outerImageIn f I) :
    Set.Ioo ((f.1 i 0).2 - (f.1 i 0).1) ((f.1 i 0).2 + (f.1 i 0).1) ⊆ I.1 := by
  intro t ht
  let r := (f.1 i 0).1
  let c := (f.1 i 0).2
  have hr : 0 < r := (f.2.1 i 0).1
  let x : Cube (d + 1) := fun _ ↦ ⟨(t - c) / r, by
    refine ⟨(lt_div_iff₀ hr).2 ?_, (div_lt_iff₀ hr).2 ?_⟩ <;> change c - r < t ∧ t < c + r at ht <;> linarith [ht.1, ht.2]⟩
  have hx := h i x
  have he : evalCoordinate f i x 0 = t := by
    change r * ((t - c) / r) + c = t
    field_simp [ne_of_gt hr]
    ring
  rwa [he] at hx

theorem outerComponent_eval {d : ℕ} {S : Type u} {I : OpenIntervalUnion}
    (f : Rect (d + 1) S) (h : outerImageIn f I) (i : S) (x : Cube (d + 1)) :
    ConnectedComponents.mk ⟨evalCoordinate f i x 0, h i x⟩ = outerComponent f I h i := by
  apply (I.connectedComponents_mk_eq_iff _ _).2
  apply Set.Subset.trans _ (interval_subset_outerImage f i h)
  apply Set.ordConnected_Ioo.uIcc_subset (evalCoordinate_mem_interval f i x 0)
  change (f.1 i 0).2 ∈ Set.Ioo ((f.1 i 0).2 - (f.1 i 0).1) ((f.1 i 0).2 + (f.1 i 0).1)
  have ht := evalCoordinate_mem_interval f i (zeroCube (d + 1)) 0
  rwa [evalCoordinate_zero] at ht


theorem eval_compRect {d : ℕ} {M N P : FinitePointed.{u}}
    (f : HomType d M N) (g : HomType d N P)
    (j : idx P) (i : fiber (f.1 ≫ g.1) j) (x : Cube d) (a : Fin d) :
    evalCoordinate ((compRect d (f, g)).2 j) i x a =
      evalCoordinate (g.2 j) (mid f.1 g.1 i).1
        (evaluatedCube (f.2 (mid f.1 g.1 i).1.1) (mid f.1 g.1 i).2 x) a := by
  let m := mid f.1 g.1 i
  let gA := (g.2 j).1 m.1 a
  let fA := (f.2 m.1.1).1 m.2 a
  change gA.1 * fA.1 * (x a).1 + (gA.1 * fA.2 + gA.2) =
    gA.1 * (fA.1 * (x a).1 + fA.2) + gA.2
  ring

private theorem label_injective_of_isIso {M N : FinitePointed.{u}} (f : M ⟶ N) [IsIso f] :
    Function.Injective f.toFun := by
  apply Function.LeftInverse.injective (g := (inv f).toFun)
  intro z
  exact congrArg (fun g : M ⟶ M ↦ g.toFun z) (IsIso.hom_inv_id f)

/-- Precomposition by an arrow over a pointed bijection restricts the full-image cubes pieces. -/
theorem cubesIntervalRestriction_precomp {d : ℕ} {M N P : FinitePointed.{u}}
    (p : IntervalPartitionPoset.{u}) (f : HomType (d + 1) M N) (g : HomType (d + 1) N P)
    (hf : IsIso f.1) (hg : cubesIntervalRestriction p g) :
    cubesIntervalRestriction p (compRect (d + 1) (f, g)) := by
  let : IsIso f.1 := hf
  intro j
  obtain ⟨hG, hSep⟩ := hg j
  let comp := (compRect (d + 1) (f, g)).2 j
  have hComp : outerImageIn comp p.down.carrier := by
    intro i x
    have e := eval_compRect f g j i x 0
    exact e.symm ▸ hG (mid f.1 g.1 i).1
      (evaluatedCube (f.2 (mid f.1 g.1 i).1.1) (mid f.1 g.1 i).2 x)
  have hPart (i : fiber (f.1 ≫ g.1) j) :
      outerComponent comp p.down.carrier hComp i =
        outerComponent (g.2 j) p.down.carrier hG (mid f.1 g.1 i).1 := by
    let x := zeroCube (d + 1)
    let y := evaluatedCube (f.2 (mid f.1 g.1 i).1.1) (mid f.1 g.1 i).2 x
    rw [← outerComponent_eval comp hComp i x, ← outerComponent_eval (g.2 j) hG (mid f.1 g.1 i).1 y]
    exact congrArg ConnectedComponents.mk (Subtype.ext (eval_compRect f g j i x 0))
  refine ⟨hComp, ?_⟩
  intro i i' h
  have h' := h
  rw [hPart i, hPart i'] at h'
  rcases hSep _ _ h' with e | hdis
  · left
    apply Subtype.ext
    apply Option.some.inj
    apply label_injective_of_isIso f.1
    exact (mid_alpha f.1 g.1 i).trans
      ((congrArg (fun x : fiber g.1 j ↦ some x.1) e).trans (mid_alpha f.1 g.1 i').symm)
  · right
    intro x y he
    apply hdis (evaluatedCube (f.2 (mid f.1 g.1 i).1.1) (mid f.1 g.1 i).2 x)
      (evaluatedCube (f.2 (mid f.1 g.1 i').1.1) (mid f.1 g.1 i').2 y)
    funext a
    exact (eval_compRect f g j i x a.succ).symm.trans
      ((congrFun he a).trans (eval_compRect f g j i' y a.succ))


end

end IntervalRestrictionsSection

section IntervalWreathLabelsSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
open HASpec.WreathOvercategoryEquivSpec



noncomputable section

private def encodeWreathLabel (A : WObj.{u}) (i : idx A.1) (a : idx (A.2 i)) : idx (totalObj A) :=
  ⟨finSigmaFinEquiv (⟨i.down, a.down⟩ : Σ x : Fin A.1.arity, Fin (A.2 ⟨x⟩).arity)⟩

private theorem decode_encode_outer {A : WObj.{u}} (i : idx A.1) (a : idx (A.2 i)) :
    (⟨(finSigmaFinEquiv.symm (encodeWreathLabel A i a).down).1⟩ : idx A.1) = i := by
  unfold encodeWreathLabel
  rw [Equiv.symm_apply_apply]

private theorem totalMap_encode {k : ℕ} {A B : WObj.{u}} (f : WHomType k A B)
    (j : idx B.1) (i : fiber f.1.1 j) (b : idx (B.2 j))
    (a : fiber (f.1.2 j i) b) :
    (totalMap f).toFun (some (encodeWreathLabel A i.1 a.1)) =
      some (encodeWreathLabel B j b) := by
  let σ : Σ x : Fin A.1.arity, Fin (A.2 ⟨x⟩).arity := ⟨i.1.down, a.1.down⟩
  have e : finSigmaFinEquiv.symm (encodeWreathLabel A i.1 a.1).down = σ :=
    Equiv.symm_apply_apply _ _
  have hβ : f.1.1.toFun (some ⟨(finSigmaFinEquiv.symm (encodeWreathLabel A i.1 a.1).down).1⟩) =
      some j := by
    rw [e]
    exact i.2
  have h := totalMapOf_some_some f.1 (encodeWreathLabel A i.1 a.1) j hβ
  revert hβ h
  rw [e]
  intro _ h
  obtain ⟨i0, hi⟩ := i
  obtain ⟨i0⟩ := i0
  obtain ⟨a0, ha⟩ := a
  obtain ⟨a0⟩ := a0
  exact h.trans (congrArg (Option.map (fun b ↦ encodeWreathLabel B j b)) ha)

theorem outer_labels_eq_of_common_total_label {k : ℕ} {A B : WObj.{u}}
    (f : WHomType k A B) (hf : IsIso (totalMap f))
    (j : idx B.1) {i i' : fiber f.1.1 j}
    (b : idx (B.2 j)) (a : fiber (f.1.2 j i) b) (a' : fiber (f.1.2 j i') b) :
    i = i' := by
  let : IsIso (totalMap f) := hf
  have h : (totalMap f).toFun (some (encodeWreathLabel A i.1 a.1)) =
      (totalMap f).toFun (some (encodeWreathLabel A i'.1 a'.1)) :=
    (totalMap_encode f j i b a).trans (totalMap_encode f j i' b a').symm
  have hInv : Function.LeftInverse (inv (totalMap f)).toFun (totalMap f).toFun := by
    intro x
    exact congrArg (fun g : totalObj A ⟶ totalObj A ↦ g.toFun x) (IsIso.hom_inv_id (totalMap f))
  have e := Option.some.inj (hInv.injective h)
  apply Subtype.ext
  exact (decode_encode_outer i.1 a.1).symm.trans
    ((congrArg (fun x : idx (totalObj A) ↦
      (⟨(finSigmaFinEquiv.symm x.down).1⟩ : idx A.1)) e).trans (decode_encode_outer i'.1 a'.1))


end

end IntervalWreathLabelsSection

section WreathIntervalClosureSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
open HASpec.WreathOvercategoryEquivSpec



noncomputable section

private abbrev outerHom {k : ℕ} {A B : WObj.{u}} (f : WHomType k A B) : HomType 1 A.1 B.1 :=
  ⟨f.1.1, f.2.1⟩

private theorem innerDisjoint_after_comp {k : ℕ} {A B C : WObj.{u}}
    (f : WHomType k A B) (g : WHomType k B C) (hf : IsIso (totalMap f))
    (l : idx C.1) {i i' : idx A.1} (hi : i ≠ i') {j j' : fiber g.1.1 l}
    (h : f.1.1.toFun (some i) = some j.1) (h' : f.1.1.toFun (some i') = some j'.1)
    (hs : j = j' ∨ innerImagesDisjoint g l j j')
    (b : idx (C.2 l)) (a : fiber (f.1.2 j.1 ⟨i, h⟩ ≫ g.1.2 l j) b)
    (a' : fiber (f.1.2 j'.1 ⟨i', h'⟩ ≫ g.1.2 l j') b)
    (x y : Cube k) :
    (fun r ↦ evalCoordinate
      ((compRect k (wComponent f j.1 ⟨i, h⟩, wComponent g l j)).2 b) a x r) ≠
      fun r ↦ evalCoordinate
      ((compRect k (wComponent f j'.1 ⟨i', h'⟩, wComponent g l j')).2 b) a' y r := by
  intro he
  rcases hs with e | hsep
  · subst j'
    let q := mid (f.1.2 j.1 ⟨i, h⟩) (g.1.2 l j) a
    let q' := mid (f.1.2 j.1 ⟨i', h'⟩) (g.1.2 l j) a'
    let x' := evaluatedCube (f.2.2 j.1 ⟨i, h⟩ q.1.1) q.2 x
    let y' := evaluatedCube (f.2.2 j.1 ⟨i', h'⟩ q'.1.1) q'.2 y
    have hxy : (fun r ↦ evalCoordinate (g.2.2 l j b) q.1 x' r) =
        fun r ↦ evalCoordinate (g.2.2 l j b) q'.1 y' r := by
      funext r
      exact (eval_compRect (wComponent f j.1 ⟨i, h⟩) (wComponent g l j) b a x r).symm.trans
        ((congrFun he r).trans (eval_compRect (wComponent f j.1 ⟨i', h'⟩) (wComponent g l j) b a' y r))
    have eq := (g.2.2 l j b).2.2 (a₁ := (x', q.1)) (a₂ := (y', q'.1)) hxy
    have hq : (q'.1.1 : idx (B.2 j.1)) = q.1.1 :=
      congrArg Subtype.val (congrArg Prod.snd eq).symm
    let q'' : fiber (f.1.2 j.1 ⟨i', h'⟩) q.1.1 :=
      ⟨q'.2.1, q'.2.2.trans (congrArg some hq)⟩
    exact hi (congrArg Subtype.val
      (outer_labels_eq_of_common_total_label f hf j.1 q.1.1 q.2 q''))
  · let q := mid (f.1.2 j.1 ⟨i, h⟩) (g.1.2 l j) a
    let q' := mid (f.1.2 j'.1 ⟨i', h'⟩) (g.1.2 l j') a'
    let x' := evaluatedCube (f.2.2 j.1 ⟨i, h⟩ q.1.1) q.2 x
    let y' := evaluatedCube (f.2.2 j'.1 ⟨i', h'⟩ q'.1.1) q'.2 y
    apply hsep b q.1 q'.1 x' y'
    funext r
    exact (eval_compRect (wComponent f j.1 ⟨i, h⟩) (wComponent g l j) b a x r).symm.trans
      ((congrFun he r).trans (eval_compRect (wComponent f j'.1 ⟨i', h'⟩) (wComponent g l j') b a' y r))

/-- Precomposition by an arrow of W₀ preserves the wreath interval piece. -/
theorem wreathIntervalRestriction_precomp {k : ℕ} {A B C : WObj.{u}}
    (p : IntervalPartitionPoset.{u}) (f : WHomType k A B) (g : WHomType k B C)
    (hf : IsIso (totalMap f)) (hg : wreathIntervalRestriction p g) :
    wreathIntervalRestriction p (wComp k (f, g)) := by
  intro l
  obtain ⟨hG, hSep⟩ := hg l
  let comp := (wComp k (f, g)).2.1 l
  have hComp : outerImageIn comp p.down.carrier := by
    intro i x
    have e := eval_compRect (outerHom f) (outerHom g) l i x 0
    exact e.symm ▸ hG _ _
  have hPart (i : fiber (f.1.1 ≫ g.1.1) l) :
      outerComponent comp p.down.carrier hComp i =
        outerComponent (g.2.1 l) p.down.carrier hG (mid f.1.1 g.1.1 i).1 := by
    let q := mid f.1.1 g.1.1 i
    let x := zeroCube 1
    let y := evaluatedCube (f.2.1 q.1.1) q.2 x
    rw [← outerComponent_eval comp hComp i x, ← outerComponent_eval (g.2.1 l) hG q.1 y]
    exact congrArg ConnectedComponents.mk
      (Subtype.ext (eval_compRect (outerHom f) (outerHom g) l i x 0))
  refine ⟨hComp, ?_⟩
  intro i i' h
  by_cases hi : i = i'
  · exact Or.inl hi
  · right
    intro b a a' x y
    have h' := h
    rw [hPart i, hPart i'] at h'
    exact innerDisjoint_after_comp f g hf l
      (fun e ↦ hi (Subtype.ext e)) (mid_alpha f.1.1 g.1.1 i) (mid_alpha f.1.1 g.1.1 i')
      (hSep _ _ h') b a a' x y


end

end WreathIntervalClosureSection

section ThetaIntervalSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
open HASpec.WreathOvercategoryEquivSpec



noncomputable section

/-- The total-cube functor sends a full-image wreath piece to the corresponding cubes piece. -/
theorem thetaRect_preserves_interval {k : ℕ} {A B : WObj.{u}}
    (p : IntervalPartitionPoset.{u}) (f : WHomType k A B) (hf : wreathIntervalRestriction p f) :
    cubesIntervalRestriction p (thetaRect k f) := by
  intro b
  let jb := finSigmaFinEquiv.symm b.down
  let J : idx B.1 := ⟨jb.1⟩
  let group (i : fiber (totalMap f) b) : fiber f.1.1 J :=
    ⟨⟨(finSigmaFinEquiv.symm i.1.down).1⟩, splitTotal_fst f.1 b i⟩
  let label (i : fiber (totalMap f) b) : fiber (f.1.2 J (group i)) ⟨jb.2⟩ :=
    ⟨⟨(finSigmaFinEquiv.symm i.1.down).2⟩, splitTotal_snd f.1 b i⟩
  obtain ⟨hW, hSep⟩ := hf J
  let F := (thetaRect k f).2 b
  have hU : outerImageIn F p.down.carrier := fun i x ↦ hW (group i) (fun _ ↦ x 0)
  have hc (i : fiber (totalMap f) b) :
      outerComponent F p.down.carrier hU i = outerComponent (f.2.1 J) p.down.carrier hW (group i) := rfl
  refine ⟨hU, ?_⟩
  intro i j hr
  have hr' := hr
  rw [hc i, hc j] at hr'
  by_cases hij : i = j
  · exact Or.inl hij
  · right
    intro x y hxy
    rcases hSep (group i) (group j) hr' with eq | hdis
    · let x' : Cube (k + 1) := Fin.cases (zeroCube 1 0) (fun r ↦ x r.succ)
      let y' : Cube (k + 1) := Fin.cases (zeroCube 1 0) (fun r ↦ y r.succ)
      have heq : (fun r ↦ evalCoordinate F i x' r) = fun r ↦ evalCoordinate F j y' r := by
        funext r
        cases r using Fin.cases with
        | zero =>
          change evalCoordinate (f.2.1 J) (group i) (zeroCube 1) 0 =
            evalCoordinate (f.2.1 J) (group j) (zeroCube 1) 0
          rw [eq]
        | succ r =>
          exact congrFun hxy r
      have hEq := F.2.2 (a₁ := (x', i)) (a₂ := (y', j)) heq
      exact hij (congrArg Prod.snd hEq)
    · exact hdis ⟨jb.2⟩ (label i) (label j) (fun r ↦ x r.succ) (fun r ↦ y r.succ) hxy


end

end ThetaIntervalSection

section IntervalPresheafSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory MonoidalCategory
open HASpec.WreathOvercategoryEquivSpec



noncomputable section


private def cubesPieceValue {d : ℕ} (Z : tE.{u} (d + 1))
    (p : IntervalPartitionPoset.{u}) (A : tE.{u} (d + 1)) :
    Set (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj :=
  cubesValue (d + 1) Z A ∩ Set.ofPred (cubesIntervalRestriction p)

private theorem cubesPiece_precomp {d : ℕ} (Z : tE.{u} (d + 1))
    (p : IntervalPartitionPoset.{u}) (A B : tE.{u} (d + 1))
    (f : HomType (d + 1) A B) (g : HomType (d + 1) B Z)
    (hf : f ∈ (cubesArrows (d + 1)).arrows A B) (hg : g ∈ cubesPieceValue Z p B) :
    compRect (d + 1) (f, g) ∈ cubesPieceValue Z p A :=
  ⟨cubesValue_precomp f g hf hg.1, cubesIntervalRestriction_precomp p f g hf hg.2⟩

/-- The piece of U cut out by the full-image restrictions of Construction 5.1.2.15. -/
def cubesIntervalPresheaf {d : ℕ} (Z : tE.{u} (d + 1)) (p : IntervalPartitionPoset.{u}) :
    TopPresheaf (E₀.{u} (d + 1)) :=
  restrictedRepresentable (cubesArrows (d + 1)) Z (cubesPieceValue Z p) (cubesPiece_precomp Z p)

private def inclusionOfRestrictedRepresentables
    {C : TopologicalCategory.{u, u}} (R : WideRestriction C) (Z : C)
    (V W : ∀ A : C, Set (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj)
    (hV : ∀ (A B : C) (f : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj) (g : (B ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj),
      f ∈ R.arrows A B → g ∈ V B → cgUnderlyingMap (eComp CompactlyGeneratedWeakHausdorff.{u} A B Z) (f, g) ∈ V A)
    (hW : ∀ (A B : C) (f : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj) (g : (B ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj),
      f ∈ R.arrows A B → g ∈ W B → cgUnderlyingMap (eComp CompactlyGeneratedWeakHausdorff.{u} A B Z) (f, g) ∈ W A)
    (h : ∀ A : C, V A ⊆ W A) :
    TopPresheafMap (𝟙 (category R))
      (restrictedRepresentable R Z V hV) (restrictedRepresentable R Z W hW) where
  app A := by
    change C.Obj at A
    let i := cgSubspaceInclusion (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z) (V A)
    exact (cgSubspaceHomEquiv (cgSubspace (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z) (V A)) (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z) (W A)).symm
      ⟨fun x ↦ ⟨cgUnderlyingMap i x, h A x.property⟩,
        (cgUnderlyingMap i).continuous.codRestrict (fun x ↦ h A x.property)⟩
  naturality A B := by
    apply cgHom_ext
    intro x
    apply Subtype.ext
    rfl

def cubesIntervalPresheaf_inclusion {d : ℕ} (Z : tE.{u} (d + 1)) (p : IntervalPartitionPoset.{u}) :
    TopPresheafMap (𝟙 (E₀.{u} (d + 1))) (cubesIntervalPresheaf Z p) (cubesPresheaf (d + 1) Z) :=
  inclusionOfRestrictedRepresentables (cubesArrows (d + 1)) Z (cubesPieceValue Z p) (cubesValue (d + 1) Z)
    (cubesPiece_precomp Z p) (fun _ _ f g hf hg ↦ cubesValue_precomp f g hf hg) (fun _ _ hf ↦ hf.1)

def cubesIntervalPresheaf_transition {d : ℕ} (Z : tE.{u} (d + 1))
    {p q : IntervalPartitionPoset.{u}} (h : p ≤ q) :
    TopPresheafMap (𝟙 (E₀.{u} (d + 1))) (cubesIntervalPresheaf Z p) (cubesIntervalPresheaf Z q) :=
  inclusionOfRestrictedRepresentables (cubesArrows (d + 1)) Z
    (cubesPieceValue Z p) (cubesPieceValue Z q) (cubesPiece_precomp Z p) (cubesPiece_precomp Z q)
    (fun _ _ hf ↦ ⟨hf.1, cubesIntervalRestriction_mono h hf.2⟩)

private def wreathPieceValue (k n : ℕ) (p : IntervalPartitionPoset.{u}) (A : W.{u} k) :
    Set (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] (wreathApex n : W.{u} k)).obj :=
  wreathValue k n A ∩ Set.ofPred (wreathIntervalRestriction p)

private theorem wreathPiece_precomp {k n : ℕ} (p : IntervalPartitionPoset.{u}) (A B : W.{u} k)
    (f : WHomType k A B) (g : WHomType k B (wreathApex n))
    (hf : f ∈ (wreathArrows k).arrows A B) (hg : g ∈ wreathPieceValue k n p B) :
    wComp k (f, g) ∈ wreathPieceValue k n p A :=
  ⟨wreathValue_precomp f g hf hg.1, wreathIntervalRestriction_precomp p f g hf.2 hg.2⟩

/-- The piece of T cut out by the full-image restrictions in Construction 5.1.2.15. -/
def wreathIntervalPresheaf (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    TopPresheaf (W₀.{u} k) :=
  restrictedRepresentable (wreathArrows k) (wreathApex n) (wreathPieceValue k n p) (wreathPiece_precomp p)

def wreathIntervalPresheaf_inclusion (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    TopPresheafMap (𝟙 (W₀.{u} k)) (wreathIntervalPresheaf k n p) (wreathPresheaf k n) :=
  inclusionOfRestrictedRepresentables (wreathArrows k) (wreathApex n)
    (wreathPieceValue k n p) (wreathValue k n) (wreathPiece_precomp p)
    (fun _ _ f g hf hg ↦ wreathValue_precomp f g hf hg) (fun _ _ hf ↦ hf.1)

def wreathIntervalPresheaf_transition (k n : ℕ) {p q : IntervalPartitionPoset.{u}} (h : p ≤ q) :
    TopPresheafMap (𝟙 (W₀.{u} k)) (wreathIntervalPresheaf k n p) (wreathIntervalPresheaf k n q) :=
  inclusionOfRestrictedRepresentables (wreathArrows k) (wreathApex n)
    (wreathPieceValue k n p) (wreathPieceValue k n q) (wreathPiece_precomp p)
    (wreathPiece_precomp q) (fun _ _ hf ↦ ⟨hf.1, wreathIntervalRestriction_mono h hf.2⟩)

/-- The total-cube map preserves the same interval piece on the two presheaves. -/
def thetaIntervalPresheafMap (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    TopPresheafMap (xi₀.{u} k) (wreathIntervalPresheaf k n p)
      (cubesIntervalPresheaf (d := k) (totalObj (wreathApex n)) p) :=
  restrictedRepresentableMap (wreathArrows k) (wreathApex n) (wreathPieceValue k n p)
    (wreathPiece_precomp p) (cubesArrows (k + 1)) (tTheta k) (fun _ _ f hf ↦ theta_wreathArrow f hf)
    (cubesPieceValue (totalObj (wreathApex n)) p)
    (cubesPiece_precomp (totalObj (wreathApex n)) p)
    (fun _ f hf ↦ ⟨theta_wreathValue f hf.1, thetaRect_preserves_interval p f hf.2⟩)


end

end IntervalPresheafSection

section CubePieceChartsSection

open HigherAlgebra.Topology ContinuousMap



noncomputable section

def componentBounds (I : OpenIntervalUnion) (c : ConnectedComponents ↥I.1) :
    { b : ℝ × ℝ // -1 ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ 1 ∧
      (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}) : Set ℝ) = Set.Ioo b.1 b.2 } := by
  let a := (I.exists_Ioo_of_connectedComponent c).choose
  let b := (I.exists_Ioo_of_connectedComponent c).choose_spec.choose
  exact ⟨(a, b), (I.exists_Ioo_of_connectedComponent c).choose_spec.choose_spec⟩

abbrev CubeIntervalPiece (k : ℕ) (S : Type u) (p : IntervalPartitionPoset.{u}) :=
  { f : RectilinearEmbedding (k + 1) S //
    ∃ h : outerImageIn f p.down.carrier, ∀ i j,
      p.down.rel (outerComponent f p.down.carrier h i) (outerComponent f p.down.carrier h j) →
      i = j ∨ ∀ x y : OpenCube (k + 1), (fun a : Fin k ↦ evalCoordinate f i x a.succ) ≠
        fun a : Fin k ↦ evalCoordinate f j y a.succ }

def cubeIntervalComponent {k : ℕ} {S : Type u} (p : IntervalPartitionPoset.{u})
    (f : CubeIntervalPiece k S p) (i : S) : ConnectedComponents ↥p.down.carrier.1 :=
  outerComponent f.1 p.down.carrier f.2.choose i

abbrev Clo {S : Type u} (p : IntervalPartitionPoset.{u}) (c : S → ConnectedComponents ↥p.down.carrier.1) :=
  fun i ↦ (componentBounds p.down.carrier (c i)).1.1

abbrev Chi {S : Type u} (p : IntervalPartitionPoset.{u}) (c : S → ConnectedComponents ↥p.down.carrier.1) :=
  fun i ↦ (componentBounds p.down.carrier (c i)).1.2

private abbrev relationOf {S : Type u} (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) (i j : S) : Prop :=
  i ≠ j ∧ p.down.rel (c i) (c j)

theorem componentBounds_mem_iff {I : OpenIntervalUnion} (c : ConnectedComponents ↥I.1) (x : ℝ) :
    x ∈ Set.Ioo (componentBounds I c).1.1 (componentBounds I c).1.2 ↔
      ∃ h : x ∈ I.1, ConnectedComponents.mk ⟨x, h⟩ = c := by
  constructor
  · intro hx
    rw [← (componentBounds I c).2.2.2.2] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, he⟩
    rw [← (componentBounds I c).2.2.2.2]
    exact ⟨⟨x, hx⟩, he, rfl⟩

private def cubeFiberToChart {k : ℕ} {S : Type u} (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1)
    (f : { f : CubeIntervalPiece k S p // cubeIntervalComponent p f = c }) :
    CubesRectChart k (Clo p c) (Chi p c) (relationOf p c) := by
  refine ⟨f.1.1, ?_, ?_⟩
  · intro i x
    apply (componentBounds_mem_iff (c i) _).2
    refine ⟨f.1.2.choose i x, ?_⟩
    exact (outerComponent_eval f.1.1 f.1.2.choose i x).trans (congrFun f.2 i)
  · intro i j hR x y
    obtain ⟨hne, hr⟩ := hR
    have he := f.1.2.choose_spec i j
    change p.down.rel (cubeIntervalComponent p f.1 i) (cubeIntervalComponent p f.1 j) →
      i = j ∨ _ at he
    rw [f.2] at he
    exact ((he hr).resolve_left hne) x y

private def cubeChartToFiber {k : ℕ} {S : Type u} (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1)
    (f : CubesRectChart k (Clo p c) (Chi p c) (relationOf p c)) :
    { f : CubeIntervalPiece k S p // cubeIntervalComponent p f = c } := by
  have hc (i : S) (x : OpenCube (k + 1)) :
      ∃ h : evalCoordinate f.1 i x 0 ∈ p.down.carrier.1,
        ConnectedComponents.mk ⟨evalCoordinate f.1 i x 0, h⟩ = c i :=
    (componentBounds_mem_iff (c i) _).1 (f.2.1 i x)
  have h : outerImageIn f.1 p.down.carrier := fun i x ↦ (hc i x).choose
  have he (i : S) : outerComponent f.1 p.down.carrier h i = c i :=
    (outerComponent_eval f.1 h i (zeroCube (k + 1))).symm.trans ((hc i _).choose_spec)
  refine ⟨⟨f.1, ⟨h, ?_⟩⟩, ?_⟩
  · intro i j hr
    by_cases hEq : i = j
    · exact Or.inl hEq
    · right
      rw [he i, he j] at hr
      exact f.2.2 i j ⟨hEq, hr⟩
  · exact funext he

def cubeIntervalFiberChart {k : ℕ} {S : Type u} (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) :
    { f : CubeIntervalPiece k S p // cubeIntervalComponent p f = c } ≃ₜ
      CubesRectChart k (Clo p c) (Chi p c) (relationOf p c) where
  toFun := cubeFiberToChart p c
  invFun := cubeChartToFiber p c
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem componentBoxes_disjoint_of_unrelated {S : Type u} (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) (i j : S) (hn : i ≠ j)
    (hR : ¬ relationOf p c i j) :
    Disjoint (Set.Ioo (Clo p c i) (Chi p c i)) (Set.Ioo (Clo p c j) (Chi p c j)) := by
  apply Set.disjoint_left.2
  intro x hx hy
  obtain ⟨h₁, e₁⟩ := (componentBounds_mem_iff (c i) x).1 hx
  obtain ⟨h₂, e₂⟩ := (componentBounds_mem_iff (c j) x).1 hy
  have he : c i = c j := e₁.symm.trans e₂
  exact hR ⟨hn, he ▸ p.down.equiv.refl _⟩

def cubeIntervalFiberGraphChart {k : ℕ} {S : Type u} (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) :
    { f : CubeIntervalPiece k S p // cubeIntervalComponent p f = c } ≃ₜ
      GraphRect 1 (fun i _ ↦ Clo p c i) (fun i _ ↦ Chi p c i) (fun _ _ ↦ False) ×
      GraphRect k (fun _ _ ↦ -1) (fun _ _ ↦ 1) (relationOf p c) :=
  (cubeIntervalFiberChart p c).trans
    (cubesRectChartHomeomorph
      (fun i ↦ (componentBounds p.down.carrier (c i)).2.1)
      (fun i ↦ (componentBounds p.down.carrier (c i)).2.2.2.1)
      (componentBoxes_disjoint_of_unrelated p c))

theorem isOpen_component_fiber {S X : Type u} [Finite S] [TopologicalSpace X]
    (I : OpenIntervalUnion) (height : S → X → ℝ)
    (hh : ∀ i, Continuous (height i)) (hr : ∀ i x, height i x ∈ I.1)
    (c : S → ConnectedComponents ↥I.1) :
    IsOpen ((fun x i ↦ ConnectedComponents.mk ⟨height i x, hr i x⟩) ⁻¹' {c}) := by
  have e : (fun x i ↦ ConnectedComponents.mk ⟨height i x, hr i x⟩) ⁻¹' {c} =
      ⋂ i : S, (height i) ⁻¹' Set.Ioo (componentBounds I (c i)).1.1 (componentBounds I (c i)).1.2 := by
    ext x
    constructor
    · intro hx
      apply Set.mem_iInter.2
      intro i
      change (fun i ↦ ConnectedComponents.mk ⟨height i x, hr i x⟩) = c at hx
      exact (componentBounds_mem_iff (c i) _).2 ⟨hr i x, congrFun hx i⟩
    · intro hx
      change (fun i ↦ ConnectedComponents.mk ⟨height i x, hr i x⟩) = c
      funext i
      obtain ⟨h, he⟩ := (componentBounds_mem_iff (c i) _).1 (Set.mem_iInter.1 hx i)
      exact he
  rw [e]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (hh i)

abbrev CubeCenter (k : ℕ) (S : Type u) :=
  GraphConf (k + 1) (fun (_ : S) _ ↦ -1) (fun (_ : S) _ ↦ 1)
    (fun i j : S ↦ i ≠ j)

abbrev cubeCenterHeight {k : ℕ} {S : Type u} (i : S) (f : CubeCenter k S) : ℝ := f.1 i 0

abbrev cubeCenterAllowed {k : ℕ} {S : Type u} (i j : S) : Set (CubeCenter k S) :=
  {f | i = j ∨ (fun r : Fin k ↦ f.1 i r.succ) ≠ fun r : Fin k ↦ f.1 j r.succ}

abbrev CubeCenterPiece (k : ℕ) (S : Type u) (p : IntervalPartitionPoset.{u}) :=
  ↥(IntervalPartition.centerPiece p (cubeCenterHeight (k := k) (S := S)) cubeCenterAllowed)

private def cubeCenterComponent {k : ℕ} {S : Type u} (p : IntervalPartitionPoset.{u})
    (f : CubeCenterPiece k S p) (i : S) : ConnectedComponents ↥p.down.carrier.1 :=
  ConnectedComponents.mk ⟨f.1.1 i 0, f.2.choose i⟩

private theorem cubeCenterComponent_isOpen {k : ℕ} {S : Type u} [Finite S]
    (p : IntervalPartitionPoset.{u}) (c : S → ConnectedComponents ↥p.down.carrier.1) :
    IsOpen (cubeCenterComponent (k := k) p ⁻¹' {c}) :=
  isOpen_component_fiber p.down.carrier (fun i (f : CubeCenterPiece k S p) ↦ f.1.1 i 0)
    (fun i ↦ (continuous_apply (0 : Fin (k + 1))).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)))
    (fun i f ↦ f.2.choose i) c

private theorem cubeIntervalComponent_isOpen {k : ℕ} {S : Type u} [Finite S]
    (p : IntervalPartitionPoset.{u}) (c : S → ConnectedComponents ↥p.down.carrier.1) :
    IsOpen (cubeIntervalComponent (k := k) p ⁻¹' {c}) := by
  have hr (i : S) (f : CubeIntervalPiece k S p) : (f.1.1 i 0).2 ∈ p.down.carrier.1 := by
    have h := f.2.choose i (zeroCube (k + 1))
    change (f.1.1 i 0).1 * 0 + (f.1.1 i 0).2 ∈ p.down.carrier.1 at h
    rwa [mul_zero, zero_add] at h
  exact isOpen_component_fiber p.down.carrier (fun i (f : CubeIntervalPiece k S p) ↦ (f.1.1 i 0).2)
    (fun i ↦ continuous_snd.comp ((continuous_apply (0 : Fin (k + 1))).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)))) hr c

private abbrev CubeVerticalConf {S : Type u} (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) :=
  GraphConf 1 (fun i _ ↦ Clo p c i) (fun i _ ↦ Chi p c i) (fun _ _ ↦ False)

private abbrev CubeHorizontalConf {S : Type u} (k : ℕ) (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) :=
  GraphConf k (fun _ _ ↦ -1) (fun _ _ ↦ 1) (relationOf p c)

private def cubeCenterFiberChart {k : ℕ} {S : Type u} (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) :
    {f : CubeCenterPiece k S p // cubeCenterComponent p f = c} ≃ₜ
      CubeVerticalConf p c × CubeHorizontalConf k p c where
  toFun f :=
    (⟨fun i _ ↦ f.1.1.1 i 0,
      fun i _ ↦ (componentBounds_mem_iff (c i) _).2 ⟨f.1.2.choose i, congrFun f.2 i⟩,
      fun _ _ h ↦ h.elim⟩,
    ⟨fun i r ↦ f.1.1.1 i r.succ, fun i r ↦ f.1.1.2.1 i r.succ, fun i j h ↦ by
      have h' := f.1.2.choose_spec i j
      change p.down.rel (cubeCenterComponent p f.1 i) (cubeCenterComponent p f.1 j) →
        i = j ∨ _ at h'
      rw [f.2] at h'
      exact (h' h.2).resolve_left h.1⟩)
  invFun f := by
    let x (i : S) : Fin (k + 1) → ℝ := Fin.cases (f.1.1 i 0) (f.2.1 i)
    have hb (i : S) (r : Fin (k + 1)) : x i r ∈ Set.Ioo (-1 : ℝ) 1 := by
      cases r using Fin.cases with
      | zero =>
        have h := f.1.2.1 i 0
        exact ⟨(componentBounds p.down.carrier (c i)).2.1.trans_lt h.1,
          h.2.trans_le (componentBounds p.down.carrier (c i)).2.2.2.1⟩
      | succ r => exact f.2.2.1 i r
    have hc (i : S) : ∃ h : x i 0 ∈ p.down.carrier.1,
        ConnectedComponents.mk ⟨x i 0, h⟩ = c i :=
      (componentBounds_mem_iff (c i) _).1 (f.1.2.1 i 0)
    have hn (i j : S) (h : i ≠ j) : x i ≠ x j := by
      intro he
      by_cases hR : relationOf p c i j
      · exact f.2.2.2 i j hR (funext fun r ↦ congrFun he r.succ)
      · have ej : x i 0 = x j 0 := congrFun he 0
        have hj : x j 0 ∈ Set.Ioo (Clo p c j) (Chi p c j) := f.1.2.1 j 0
        rw [← ej] at hj
        exact Set.disjoint_left.1 (componentBoxes_disjoint_of_unrelated p c i j h hR) (f.1.2.1 i 0) hj
    refine ⟨⟨⟨x, hb, hn⟩, ⟨fun i ↦ (hc i).choose, ?_⟩⟩, funext fun i ↦ (hc i).choose_spec⟩
    intro i j h
    change p.down.rel (ConnectedComponents.mk ⟨x i 0, (hc i).choose⟩)
      (ConnectedComponents.mk ⟨x j 0, (hc j).choose⟩) at h
    rw [(hc i).choose_spec, (hc j).choose_spec] at h
    by_cases he : i = j
    · exact Or.inl he
    · exact Or.inr (f.2.2.2 i j ⟨he, h⟩)
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext i r
    cases r using Fin.cases <;> rfl
  right_inv f := by
    apply Prod.ext
    · apply Subtype.ext
      funext i r
      have e : r = 0 := Subsingleton.elim _ _
      subst r
      rfl
    · rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_pi fun i ↦ continuous_pi fun _ ↦
        (continuous_apply (0 : Fin (k + 1))).comp
          ((continuous_apply i).comp (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_subtype_val)))
    · apply Continuous.subtype_mk
      exact continuous_pi fun i ↦ continuous_pi fun r ↦
        (continuous_apply r.succ).comp
          ((continuous_apply i).comp (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_subtype_val)))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro r
    cases r using Fin.cases with
    | zero =>
      exact (continuous_apply (0 : Fin 1)).comp
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
    | succ r =>
      exact (continuous_apply r).comp
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

/-- The graph center equivalences on the component strata assemble to the ordinary center map. -/
theorem cubeIntervalCenter_homotopyEquiv {k : ℕ} {S : Type u} [Finite S]
    (p : IntervalPartitionPoset.{u}) :
    ∃ e : CubeIntervalPiece k S p ≃ₕ CubeCenterPiece k S p,
      ∀ f i r, (e f).1.1 i r = (f.1.1 i r).2 := by
  classical
  let C := S → ConnectedComponents ↥p.down.carrier.1
  have ev (c : C) := graphRectCenter_homotopyEquiv
    (k := 1) (fun i _ ↦ Clo p c i) (fun i _ ↦ Chi p c i) (fun _ _ ↦ False)
  have eh (c : C) := graphRectCenter_homotopyEquiv
    (k := k) (fun _ _ ↦ -1) (fun _ _ ↦ 1) (relationOf p c)
  let e (c : C) :=
    (cubeIntervalFiberGraphChart (k := k) p c).toHomotopyEquiv.trans
      ((ev c).choose.prodCongr (eh c).choose |>.trans
        (cubeCenterFiberChart (k := k) p c).symm.toHomotopyEquiv)
  let a := sigmaOpenFibers (cubeIntervalComponent (k := k) p) (cubeIntervalComponent_isOpen (k := k) (S := S) p)
  let b := sigmaOpenFibers (cubeCenterComponent (k := k) p) (cubeCenterComponent_isOpen (k := k) (S := S) p)
  refine ⟨a.toHomotopyEquiv.trans ((sigmaCenterEquiv e).trans b.symm.toHomotopyEquiv), ?_⟩
  intro f i r
  let c := cubeIntervalComponent p f
  let x := cubeIntervalFiberGraphChart (k := k) p c ⟨f, rfl⟩
  let y := ((ev c).choose.toFun x.1, (eh c).choose.toFun x.2)
  change ((cubeCenterFiberChart p c).symm y).1.1.1 i r = (f.1.1 i r).2
  have hv : y.1 = graphRectCenter _ _ _ x.1 := (congrArg (fun g ↦ g x.1) (ev c).choose_spec)
  have hh : y.2 = graphRectCenter _ _ _ x.2 := (congrArg (fun g ↦ g x.2) (eh c).choose_spec)
  cases r using Fin.cases with
  | zero =>
    change y.1.1 i 0 = (f.1.1 i 0).2
    rw [hv]
    rfl
  | succ r =>
    change y.2.1 i r = (f.1.1 i r.succ).2
    rw [hh]
    rfl


end

end CubePieceChartsSection

section WreathOuterChartSection

open HigherAlgebra.Topology ContinuousMap



noncomputable section

variable {S : Type u}

abbrev OuterRect (S : Type u) (p : IntervalPartitionPoset.{u}) :=
  {f : RectilinearEmbedding 1 S // outerImageIn (d := 0) f p.down.carrier}

def outerRectComponent (p : IntervalPartitionPoset.{u}) (f : OuterRect S p) (i : S) :
    ConnectedComponents ↥p.down.carrier.1 := outerComponent f.1 p.down.carrier f.2 i

private theorem outerRectComponent_height_mem (p : IntervalPartitionPoset.{u})
    (f : OuterRect S p) (i : S) : (f.1.1 i 0).2 ∈ p.down.carrier.1 := by
  have h := f.2 i (zeroCube 1)
  change (f.1.1 i 0).1 * 0 + (f.1.1 i 0).2 ∈ p.down.carrier.1 at h
  rwa [mul_zero, zero_add] at h

theorem outerRectComponent_isOpen [Finite S] (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) :
    IsOpen (outerRectComponent p ⁻¹' {c}) :=
  isOpen_component_fiber p.down.carrier (fun i (f : OuterRect S p) ↦ (f.1.1 i 0).2)
    (fun i ↦ continuous_snd.comp ((continuous_apply (0 : Fin 1)).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))))
    (fun i f ↦ outerRectComponent_height_mem p f i) c

/-- Prescribing components on the outer intervals of a wreath morphism just changes
the endpoint bounds of its one-dimensional rectangle graph. -/
def outerRectFiberChart (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) :
    {f : OuterRect S p // outerRectComponent p f = c} ≃ₜ
      GraphRect 1 (fun i _ ↦ Clo p c i) (fun i _ ↦ Chi p c i) (· ≠ ·) where
  toFun f :=
    ⟨f.1.1.1, fun i r ↦ by
      have h (i : S) (x : OpenCube 1) : verticalEval f.1.1 i x ∈ Set.Ioo (Clo p c i) (Chi p c i) := by
        apply (componentBounds_mem_iff (c i) _).2
        exact ⟨f.1.2 i x, (outerComponent_eval f.1.1 f.1.2 i x).trans (congrFun f.2 i)⟩
      have hr : r = 0 := Subsingleton.elim _ _
      subst r
      exact ⟨(f.1.1.2.1 i 0).1, verticalBounds h i⟩,
      (ambientRectToGraph 1 S f.1.1).2.2⟩
  invFun f := by
    let g : GraphRect 1 (fun (_ : S) _ ↦ -1) (fun _ _ ↦ 1) (· ≠ ·) :=
      ⟨f.1, fun i r ↦
        ⟨(f.2.1 i r).1, (componentBounds p.down.carrier (c i)).2.1.trans (f.2.1 i r).2.1,
          (f.2.1 i r).2.2.trans (componentBounds p.down.carrier (c i)).2.2.2.1⟩, f.2.2⟩
    let e := (ambientRectToGraph 1 S).symm g
    have h (i : S) (x : OpenCube 1) :
        ∃ h : evalCoordinate e i x 0 ∈ p.down.carrier.1,
          ConnectedComponents.mk ⟨evalCoordinate e i x 0, h⟩ = c i := by
      apply (componentBounds_mem_iff (c i) _).1
      change (f.1 i 0).1 * (x 0).1 + (f.1 i 0).2 ∈ Set.Ioo (Clo p c i) (Chi p c i)
      have hb := f.2.1 i 0
      have hx := (x 0).2
      constructor <;> nlinarith [hb.1, hb.2.1, hb.2.2, hx.1, hx.2]
    let hr : outerImageIn (d := 0) e p.down.carrier := fun i x ↦ (h i x).choose
    exact ⟨⟨e, hr⟩, funext fun i ↦
      (outerComponent_eval e hr i (zeroCube 1)).symm.trans ((h i _).choose_spec)⟩
  left_inv _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _

abbrev OuterCenter (S : Type u) (p : IntervalPartitionPoset.{u}) :=
  {f : CubeCenter 0 S // ∀ i, f.1 i 0 ∈ p.down.carrier.1}

def outerCenterComponent (p : IntervalPartitionPoset.{u}) (f : OuterCenter S p) (i : S) :
    ConnectedComponents ↥p.down.carrier.1 := ConnectedComponents.mk ⟨f.1.1 i 0, f.2 i⟩

theorem outerCenterComponent_isOpen [Finite S] (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) :
    IsOpen (outerCenterComponent p ⁻¹' {c}) :=
  isOpen_component_fiber p.down.carrier (fun i (f : OuterCenter S p) ↦ f.1.1 i 0)
    (fun i ↦ (continuous_apply (0 : Fin 1)).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)))
    (fun i f ↦ f.2 i) c

def outerCenterFiberChart (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) :
    {f : OuterCenter S p // outerCenterComponent p f = c} ≃ₜ
      GraphConf 1 (fun i _ ↦ Clo p c i) (fun i _ ↦ Chi p c i) (· ≠ ·) where
  toFun f :=
    ⟨f.1.1.1, fun i r ↦ by
      have hr : r = 0 := Subsingleton.elim _ _
      subst r
      exact (componentBounds_mem_iff (c i) _).2 ⟨f.1.2 i, congrFun f.2 i⟩, f.1.1.2.2⟩
  invFun f := by
    have h (i : S) : ∃ h : f.1 i 0 ∈ p.down.carrier.1,
        ConnectedComponents.mk ⟨f.1 i 0, h⟩ = c i :=
      (componentBounds_mem_iff (c i) _).1 (f.2.1 i 0)
    exact ⟨⟨⟨f.1, fun i r ↦
        ⟨(componentBounds p.down.carrier (c i)).2.1.trans_lt (f.2.1 i r).1,
          (f.2.1 i r).2.trans_le (componentBounds p.down.carrier (c i)).2.2.2.1⟩, f.2.2⟩,
      fun i ↦ (h i).choose⟩, funext fun i ↦ (h i).choose_spec⟩
  left_inv _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _

/-- Center evaluation with its component assignment fixed. -/
theorem outerRectFiberCenter_homotopyEquiv [Finite S] (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) :
    ∃ e : {f : OuterRect S p // outerRectComponent p f = c} ≃ₕ
        {f : OuterCenter S p // outerCenterComponent p f = c},
      ∀ f i r, (e f).1.1.1 i r = (f.1.1.1 i r).2 := by
  obtain ⟨e, he⟩ := graphRectCenter_homotopyEquiv
    (fun i (_ : Fin 1) ↦ Clo p c i) (fun i _ ↦ Chi p c i) (· ≠ ·)
  refine ⟨(outerRectFiberChart p c).toHomotopyEquiv.trans
    (e.trans (outerCenterFiberChart p c).symm.toHomotopyEquiv), ?_⟩
  intro f i r
  change (e.toFun (outerRectFiberChart p c f)).1 i r = (f.1.1.1 i r).2
  rw [he]
  rfl


end
end WreathOuterChartSection

section WreathOuterPresheafSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory MonoidalCategory
open HASpec.WreathOvercategoryEquivSpec
open HigherAlgebra.FinitePointed (active_comp)



noncomputable section


private abbrev OuterOnlyValue (k : ℕ) (p : IntervalPartitionPoset.{u}) (A : W.{u} k) :
    Set (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] (wreathApex 0 : W.{u} k)).obj :=
  Set.ofPred (fun f : WHomType k A (wreathApex 0) ↦
    f.1.1.toFun ⁻¹' {none} = {none} ∧ wreathIntervalRestriction p f)

private theorem outerOnlyValue_precomp {k : ℕ} (p : IntervalPartitionPoset.{u}) (A B : W.{u} k)
    (f : WHomType k A B) (g : WHomType k B (wreathApex 0))
    (hf : f ∈ (wreathArrows k).arrows A B) (hg : g ∈ OuterOnlyValue k p B) :
    wComp k (f, g) ∈ OuterOnlyValue k p A :=
  ⟨active_comp _ _ _ _ _ hf.1 hg.1, wreathIntervalRestriction_precomp p f g hf.2 hg.2⟩

/-- The outer-interval presheaf in 5.1.2.18. Maps into the one-group apex with no inner
labels keep only the outer rectilinear data. -/
def wreathOuterPresheaf (k : ℕ) (p : IntervalPartitionPoset.{u}) : TopPresheaf (W₀.{u} k) :=
  restrictedRepresentable (wreathArrows k) (wreathApex 0) (OuterOnlyValue k p) (outerOnlyValue_precomp p)

private def collapseInnerLabels (k n : ℕ) : WHomType k (wreathApex n : WObj.{u}) (wreathApex 0) :=
  ⟨⟨𝟙 (FinitePointed.obj 1), fun _ _ ↦ ⟨fun _ ↦ none, rfl⟩⟩,
    (idRect 1 (FinitePointed.obj 1)).2, fun _ _ b ↦ Fin.elim0 b.down⟩

private theorem forgetInner_outer {k n : ℕ} {A : WObj.{u}}
    (f : WHomType k A (wreathApex n)) :
    (⟨(wComp k (f, collapseInnerLabels k n)).1.1, (wComp k (f, collapseInnerLabels k n)).2.1⟩ :
      HomType 1 A.1 (FinitePointed.obj 1)) = ⟨f.1.1, f.2.1⟩ :=
  compRect_id_right 1 ⟨f.1.1, f.2.1⟩

private theorem forgetInner_mem {k n : ℕ} {A : WObj.{u}} (p : IntervalPartitionPoset.{u})
    {f : WHomType k A (wreathApex n)}
    (ha : f.1.1.toFun ⁻¹' {none} = {none}) (hp : wreathIntervalRestriction p f) :
    wComp k (f, collapseInnerLabels k n) ∈ OuterOnlyValue k p A := by
  let h : HomType 1 A.1 (FinitePointed.obj 1) :=
    ⟨(wComp k (f, collapseInnerLabels k n)).1.1, (wComp k (f, collapseInnerLabels k n)).2.1⟩
  have he : h = ⟨f.1.1, f.2.1⟩ := forgetInner_outer f
  constructor
  · change h.1.toFun ⁻¹' {none} = {none}
    rw [he]
    exact ha
  · intro b
    have hh : ∃ hf : outerImageIn (d := 0) (h.2 b) p.down.carrier, True := by
      rw [he]
      exact ⟨(hp b).choose, True.intro⟩
    obtain ⟨hfit, -⟩ := hh
    exact ⟨hfit, fun _ _ _ ↦ Or.inr (fun c ↦ Fin.elim0 c.down)⟩

/-- Forgetting the inner rectangles is induced by collapsing the inner labels of the apex. -/
def wreathForgetInner (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    TopPresheafMap (𝟙 (W₀.{u} k)) (wreathIntervalPresheaf k n p) (wreathOuterPresheaf k p) where
  app A := by
    change WObj.{u} at A
    let s := cgSubspaceInclusion (WHomSpace k A (wreathApex n)) (Set.ofPred (fun f : WHomType k A (wreathApex n) ↦
      f.1.1.toFun ⁻¹' {none} = {none} ∧ (totalMap f).toFun ⁻¹' {none} = {none}) ∩
        Set.ofPred (wreathIntervalRestriction p))
    let f : C(((wreathIntervalPresheaf k n p).obj A).obj, WHomType k A (wreathApex 0)) :=
      ⟨fun x ↦ wComp k (cgUnderlyingMap s x, collapseInnerLabels k n),
        (wCompCont k A (wreathApex n) (wreathApex 0)).comp
          ((cgUnderlyingMap s).continuous.prodMk continuous_const)⟩
    exact (cgSubspaceHomEquiv ((wreathIntervalPresheaf k n p).obj A)
      (WHomSpace k A (wreathApex 0)) (OuterOnlyValue k p A)).symm
      ⟨fun x ↦ ⟨f x, forgetInner_mem p x.2.1.1 x.2.2⟩,
        f.continuous.codRestrict (fun x ↦ forgetInner_mem p x.2.1.1 x.2.2)⟩
  naturality A B := by
    apply cgHom_ext
    intro x
    apply Subtype.ext
    change wComp k (wComp k (x.1.val, x.2.val), collapseInnerLabels k n) =
      wComp k (x.1.val, wComp k (x.2.val, collapseInnerLabels k n))
    exact wComp_assoc k x.1.val x.2.val (collapseInnerLabels k n)


end
end WreathOuterPresheafSection

section WreathPieceCenterSection

open HigherAlgebra.Topology ContinuousMap



noncomputable section

variable {A J : Type u} {B : A → J → Type u} {k : ℕ}

private abbrev InnerRect (k : ℕ) (B : A → J → Type u) (a : A) (b : J) :=
  GraphRect k (fun (_ : B a b) _ ↦ -1) (fun _ _ ↦ 1) (· ≠ ·)

private abbrev InnerConf (k : ℕ) (B : A → J → Type u) (a : A) (b : J) :=
  GraphConf k (fun (_ : B a b) _ ↦ -1) (fun _ _ ↦ 1) (· ≠ ·)

abbrev WreathGraphPiece (k : ℕ) (B : A → J → Type u) (p : IntervalPartitionPoset.{u}) :=
  {f : OuterRect A p × (∀ a b, InnerRect k B a b) //
     ∀ (a a' : A) (b : J) (i : B a b) (i' : B a' b), a ≠ a' →
       p.down.rel (outerRectComponent p f.1 a) (outerRectComponent p f.1 a') →
       ∃ r : Fin k, ((f.2 a b).1 i r).2 + ((f.2 a b).1 i r).1 ≤
         ((f.2 a' b).1 i' r).2 - ((f.2 a' b).1 i' r).1 ∨
         ((f.2 a' b).1 i' r).2 + ((f.2 a' b).1 i' r).1 ≤
         ((f.2 a b).1 i r).2 - ((f.2 a b).1 i r).1 }

abbrev WreathCenterTuplePiece (k : ℕ) (B : A → J → Type u) (p : IntervalPartitionPoset.{u}) :=
  {f : OuterCenter A p × (∀ a b, InnerConf k B a b) //
     ∀ (a a' : A) (b : J) (i : B a b) (i' : B a' b), a ≠ a' →
       p.down.rel (outerCenterComponent p f.1 a) (outerCenterComponent p f.1 a') →
       (f.2 a b).1 i ≠ (f.2 a' b).1 i' }

private abbrev related {p : IntervalPartitionPoset.{u}}
    (c : A → ConnectedComponents ↥p.down.carrier.1) (a b : A) : Prop :=
  p.down.rel (c a) (c b)

private def wreathGraphComponent (p : IntervalPartitionPoset.{u}) (f : WreathGraphPiece k B p) :=
  outerRectComponent p f.1.1

private def wreathCenterComponent (p : IntervalPartitionPoset.{u}) (f : WreathCenterTuplePiece k B p) :=
  outerCenterComponent p f.1.1

def wreathGraphFiberChart (p : IntervalPartitionPoset.{u})
    (c : A → ConnectedComponents ↥p.down.carrier.1) :
    {f : WreathGraphPiece k B p // wreathGraphComponent p f = c} ≃ₜ
      {f : OuterRect A p // outerRectComponent p f = c} ×
        (∀ b : J, GroupedRect k (fun a ↦ B a b) (related c)) where
  toFun f :=
    (⟨f.1.1.1, f.2⟩, fun b ↦ ⟨fun a ↦ f.1.1.2 a b, fun a a' i i' hn h ↦ by
      have hc : outerRectComponent p f.1.1.1 = c := f.2
      exact f.1.2 a a' b i i' hn (by rw [hc]; exact h)⟩)
  invFun f :=
    ⟨⟨(f.1.1, fun a b ↦ (f.2 b).1 a), fun a a' b i i' hn h ↦ by
      rw [f.1.2] at h
      exact (f.2 b).2 a a' i i' hn h⟩, f.1.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
    · apply continuous_pi
      intro b
      apply Continuous.subtype_mk
      apply continuous_pi
      intro a
      exact (continuous_apply b).comp ((continuous_apply a).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_subtype_val.comp continuous_fst
    · apply continuous_pi
      intro a
      apply continuous_pi
      intro b
      exact (continuous_apply a).comp (continuous_subtype_val.comp
        ((continuous_apply b).comp continuous_snd))

def wreathCenterFiberChart (p : IntervalPartitionPoset.{u})
    (c : A → ConnectedComponents ↥p.down.carrier.1) :
    {f : WreathCenterTuplePiece k B p // wreathCenterComponent p f = c} ≃ₜ
      {f : OuterCenter A p // outerCenterComponent p f = c} ×
        (∀ b : J, GroupedConf k (fun a ↦ B a b) (related c)) where
  toFun f :=
    (⟨f.1.1.1, f.2⟩, fun b ↦ ⟨fun a ↦ f.1.1.2 a b, fun a a' i i' hn h ↦ by
      have hc : outerCenterComponent p f.1.1.1 = c := f.2
      exact f.1.2 a a' b i i' hn (by rw [hc]; exact h)⟩)
  invFun f :=
    ⟨⟨(f.1.1, fun a b ↦ (f.2 b).1 a), fun a a' b i i' hn h ↦ by
      rw [f.1.2] at h
      exact (f.2 b).2 a a' i i' hn h⟩, f.1.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
    · apply continuous_pi
      intro b
      apply Continuous.subtype_mk
      apply continuous_pi
      intro a
      exact (continuous_apply b).comp ((continuous_apply a).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_subtype_val.comp continuous_fst
    · apply continuous_pi
      intro a
      apply continuous_pi
      intro b
      exact (continuous_apply a).comp (continuous_subtype_val.comp
        ((continuous_apply b).comp continuous_snd))

/-- Center evaluation with the prescribed boxes and horizontal graph conditions of
the wreath pieces. -/
theorem wreathGraphPieceCenter_homotopyEquiv [Finite A] [∀ a b, Finite (B a b)]
    (p : IntervalPartitionPoset.{u}) :
    ∃ e : WreathGraphPiece k B p ≃ₕ WreathCenterTuplePiece k B p,
      (∀ f a r, (e f).1.1.1.1 a r = (f.1.1.1.1 a r).2) ∧
      (∀ f a b i r, ((e f).1.2 a b).1 i r = ((f.1.2 a b).1 i r).2) := by
  classical
  let C := A → ConnectedComponents ↥p.down.carrier.1
  let H₀ (c : C) := outerRectFiberCenter_homotopyEquiv p c
  let H₁ (c : C) (b : J) :=
    groupedRectCenter_homotopyEquiv (d := k) (B := fun a ↦ B a b) (R := related c)
      (fun a ↦ p.down.equiv.refl (c a))
  let e (c : C) := (wreathGraphFiberChart (B := B) (k := k) p c).toHomotopyEquiv.trans
    (((H₀ c).choose.prodCongr (HomotopyEquiv.piCongrRight fun b ↦ (H₁ c b).choose)).trans
      (wreathCenterFiberChart (B := B) (k := k) p c).symm.toHomotopyEquiv)
  let src := sigmaOpenFibers (wreathGraphComponent (B := B) (k := k) p) (fun c ↦
    (outerRectComponent_isOpen p c).preimage (continuous_fst.comp continuous_subtype_val))
  let tgt := sigmaOpenFibers (wreathCenterComponent (B := B) (k := k) p) (fun c ↦
    (outerCenterComponent_isOpen p c).preimage (continuous_fst.comp continuous_subtype_val))
  refine ⟨src.toHomotopyEquiv.trans ((sigmaCenterEquiv e).trans tgt.symm.toHomotopyEquiv), ?_, ?_⟩
  · intro f a r
    exact (H₀ (wreathGraphComponent p f)).choose_spec ⟨f.1.1, rfl⟩ a r
  · intro f a b i r
    exact (H₁ (wreathGraphComponent p f) b).choose_spec
      ((wreathGraphFiberChart p (wreathGraphComponent p f) ⟨f, rfl⟩).2 b) a i r


end
end WreathPieceCenterSection

section CubesPointComparisonSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
private abbrev ActivePointedHom (M N : FinitePointed.{u}) :=
  {α : M ⟶ N // α.toFun ⁻¹' {none} = {none}}

abbrev CubesRectValue (k : ℕ) (M N : FinitePointed.{u}) :=
  {f : HomType (k + 1) M N // f.1.toFun ⁻¹' {none} = {none}}

abbrev CubesRectPiece (k : ℕ) (M N : FinitePointed.{u}) (p : IntervalPartitionPoset.{u}) :=
  {f : HomType (k + 1) M N // f.1.toFun ⁻¹' {none} = {none} ∧ cubesIntervalRestriction p f}

abbrev CubesConfig (k : ℕ) (M N : FinitePointed.{u}) :=
  Σ α : ActivePointedHom M N, ∀ b : idx N, CubeCenter k (fiber α.1 b)

abbrev CubesConfigPiece (k : ℕ) (M N : FinitePointed.{u}) (p : IntervalPartitionPoset.{u}) :=
  Σ α : ActivePointedHom M N, ∀ b : idx N, CubeCenterPiece k (fiber α.1 b) p

def cubesRectPieceStrata (k : ℕ) (M N : FinitePointed.{u}) (p : IntervalPartitionPoset.{u}) :
    CubesRectPiece k M N p ≃ₜ (Σ α : ActivePointedHom M N, ∀ b : idx N, CubeIntervalPiece k (fiber α.1 b) p) :=
  (sigmaRestrictedHomeomorph (fun α : M ⟶ N ↦ α.toFun ⁻¹' {none} = {none})
    (fun α f ↦ cubesIntervalRestriction p (⟨α, f⟩ : HomType (k + 1) M N))).trans
    (sigmaStratumHomeomorph fun _ ↦ piRestrictedHomeomorph
      (fun _ f ↦ ∃ h : outerImageIn f p.down.carrier, ∀ i j,
        p.down.rel (outerComponent f p.down.carrier h i) (outerComponent f p.down.carrier h j) →
        i = j ∨ ∀ x y : OpenCube (k + 1), (fun a : Fin k ↦ evalCoordinate f i x a.succ) ≠
          fun a : Fin k ↦ evalCoordinate f j y a.succ))

theorem cubesRectPieceCenter_homotopyEquiv (k : ℕ) (M N : FinitePointed.{u})
    (p : IntervalPartitionPoset.{u}) :
    ∃ e : CubesRectPiece k M N p ≃ₕ CubesConfigPiece k M N p,
      ∃ h : ∀ f, (e f).1.1 = f.1.1,
        ∀ f b (i : fiber (e f).1.1 b) r,
          ((e f).2 b).1.1 i r = ((f.1.2 b).1 ⟨i.1, (h f) ▸ i.2⟩ r).2 := by
  classical
  let E (a : ActivePointedHom M N) (b : idx N) :=
    cubeIntervalCenter_homotopyEquiv (k := k) (S := fiber a.1 b) p
  let e := (cubesRectPieceStrata k M N p).toHomotopyEquiv.trans
    (sigmaCenterEquiv fun a ↦ HomotopyEquiv.piCongrRight fun b ↦ (E a b).choose)
  refine ⟨e, fun _ ↦ rfl, ?_⟩
  intro f b i r
  let a : ActivePointedHom M N := ⟨f.1.1, f.2.1⟩
  exact (E a b).choose_spec ((cubesRectPieceStrata k M N p f).2 b) i r


end CubesPointComparisonSection

section WreathPointComparisonSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec



noncomputable section

variable {A J : Type u} {B : A → J → Type u} {k : ℕ}

private abbrev WreathOutputRect (k : ℕ) (B : A → J → Type u) :=
  Rect 1 A × (∀ a b, Rect k (B a b))

private abbrev WreathOutputPiece (k : ℕ) (B : A → J → Type u) (p : IntervalPartitionPoset.{u}) :=
  { f : WreathOutputRect k B //
    ∃ hf : outerImageIn (d := 0) f.1 p.down.carrier,
      ∀ a a', p.down.rel (outerComponent f.1 p.down.carrier hf a)
        (outerComponent f.1 p.down.carrier hf a') →
        a = a' ∨ ∀ b (i : B a b) (i' : B a' b) (x y : Cube k),
          (fun r : Fin k ↦ evalCoordinate (f.2 a b) i x r) ≠
            fun r ↦ evalCoordinate (f.2 a' b) i' y r }

def wreathOutputGraphChart (p : IntervalPartitionPoset.{u}) :
    WreathOutputPiece k B p ≃ₜ WreathGraphPiece k B p where
  toFun f := ⟨(⟨f.1.1, f.2.choose⟩, fun a b ↦ ambientRectToGraph k (B a b) (f.1.2 a b)), by
    intro a a' b i i' hn h
    exact (disjoint_openBoxes_iff ((f.1.2 a b).1 i) ((f.1.2 a' b).1 i')
      (fun r ↦ ((f.1.2 a b).2.1 i r).1) (fun r ↦ ((f.1.2 a' b).2.1 i' r).1)).1
      (((f.2.choose_spec a a' h).resolve_left hn) b i i')⟩
  invFun f :=
    ⟨(f.1.1.1, fun a b ↦ (ambientRectToGraph k (B a b)).symm (f.1.2 a b)),
      f.1.1.2, fun a a' h ↦ by
        by_cases e : a = a'
        · exact Or.inl e
        right
        intro b i i'
        exact (disjoint_openBoxes_iff ((f.1.2 a b).1 i) ((f.1.2 a' b).1 i')
          (fun r ↦ ((f.1.2 a b).2.1 i r).1) (fun r ↦ ((f.1.2 a' b).2.1 i' r).1)).2
          (f.2 a a' b i i' e h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
    · apply continuous_pi
      intro a
      apply continuous_pi
      intro b
      exact (ambientRectToGraph k (B a b)).continuous.comp
        ((continuous_apply b).comp ((continuous_apply a).comp
          (continuous_snd.comp continuous_subtype_val)))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    · apply continuous_pi
      intro a
      apply continuous_pi
      intro b
      exact (ambientRectToGraph k (B a b)).symm.continuous.comp
        ((continuous_apply b).comp ((continuous_apply a).comp
          (continuous_snd.comp continuous_subtype_val)))

abbrev ActiveWreathMap (A Z : WObj.{u}) :=
  {m : WMap A Z // m.1.toFun ⁻¹' {none} = {none} ∧ (totalMapOf m).toFun ⁻¹' {none} = {none}}

abbrev InnerLabels {A Z : WObj.{u}} (m : WMap A Z) (b : idx Z.1)
    (a : fiber m.1 b) (c : idx (Z.2 b)) := fiber (m.2 b a) c

abbrev WreathRectValue (k : ℕ) (A Z : WObj.{u}) :=
  {f : WHomType k A Z // f.1.1.toFun ⁻¹' {none} = {none} ∧ (totalMap f).toFun ⁻¹' {none} = {none}}

abbrev WreathRectPiece (k : ℕ) (A Z : WObj.{u}) (p : IntervalPartitionPoset.{u}) :=
  {f : WHomType k A Z // (f.1.1.toFun ⁻¹' {none} = {none} ∧ (totalMap f).toFun ⁻¹' {none} = {none}) ∧
    wreathIntervalRestriction p f}

abbrev WreathConfigPiece (k : ℕ) (A Z : WObj.{u}) (p : IntervalPartitionPoset.{u}) :=
  Σ m : ActiveWreathMap A Z, ∀ b : idx Z.1, WreathCenterTuplePiece k (InnerLabels m.1 b) p

private def wreathOutputStrata {A Z : WObj.{u}} (m : WMap A Z)
    (p : IntervalPartitionPoset.{u}) :
    {f : (∀ b : idx Z.1, Rect 1 (fiber m.1 b)) ×
      (∀ (b : idx Z.1) (i : fiber m.1 b) (c : idx (Z.2 b)), Rect k (fiber (m.2 b i) c)) //
      wreathIntervalRestriction p (⟨m, f⟩ : WHomType k A Z)} ≃ₜ
      ∀ b : idx Z.1, WreathOutputPiece k (InnerLabels m b) p where
  toFun f b := ⟨(f.1.1 b, f.1.2 b), f.2 b⟩
  invFun f := ⟨(fun b ↦ (f b).1.1, fun b ↦ (f b).1.2), fun b ↦ (f b).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_pi
    intro b
    apply Continuous.subtype_mk
    exact ((continuous_apply b).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_apply b).comp (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_pi fun b ↦ continuous_fst.comp (continuous_subtype_val.comp (continuous_apply b))
    · exact continuous_pi fun b ↦ continuous_snd.comp (continuous_subtype_val.comp (continuous_apply b))

def wreathRectPieceStrata (k : ℕ) (A Z : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    WreathRectPiece k A Z p ≃ₜ
      (Σ m : ActiveWreathMap A Z, ∀ b : idx Z.1, WreathGraphPiece k (InnerLabels m.1 b) p) :=
  (sigmaRestrictedHomeomorph (fun m : WMap A Z ↦
    m.1.toFun ⁻¹' {none} = {none} ∧ (totalMapOf m).toFun ⁻¹' {none} = {none})
    (fun m f ↦ wreathIntervalRestriction p (⟨m, f⟩ : WHomType k A Z))).trans
    (sigmaStratumHomeomorph fun m ↦
      (wreathOutputStrata m.1 p).trans (Homeomorph.piCongrRight fun _ ↦ wreathOutputGraphChart p))

def transportOuterWreathLabel {A Z : WObj.{u}} {m n : WMap A Z} (h : m = n) {b : idx Z.1}
    (a : fiber m.1 b) : fiber n.1 b :=
  ⟨a.1, by rw [← h]; exact a.2⟩

def transportInnerWreathLabel {A Z : WObj.{u}} {m n : WMap A Z} (h : m = n) {b : idx Z.1}
    {a : fiber m.1 b} {c : idx (Z.2 b)} (i : InnerLabels m b a c) :
    InnerLabels n b (transportOuterWreathLabel h a) c :=
  ⟨i.1, by subst n; exact i.2⟩

set_option maxHeartbeats 1600000 in
theorem wreathRectPieceCenter_homotopyEquiv (k : ℕ) (A Z : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    ∃ e : WreathRectPiece k A Z p ≃ₕ WreathConfigPiece k A Z p,
      ∃ h : ∀ f, (e f).1.1 = f.1.1,
        (∀ f b (a : fiber (e f).1.1.1 b) r, ((e f).2 b).1.1.1.1 a r =
          ((f.1.2.1 b).1 (transportOuterWreathLabel (h f) a) r).2) ∧
        ∀ f b (a : fiber (e f).1.1.1 b) c
          (i : InnerLabels (e f).1.1 b a c) r, (((e f).2 b).1.2 a c).1 i r =
          ((f.1.2.2 b (transportOuterWreathLabel (h f) a) c).1
            (transportInnerWreathLabel (h f) i) r).2 := by
  classical
  let H (m : ActiveWreathMap A Z) (b : idx Z.1) :=
    wreathGraphPieceCenter_homotopyEquiv (k := k) (B := InnerLabels m.1 b) p
  let e := (wreathRectPieceStrata k A Z p).toHomotopyEquiv.trans
    (sigmaCenterEquiv fun m ↦ HomotopyEquiv.piCongrRight fun b ↦ (H m b).choose)
  refine ⟨e, fun _ ↦ rfl, ?_, ?_⟩
  · intro f b a r
    let m : ActiveWreathMap A Z := ⟨f.1.1, f.2.1⟩
    exact (H m b).choose_spec.1 ((wreathRectPieceStrata k A Z p f).2 b) a r
  · intro f b a c i r
    let m : ActiveWreathMap A Z := ⟨f.1.1, f.2.1⟩
    exact (H m b).choose_spec.2 ((wreathRectPieceStrata k A Z p f).2 b) a c i r


end
end WreathPointComparisonSection

section CubesComponentPresheafSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
open HASpec.WreathOvercategoryEquivSpec
open HigherAlgebra.FinitePointed (active_comp active_iso)
open HigherToposTheory.TopologicalCategory (discreteSpace discreteTopologicalCategory)



noncomputable section

private abbrev FinTop := discreteTopologicalCategory FinitePointed.{u}

private def bijectivePointedValue (A B : FinitePointed.{u}) : Set (A ⟶ B) :=
  Set.ofPred (fun f ↦ IsIso f)

private theorem bijectivePointedValue_comp (A B E : FinitePointed.{u}) (f : A ⟶ B) (g : B ⟶ E)
    (hf : f ∈ bijectivePointedValue A B) (hg : g ∈ bijectivePointedValue B E) :
    f ≫ g ∈ bijectivePointedValue A E := by
  let : IsIso f := hf
  let : IsIso g := hg
  exact inferInstanceAs (IsIso (f ≫ g))

private def bijectivePointedArrows : WideRestriction FinTop.{u} where
  arrows A B := bijectivePointedValue A B
  id_mem A _ := inferInstanceAs (IsIso (𝟙 (show FinitePointed from A)))
  comp_mem A B E f g hf hg := bijectivePointedValue_comp A B E f g hf hg

def cubesForgetTopology (k : ℕ) : E₀.{u} k ⟶ category bijectivePointedArrows.{u} :=
  HigherAlgebra.Topology.WideRestriction.map (cubesArrows k) bijectivePointedArrows (tForget k) (fun _ _ _ h ↦ h)

private abbrev activePointedValue (N M : FinitePointed.{u}) : Set (M ⟶ N) :=
  Set.ofPred (fun f ↦ f.toFun ⁻¹' {none} = {none})

private theorem activePointedValue_precomp (N A B : FinitePointed.{u})
    (f : A ⟶ B) (g : B ⟶ N)
    (hf : f ∈ bijectivePointedValue A B) (hg : g ∈ activePointedValue N B) :
    f ≫ g ∈ activePointedValue N A := by
  let : IsIso f := hf
  exact active_comp _ _ _ _ _ (active_iso _ _ (asIso f)) hg

def intervalComponentApex (p : IntervalPartitionPoset.{u}) : FinitePointed.{u} :=
  letI : Fintype (ConnectedComponents ↥p.down.carrier.1) := Fintype.ofFinite _
  FinitePointed.obj (Fintype.card (ConnectedComponents ↥p.down.carrier.1))

def intervalComponentLabel (p : IntervalPartitionPoset.{u}) :
    ConnectedComponents ↥p.down.carrier.1 ≃ idx (intervalComponentApex p) :=
  letI : Fintype (ConnectedComponents ↥p.down.carrier.1) := Fintype.ofFinite _
  (Fintype.equivFin _).trans Equiv.ulift.symm

/-- The discrete interval-label presheaf of 5.1.2.18. Active pointed maps
to the component apex are labelings of the source's ordinary elements. -/
def cubesComponentPresheaf (k : ℕ) (p : IntervalPartitionPoset.{u}) : TopPresheaf (E₀.{u} k) :=
  reindexTopPresheaf (cubesForgetTopology k)
    (restrictedRepresentable bijectivePointedArrows (intervalComponentApex p : FinTop)
      (activePointedValue (intervalComponentApex p)) (activePointedValue_precomp (intervalComponentApex p)))

def activeLabelTarget {M N : FinitePointed.{u}} (α : M ⟶ N)
    (h : α.toFun ⁻¹' {none} = {none}) (i : idx M) :
    {b : idx N // α.toFun (some i) = some b} := by
  cases e : α.toFun (some i) with
  | none =>
    have he : some i ∈ α.toFun ⁻¹' ({none} : Set (Option (idx N))) := e
    rw [h] at he
    exact False.elim (Option.some_ne_none _ he)
  | some j => exact ⟨j, rfl⟩

private def cubesComponentPointMap {k : ℕ} {M N : FinitePointed.{u}} (p : IntervalPartitionPoset.{u})
    (f : CubesRectPiece k M N p) (i : idx M) : ConnectedComponents ↥p.down.carrier.1 :=
  let b := activeLabelTarget f.1.1 f.2.1 i
  outerComponent (f.1.2 b.1) p.down.carrier (f.2.2 b.1).choose ⟨i, b.2⟩

def cubesComponentPointedMap {k : ℕ} {M N : FinitePointed.{u}} (p : IntervalPartitionPoset.{u})
    (f : CubesRectPiece k M N p) : M ⟶ intervalComponentApex p :=
  ⟨fun x ↦ x.map (fun i ↦ intervalComponentLabel p (cubesComponentPointMap p f i)), rfl⟩

theorem cubesComponentPointedMap_active {k : ℕ} {M N : FinitePointed.{u}} (p : IntervalPartitionPoset.{u})
    (f : CubesRectPiece k M N p) : (cubesComponentPointedMap p f).toFun ⁻¹' {none} = {none} := by
  ext x
  cases x
  · exact iff_of_true rfl rfl
  · exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)

private theorem cubesComponentPointedMap_continuous {k : ℕ} {M N : FinitePointed.{u}}
    (p : IntervalPartitionPoset.{u}) :
    Continuous (fun f : CubesRectPiece k M N p ↦
      (show TopCat.discrete.obj (M ⟶ intervalComponentApex p) from cubesComponentPointedMap p f)) := by
  let e := cubesRectPieceStrata k M N p
  have hf : Continuous (fun x ↦
      (show TopCat.discrete.obj (M ⟶ intervalComponentApex p) from cubesComponentPointedMap p (e.symm x))) := by
    apply continuous_sigma
    intro α
    apply continuous_discrete_rng.2
    intro l₀
    let b := activeLabelTarget α.1 α.2
    let h (i : idx M) (x : ∀ j : idx N, CubeIntervalPiece k (fiber α.1 j) p) : ℝ :=
      ((x (b i).1).1.1 ⟨i, (b i).2⟩ 0).2
    have hmem (i) (x) : h i x ∈ p.down.carrier.1 := by
      have hx := (x (b i).1).2.choose ⟨i, (b i).2⟩ (zeroCube (k + 1))
      change _ * 0 + h i x ∈ _ at hx
      rwa [mul_zero, zero_add] at hx
    let c (x : ∀ j : idx N, CubeIntervalPiece k (fiber α.1 j) p) (i : idx M) :
        ConnectedComponents ↥p.down.carrier.1 :=
      ConnectedComponents.mk ⟨h i x, hmem i x⟩
    have hfun (x) : cubesComponentPointedMap p (e.symm (Sigma.mk α x)) =
        (show M ⟶ intervalComponentApex p from
          ⟨fun y ↦ y.map (fun i ↦ intervalComponentLabel p (c x i)), rfl⟩) := rfl
    have hop (l : idx M → ConnectedComponents ↥p.down.carrier.1) : IsOpen (c ⁻¹' {l}) :=
      isOpen_component_fiber p.down.carrier h
        (fun i ↦ continuous_snd.comp ((continuous_apply (0 : Fin (k + 1))).comp
          ((continuous_apply (⟨i, (b i).2⟩ : fiber α.1 (b i).1)).comp (continuous_subtype_val.comp
            (continuous_subtype_val.comp (continuous_apply (b i).1)))))) hmem l
    let L := {l : idx M → ConnectedComponents ↥p.down.carrier.1 //
      (⟨fun y ↦ y.map (fun i ↦ intervalComponentLabel p (l i)), rfl⟩ : M ⟶ intervalComponentApex p) = l₀}
    have he : (fun x ↦ (show TopCat.discrete.obj (M ⟶ intervalComponentApex p) from
        cubesComponentPointedMap p (e.symm (Sigma.mk α x)))) ⁻¹' {l₀} = ⋃ l : L, c ⁻¹' {l.val} := by
      ext x
      constructor
      · intro hx
        exact Set.mem_iUnion.2 ⟨⟨c x, (hfun x).symm.trans hx⟩, rfl⟩
      · intro hx
        obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx
        change c x = l.val at hl
        exact (hfun x).trans (hl.symm ▸ l.property)
    rw [he]
    exact isOpen_iUnion fun l ↦ hop l.val
  have he : (fun f : CubesRectPiece k M N p ↦
      (show TopCat.discrete.obj (M ⟶ intervalComponentApex p) from cubesComponentPointedMap p f)) =
      (fun x ↦ (show TopCat.discrete.obj (M ⟶ intervalComponentApex p) from
        cubesComponentPointedMap p (e.symm x))) ∘ e := by
    funext f
    exact congrArg (cubesComponentPointedMap p) (e.symm_apply_apply f).symm
  rw [he]
  exact hf.comp e.continuous

private def precompCubesRectPiece {k : ℕ} {A M N : FinitePointed.{u}}
    (p : IntervalPartitionPoset.{u}) (f : HomType (k + 1) A M) (g : CubesRectPiece k M N p)
    (h : IsIso f.1) : CubesRectPiece k A N p :=
  ⟨compRect (k + 1) (f, g.val), cubesValue_precomp f g.val h g.property.1,
    cubesIntervalRestriction_precomp p f g.val h g.property.2⟩

private theorem componentPointMap_eq {k : ℕ} {M N : FinitePointed.{u}}
    (p : IntervalPartitionPoset.{u}) (g : CubesRectPiece k M N p)
    (i : idx M) (b : idx N) (hb : g.1.1.toFun (some i) = some b) :
    cubesComponentPointMap p g i =
      outerComponent (g.1.2 b) p.down.carrier (g.2.2 b).choose ⟨i, hb⟩ := by
  let P (t : {b : idx N // g.1.1.toFun (some i) = some b}) :
      ConnectedComponents ↥p.down.carrier.1 :=
    outerComponent (g.1.2 t.1) p.down.carrier (g.2.2 t.1).choose ⟨i, t.2⟩
  change P (activeLabelTarget g.1.1 g.2.1 i) = P ⟨b, hb⟩
  apply congrArg P
  apply Subtype.ext
  exact Option.some.inj ((activeLabelTarget g.1.1 g.2.1 i).2.symm.trans hb)

theorem cubesComponentPointedMap_apply_of_label {k : ℕ} {M N : FinitePointed.{u}}
    (p : IntervalPartitionPoset.{u}) (g : CubesRectPiece k M N p)
    (i : idx M) (b : idx N) (hb : g.1.1.toFun (some i) = some b) :
    (cubesComponentPointedMap p g).toFun (some i) =
      some (intervalComponentLabel p (outerComponent (g.1.2 b) p.down.carrier (g.2.2 b).choose ⟨i, hb⟩)) :=
  congrArg (fun c ↦ some (intervalComponentLabel p c)) (componentPointMap_eq p g i b hb)

private theorem cubesComponentPointedMap_precomp {k : ℕ} {A M N : FinitePointed.{u}}
    (p : IntervalPartitionPoset.{u}) (f : HomType (k + 1) A M) (g : CubesRectPiece k M N p)
    (h : IsIso f.1) :
    cubesComponentPointedMap p (precompCubesRectPiece p f g h) = f.1 ≫ cubesComponentPointedMap p g := by
  let fg := precompCubesRectPiece p f g h
  apply Pointed.Hom.ext
  funext i
  cases i with
  | none => exact (congrArg (cubesComponentPointedMap p g).toFun f.1.map_point).symm
  | some i =>
    let a := activeLabelTarget f.1 (active_iso _ _ (asIso f.1)) i
    let b := activeLabelTarget g.1.1 g.2.1 a.1
    let j : fiber (f.1 ≫ g.1.1) b.1 := ⟨i, (congrArg g.1.1.toFun a.2).trans b.2⟩
    have hm : (mid f.1 g.1.1 j).1 = ⟨a.1, b.2⟩ := by
      apply Subtype.ext
      exact Option.some.inj ((mid_alpha f.1 g.1.1 j).symm.trans a.2)
    let x := zeroCube (k + 1)
    let y := evaluatedCube (f.2 (mid f.1 g.1.1 j).1.1) (mid f.1 g.1.1 j).2 x
    have hc : outerComponent (fg.1.2 b.1) p.down.carrier (fg.2.2 b.1).choose j =
        outerComponent (g.1.2 b.1) p.down.carrier (g.2.2 b.1).choose (mid f.1 g.1.1 j).1 := by
      exact (outerComponent_eval (fg.1.2 b.1) (fg.2.2 b.1).choose j x).symm.trans
        ((congrArg ConnectedComponents.mk (Subtype.ext (eval_compRect f g.val b.1 j x 0))).trans
          (outerComponent_eval (g.1.2 b.1) (g.2.2 b.1).choose (mid f.1 g.1.1 j).1 y))
    have he : cubesComponentPointMap p fg i = cubesComponentPointMap p g a.1 :=
      (componentPointMap_eq p fg i b.1 j.2).trans
        (hc.trans ((congrArg _ hm).trans (componentPointMap_eq p g a.1 b.1 b.2).symm))
    exact (congrArg (fun c ↦ some (intervalComponentLabel p c)) he).trans
      (congrArg (cubesComponentPointedMap p g).toFun a.2).symm

/-- The map to the discrete component assignments in 5.1.2.18. -/
def cubesForgetRectangles (k : ℕ) (N : FinitePointed.{u}) (p : IntervalPartitionPoset.{u}) :
    TopPresheafMap (𝟙 (E₀.{u} (k + 1))) (cubesIntervalPresheaf (d := k) N p)
      (cubesComponentPresheaf (k + 1) p) where
  app M := by
    let D := discreteSpace (Quiver.Hom (V := FinitePointed.{u}) M (intervalComponentApex p))
    letI : TopologicalSpace (Quiver.Hom (V := FinitePointed.{u}) M (intervalComponentApex p)) :=
      inferInstanceAs (TopologicalSpace (TopCat.discrete.obj _))
    let f : C(CubesRectPiece k M N p, ↥(activePointedValue (intervalComponentApex p) M)) :=
      ⟨fun x ↦ ⟨cubesComponentPointedMap p x, cubesComponentPointedMap_active p x⟩,
        (cubesComponentPointedMap_continuous p).codRestrict (cubesComponentPointedMap_active p)⟩
    exact (cgSubspaceHomEquiv _ D (activePointedValue (intervalComponentApex p) M)).symm
      ⟨f, continuous_le_dom (compactGeneration_refines _) f.continuous⟩
  naturality A M := by
    apply cgHom_ext
    intro x
    apply Subtype.ext
    change cubesComponentPointedMap p (precompCubesRectPiece p x.1.val x.2 x.1.property) =
      x.1.val.1 ≫ cubesComponentPointedMap p x.2
    exact cubesComponentPointedMap_precomp p x.1.val x.2 x.1.property



end
end CubesComponentPresheafSection

section WreathOuterValueChartSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
open HASpec.WreathOvercategoryEquivSpec



noncomputable section

private abbrev onePoint : idx (FinitePointed.obj.{u} 1) := ⟨0⟩

private theorem eq_onePoint (i : idx (FinitePointed.obj.{u} 1)) : i = onePoint := Subsingleton.elim _ _

def constantActivePointedMap (M : FinitePointed.{u}) : M ⟶ FinitePointed.obj.{u} 1 :=
  ⟨fun s ↦ s.map (fun _ ↦ onePoint), rfl⟩

private theorem constantActivePointedMap_active (M : FinitePointed.{u}) :
    (constantActivePointedMap M).toFun ⁻¹' {none} = {none} := by
  ext s
  cases s
  · exact iff_of_true rfl rfl
  · exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)

theorem activePointedMap_eq_constant {M : FinitePointed.{u}} (a : M ⟶ FinitePointed.obj.{u} 1)
    (ha : a.toFun ⁻¹' {none} = {none}) : a = constantActivePointedMap M := by
  apply FinitePointed.hom_one_ext
  intro i
  let j := activeLabelTarget a ha i
  rw [j.2, eq_onePoint j.1]
  exact Iff.rfl

private def canonicalOuterWreathMap (A : WObj.{u}) : WMap A (wreathApex 0) :=
  ⟨constantActivePointedMap A.1, fun _ _ ↦ ⟨fun _ ↦ none, rfl⟩⟩

private theorem outerWreathMap_eq_canonical {A : WObj.{u}} (m : WMap A (wreathApex 0))
    (hm : m.1.toFun ⁻¹' {none} = {none}) : m = canonicalOuterWreathMap A := by
  refine Sigma.ext (activePointedMap_eq_constant m.1 hm) ?_
  generalize he : canonicalOuterWreathMap A = c
  rcases m with ⟨a, b⟩
  rcases c with ⟨a', b'⟩
  have ea : a = a' := (activePointedMap_eq_constant a hm).trans
    (congrArg Sigma.fst he)
  subst a'
  apply heq_of_eq
  funext j i
  apply Pointed.Hom.ext
  funext s
  exact Subsingleton.elim _ _

abbrev OnlyOuterRectPiece (k : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :=
  {f : WHomType k A (wreathApex 0) //
    f.1.1.toFun ⁻¹' {none} = {none} ∧ wreathIntervalRestriction p f}

private abbrev OuterWreathShape (A : WObj.{u}) :=
  {m : WMap A (wreathApex 0) // m.1.toFun ⁻¹' {none} = {none}}

private instance (A : WObj.{u}) : Unique (OuterWreathShape A) where
  default := ⟨canonicalOuterWreathMap A, constantActivePointedMap_active A.1⟩
  uniq m := Subtype.ext (outerWreathMap_eq_canonical m.1 m.2)

private def outerLabelEquiv {A : WObj.{u}} (m : OuterWreathShape A) :
    idx A.1 ≃ fiber m.1.1 onePoint where
  toFun i := ⟨i, (activeLabelTarget m.1.1 m.2 i).2.trans
     (congrArg some (eq_onePoint (activeLabelTarget m.1.1 m.2 i).1))⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private abbrev OuterWreathData (k : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (m : WMap A (wreathApex 0)) :=
  {f : (∀ j : idx (FinitePointed.obj.{u} 1), Rect 1 (fiber m.1 j)) ×
    (∀ (j : idx (FinitePointed.obj.{u} 1)) (i : fiber m.1 j) (b : idx (FinitePointed.obj.{u} 0)),
      Rect k (fiber (m.2 j i) b)) //
    wreathIntervalRestriction p (⟨m, f⟩ : WHomType k A (wreathApex 0))}

private def outerWreathDataChart {A : WObj.{u}} (k : ℕ) (p : IntervalPartitionPoset.{u})
    (m : OuterWreathShape A) :
    OuterWreathData k A p m.val ≃ₜ OuterRect (fiber m.val.1 onePoint) p where
  toFun f := ⟨f.1.1 onePoint, (f.2 onePoint).choose⟩
  invFun r :=
    ⟨(fun j ↦ (eq_onePoint j).symm ▸ r.1, fun _ _ b ↦ Fin.elim0 b.down), by
      intro j
      have ej := eq_onePoint j
      subst j
      exact ⟨r.2, fun _ _ _ ↦ Or.inr (fun b ↦ Fin.elim0 b.down)⟩⟩
  left_inv f := by
    apply Subtype.ext
    apply Prod.ext
    · funext j
      have ej := eq_onePoint j
      subst j
      rfl
    · funext j i b
      exact Fin.elim0 b.down
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_apply onePoint).comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      have ej := eq_onePoint j
      subst j
      exact continuous_subtype_val
    · apply continuous_pi
      intro j
      apply continuous_pi
      intro i
      apply continuous_pi
      intro b
      exact Fin.elim0 b.down

def outerRectRelabel {S T : Type u} (e : S ≃ T) (p : IntervalPartitionPoset.{u}) :
    OuterRect T p ≃ₜ OuterRect S p where
  toFun f := ⟨⟨fun i ↦ f.1.1 (e i), fun i a ↦ f.1.2.1 (e i) a, by
    intro x y h
    have he := f.1.2.2 (a₁ := (x.1, e x.2)) (a₂ := (y.1, e y.2)) h
    exact Prod.ext (congrArg (Prod.fst : Cube 1 × T → Cube 1) he)
      (e.injective (congrArg Prod.snd he))⟩,
    fun i x ↦ f.2 (e i) x⟩
  invFun f := ⟨⟨fun i ↦ f.1.1 (e.symm i), fun i a ↦ f.1.2.1 (e.symm i) a, by
    intro x y h
    have he := f.1.2.2 (a₁ := (x.1, e.symm x.2)) (a₂ := (y.1, e.symm y.2)) h
    exact Prod.ext (congrArg (Prod.fst : Cube 1 × S → Cube 1) he)
      (e.symm.injective (congrArg Prod.snd he))⟩,
    fun i x ↦ f.2 (e.symm i) x⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg f.1.1 (e.apply_symm_apply i)
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg f.1.1 (e.symm_apply_apply i)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ (continuous_apply (e i)).comp
      (show Continuous (fun f : OuterRect T p ↦ f.1.1) from
        continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ (continuous_apply (e.symm i)).comp
      (show Continuous (fun f : OuterRect S p ↦ f.1.1) from
        continuous_subtype_val.comp continuous_subtype_val)

private def sigmaConstUnique (I X : Type u) [Unique I] [TopologicalSpace X] :
    (Σ _ : I, X) ≃ₜ X where
  toFun x := x.2
  invFun x := ⟨default, x⟩
  left_inv x := by
    have he : (default : I) = x.1 := Subsingleton.elim _ _
    exact Sigma.ext he HEq.rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ ↦ continuous_id
  continuous_invFun := @continuous_sigmaMk I (fun _ ↦ X) (fun _ ↦ inferInstance) default

/-- The value of the outer-only presheaf is the printed space of outer intervals. -/
def wreathOuterValueChart (k : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    OnlyOuterRectPiece k A p ≃ₜ OuterRect (idx A.1) p :=
  (sigmaRestrictedHomeomorph (fun m : WMap A (wreathApex 0) ↦ m.1.toFun ⁻¹' {none} = {none})
    (fun m f ↦ wreathIntervalRestriction p (⟨m, f⟩ : WHomType k A (wreathApex 0)))).trans
    ((sigmaStratumHomeomorph fun m : OuterWreathShape A ↦
      (outerWreathDataChart k p m).trans (outerRectRelabel (outerLabelEquiv m) p)).trans
        (sigmaConstUnique (OuterWreathShape A) (OuterRect (idx A.1) p)))


end
end WreathOuterValueChartSection

section CubesForgetfulFibrationSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory HomotopicalAlgebra
open HigherToposTheory.TopologicalCategory (discreteSpace)
open LeanFormalizations.Quasicategories (rightFibrations)
open scoped SSet.modelCategoryQuillen



private theorem discrete_cubesComponentValue (k : ℕ) (p : IntervalPartitionPoset.{u}) (M : E₀.{u} k) :
    DiscreteTopology ((cubesComponentPresheaf k p).obj M).obj := by
  let X := discreteSpace (Quiver.Hom (V := FinitePointed.{u}) M (intervalComponentApex p))
  let S : Set X.obj := {f | f.toFun ⁻¹' {none} = {none}}
  change DiscreteTopology (cgSubspace X S).obj
  let : DiscreteTopology X.obj := inferInstanceAs
    (DiscreteTopology (TopCat.discrete.obj (Quiver.Hom (V := FinitePointed.{u}) M (intervalComponentApex p))))
  let incl := cgUnderlyingMap (cgSubspaceInclusion X S)
  exact DiscreteTopology.of_continuous_injective incl.continuous Subtype.val_injective

theorem fibration_cubesForgetRectangles_app (k : ℕ) (N : FinitePointed.{u})
    (p : IntervalPartitionPoset.{u}) (M : E₀.{u} (k + 1)) :
    Fibration (cgSingular.map ((cubesForgetRectangles k N p).app M)) := by
  exact @fibration_cgSingular_map_of_discrete _ _
    (discrete_cubesComponentValue (k + 1) p ((𝟙 (E₀ (k + 1))).obj M)) _

theorem rightFibrations_cubesForgetRectangles (k : ℕ) (N : FinitePointed.{u})
    (p : IntervalPartitionPoset.{u}) :
    rightFibrations (overOfPresheafMap (cubesForgetRectangles k N p)) :=
  rightFibrations_overOfPresheafForgetful _ (fibration_cubesForgetRectangles_app k N p)


end CubesForgetfulFibrationSection

section ThetaOuterComponentSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
open HigherToposTheory.TopologicalCategory (discreteSpace)
open HigherAlgebra.FinitePointed (active_comp)
open HASpec.WreathOvercategoryEquivSpec



noncomputable section

private abbrev soleOuterIdx : idx (FinitePointed.obj.{u} 1) := ⟨0⟩

def totalOuterIndex (A : WObj.{u}) (i : idx (totalObj A)) : idx A.1 :=
  ⟨(finSigmaFinEquiv.symm i.down).1⟩

def outerComponentChoice {k : ℕ} {A : WObj.{u}} (p : IntervalPartitionPoset.{u})
    (f : OnlyOuterRectPiece k A p) : idx A.1 → ConnectedComponents ↥p.down.carrier.1 :=
  outerRectComponent p (wreathOuterValueChart k A p f)

private theorem outerComponentChoice_eval {k : ℕ} {A : WObj.{u}} (p : IntervalPartitionPoset.{u})
    (f : OnlyOuterRectPiece k A p) (i : idx A.1) (hi : f.1.1.1.toFun (some i) = some soleOuterIdx) :
    outerComponentChoice p f i =
      outerComponent (f.1.2.1 soleOuterIdx) p.down.carrier (f.2.2 soleOuterIdx).choose ⟨i, hi⟩ := rfl

def pointedMapOfComponentChoice (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : idx A.1 → ConnectedComponents ↥p.down.carrier.1) : totalObj A ⟶ intervalComponentApex p :=
  ⟨fun x ↦ x.map (fun i ↦ intervalComponentLabel p (c (totalOuterIndex A i))), rfl⟩

theorem pointedMapOfComponentChoice_active (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : idx A.1 → ConnectedComponents ↥p.down.carrier.1) :
    (pointedMapOfComponentChoice A p c).toFun ⁻¹' {none} = {none} := by
  ext x
  cases x
  · exact iff_of_true rfl rfl
  · exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)

private theorem outerComponentChoice_continuous {k : ℕ} {A : WObj.{u}} (p : IntervalPartitionPoset.{u}) :
    Continuous (fun f : OnlyOuterRectPiece k A p ↦
      (show TopCat.discrete.obj (idx A.1 → ConnectedComponents ↥p.down.carrier.1) from
        outerComponentChoice p f)) := by
  let R := TopCat.discrete.obj (idx A.1 → ConnectedComponents ↥p.down.carrier.1)
  let g (r : OuterRect (idx A.1) p) : R := outerRectComponent p r
  have hg : Continuous g := continuous_discrete_rng.2 (fun c ↦ outerRectComponent_isOpen p c)
  exact hg.comp (wreathOuterValueChart k A p).continuous

private def precompOuterRectPiece {k : ℕ} {A B : WObj.{u}} (p : IntervalPartitionPoset.{u})
    (f : WHomType k A B) (g : OnlyOuterRectPiece k B p)
    (h₁ : f.1.1.toFun ⁻¹' {none} = {none}) (h₂ : IsIso (totalMap f)) :
    OnlyOuterRectPiece k A p :=
  ⟨wComp k (f, g.val), active_comp _ _ _ _ _ h₁ g.2.1,
    wreathIntervalRestriction_precomp p f g.val h₂ g.2.2⟩

private theorem outerComponentChoice_precomp {k : ℕ} {A B : WObj.{u}} (p : IntervalPartitionPoset.{u})
    (f : WHomType k A B) (g : OnlyOuterRectPiece k B p)
    (h₁ : f.1.1.toFun ⁻¹' {none} = {none}) (h₂ : IsIso (totalMap f))
    (i : idx A.1) (j : idx B.1) (hij : f.1.1.toFun (some i) = some j) :
    outerComponentChoice p (precompOuterRectPiece p f g h₁ h₂) i =
      outerComponentChoice p g j := by
  let g' := precompOuterRectPiece p f g h₁ h₂
  have hj : g.1.1.1.toFun (some j) = some soleOuterIdx := by
    have ha := activePointedMap_eq_constant g.1.1.1 g.2.1
    exact congrArg (fun q : B.1 ⟶ FinitePointed.obj 1 ↦ q.toFun (some j)) ha
  have hi : g'.1.1.1.toFun (some i) = some soleOuterIdx :=
    (congrArg g.1.1.1.toFun hij).trans hj
  let a : fiber (f.1.1 ≫ g.1.1.1) soleOuterIdx := ⟨i, hi⟩
  let m := mid f.1.1 g.1.1.1 a
  have hm : m.1 = ⟨j, hj⟩ := Subtype.ext
    (Option.some.inj ((mid_alpha f.1.1 g.1.1.1 a).symm.trans hij))
  let x := zeroCube 1
  let y := evaluatedCube (f.2.1 m.1.1) m.2 x
  have hEval : evalCoordinate (g'.1.2.1 soleOuterIdx) a x 0 = evalCoordinate (g.1.2.1 soleOuterIdx) m.1 y 0 :=
    eval_compRect (⟨f.1.1, f.2.1⟩ : HomType 1 A.1 B.1)
      (⟨g.1.1.1, g.1.2.1⟩ : HomType 1 B.1 (FinitePointed.obj 1)) soleOuterIdx a x 0
  calc
    _ = outerComponent (g'.1.2.1 soleOuterIdx) p.down.carrier (g'.2.2 soleOuterIdx).choose a :=
      outerComponentChoice_eval p g' i hi
    _ = outerComponent (g.1.2.1 soleOuterIdx) p.down.carrier (g.2.2 soleOuterIdx).choose m.1 :=
      (outerComponent_eval _ _ _ x).symm.trans
        ((congrArg ConnectedComponents.mk (Subtype.ext hEval)).trans (outerComponent_eval _ _ _ y))
    _ = _ := (congrArg _ hm).trans (outerComponentChoice_eval p g j hj).symm

private theorem pointedMapOfComponentChoice_precomp {k : ℕ} {A B : WObj.{u}}
    (p : IntervalPartitionPoset.{u}) (f : WHomType k A B) (g : OnlyOuterRectPiece k B p)
    (h₁ : f.1.1.toFun ⁻¹' {none} = {none}) (h₂ : IsIso (totalMap f)) :
    pointedMapOfComponentChoice A p (outerComponentChoice p (precompOuterRectPiece p f g h₁ h₂)) =
      totalMap f ≫ pointedMapOfComponentChoice B p (outerComponentChoice p g) := by
  apply Pointed.Hom.ext
  funext i
  cases i with
  | none => rfl
  | some i =>
    let j := activeLabelTarget (totalMap f) (HigherAlgebra.FinitePointed.active_iso _ _ (asIso (totalMap f))) i
    have hc := outerComponentChoice_precomp p f g h₁ h₂
      (totalOuterIndex A i) (totalOuterIndex B j.1) (splitTotal_fst f.1 j.1 ⟨i, j.2⟩)
    exact (congrArg (fun c ↦ some (intervalComponentLabel p c)) hc).trans
      (congrArg (pointedMapOfComponentChoice B p (outerComponentChoice p g)).toFun j.2).symm

/-- On the base of 5.1.2.18, each inner label acquires the component of its outer group. -/
def thetaOuterComponentMap (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    TopPresheafMap (xi₀.{u} k) (wreathOuterPresheaf k p) (cubesComponentPresheaf (k + 1) p) where
  app A := by
    let D := discreteSpace (Quiver.Hom (V := FinitePointed.{u}) (totalObj A) (intervalComponentApex p))
    let S : Set D.obj := {f | f.toFun ⁻¹' {none} = {none}}
    let h : C(OnlyOuterRectPiece k A p, D.obj) :=
      ⟨fun f ↦ pointedMapOfComponentChoice A p (outerComponentChoice p f),
        (continuous_of_discreteTopology (f := fun c : TopCat.discrete.obj
          (idx A.1 → ConnectedComponents ↥p.down.carrier.1) ↦
            (show D.obj from pointedMapOfComponentChoice A p c))).comp (outerComponentChoice_continuous p)⟩
    let v : C(OnlyOuterRectPiece k A p, S) :=
      ⟨fun x ↦ ⟨h x, pointedMapOfComponentChoice_active A p _⟩,
        h.continuous.codRestrict (fun x ↦ pointedMapOfComponentChoice_active A p (outerComponentChoice p x))⟩
    exact (cgSubspaceHomEquiv _ D S).symm ⟨v, continuous_le_dom (compactGeneration_refines _) v.continuous⟩
  naturality A B := by
    apply cgHom_ext
    intro x
    apply Subtype.ext
    change pointedMapOfComponentChoice A p (outerComponentChoice p
        (precompOuterRectPiece p x.1.val x.2 x.1.property.1 x.1.property.2)) =
      totalMap x.1.val ≫ pointedMapOfComponentChoice B p (outerComponentChoice p x.2)
    exact pointedMapOfComponentChoice_precomp p x.1.val x.2 x.1.property.1 x.1.property.2


end
end ThetaOuterComponentSection

section OuterComponentFullSubcategorySection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Limits SSet
open HigherAlgebra.SimplicialCategory (singEval simplexBasepoint)
open scoped Simplicial



noncomputable section

abbrev WreathOuterTotal (k : ℕ) (p : IntervalPartitionPoset.{u}) :=
  (overOfPresheaf (W₀.{u} k) (wreathOuterPresheaf k p)).left

def componentBijectiveVertex (k : ℕ) (p : IntervalPartitionPoset.{u})
    (v : (WreathOuterTotal k p) _⦋0⦌) : Prop :=
  Function.Bijective (outerComponentChoice p (presheafTotalVertexValue (W₀ k) (wreathOuterPresheaf k p) v))

/-- The full subcategory X from the proof of 5.1.2.18. -/
def wreathComponentBijectiveSubcategory (k : ℕ) (p : IntervalPartitionPoset.{u}) :=
  fullSubcategory (WreathOuterTotal k p)
    (fun x ↦ componentBijectiveVertex k p (SSet.HomotopyCategory.objEquiv x))


end
end OuterComponentFullSubcategorySection

section OuterRegroupingObjectSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec



noncomputable section

private abbrev ComponentApexIdx (p : IntervalPartitionPoset.{u}) := idx (intervalComponentApex p)
private abbrev PartitionComponent (p : IntervalPartitionPoset.{u}) := ConnectedComponents ↥p.down.carrier.1

abbrev regroupComponent (p : IntervalPartitionPoset.{u}) (j : ComponentApexIdx p) : PartitionComponent p :=
  (intervalComponentLabel p).symm j

private abbrev lower (p : IntervalPartitionPoset.{u}) (j : ComponentApexIdx p) :=
  (componentBounds p.down.carrier (regroupComponent p j)).val.1

private abbrev upper (p : IntervalPartitionPoset.{u}) (j : ComponentApexIdx p) :=
  (componentBounds p.down.carrier (regroupComponent p j)).val.2

def regroupIntervalScale (p : IntervalPartitionPoset.{u}) (j : ComponentApexIdx p) :=
  (upper p j - lower p j) / 2

def regroupIntervalCenter (p : IntervalPartitionPoset.{u}) (j : ComponentApexIdx p) :=
  (upper p j + lower p j) / 2

theorem regroupIntervalScale_pos (p : IntervalPartitionPoset.{u}) (j : ComponentApexIdx p) :
    0 < regroupIntervalScale p j :=
  div_pos (sub_pos.2 (componentBounds p.down.carrier (regroupComponent p j)).property.2.1) (by norm_num)

private theorem regroupInterval_eval_mem (p : IntervalPartitionPoset.{u}) (j : ComponentApexIdx p)
    (x : Set.Ioo (-1 : ℝ) 1) :
    regroupIntervalScale p j * x.val + regroupIntervalCenter p j ∈ Set.Ioo (lower p j) (upper p j) := by
  have hpos := regroupIntervalScale_pos p j
  have h₁ : regroupIntervalCenter p j - regroupIntervalScale p j = lower p j := by
    unfold regroupIntervalCenter regroupIntervalScale
    ring
  have h₂ : regroupIntervalCenter p j + regroupIntervalScale p j = upper p j := by
    unfold regroupIntervalCenter regroupIntervalScale
    ring
  constructor <;> nlinarith [x.property.1, x.property.2]

/-- One outer group for each component, with its interval embedding onto that component. -/
def regroupOuterRect (p : IntervalPartitionPoset.{u}) : OuterRect (ComponentApexIdx p) p := by
  let r (j : ComponentApexIdx p) (_ : Fin 1) := (regroupIntervalScale p j, regroupIntervalCenter p j)
  have hparam (j : ComponentApexIdx p) (i : Fin 1) : 0 < (r j i).1 ∧ -1 ≤ (r j i).2 - (r j i).1 ∧
      (r j i).2 + (r j i).1 ≤ 1 := by
    have h := (componentBounds p.down.carrier (regroupComponent p j)).property
    refine ⟨regroupIntervalScale_pos p j, ?_, ?_⟩
    · change -1 ≤ regroupIntervalCenter p j - regroupIntervalScale p j
      unfold regroupIntervalScale regroupIntervalCenter
      linarith [h.1]
    · change regroupIntervalCenter p j + regroupIntervalScale p j ≤ 1
      unfold regroupIntervalScale regroupIntervalCenter
      linarith [h.2.2.1]
  have hinj : Function.Injective (fun q : Cube 1 × ComponentApexIdx p ↦
      fun i : Fin 1 ↦ (r q.2 i).1 * (q.1 i).val + (r q.2 i).2) := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    let a := regroupIntervalScale p i * (x 0).val + regroupIntervalCenter p i
    let b := regroupIntervalScale p j * (y 0).val + regroupIntervalCenter p j
    have hab : a = b := congrFun he 0
    obtain ⟨ha, hi⟩ := (componentBounds_mem_iff (regroupComponent p i) a).1
      (regroupInterval_eval_mem p i (x 0))
    obtain ⟨hb, hj⟩ := (componentBounds_mem_iff (regroupComponent p j) b).1
      (regroupInterval_eval_mem p j (y 0))
    have hij : i = j := (intervalComponentLabel p).symm.injective
      (hi.symm.trans ((congrArg ConnectedComponents.mk (Subtype.ext hab)).trans hj))
    subst j
    refine Prod.ext ?_ rfl
    funext l
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    apply Subtype.ext
    apply mul_left_cancel₀ (ne_of_gt (regroupIntervalScale_pos p i))
    exact add_right_cancel hab
  exact ⟨⟨r, hparam, hinj⟩, fun j x ↦
    ((componentBounds_mem_iff (regroupComponent p j) _).1
      (regroupInterval_eval_mem p j (x 0))).choose⟩

theorem outerRectComponent_regroupOuterRect (p : IntervalPartitionPoset.{u}) :
    outerRectComponent p (regroupOuterRect p) = regroupComponent p := by
  funext j
  rw [outerRectComponent, ← outerComponent_eval _ _ _ (zeroCube 1)]
  exact ((componentBounds_mem_iff (regroupComponent p j) _).1
    (regroupInterval_eval_mem p j (zeroCube 1 0))).choose_spec

theorem outerRectComponent_regroupOuterRect_bijective (p : IntervalPartitionPoset.{u}) :
    Function.Bijective (outerRectComponent p (regroupOuterRect p)) :=
  outerRectComponent_regroupOuterRect p ▸ (intervalComponentLabel p).symm.bijective

abbrev RegroupedInnerLabels (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : idx A.1 → PartitionComponent p) (j : ComponentApexIdx p) :=
  {z : idx (totalObj A) // intervalComponentLabel p (c (totalOuterIndex A z)) = j}

/-- The underlying finite pointed wedge of the groups in each interval component. -/
def regroupWreathObject (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : idx A.1 → PartitionComponent p) : WObj.{u} :=
  ⟨intervalComponentApex p, fun j ↦
    letI : Fintype (RegroupedInnerLabels A p c j) := Fintype.ofFinite _
    FinitePointed.obj (Fintype.card (RegroupedInnerLabels A p c j))⟩

def regroupWreathLabelEquiv (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : idx A.1 → PartitionComponent p) (j : ComponentApexIdx p) :
    RegroupedInnerLabels A p c j ≃ idx ((regroupWreathObject A p c).2 j) :=
  letI : Fintype (RegroupedInnerLabels A p c j) := Fintype.ofFinite _
  (Fintype.equivFin _).trans Equiv.ulift.symm


end
end OuterRegroupingObjectSection

section WreathOuterLocalChartSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
open HASpec.WreathOvercategoryEquivSpec



noncomputable section


private instance : Unique (idx (FinitePointed.obj.{u} 1)) :=
  ⟨⟨soleOuterIdx⟩, fun _ ↦ Subsingleton.elim _ _⟩

private def outerApexFiber {M : FinitePointed.{u}} (α : M ⟶ FinitePointed.obj.{u} 1)
    (ha : α.toFun ⁻¹' {none} = {none}) : idx M ≃ fiber α soleOuterIdx where
  toFun i := ⟨i, (activeLabelTarget α ha i).2.trans
    (congrArg some (Subsingleton.elim _ _))⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private def outerPieceFromHom {M : FinitePointed.{u}} (p : IntervalPartitionPoset.{u})
    (f : HomType 1 M (FinitePointed.obj.{u} 1)) (ha : f.1.toFun ⁻¹' {none} = {none})
    (hb : outerImageIn (f.2 soleOuterIdx) p.down.carrier) : OuterRect (idx M) p :=
  outerRectRelabel (outerApexFiber f.1 ha) p ⟨f.2 soleOuterIdx, hb⟩

private theorem outerPieceFromHom_congr {M : FinitePointed.{u}} (p : IntervalPartitionPoset.{u})
    {f g : HomType 1 M (FinitePointed.obj.{u} 1)} (he : f = g)
    {ha : f.1.toFun ⁻¹' {none} = {none}} {hb : outerImageIn (f.2 soleOuterIdx) p.down.carrier}
    {ha' : g.1.toFun ⁻¹' {none} = {none}} {hb' : outerImageIn (g.2 soleOuterIdx) p.down.carrier} :
    outerPieceFromHom p f ha hb = outerPieceFromHom p g ha' hb' := by
  cases he
  rfl

abbrev WreathGraphApex (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (m : ActiveWreathMap A (wreathApex n)) :=
  WreathGraphPiece k (InnerLabels m.1 soleOuterIdx) p

def wreathApexGraphChart (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    WreathRectPiece k A (wreathApex n) p ≃ₜ (Σ m : ActiveWreathMap A (wreathApex n), WreathGraphApex k n A p m) :=
  (wreathRectPieceStrata k A (wreathApex n) p).trans
    (sigmaStratumHomeomorph fun _ ↦ Homeomorph.piUnique _)

def wreathGraphApexOuter {k n : ℕ} {A : WObj.{u}} (p : IntervalPartitionPoset.{u})
    {m : ActiveWreathMap A (wreathApex n)} (f : WreathGraphApex k n A p m) :
    OuterRect (idx A.1) p :=
  outerRectRelabel (outerApexFiber m.1.1 m.2.1) p f.1.1

theorem wreathForgetInner_chart (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (f : WreathRectPiece k A (wreathApex n) p) :
    wreathOuterValueChart k A p (cgUnderlyingMap ((wreathForgetInner k n p).app A) f) =
      wreathGraphApexOuter p (wreathApexGraphChart k n A p f).2 := by
  let g := cgUnderlyingMap ((wreathForgetInner k n p).app A) f
  have h : (⟨g.1.1.1, g.1.2.1⟩ : HomType 1 A.1 (FinitePointed.obj 1)) = ⟨f.1.1.1, f.1.2.1⟩ :=
    compRect_id_right 1 ⟨f.1.1.1, f.1.2.1⟩
  change outerPieceFromHom p ⟨g.1.1.1, g.1.2.1⟩ g.2.1 (g.2.2 soleOuterIdx).choose =
    outerPieceFromHom p ⟨f.1.1.1, f.1.2.1⟩ f.2.1.1 (f.2.2 soleOuterIdx).choose
  exact outerPieceFromHom_congr p h

abbrev ComponentChoice (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :=
  idx A.1 → ConnectedComponents ↥p.down.carrier.1

abbrev OuterFiber (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) (c : ComponentChoice A p) :=
  {f : OuterRect (idx A.1) p // outerRectComponent p f = c}

private def componentRelabel {n : ℕ} {A : WObj.{u}} (p : IntervalPartitionPoset.{u})
    (m : ActiveWreathMap A (wreathApex n)) (c : ComponentChoice A p) :
    fiber m.1.1 soleOuterIdx → ConnectedComponents ↥p.down.carrier.1 :=
  c ∘ (outerApexFiber m.1.1 m.2.1).symm

private theorem componentRelabel_equiv {n : ℕ} {A : WObj.{u}} (p : IntervalPartitionPoset.{u})
    (m : ActiveWreathMap A (wreathApex n)) (c : ComponentChoice A p) (r : OuterRect (fiber m.1.1 soleOuterIdx) p) :
    outerRectComponent p r = componentRelabel p m c ↔
      outerRectComponent p (outerRectRelabel (outerApexFiber m.1.1 m.2.1) p r) = c := by
  let e := outerApexFiber m.1.1 m.2.1
  constructor
  · intro h
    funext i
    change outerRectComponent p r (e i) = c i
    exact (congrFun h (e i)).trans (congrArg c (e.symm_apply_apply i))
  · intro h
    funext i
    change outerRectComponent p r i = c (e.symm i)
    have he := congrFun h (e.symm i)
    change outerRectComponent p r (e (e.symm i)) = c (e.symm i) at he
    rw [e.apply_symm_apply] at he
    exact he

abbrev HorizontalChart {n : ℕ} {A : WObj.{u}} (k : ℕ) (p : IntervalPartitionPoset.{u})
    (m : ActiveWreathMap A (wreathApex n)) (c : ComponentChoice A p) :=
  ∀ b : idx (FinitePointed.obj.{u} n),
    GroupedRect k (fun a ↦ InnerLabels m.1 soleOuterIdx a b)
      (fun a a' ↦ p.down.rel (componentRelabel p m c a) (componentRelabel p m c a'))

def wreathGraphApexProduct {k n : ℕ} {A : WObj.{u}} (p : IntervalPartitionPoset.{u})
    (m : ActiveWreathMap A (wreathApex n)) (c : ComponentChoice A p) :
    {f : WreathGraphApex k n A p m // outerRectComponent p (wreathGraphApexOuter p f) = c} ≃ₜ
      OuterFiber A p c × HorizontalChart k p m c :=
  ((Homeomorph.refl (WreathGraphApex k n A p m)).subtype
    (fun f ↦ (componentRelabel_equiv p m c f.1.1).symm)).trans
    ((wreathGraphFiberChart p (componentRelabel p m c)).trans
      (((outerRectRelabel (outerApexFiber m.1.1 m.2.1) p).subtype
        (componentRelabel_equiv p m c)).prodCongr (Homeomorph.refl _)))

def wreathForgetInnerOrdinary (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    C(WreathRectPiece k A (wreathApex n) p, OuterRect (idx A.1) p) :=
  ⟨fun f ↦ wreathGraphApexOuter p (wreathApexGraphChart k n A p f).2, by
    let g (x : Σ m : ActiveWreathMap A (wreathApex n), WreathGraphApex k n A p m) :
        OuterRect (idx A.1) p := wreathGraphApexOuter p x.2
    have hg : Continuous g := continuous_sigma fun m ↦
      (outerRectRelabel (outerApexFiber m.1.1 m.2.1) p).continuous.comp
        (continuous_fst.comp continuous_subtype_val)
    exact hg.comp (wreathApexGraphChart k n A p).continuous⟩

private def sigmaTrueHomeomorph {I : Type u} {X : I → Type u} [∀ i, TopologicalSpace (X i)] :
    (Σ i : {_i : I // True}, X i.val) ≃ₜ Σ i : I, X i where
  toFun x := ⟨x.1.val, x.2⟩
  invFun x := ⟨⟨x.1, True.intro⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ ↦ continuous_sigmaMk
  continuous_invFun := continuous_sigma fun (i : I) ↦
    @continuous_sigmaMk {_i : I // True} (fun i ↦ X i.val) (fun _ ↦ inferInstance) ⟨i, True.intro⟩

def wreathForgetInnerProduct (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) :
    {f : WreathRectPiece k A (wreathApex n) p // outerRectComponent p (wreathForgetInnerOrdinary k n A p f) = c} ≃ₜ
      OuterFiber A p c × (Σ m : ActiveWreathMap A (wreathApex n), HorizontalChart k p m c) :=
  let e := wreathApexGraphChart k n A p
  let P (x : Σ m : ActiveWreathMap A (wreathApex n), WreathGraphApex k n A p m) :=
    outerRectComponent p (wreathGraphApexOuter p x.2) = c
  (e.subtype (p := fun f ↦ outerRectComponent p (wreathForgetInnerOrdinary k n A p f) = c)
    (q := fun x ↦ True ∧ P x) (fun _ ↦ ⟨fun h ↦ ⟨True.intro, h⟩, And.right⟩)).trans
    ((sigmaRestrictedHomeomorph (fun _ ↦ True)
      (fun m (f : WreathGraphApex k n A p m) ↦ P ⟨m, f⟩)).trans
      ((sigmaStratumHomeomorph (fun m ↦ (wreathGraphApexProduct (k := k) p m.val c).trans
        (Homeomorph.prodComm _ _))).trans
        (Homeomorph.sigmaProdDistrib.symm.trans
          ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr sigmaTrueHomeomorph)))))


end
end WreathOuterLocalChartSection

section RegroupFiberSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section

abbrev AllLabels (A : WObj.{u}) := Σ i : idx A.1, idx (A.2 i)

def allLabelsEquiv (A : WObj.{u}) : AllLabels A ≃ idx (totalObj A) where
  toFun x := ⟨finSigmaFinEquiv (⟨x.1.down, x.2.down⟩ :
    Σ i : Fin A.1.arity, Fin (A.2 ⟨i⟩).arity)⟩
  invFun z := ⟨⟨(finSigmaFinEquiv.symm z.down).1⟩, ⟨(finSigmaFinEquiv.symm z.down).2⟩⟩
  left_inv x := by
    change (fun s : Σ i : Fin A.1.arity, Fin (A.2 ⟨i⟩).arity ↦
      (⟨⟨s.1⟩, ⟨s.2⟩⟩ : AllLabels A)) (finSigmaFinEquiv.symm (finSigmaFinEquiv _)) = _
    rw [Equiv.symm_apply_apply]
  right_inv z := ULift.ext (finSigmaFinEquiv.apply_symm_apply z.down)

variable (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) (c : ComponentChoice A p)

def regroupLabels : AllLabels A ≃ AllLabels (regroupWreathObject A p c) :=
  (allLabelsEquiv A).trans ((Equiv.sigmaFiberEquiv
    (fun z : idx (totalObj A) ↦ intervalComponentLabel p (c (totalOuterIndex A z)))).symm.trans
    (Equiv.sigmaCongrRight (regroupWreathLabelEquiv A p c)))

theorem regroupLabels_component (x : AllLabels A) :
    regroupComponent p (regroupLabels A p c x).1 = c x.1 := by
  change (intervalComponentLabel p).symm (intervalComponentLabel p
    (c ((allLabelsEquiv A).symm (allLabelsEquiv A x)).1)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

def regroupBoxes {I J : Type u} {B : I → Type u} {D : J → Type u}
    {R : I → I → Prop} {S : J → J → Prop}
    (hr : ∀ i, R i i) (hs : ∀ j, S j j) (e : Sigma B ≃ Sigma D)
    (he : ∀ x y, R x.1 y.1 ↔ S (e x).1 (e y).1) (k : ℕ) :
    GroupedRect k D S ≃ₜ GroupedRect k B R :=
  (groupedRectChart hs).trans (Homeomorph.trans
    { toFun := fun f ↦ ⟨fun x ↦ f.1 (e x), fun x ↦ f.2.1 (e x),
        fun x y h ↦ f.2.2 _ _ ⟨e.injective.ne h.1, (he x y).mp h.2⟩⟩
      invFun := fun f ↦ ⟨fun x ↦ f.1 (e.symm x), fun x ↦ f.2.1 (e.symm x),
        fun x y h ↦ f.2.2 _ _ ⟨e.symm.injective.ne h.1, (he _ _).mpr (by
          rw [e.apply_symm_apply, e.apply_symm_apply]
          exact h.2)⟩⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ congrArg f.1 (e.apply_symm_apply x))
      right_inv := fun f ↦ Subtype.ext (funext fun x ↦ congrArg f.1 (e.symm_apply_apply x))
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro x
        exact (continuous_apply (e x)).comp continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro x
        exact (continuous_apply (e.symm x)).comp continuous_subtype_val }
    (groupedRectChart hr).symm)

end
end RegroupFiberSection

section RegroupOutputSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
abbrev OutputFn (A : WObj.{u}) (n : ℕ) := AllLabels A → idx (FinitePointed.obj.{u} n)
variable {A : WObj.{u}} {n : ℕ}

def outputShape (f : OutputFn A n) : WMap A (wreathApex n) :=
  ⟨constantActivePointedMap A.1, fun _ i ↦ ⟨fun x ↦ x.map fun y ↦ f ⟨i.1,y⟩, rfl⟩⟩

def outputActive (f : OutputFn A n) : ActiveWreathMap A (wreathApex n) :=
  ⟨outputShape f, by
    constructor
    · ext s
      cases s
      · exact iff_of_true rfl rfl
      · exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)
    · ext s
      cases s with
      | none => exact iff_of_true rfl rfl
      | some z =>
        change (totalMapOf (outputShape f)).toFun (some z) = none ↔ some z = none
        rw [totalMapOf_some_some (outputShape f) z soleOuterIdx rfl]
        exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)⟩

def outputFiberLabels (f : OutputFn A n) (b : idx (FinitePointed.obj.{u} n)) :
    (Σ a, InnerLabels (outputActive f).1 soleOuterIdx a b) ≃ {x // f x = b} where
  toFun x := ⟨⟨x.1.1,x.2.1⟩, Option.some.inj x.2.2⟩
  invFun x := ⟨⟨x.1.1,rfl⟩, ⟨x.1.2, congrArg some x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (p : IntervalPartitionPoset.{u}) (c : ComponentChoice A p)

def regroupOutput (f : OutputFn (regroupWreathObject A p c) n) : OutputFn A n :=
  f ∘ regroupLabels A p c

def regroupHorizontal (f : OutputFn (regroupWreathObject A p c) n) (k : ℕ) :
    HorizontalChart k p (outputActive f) (regroupComponent p) ≃ₜ
    HorizontalChart k p (outputActive (regroupOutput p c f)) c := by
  apply Homeomorph.piCongrRight
  intro b
  let e := (outputFiberLabels (regroupOutput p c f) b).trans
    ((Equiv.subtypeEquiv (regroupLabels A p c) (p := fun x ↦ regroupOutput p c f x = b)
      (q := fun x ↦ f x = b) (fun _ ↦ Iff.rfl)).trans (outputFiberLabels f b).symm)
  refine regroupBoxes.{u} (B := fun a ↦ InnerLabels (outputActive (regroupOutput p c f)).1 soleOuterIdx a b)
    (D := fun a ↦ InnerLabels (outputActive f).1 soleOuterIdx a b) (R := fun i j ↦ p.down.rel (c i.1) (c j.1))
    (S := fun i j ↦ p.down.rel (regroupComponent p i.1) (regroupComponent p j.1))
    (fun _ ↦ p.down.equiv.refl _) (fun _ ↦ p.down.equiv.refl _) e ?_ k
  intro x y
  change p.down.rel (c x.1.1) (c y.1.1) ↔ p.down.rel
    (regroupComponent p (regroupLabels A p c ((outputFiberLabels (regroupOutput p c f) b) x).1).1)
    (regroupComponent p (regroupLabels A p c ((outputFiberLabels (regroupOutput p c f) b) y).1).1)
  rw [regroupLabels_component, regroupLabels_component]
  exact Iff.rfl

end
end RegroupOutputSection

section RegroupActiveSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A : WObj.{u}} {n : ℕ}
private abbrev Inner (A : WObj.{u}) (n : ℕ) :=
  ∀ (j : idx (FinitePointed.obj.{u} 1)) (i : fiber (constantActivePointedMap A.1) j),
    A.2 i.1 ⟶ FinitePointed.obj.{u} n
private def readInner (g : Inner A n) (x : AllLabels A) :=
  (g soleOuterIdx ⟨x.1,rfl⟩).toFun (some x.2)

private theorem inner_ne_none (g : Inner A n)
    (h : (totalMapOf (A := A) (B := wreathApex n) ⟨constantActivePointedMap A.1,g⟩).toFun ⁻¹'
      {none} = {none}) (x : AllLabels A) : readInner g x ≠ none := by
  let m : WMap A (wreathApex n) := ⟨constantActivePointedMap A.1,g⟩
  intro he
  have ht : some (allLabelsEquiv A x) ∈ (totalMapOf m).toFun ⁻¹' {none} := by
    change (totalMapOf m).toFun (some (allLabelsEquiv A x)) = none
    rw [totalMapOf_some_some m _ soleOuterIdx rfl]
    have hh : readInner g ((allLabelsEquiv A).symm (allLabelsEquiv A x)) = none := by
      rw [Equiv.symm_apply_apply]; exact he
    exact congrArg (Option.map (fun b ↦ allLabelsEquiv (wreathApex n) ⟨soleOuterIdx,b⟩)) hh
  rw [show (totalMapOf m).toFun ⁻¹' {none} = {none} from h] at ht
  exact Option.some_ne_none _ ht

theorem outputActive_bijective (A : WObj.{u}) (n : ℕ) :
    Function.Bijective (outputActive (A := A) (n := n)) := by
  constructor
  · intro f g h
    have e := congrArg Subtype.val h
    have eg : (outputShape f).2 = (outputShape g).2 := eq_of_heq (Sigma.mk.inj e).2
    funext x
    exact Option.some.inj (congrArg (fun a : Inner A n ↦ readInner a x) eg)
  · rintro ⟨⟨a,g⟩,ha,hg⟩
    have e : a = constantActivePointedMap A.1 := activePointedMap_eq_constant a ha
    subst a
    let f : OutputFn A n := fun x ↦ (readInner g x).get (Option.ne_none_iff_isSome.mp
      (inner_ne_none g hg x))
    refine ⟨f, Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))⟩
    change (outputShape f).2 = g
    funext j i
    have ej : j = soleOuterIdx := Subsingleton.elim _ _
    subst j
    apply Pointed.Hom.ext
    funext s
    cases s with
    | none => exact (g soleOuterIdx i).map_point.symm
    | some y => exact Option.some_get _

def outputEquiv (A : WObj.{u}) (n : ℕ) :
    OutputFn A n ≃ ActiveWreathMap A (wreathApex n) :=
  Equiv.ofBijective _ (outputActive_bijective A n)


def reindexSummands {I J : Type u} (e : I ≃ J) (B : J → Type u) [∀ j, TopologicalSpace (B j)] :
    (Σ i, B (e i)) ≃ₜ Sigma B where
  toEquiv := Equiv.sigmaCongrLeft e
  continuous_toFun := continuous_sigma fun _ ↦ continuous_sigmaMk
  continuous_invFun := by
    apply continuous_sigma
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    have h : (fun x : B (e i) ↦ (Equiv.sigmaCongrLeft (β := B) e).symm ⟨e i,x⟩) =
        (fun x ↦ (⟨i,x⟩ : Σ a, B (e a))) :=
      funext fun x ↦ (Equiv.sigmaCongrLeft (β := B) e).symm_apply_apply ⟨i,x⟩
    exact h.symm ▸ (@continuous_sigmaMk I (fun a ↦ B (e a)) (fun _ ↦ inferInstance) i)

abbrev HorizontalSum (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) (c : ComponentChoice A p) :=
  Σ m : ActiveWreathMap A (wreathApex n), HorizontalChart k p m c

def regroupHorizontalSum (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) :
    HorizontalSum k n (regroupWreathObject A p c) p (regroupComponent p) ≃ₜ
      HorizontalSum k n A p c :=
  let e : OutputFn (regroupWreathObject A p c) n ≃ OutputFn A n :=
    Equiv.arrowCongr (regroupLabels A p c).symm (Equiv.refl _)
  (reindexSummands (outputEquiv (regroupWreathObject A p c) n)
    (fun m ↦ HorizontalChart k p m (regroupComponent p))).symm.trans
    ((sigmaStratumHomeomorph fun f ↦ regroupHorizontal p c f k).trans
      (reindexSummands (e.trans (outputEquiv A n)) (fun m ↦ HorizontalChart k p m c)))

end
end RegroupActiveSection

section RegroupPointSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
abbrev WreathPointFiber (f : OuterRect (idx A.1) p) :=
  {x : WreathRectPiece k A (wreathApex n) p // wreathForgetInnerOrdinary k n A p x = f}

def pointHorizontal (c : ComponentChoice A p) (f : OuterRect (idx A.1) p)
    (hf : outerRectComponent p f = c) :
    WreathPointFiber k n A p f ≃ₜ HorizontalSum k n A p c :=
  let e := wreathForgetInnerProduct k n A p c
  let z : OuterFiber A p c := ⟨f,hf⟩
  let i (x : WreathPointFiber k n A p f) :
      {x : WreathRectPiece k A (wreathApex n) p //
        outerRectComponent p (wreathForgetInnerOrdinary k n A p x) = c} :=
    ⟨x.val,(congrArg (outerRectComponent p) x.property).trans hf⟩
  have hi : Continuous i := Continuous.subtype_mk continuous_subtype_val _
  have h (y : HorizontalSum k n A p c) :
      wreathForgetInnerOrdinary k n A p (e.symm (z,y)).val = f :=
    congrArg (fun a ↦ a.1.val) (e.apply_symm_apply (z,y))
  { toFun := fun x ↦ (e (i x)).2
    invFun := fun y ↦ ⟨(e.symm (z,y)).val,h y⟩
    left_inv := by
      intro x
      have hx : (e (i x)).1 = z := Subtype.ext x.property
      apply Subtype.ext
      change (e.symm (z,(e (i x)).2)).val = (i x).val
      rw [← hx, Prod.mk.eta, e.symm_apply_apply]
    right_inv := by
      intro y
      exact congrArg Prod.snd (e.apply_symm_apply (z,y))
    continuous_toFun := continuous_snd.comp (e.continuous.comp hi)
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_const.prodMk continuous_id)) }

def regroupPointFiber (f : OuterRect (idx A.1) p) :
    WreathPointFiber k n (regroupWreathObject A p (outerRectComponent p f)) p (regroupOuterRect p) ≃ₜ
    WreathPointFiber k n A p f :=
  (pointHorizontal k n _ p _ _ (outerRectComponent_regroupOuterRect p)).trans
    ((regroupHorizontalSum k n A p (outerRectComponent p f)).trans
      (pointHorizontal k n A p _ f rfl).symm)

end
end RegroupPointSection

section RegroupUnitMapSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) (c : ComponentChoice A p)
local notation "L" => regroupWreathObject A p c

def unitOuter : A.1 ⟶ intervalComponentApex p :=
  ⟨fun x ↦ x.map fun i ↦ intervalComponentLabel p (c i),rfl⟩

theorem unitOuter_active : (unitOuter A p c).toFun ⁻¹' {none} = {none} := by
  ext s
  cases s
  · exact iff_of_true rfl rfl
  · exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)

theorem unitOuter_component {j} (i : fiber (unitOuter A p c) j) : c i.1 = regroupComponent p j := by
  have h : intervalComponentLabel p (c i.1) = j := Option.some.inj i.2
  exact (intervalComponentLabel p).eq_symm_apply.mpr h

def unitInnerLabel (j) (i : fiber (unitOuter A p c) j) (x : idx (A.2 i.1)) : idx (L.2 j) :=
  regroupWreathLabelEquiv A p c j ⟨allLabelsEquiv A ⟨i.1,x⟩,by
    change intervalComponentLabel p (c ((allLabelsEquiv A).symm
      (allLabelsEquiv A ⟨i.1,x⟩)).1) = j
    rw [Equiv.symm_apply_apply]
    exact Option.some.inj i.2⟩

theorem unitInnerLabel_pair (j) (i : fiber (unitOuter A p c) j) (x : idx (A.2 i.1)) :
    (⟨j,unitInnerLabel A p c j i x⟩ : AllLabels L) = regroupLabels A p c ⟨i.1,x⟩ := by
  let z := allLabelsEquiv A ⟨i.1,x⟩
  have e : intervalComponentLabel p (c (totalOuterIndex A z)) = j :=
    by
      change intervalComponentLabel p (c ((allLabelsEquiv A).symm (allLabelsEquiv A ⟨i.1,x⟩)).1) = j
      rw [Equiv.symm_apply_apply]
      exact Option.some.inj i.2
  change (⟨j,regroupWreathLabelEquiv A p c j ⟨z,e⟩⟩ : AllLabels L) = _
  exact congrArg (Equiv.sigmaCongrRight (regroupWreathLabelEquiv A p c))
    ((Equiv.sigmaFiberEquiv (fun t ↦ intervalComponentLabel p (c (totalOuterIndex A t)))).symm_apply_apply
      ⟨j,⟨z,e⟩⟩).symm

def unitShape : WMap A L :=
  ⟨unitOuter A p c, fun j i ↦ ⟨fun s ↦ s.map (unitInnerLabel A p c j i),rfl⟩⟩

def unitTotalEquiv : idx (totalObj A) ≃ idx (totalObj L) :=
  (allLabelsEquiv A).symm.trans ((regroupLabels A p c).trans (allLabelsEquiv L))

theorem unitTotal_some (z : idx (totalObj A)) :
    (totalMapOf (unitShape A p c)).toFun (some z) = some (unitTotalEquiv A p c z) := by
  let j := intervalComponentLabel p (c (totalOuterIndex A z))
  rw [totalMapOf_some_some (unitShape A p c) z j rfl]
  exact congrArg (fun x ↦ some (allLabelsEquiv L x))
    (unitInnerLabel_pair A p c j ⟨totalOuterIndex A z,rfl⟩ ((allLabelsEquiv A).symm z).2)

theorem unitTotal_iso : IsIso (totalMapOf (unitShape A p c)) := by
  refine ⟨⟨⟨fun x ↦ x.map (unitTotalEquiv A p c).symm,rfl⟩,?_,?_⟩⟩
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some z =>
      change Option.map _ ((totalMapOf (unitShape A p c)).toFun (some z)) = some z
      rw [unitTotal_some,Option.map_some,Equiv.symm_apply_apply]
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some z =>
      change (totalMapOf (unitShape A p c)).toFun (some ((unitTotalEquiv A p c).symm z)) = some z
      rw [unitTotal_some,Equiv.apply_symm_apply]

end
end RegroupUnitMapSection

section RegroupUnitSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) (c : ComponentChoice A p)

def unitInnerRect (k : ℕ) (j) (i : fiber (unitOuter A p c) j) (b) :
    Rect k (fiber ((unitShape A p c).2 j i) b) := by
  refine ⟨fun _ _ ↦ (1,0), fun _ _ ↦ by norm_num, ?_⟩
  rintro ⟨x,a⟩ ⟨y,d⟩ h
  have he : unitInnerLabel A p c j i a.1 = unitInnerLabel A p c j i d.1 :=
    Option.some.inj (a.2.trans d.2.symm)
  have e := (regroupWreathLabelEquiv A p c j).injective he
  have ea : (⟨i.1,a.1⟩ : AllLabels A) = ⟨i.1,d.1⟩ :=
    (allLabelsEquiv A).injective (congrArg Subtype.val e)
  refine Prod.ext ?_ (Subtype.ext (eq_of_heq (Sigma.mk.inj ea).2))
  funext r
  apply Subtype.ext
  have hr : 1 * (x r).val + 0 = 1 * (y r).val + 0 := congrFun h r
  rwa [one_mul, one_mul, add_zero, add_zero] at hr

variable (f : OuterRect (idx A.1) p)
local notation "C" => outerRectComponent p f

def normBox (j : idx (intervalComponentApex p)) (i : idx A.1) (r : Fin 1) :=
  ((f.1.1 i r).1 / regroupIntervalScale p j,
   ((f.1.1 i r).2 - regroupIntervalCenter p j) / regroupIntervalScale p j)

theorem normBox_comp (j : idx (intervalComponentApex p)) (i : idx A.1) (r : Fin 1) :
    (regroupIntervalScale p j * (normBox A p f j i r).1,
     regroupIntervalScale p j * (normBox A p f j i r).2 + regroupIntervalCenter p j) = f.1.1 i r := by
  have h := (regroupIntervalScale_pos p j).ne'
  unfold normBox
  dsimp only
  rw [mul_div_cancel₀ _ h, mul_div_cancel₀ _ h, sub_add_cancel]

def unitOuterRect (j) : Rect 1 (fiber (unitOuter A p C) j) := by
  refine ⟨fun i ↦ normBox A p f j i.1, ?_, ?_⟩
  · intro i r
    have h := (outerRectFiberChart p C ⟨f,rfl⟩).2.1 i.1 r
    change 0 < (f.1.1 i.1 r).1 ∧ Clo p C i.1 ≤ (f.1.1 i.1 r).2 - (f.1.1 i.1 r).1 ∧
      (f.1.1 i.1 r).2 + (f.1.1 i.1 r).1 ≤ Chi p C i.1 at h
    unfold Clo Chi at h
    rw [unitOuter_component A p C i] at h
    have hs := regroupIntervalScale_pos p j
    refine ⟨div_pos h.1 hs, ?_, ?_⟩
    · unfold normBox
      dsimp only
      rw [← sub_div, le_div_iff₀ hs]
      unfold regroupIntervalScale regroupIntervalCenter
      linarith [h.2.1]
    · unfold normBox
      dsimp only
      rw [← add_div, div_le_iff₀ hs]
      unfold regroupIntervalScale regroupIntervalCenter
      linarith [h.2.2]
  · rintro ⟨x,i⟩ ⟨y,l⟩ he
    have h : (x,i.val) = (y,l.val) := by
      apply f.1.2.2
      funext r
      change (f.1.1 i.val r).1 * (x r).val + (f.1.1 i.val r).2 =
        (f.1.1 l.val r).1 * (y r).val + (f.1.1 l.val r).2
      rw [← normBox_comp A p f j i.val r, ← normBox_comp A p f j l.val r]
      dsimp only
      have hr : (normBox A p f j i.val r).1 * (x r).val + (normBox A p f j i.val r).2 =
        (normBox A p f j l.val r).1 * (y r).val + (normBox A p f j l.val r).2 := congrFun he r
      rw [mul_assoc, mul_assoc, ← add_assoc, ← add_assoc, ← mul_add, ← mul_add, hr]
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)

def regroupUnit (k : ℕ) : WHomType k A (regroupWreathObject A p C) :=
  ⟨unitShape A p C, unitOuterRect A p f, unitInnerRect A p C k⟩

end
end RegroupUnitSection

section RegroupCompositionSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {k n : ℕ} {A : WObj.{u}} (p : IntervalPartitionPoset.{u})
    (f : OuterRect (idx A.1) p)
local notation "C" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C

def chartHom {B : WObj.{u}} {c : ComponentChoice B p} (r : OuterRect (idx B.1) p)
    (hr : outerRectComponent p r = c) (g : OutputFn B n)
    (h : HorizontalChart k p (outputActive g) c) : WHomType k B (wreathApex n) :=
  ((pointHorizontal k n B p c r hr).symm ⟨outputActive g,h⟩).1.1

def boxAt {B : WObj.{u}} {c : ComponentChoice B p} {g : OutputFn B n}
    (h : HorizontalChart k p (outputActive g) c) (b : idx (FinitePointed.obj.{u} n))
    (x : {x // g x = b}) (r : Fin k) :=
  ((h b).1 ⟨x.1.1,rfl⟩).1 ⟨x.1.2,congrArg some x.2⟩ r

set_option maxHeartbeats 2000000 in
theorem unit_chart_comp (g : OutputFn L n) (h : HorizontalChart k p (outputActive g) (regroupComponent p)) :
    wComp k (regroupUnit A p f k, chartHom p (regroupOuterRect p)
      (outerRectComponent_regroupOuterRect p) g h) =
    chartHom p f rfl (regroupOutput p C g) (regroupHorizontal p C g k h) := by
  have ho : unitOuter A p C ≫ constantActivePointedMap (intervalComponentApex p) =
      constantActivePointedMap A.1 := by
    apply Pointed.Hom.ext
    funext s
    cases s <;> rfl
  refine wHomType_ext _ _ ho (homType_ext ho ?_) ?_
  · intro j i r
    have ej : j = soleOuterIdx := Subsingleton.elim _ _
    subst j
    exact normBox_comp A p f (intervalComponentLabel p (C i.1)) i.1 r
  · intro j i
    have ej : j = soleOuterIdx := Subsingleton.elim _ _
    subst j
    let a := intervalComponentLabel p (C i.1)
    let t : fiber (unitOuter A p C) a := ⟨i.1,rfl⟩
    have hm : (unitShape A p C).2 a t ≫ (outputShape g).2 soleOuterIdx ⟨a,rfl⟩ =
        (outputShape (regroupOutput p C g)).2 soleOuterIdx i := by
      apply Pointed.Hom.ext
      funext s
      cases s with
      | none => rfl
      | some x => exact congrArg (fun z ↦ some (g z)) (unitInnerLabel_pair A p C a t x)
    refine homType_ext hm ?_
    intro b x r
    let z : AllLabels A := ⟨i.1,x.1⟩
    have hz : g (regroupLabels A p C z) = b := Option.some.inj x.2
    have he : (⟨a,unitInnerLabel A p C a t x.1⟩ : AllLabels L) = regroupLabels A p C z :=
      unitInnerLabel_pair A p C a t x.1
    let y : {y // g y = b} := ⟨_, (congrArg g he).trans hz⟩
    let d := boxAt p h b y r
    change (d.1 * 1, d.1 * 0 + d.2) = boxAt p h b ⟨_,hz⟩ r
    rw [mul_one,mul_zero,zero_add,Prod.mk.eta]
    exact congrArg (fun w ↦ boxAt p h b w r) (Subtype.ext he)

end
end RegroupCompositionSection

section RegroupRestrictionSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (f : OuterRect (idx A.1) p)
local notation "C" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C

theorem regroupHorizontalSum_apply (g : OutputFn L n)
    (h : HorizontalChart k p (outputActive g) (regroupComponent p)) :
    regroupHorizontalSum k n A p C ⟨outputActive g,h⟩ =
      ⟨outputActive (regroupOutput p C g),regroupHorizontal p C g k h⟩ := by
  let e := reindexSummands (outputEquiv L n) (fun m ↦ HorizontalChart k p m (regroupComponent p))
  have he : e.symm ⟨outputActive g,h⟩ = ⟨g,h⟩ := e.symm_apply_apply ⟨g,h⟩
  exact congrArg (fun z : Σ g : OutputFn L n, HorizontalChart k p (outputActive g) (regroupComponent p) ↦
    (⟨outputActive (regroupOutput p C z.1),regroupHorizontal p C z.1 k z.2⟩ : HorizontalSum k n A p C)) he

theorem regroupPointFiber_apply (y : WreathPointFiber k n L p (regroupOuterRect p)) :
    (regroupPointFiber k n A p f y).1.1 = wComp k (regroupUnit A p f k,y.1.1) := by
  let e := pointHorizontal k n L p (regroupComponent p) (regroupOuterRect p)
    (outerRectComponent_regroupOuterRect p)
  obtain ⟨⟨m,h⟩,rfl⟩ := e.symm.surjective y
  obtain ⟨g,rfl⟩ := outputActive_bijective L n |>.surjective m
  change ((pointHorizontal k n A p C f rfl).symm
    (regroupHorizontalSum k n A p C (e (e.symm ⟨outputActive g,h⟩)))).1.1 = _
  rw [e.apply_symm_apply,regroupHorizontalSum_apply]
  exact (unit_chart_comp p f g h).symm

theorem exists_strict_regroup (x : WreathPointFiber k n A p f) :
    ∃! y : WreathPointFiber k n L p (regroupOuterRect p),
      wComp k (regroupUnit A p f k,y.1.1) = x.1.1 := by
  let e := regroupPointFiber k n A p f
  refine ⟨e.symm x, ?_, ?_⟩
  · refine (regroupPointFiber_apply k n A p f (e.symm x)).symm.trans ?_
    exact congrArg (fun z ↦ z.1.1) (e.apply_symm_apply x)
  · intro y hy
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (Subtype.ext ((regroupPointFiber_apply k n A p f y).trans hy))

end
end RegroupRestrictionSection

section RegroupTotalEdgeSection
open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Limits Opposite SSet
open HASpec.WreathOvercategoryEquivSpec
open scoped Simplicial
noncomputable section

theorem valueData_injective (C : TopologicalCategory.{u,u}) (F : TopPresheaf C) :
    Function.Injective (fun z : Σ a : C, (F.obj a).obj ↦ valueData C F z.1 z.2) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have e : a = b := Option.some.inj (congrArg Sigma.fst h)
  subst b
  exact congrArg (Sigma.mk a) (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)

variable (k n : ℕ) (p : IntervalPartitionPoset.{u})
abbrev WreathTotal := TotalAt (W₀ k) (wreathIntervalPresheaf k n p)
local notation "T" => wreathIntervalPresheaf k n p
local notation "R" => wreathOuterPresheaf k p
local notation "χ" => overOfPresheafMap (wreathForgetInner k n p)

theorem target_in_X (z : (Δ[0] : SSet.{u}) ⟶ WreathTotal k n p)
    (A : WObj.{u}) (y : WreathRectPiece k A (wreathApex n) p)
    (hz : coneData (W₀ k) T z = valueData (W₀ k) T A y)
    (hy : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n A p y))) :
    componentBijectiveVertex k p (SSet.yonedaEquiv (z ≫ χ)) := by
  let w := SSet.yonedaEquiv (z ≫ χ)
  let y' := cgUnderlyingMap ((wreathForgetInner k n p).app A) y
  have he : coneData (W₀ k) R (SSet.yonedaEquiv.symm w) = valueData (W₀ k) R A y' := by
    unfold w
    rw [Equiv.symm_apply_apply,coneData_map,hz]
    rfl
  have he' := (coneData_vertex (W₀ k) R w).symm.trans he
  let P (x : Σ a : W₀ k, ((wreathOuterPresheaf k p).obj a).obj) := Function.Bijective (outerComponentChoice p x.2)
  have eq : (⟨presheafTotalVertexBase (W₀ k) R w,presheafTotalVertexValue (W₀ k) R w⟩ :
      Σ a : W₀ k, ((wreathOuterPresheaf k p).obj a).obj) = ⟨A,y'⟩ := valueData_injective (W₀ k) R he'
  apply (congrArg P eq).mpr
  change Function.Bijective (outerRectComponent p (wreathOuterValueChart k A p y'))
  erw [wreathForgetInner_chart]
  exact hy

set_option maxHeartbeats 2000000 in
theorem exists_regroupTotalEdge (z : (WreathTotal k n p) _⦋0⦌) :
    ∃ s : (Δ[1] : SSet.{u}) ⟶ WreathTotal k n p,
      SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ s = SSet.yonedaEquiv.symm z ∧
      componentBijectiveVertex k p (SSet.yonedaEquiv
        ((SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ s) ≫ χ)) := by
  let A : WObj.{u} := presheafTotalVertexBase (W₀ k) T z
  let x : WreathRectPiece k A (wreathApex n) p := presheafTotalVertexValue (W₀ k) T z
  let f := wreathForgetInnerOrdinary k n A p x
  let c := outerRectComponent p f
  let B := regroupWreathObject A p c
  let v : ((show W₀ k from A) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show W₀ k from B)).obj :=
    ⟨regroupUnit A p f k,unitOuter_active A p c,unitTotal_iso A p c⟩
  obtain ⟨y,hy,_⟩ := exists_strict_regroup k n A p f ⟨x,rfl⟩
  obtain ⟨s,hs⟩ := exists_strictTotalEdge (W₀ k) T (a := A) (b := B) v y.1
  obtain ⟨h₁,h₀⟩ := strictTotalEdge_faces (W₀ k) T (a := A) (b := B) v y.1 s hs
  refine ⟨s,coneData_injective (W₀ k) T ?_,target_in_X k n p _ B y.1 h₀ ?_⟩
  · rw [h₁,coneData_vertex]
    exact congrArg (valueData (W₀ k) T A) (Subtype.ext hy)
  · rw [y.property]
    exact outerRectComponent_regroupOuterRect_bijective p

end
end RegroupTotalEdgeSection

section IntervalPostcompSection
open HigherAlgebra.Topology ContinuousMap
noncomputable section
abbrev IntervalBox (a b : ℝ) := {d : ℝ × ℝ // 0 < d.1 ∧ a ≤ d.2 - d.1 ∧ d.2 + d.1 ≤ b}
abbrev IntervalFamily (S : Type u) (a b : ℝ) :=
  GraphRect 1 (fun (_ : S) _ ↦ a) (fun _ _ ↦ b) (· ≠ ·)
variable (S : Type u) {a b : ℝ}

def intervalAction (d : IntervalBox a b) (x : IntervalFamily S (-1) 1) :
    IntervalFamily S a b := by
  refine ⟨fun i r ↦ (d.1.1 * (x.1 i r).1, d.1.1 * (x.1 i r).2 + d.1.2),?_,?_⟩
  · intro i r
    have hx := x.2.1 i r
    refine ⟨mul_pos d.2.1 hx.1,?_,?_⟩
    · dsimp only
      linarith [d.2.2.1,mul_le_mul_of_nonneg_left hx.2.1 d.2.1.le]
    · dsimp only
      linarith [d.2.2.2,mul_le_mul_of_nonneg_left hx.2.2 d.2.1.le]
  · intro i j hij
    obtain ⟨r,h⟩ := x.2.2 i j hij
    refine ⟨r,?_⟩
    dsimp only
    rcases h with h|h
    · left; linarith [mul_le_mul_of_nonneg_left h d.2.1.le]
    · right; linarith [mul_le_mul_of_nonneg_left h d.2.1.le]

theorem continuous_intervalAction :
    Continuous (fun z : IntervalBox a b × IntervalFamily S (-1) 1 ↦ intervalAction S z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro r
  exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_fst.comp ((continuous_apply r).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_snd))))).prodMk
    (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_snd.comp ((continuous_apply r).comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd))))).add
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))

def intervalActionOnto (d : IntervalBox a b) (hl : a = d.1.2 - d.1.1) (hr : b = d.1.2 + d.1.1) :
    IntervalFamily S (-1) 1 ≃ₜ IntervalFamily S a b where
  toFun := intervalAction S d
  invFun x := by
    refine ⟨fun i r ↦ ((x.1 i r).1 / d.1.1, ((x.1 i r).2 - d.1.2) / d.1.1),?_,?_⟩
    · intro i r
      have hx := x.2.1 i r
      refine ⟨div_pos hx.1 d.2.1,?_,?_⟩
      · dsimp only
        rw [← sub_div,le_div_iff₀ d.2.1]
        linarith [hx.2.1]
      · dsimp only
        rw [← add_div,div_le_iff₀ d.2.1]
        linarith [hx.2.2]
    · intro i j hij
      obtain ⟨r,h⟩ := x.2.2 i j hij
      refine ⟨r,?_⟩
      dsimp only
      rw [← add_div,← sub_div,← add_div,← sub_div,div_le_div_iff_of_pos_right d.2.1,
        div_le_div_iff_of_pos_right d.2.1]
      rcases h with h|h
      · left; linarith
      · right; linarith
  left_inv x := by
    apply Subtype.ext
    funext i r
    change (d.1.1 * (x.1 i r).1 / d.1.1, (d.1.1 * (x.1 i r).2 + d.1.2 - d.1.2) / d.1.1) = _
    rw [add_sub_cancel_right,mul_div_cancel_left₀ _ d.2.1.ne',mul_div_cancel_left₀ _ d.2.1.ne']
  right_inv x := by
    apply Subtype.ext
    funext i r
    change (d.1.1 * ((x.1 i r).1 / d.1.1),d.1.1 * (((x.1 i r).2 - d.1.2) / d.1.1) + d.1.2) = _
    rw [mul_div_cancel₀ _ d.2.1.ne',mul_div_cancel₀ _ d.2.1.ne',sub_add_cancel]
  continuous_toFun := (continuous_intervalAction S).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro r
    have h : Continuous (fun x : IntervalFamily S a b ↦ x.1 i r) :=
      (continuous_apply r).comp ((continuous_apply i).comp continuous_subtype_val)
    exact (h.fst.div_const _).prodMk ((h.snd.sub continuous_const).div_const _)

theorem intervalAction_equiv (hab : a < b) (d : IntervalBox a b) :
    ∃ e : IntervalFamily S (-1) 1 ≃ₕ IntervalFamily S a b,
      ∀ x, e x = intervalAction S d x := by
  let m : IntervalBox a b := ⟨((b-a)/2,(a+b)/2),by dsimp; constructor <;> [linarith; constructor <;> linarith]⟩
  let e := (intervalActionOnto S m (by dsimp [m]; ring) (by dsimp [m]; ring)).toHomotopyEquiv
  let g : C(IntervalFamily S (-1) 1, IntervalFamily S a b) :=
    ⟨intervalAction S d,(continuous_intervalAction S).comp (continuous_const.prodMk continuous_id)⟩
  let : ContractibleSpace (IntervalBox a b) := contractibleSpace_singleIntervalRect hab
  let γ := PathConnectedSpace.somePath d m
  have h : g.Homotopic e.toFun := by
    refine ⟨{ toFun := fun z ↦ intervalAction S (γ z.1) z.2
              continuous_toFun := (continuous_intervalAction S).comp
                ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro x
      rw [γ.source]
      rfl
    · intro x
      rw [γ.target]
      rfl
  exact ⟨⟨g,e.invFun,((Homotopic.refl _).comp h).trans e.left_inv,
    (h.comp (Homotopic.refl _)).trans e.right_inv⟩,fun _ ↦ rfl⟩

end
end IntervalPostcompSection

section OuterGroupChartSection
open HigherAlgebra.Topology ContinuousMap
noncomputable section
variable {S J : Type u} (p : IntervalPartitionPoset.{u}) (c : J ≃ ConnectedComponents ↥p.down.carrier.1)
  (α : S → J)

abbrev CompGroup (j : J) := IntervalFamily {i // α i = j} (Clo p c j) (Chi p c j)
abbrev ByGroup := GraphRect 1 (fun i _ ↦ Clo p c (α i)) (fun i _ ↦ Chi p c (α i)) (· ≠ ·)

private theorem separated_groups {i j : J} (h : i ≠ j) :
    Chi p c i ≤ Clo p c j ∨ Chi p c j ≤ Clo p c i := by
  by_contra! hn
  have hi : Clo p c i < Chi p c i := (componentBounds p.down.carrier (c i)).2.2.1
  have hj : Clo p c j < Chi p c j := (componentBounds p.down.carrier (c j)).2.2.1
  have hp : max (Clo p c i) (Clo p c j) < min (Chi p c i) (Chi p c j) :=
    max_lt (lt_min hi hn.2) (lt_min hn.1 hj)
  obtain ⟨t,ht,hu⟩ := exists_between hp
  obtain ⟨_,e⟩ := (componentBounds_mem_iff (c i) t).mp
    ⟨(le_max_left _ _).trans_lt ht,hu.trans_le (min_le_left _ _)⟩
  obtain ⟨_,e'⟩ := (componentBounds_mem_iff (c j) t).mp
    ⟨(le_max_right _ _).trans_lt ht,hu.trans_le (min_le_right _ _)⟩
  exact h (c.injective (e.symm.trans e'))

def outerByGroup : ByGroup p c α ≃ₜ ∀ j, CompGroup p c α j where
  toFun x j := ⟨fun i ↦ x.1 i.1, fun i r ↦ by
    have h := x.2.1 i.val r
    change 0 < _ ∧ Clo p c (α i.val) ≤ _ ∧ _ ≤ Chi p c (α i.val) at h
    rw [i.property] at h
    exact h,fun i l h ↦ x.2.2 i.1 l.1 (fun e ↦ h (Subtype.ext e))⟩
  invFun x := by
    refine ⟨fun i ↦ (x (α i)).1 ⟨i,rfl⟩, fun i ↦ (x (α i)).2.1 ⟨i,rfl⟩, ?_⟩
    intro i l hil
    by_cases h : α i = α l
    · have aux (j : J) (hj : α l = j) :
          (x j).1 ⟨l,hj⟩ = (x (α l)).1 ⟨l,rfl⟩ := by subst j; rfl
      dsimp only
      rw [← aux (α i) h.symm]
      exact (x (α i)).2.2 ⟨i,rfl⟩ ⟨l,h.symm⟩ (fun e ↦ hil (congrArg Subtype.val e))
    · refine ⟨0,?_⟩
      have hi := (x (α i)).2.1 ⟨i,rfl⟩ 0
      have hl := (x (α l)).2.1 ⟨l,rfl⟩ 0
      exact (separated_groups p c h).imp
        (fun e ↦ hi.2.2.trans (e.trans hl.2.1)) (fun e ↦ hl.2.2.trans (e.trans hi.2.1))
  left_inv _ := Subtype.ext rfl
  right_inv x := by
    funext j
    apply Subtype.ext
    funext i
    rcases i with ⟨i,rfl⟩
    rfl
  continuous_toFun := by
    apply continuous_pi
    intro j
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply i.val).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (⟨i,rfl⟩ : {l // α l = α i})).comp
      (continuous_subtype_val.comp (continuous_apply (α i)))


theorem outerPostcomposition_equiv (g : OuterRect J p) (hg : outerRectComponent p g = c) :
    ∃ e : (∀ j : J, RectilinearEmbedding 1 {i // α i = j}) ≃ₕ
        {f : OuterRect S p // outerRectComponent p f = c ∘ α},
      ∀ x i r, (e x).1.1.1 i r =
        ((g.1.1 (α i) 0).1 * ((x (α i)).1 ⟨i,rfl⟩ r).1,
         (g.1.1 (α i) 0).1 * ((x (α i)).1 ⟨i,rfl⟩ r).2 + (g.1.1 (α i) 0).2) := by
  let d (j : J) : IntervalBox (Clo p c j) (Chi p c j) :=
    ⟨g.1.1 j 0,(outerRectFiberChart p c ⟨g,hg⟩).2.1 j 0⟩
  let h (j : J) := intervalAction_equiv {i // α i = j}
    (componentBounds p.down.carrier (c j)).2.2.1 (d j)
  let e (j : J) := (ambientRectToGraph 1 {i // α i = j}).toHomotopyEquiv.trans (h j).choose
  refine ⟨(HomotopyEquiv.piCongrRight e).trans
    ((outerByGroup p c α).symm.toHomotopyEquiv.trans
      (outerRectFiberChart p (c ∘ α)).symm.toHomotopyEquiv),?_⟩
  intro x i r
  let j := α i
  let y := ambientRectToGraph 1 {l // α l = j} (x j)
  exact congrArg (fun z : CompGroup p c α j ↦ z.1 ⟨i,rfl⟩ r) ((h j).choose_spec y)

end
end OuterGroupChartSection

section OuterWCompSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
  (α : A.1 ⟶ B.1) (ha : α.toFun ⁻¹' {none} = {none})
abbrev outerTarget {M N : FinitePointed.{u}} (β : M ⟶ N)
    (hb : β.toFun ⁻¹' {none} = {none}) (i : idx M) := (activeLabelTarget β hb i).val

private def changeFiber {I : Type u} (P Q : I → Prop) (h : P = Q) :
    Rect 1 (Subtype P) ≃ₜ Rect 1 (Subtype Q) := by
  subst Q
  exact Homeomorph.refl _

def outerActiveFiber {M N : FinitePointed.{u}} (β : M ⟶ N)
    (hb : β.toFun ⁻¹' {none} = {none}) (j : idx N) :
    Rect 1 (fiber β j) ≃ₜ RectilinearEmbedding 1 {i // outerTarget β hb i = j} := by
  refine changeFiber (fun i ↦ β.toFun (some i) = some j) (fun i ↦ outerTarget β hb i = j) ?_
  funext i
  exact propext (by rw [(activeLabelTarget β hb i).2]; exact ⟨Option.some.inj,congrArg some⟩)

theorem outerActiveFiber_eval {M N : FinitePointed.{u}} (β : M ⟶ N)
    (hb : β.toFun ⁻¹' {none} = {none}) (i : idx M)
    (x : Rect 1 (fiber β (outerTarget β hb i))) :
    (outerActiveFiber β hb _ x).1 ⟨i,rfl⟩ = x.1 ⟨i,(activeLabelTarget β hb i).2⟩ := by
  have aux (P Q : idx M → Prop) (e : P = Q) (x : Rect 1 (Subtype P)) (hp : P i) (hq : Q i) :
      (changeFiber P Q e x).1 ⟨i,hq⟩ = x.1 ⟨i,hp⟩ := by
    subst Q
    rfl
  exact aux (fun i' ↦ β.toFun (some i') = some (outerTarget β hb i)) (fun t ↦ outerTarget β hb t = outerTarget β hb i) (funext fun j ↦ propext (by
    rw [(activeLabelTarget β hb j).2]; exact ⟨Option.some.inj,congrArg some⟩)) x (activeLabelTarget β hb i).2 rfl

theorem outerWComp_equiv (g : WreathRectPiece k B (wreathApex n) p)
    (hg : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p g))) :
    ∃ e : (∀ j, Rect 1 (fiber α j)) ≃ₕ
        OuterFiber A p (outerRectComponent p (wreathForgetInnerOrdinary k n B p g) ∘ outerTarget α ha),
      ∀ (v : WHomType k A B) (hv : v.1.1 = α)
        (w : WreathRectPiece k A (wreathApex n) p), w.1 = wComp k (v,g.1) →
        (e (hv ▸ v.2.1)).1 = wreathForgetInnerOrdinary k n A p w := by
  let r := wreathForgetInnerOrdinary k n B p g
  let c := Equiv.ofBijective (outerRectComponent p r) hg
  obtain ⟨e,he⟩ := outerPostcomposition_equiv p c (outerTarget α ha) r rfl
  refine ⟨(Homeomorph.piCongrRight (outerActiveFiber α ha)).toHomotopyEquiv.trans e,?_⟩
  rintro ⟨⟨β,m⟩,v,t⟩ hv ⟨w,hw⟩ h
  change β = α at hv
  subst β
  change w = _ at h
  subst w
  apply Subtype.ext
  apply Subtype.ext
  funext i l
  have el : l = 0 := Subsingleton.elim _ _
  subst l
  refine (he ((Homeomorph.piCongrRight (outerActiveFiber α ha)) v) i 0).trans ?_
  let j := outerTarget α ha i
  have hj := (activeLabelTarget α ha i).2
  let o : idx (FinitePointed.obj.{u} 1) := ⟨0⟩
  have hgo : g.1.1.1.toFun (some j) = some o :=
    (activeLabelTarget _ g.2.1.1 j).2.trans (congrArg some (Subsingleton.elim _ _))
  let q : fiber (α ≫ g.1.1.1) o := ⟨i, (congrArg g.1.1.1.toFun hj).trans hgo⟩
  have hmid : mid α g.1.1.1 q = ⟨⟨j,hgo⟩,⟨i,hj⟩⟩ := by
    unfold mid
    split
    · rename_i hnone; exact False.elim (Option.some_ne_none _ (hj.symm.trans hnone))
    · rename_i j' hj'
      have ej : j' = j := Option.some.inj (hj'.symm.trans hj)
      subst j'
      rfl
  let t' := (outerActiveFiber α ha j (v j)).1 ⟨i,rfl⟩ 0
  change ((r.1.1 j 0).1 * t'.1,(r.1.1 j 0).1 * t'.2 + (r.1.1 j 0).2) =
    (((g.1.2.1 o).1 (mid α g.1.1.1 q).1 0).1 * ((v (mid α g.1.1.1 q).1.1).1 (mid α g.1.1.1 q).2 0).1,
     ((g.1.2.1 o).1 (mid α g.1.1.1 q).1 0).1 * ((v (mid α g.1.1.1 q).1.1).1 (mid α g.1.1.1 q).2 0).2 +
       ((g.1.2.1 o).1 (mid α g.1.1.1 q).1 0).2)
  rw [hmid]
  unfold t' j
  rw [outerActiveFiber_eval]
  rfl
end
end OuterWCompSection

section HorizontalLabelsSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}}

def ordinaryIso {M N : FinitePointed.{u}} (f : M ⟶ N) (hf : IsIso f) : idx M ≃ idx N := by
  let g := inv f
  have hf' := FinitePointed.active_iso _ _ (asIso f)
  have hg' := FinitePointed.active_iso _ _ (asIso g)
  refine ⟨outerTarget f hf',outerTarget g hg',?_,?_⟩
  · intro i
    apply Option.some.inj
    refine (activeLabelTarget g hg' _).2.symm.trans ?_
    rw [show some (outerTarget f hf' i) = _ from (activeLabelTarget f hf' i).2.symm]
    exact congrArg (fun h : M ⟶ M ↦ h.toFun (some i)) (IsIso.hom_inv_id f)
  · intro i
    apply Option.some.inj
    refine (activeLabelTarget f hf' _).2.symm.trans ?_
    rw [show some (outerTarget g hg' i) = _ from (activeLabelTarget g hg' i).2.symm]
    exact congrArg (fun h : N ⟶ N ↦ h.toFun (some i)) (IsIso.inv_hom_id f)

abbrev WideShape (A B : WObj.{u}) :=
  {m : WMap A B // m.1.toFun ⁻¹' {none} = {none} ∧ IsIso (totalMapOf m)}

def shapeLabels (m : WideShape A B) : AllLabels A ≃ AllLabels B :=
  (allLabelsEquiv A).trans ((ordinaryIso (totalMapOf m.1) m.2.2).trans (allLabelsEquiv B).symm)

theorem shapeLabels_total (m : WideShape A B) (x : AllLabels A) :
    (totalMapOf m.1).toFun (some (allLabelsEquiv A x)) =
      some (allLabelsEquiv B (shapeLabels m x)) := by
  unfold shapeLabels
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  let : IsIso (totalMapOf m.1) := m.2.2
  exact (activeLabelTarget _ (FinitePointed.active_iso _ _ (asIso (totalMapOf m.1))) _).2

theorem shapeLabels_inner (m : WideShape A B) (j) (i : fiber m.1.1 j) (x : idx (A.2 i.1)) :
    ∃ y : idx (B.2 j), (m.1.2 j i).toFun (some x) = some y ∧
      shapeLabels m ⟨i.1,x⟩ = ⟨j,y⟩ := by
  let z := allLabelsEquiv A ⟨i.1,x⟩
  have h : (allLabelsEquiv A).symm z = ⟨i.1,x⟩ := Equiv.symm_apply_apply _ _
  have hj : m.1.1.toFun (some ((allLabelsEquiv A).symm z).1) = some j := by
    rw [h]
    exact i.2
  have he := (totalMapOf_some_some m.1 z j hj).symm.trans (shapeLabels_total m ⟨i.1,x⟩)
  change Option.map (fun b ↦ allLabelsEquiv B ⟨j,b⟩)
    ((m.1.2 j ⟨((allLabelsEquiv A).symm z).1,hj⟩).toFun (some ((allLabelsEquiv A).symm z).2)) =
      some (allLabelsEquiv B (shapeLabels m ⟨i.1,x⟩)) at he
  revert hj he
  rw [h]
  intro _ he
  cases e : (m.1.2 j i).toFun (some x) with
  | none =>
    change Option.map _ ((m.1.2 j i).toFun (some x)) = _ at he
    rw [e] at he
    contradiction
  | some y =>
    refine ⟨y,rfl,(allLabelsEquiv B).injective (Option.some.inj ?_)⟩
    exact he.symm.trans (congrArg (Option.map (fun b ↦ allLabelsEquiv B ⟨j,b⟩)) e)

theorem shapeLabels_outer (m : WideShape A B) (x : AllLabels A) :
    m.1.1.toFun (some x.1) = some (shapeLabels m x).1 := by
  let j := activeLabelTarget _ m.2.1 x.1
  obtain ⟨y,_,h⟩ := shapeLabels_inner m j.val ⟨x.1,j.2⟩ x.2
  exact j.2.trans (congrArg (fun z ↦ some z.1) h.symm)

abbrev LabelShape (A B : WObj.{u}) :=
  Σ α : {β : A.1 ⟶ B.1 // β.toFun ⁻¹' {none} = {none}},
    {e : AllLabels A ≃ AllLabels B // ∀ x, α.val.toFun (some x.1) = some (e x).1}

def labelShape (m : WideShape A B) : LabelShape A B :=
  ⟨⟨m.1.1,m.2.1⟩,shapeLabels m,shapeLabels_outer m⟩

theorem labelShape_injective : Function.Injective (labelShape (A := A) (B := B)) := by
  rintro ⟨⟨α,m⟩,h⟩ ⟨⟨β,l⟩,k⟩ e
  have he : α = β := congrArg (fun a ↦ a.1.1) e
  subst β
  have he' := congrArg (fun z : LabelShape A B ↦ z.2.val) e
  apply Subtype.ext
  refine Sigma.ext rfl (heq_of_eq ?_)
  change m = l
  funext j i
  apply Pointed.Hom.ext
  funext s
  cases s with
  | none => exact (m j i).map_point.trans (l j i).map_point.symm
  | some x =>
    obtain ⟨y,hy,hmy⟩ := shapeLabels_inner (A := A) (B := B) ⟨⟨α,m⟩,h⟩ j i x
    obtain ⟨z,hz,hlz⟩ := shapeLabels_inner (A := A) (B := B) ⟨⟨α,l⟩,k⟩ j i x
    have eyz : (⟨j,y⟩ : AllLabels B) = ⟨j,z⟩ :=
      hmy.symm.trans ((Equiv.congr_fun he' ⟨i.1,x⟩).trans hlz)
    exact hy.trans ((congrArg some (eq_of_heq (Sigma.mk.inj eyz).2)).trans hz.symm)

def labelInner (s : LabelShape A B) (j) (i : fiber s.1.1 j) (x : idx (A.2 i.1)) :
    idx (B.2 j) :=
  let h : (s.2.1 ⟨i.1,x⟩).1 = j := Option.some.inj ((s.2.2 ⟨i.1,x⟩).symm.trans i.2)
  h ▸ (s.2.1 ⟨i.1,x⟩).2

theorem labelInner_pair (s : LabelShape A B) (j) (i : fiber s.1.1 j) (x : idx (A.2 i.1)) :
    (⟨j,labelInner s j i x⟩ : AllLabels B) = s.2.1 ⟨i.1,x⟩ := by
  have aux (z : AllLabels B) (h : z.1 = j) :
      (⟨j,h ▸ z.2⟩ : AllLabels B) = z := by subst j; rfl
  exact aux _ (Option.some.inj ((s.2.2 ⟨i.1,x⟩).symm.trans i.2))

def shapeOfLabels (s : LabelShape A B) : WMap A B :=
  ⟨s.1.1,fun j i ↦ ⟨fun t ↦ t.map (labelInner s j i),rfl⟩⟩

def totalLabels (s : LabelShape A B) : idx (totalObj A) ≃ idx (totalObj B) :=
  (allLabelsEquiv A).symm.trans (s.2.1.trans (allLabelsEquiv B))

theorem totalLabels_some (s : LabelShape A B) (z : idx (totalObj A)) :
    (totalMapOf (shapeOfLabels s)).toFun (some z) = some (totalLabels s z) := by
  let x := (allLabelsEquiv A).symm z
  let j := (s.2.1 x).1
  rw [totalMapOf_some_some (shapeOfLabels s) z j (s.2.2 x)]
  exact congrArg (fun w ↦ some (allLabelsEquiv B w)) (labelInner_pair s j ⟨x.1,s.2.2 x⟩ x.2)

theorem totalLabels_iso (s : LabelShape A B) : IsIso (totalMapOf (shapeOfLabels s)) := by
  refine ⟨⟨⟨fun x ↦ x.map (totalLabels s).symm,rfl⟩,?_,?_⟩⟩
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some z =>
      change Option.map _ ((totalMapOf (shapeOfLabels s)).toFun (some z)) = some z
      rw [totalLabels_some,Option.map_some,Equiv.symm_apply_apply]
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some z =>
      change (totalMapOf (shapeOfLabels s)).toFun (some ((totalLabels s).symm z)) = some z
      rw [totalLabels_some,Equiv.apply_symm_apply]

def wideLabelEquiv (A B : WObj.{u}) : WideShape A B ≃ LabelShape A B :=
  Equiv.ofBijective labelShape ⟨labelShape_injective,by
    intro s
    let m : WideShape A B := ⟨shapeOfLabels s,s.1.2,totalLabels_iso s⟩
    refine ⟨m,Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
    change shapeLabels m = s.2.1
    ext x : 1
    apply (allLabelsEquiv B).injective
    apply Option.some.inj
    refine (shapeLabels_total m x).symm.trans ((totalLabels_some s _).trans ?_)
    unfold totalLabels
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl⟩

end
end HorizontalLabelsSection

section HorizontalBoxesSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} (m : WideShape A B)
abbrev WideInner (k : ℕ) :=
  ∀ (j : idx B.1) (i : fiber m.1.1 j) (b : idx (B.2 j)), Rect k (fiber (m.1.2 j i) b)
abbrev OneBox (k : ℕ) :=
  {d : Fin k → ℝ × ℝ // ∀ r, 0 < (d r).1 ∧ -1 ≤ (d r).2 - (d r).1 ∧ (d r).2 + (d r).1 ≤ 1}

theorem shapeLabels_at (j) (i : fiber m.1.1 j) (b) (x : fiber (m.1.2 j i) b) :
    shapeLabels m ⟨i.1,x.1⟩ = ⟨j,b⟩ := by
  obtain ⟨y,hy,he⟩ := shapeLabels_inner m j i x.1
  exact he.trans (congrArg (Sigma.mk j) (Option.some.inj (hy.symm.trans x.2)))

theorem inner_subsingleton (j) (i : fiber m.1.1 j) (b) :
    Subsingleton (fiber (m.1.2 j i) b) := by
  constructor
  intro x y
  have e := (shapeLabels m).injective ((shapeLabels_at m j i b x).trans (shapeLabels_at m j i b y).symm)
  exact Subtype.ext (eq_of_heq (Sigma.mk.inj e).2)

variable {k : ℕ}
def readBox (v : WideInner m k) (x : AllLabels A) : OneBox k :=
  let j := activeLabelTarget _ m.2.1 x.1
  let i : fiber m.1.1 j.val := ⟨x.1,j.2⟩
  let t := shapeLabels_inner m j.val i x.2
  let l : fiber (m.1.2 j.val i) t.choose := ⟨x.2,t.choose_spec.1⟩
  ⟨(v j.val i t.choose).1 l,(v j.val i t.choose).2.1 l⟩

theorem readBox_at (v : WideInner m k) (j) (i : fiber m.1.1 j) (b) (x : fiber (m.1.2 j i) b) :
    (readBox m v ⟨i.1,x.1⟩).1 = (v j i b).1 x := by
  have e : j = (activeLabelTarget _ m.2.1 i.val).val :=
    Option.some.inj (i.2.symm.trans (activeLabelTarget _ m.2.1 i.val).2)
  rcases i with ⟨i,hi⟩
  change j = (activeLabelTarget _ m.2.1 i).val at e
  subst j
  rcases x with ⟨x,hx⟩
  let t := shapeLabels_inner m _ ⟨i,hi⟩ x
  have eb : b = t.choose := Option.some.inj (hx.symm.trans t.choose_spec.1)
  subst b
  rfl

def wideInnerChart (k : ℕ) : WideInner m k ≃ₜ (AllLabels A → OneBox k) where
  toFun := readBox m
  invFun d j i b := by
    refine ⟨fun x ↦ (d ⟨i.1,x.1⟩).1, fun x ↦ (d ⟨i.1,x.1⟩).2,?_⟩
    rintro ⟨x,l⟩ ⟨y,r⟩ he
    have h := (inner_subsingleton m j i b).allEq l r
    subst r
    refine Prod.ext ?_ rfl
    funext t
    apply Subtype.ext
    exact mul_left_cancel₀ (d ⟨i.1,l.val⟩ |>.2 t).1.ne' (add_right_cancel (congrFun he t))
  left_inv v := by
    funext j i b
    exact Subtype.ext (funext (readBox_at m v j i b))
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_pi
    intro x
    apply Continuous.subtype_mk
    let j := activeLabelTarget _ m.2.1 x.1
    let i : fiber m.1.1 j.val := ⟨x.1,j.2⟩
    let t := shapeLabels_inner m j.val i x.2
    let l : fiber (m.1.2 j.val i) t.choose := ⟨x.2,t.choose_spec.1⟩
    exact (continuous_apply l).comp (continuous_subtype_val.comp
      ((continuous_apply t.choose).comp ((continuous_apply i).comp (continuous_apply j.val))))
  continuous_invFun := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    apply continuous_pi
    intro b
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    exact continuous_subtype_val.comp (continuous_apply (⟨i.val,x.val⟩ : AllLabels A))

end
end HorizontalBoxesSection

section WideCompositionSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
abbrev WideArrow (k : ℕ) (A B : WObj.{u}) :=
  {v : WHomType k A B // v.1.1.toFun ⁻¹' {none} = {none} ∧ IsIso (totalMap v)}
variable {A B D : WObj.{u}} {k : ℕ}
def shapeOf (v : WideArrow k A B) : WideShape A B := ⟨v.1.1,v.2⟩
def boxesOf (v : WideArrow k A B) := readBox (shapeOf v) (k := k) v.1.2.2

def wideComp (u : WideArrow k A B) (v : WideArrow k B D) : WideArrow k A D :=
  ⟨wComp k (u.1,v.1),(wreathArrows k).comp_mem A B D u.1 v.1 u.2 v.2⟩

theorem wideComp_labels (u : WideArrow k A B) (v : WideArrow k B D) (x : AllLabels A) :
    shapeLabels (shapeOf (wideComp u v)) x = shapeLabels (shapeOf v) (shapeLabels (shapeOf u) x) := by
  apply (allLabelsEquiv D).injective
  apply Option.some.inj
  refine (shapeLabels_total (shapeOf (wideComp u v)) x).symm.trans ?_
  change (totalMap (wComp k (u.1,v.1))).toFun _ = _
  rw [totalMap_comp]
  exact (congrArg (totalMap v.val).toFun (shapeLabels_total (shapeOf u) x)).trans
    (shapeLabels_total (shapeOf v) _)

private theorem mid_src {M N P : FinitePointed.{u}} (α : M ⟶ N) (β : N ⟶ P) {b} (i : fiber (α ≫ β) b) :
    (mid α β i).2.val = i.val := by
  unfold mid
  split
  · rename_i h; exact False.elim (Option.some_ne_none _ ((mid_alpha α β i).symm.trans h))
  · rfl

theorem wideComp_box (u : WideArrow k A B) (v : WideArrow k B D) (x : AllLabels A) (r : Fin k) :
    (boxesOf (wideComp u v) x).1 r =
      let d := (boxesOf u x).1 r
      let e := (boxesOf v (shapeLabels (shapeOf u) x)).1 r
      (e.1 * d.1,e.1 * d.2 + e.2) := by
  let m := shapeOf (wideComp u v)
  let l := activeLabelTarget _ m.2.1 x.1
  let i : fiber m.1.1 l.val := ⟨x.1,l.2⟩
  obtain ⟨b,hb,_⟩ := shapeLabels_inner m l.val i x.2
  let w : fiber (m.1.2 l.val i) b := ⟨x.2,hb⟩
  let j := mid u.1.1.1 v.1.1.1 (c := l.val) i
  let a : fiber u.1.1.1 j.1.1 := ⟨i.1,mid_alpha u.1.1.1 v.1.1.1 i⟩
  let z := mid (u.1.1.2 j.1.1 a) (v.1.1.2 l.val j.1) (c := b) w
  have ho : shapeLabels (shapeOf u) x = ⟨j.1.1,z.1.1⟩ :=
    shapeLabels_at (shapeOf u) j.1.1 a z.1.1
      ⟨x.2,mid_alpha (u.1.1.2 j.1.1 a) (v.1.1.2 l.val j.1) w⟩
  have h₁ : (boxesOf (wideComp u v) x).1 = ((wideComp u v).1.2.2 l.val i b).1 w :=
    readBox_at m _ l.val i b w
  have h₂ : (boxesOf u x).1 = (u.1.2.2 j.1.1 a z.1.1).1 z.2 := by
    have hw : z.2.1 = x.2 := mid_src (u.1.1.2 j.1.1 a) (v.1.1.2 l.val j.1) w
    have eq : (⟨a.1,z.2.val⟩ : AllLabels A) = x :=
      congrArg (Sigma.mk x.1) hw
    exact (congrArg (fun q ↦ (boxesOf u q).1) eq.symm).trans
      (readBox_at (shapeOf u) _ j.1.1 a z.1.1 z.2)
  have h₃ : (boxesOf v (shapeLabels (shapeOf u) x)).1 = (v.1.2.2 l.val j.1 b).1 z.1 :=
    (congrArg (fun q ↦ (boxesOf v q).1) ho).trans (readBox_at (shapeOf v) _ l.val j.1 b z.1)
  rw [h₁,h₂,h₃]
  rfl

end
end WideCompositionSection

section RegroupMappingSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k : ℕ} (p : IntervalPartitionPoset.{u}) (f : OuterRect (idx A.1) p)
local notation "C" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C

def wideUnit (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) (f : OuterRect (idx A.1) p) (k : ℕ) :
    WideArrow k A (regroupWreathObject A p (outerRectComponent p f)) :=
  ⟨regroupUnit A p f k,unitOuter_active A p _,unitTotal_iso A p _⟩

theorem wideUnit_labels (x : AllLabels A) :
    shapeLabels (shapeOf (wideUnit A p f k)) x = regroupLabels A p C x := by
  apply (allLabelsEquiv L).injective
  apply Option.some.inj
  refine (shapeLabels_total (shapeOf (wideUnit A p f k)) x).symm.trans
    ((unitTotal_some A p C _).trans ?_)
  unfold unitTotalEquiv
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem wideUnit_box (x : AllLabels A) (r : Fin k) :
    (boxesOf (wideUnit A p f k) x).1 r = (1,0) := rfl

theorem wideUnit_precomp (v : WideArrow k L B) :
    shapeLabels (shapeOf (wideComp (wideUnit A p f k) v)) =
      (regroupLabels A p C).trans (shapeLabels (shapeOf v)) ∧
    boxesOf (wideComp (wideUnit A p f k) v) = boxesOf v ∘ regroupLabels A p C := by
  constructor
  · apply Equiv.ext
    intro x
    rw [wideComp_labels,wideUnit_labels]
    rfl
  · funext x
    apply Subtype.ext
    funext r
    rw [wideComp_box,wideUnit_labels,wideUnit_box]
    dsimp only
    rw [mul_one,mul_zero,zero_add]
    rfl

abbrev CompatibleLabels (A B : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (d : ComponentChoice B p) :=
  {e : AllLabels A ≃ AllLabels B // ∀ x, c x.1 = d (e x).1}

def compatibleRegroup (d : ComponentChoice B p) :
    CompatibleLabels L B p (regroupComponent p) d ≃ CompatibleLabels A B p C d where
  toFun e := ⟨(regroupLabels A p C).trans e.1, fun x ↦
    (regroupLabels_component A p C x).symm.trans (e.2 _)⟩
  invFun e := ⟨(regroupLabels A p C).symm.trans e.1, fun y ↦ by
    obtain ⟨x,rfl⟩ := (regroupLabels A p C).surjective y
    rw [Equiv.trans_apply,Equiv.symm_apply_apply,regroupLabels_component]
    exact e.2 x⟩
  left_inv e := Subtype.ext (Equiv.ext fun y ↦ congrArg e.val ((regroupLabels A p C).apply_symm_apply y))
  right_inv e := Subtype.ext (Equiv.ext fun x ↦ congrArg e.val ((regroupLabels A p C).symm_apply_apply x))

abbrev InnerMapData (A B : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (d : ComponentChoice B p) (k : ℕ) :=
  Σ _ : CompatibleLabels A B p c d, AllLabels A → OneBox k

def regroupInnerMapData (d : ComponentChoice B p) (k : ℕ) :
    InnerMapData L B p (regroupComponent p) d k ≃ₜ InnerMapData A B p C d k :=
  (sigmaStratumHomeomorph (fun _ : CompatibleLabels L B p (regroupComponent p) d ↦
    (Homeomorph.piCongrLeft (Y := fun _ ↦ OneBox k) (regroupLabels A p C)).symm)).trans
    (reindexSummands (compatibleRegroup p f d) (fun _ ↦ AllLabels A → OneBox k))

end
end RegroupMappingSection

section CompatibleShapeSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} (p : IntervalPartitionPoset.{u}) (c : ComponentChoice A p)
  (d : ComponentChoice B p) (hd : Function.Bijective d)

def forcedOuter (hd : Function.Bijective d) : A.1 ⟶ B.1 :=
  ⟨fun x ↦ x.map fun i ↦ (Equiv.ofBijective d hd).symm (c i),rfl⟩

theorem forcedOuter_active : (forcedOuter p c d hd).toFun ⁻¹' {none} = {none} := by
  ext x
  cases x
  · exact iff_of_true rfl rfl
  · exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)

theorem forcedOuter_target (i : idx A.1) :
    d (outerTarget (forcedOuter p c d hd) (forcedOuter_active p c d hd) i) = c i := by
  let e := Equiv.ofBijective d hd
  have h : e.symm (c i) = outerTarget _ (forcedOuter_active p c d hd) i :=
    Option.some.inj (activeLabelTarget _ (forcedOuter_active p c d hd) i).2
  rw [← h]
  exact e.apply_symm_apply _

theorem forcedOuter_iff (m : WideShape A B) :
    m.1.1 = forcedOuter p c d hd ↔ ∀ i, d (outerTarget m.1.1 m.2.1 i) = c i := by
  let e := Equiv.ofBijective d hd
  constructor
  · intro h i
    have he : some (outerTarget m.1.1 m.2.1 i) = some (e.symm (c i)) :=
      (activeLabelTarget _ m.2.1 i).2.symm.trans
        (congrArg (fun a : A.1 ⟶ B.1 ↦ a.toFun (some i)) h)
    rw [Option.some.inj he]
    exact e.apply_symm_apply _
  · intro h
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => exact m.1.1.map_point
    | some i =>
      exact (activeLabelTarget _ m.2.1 i).2.trans
        (congrArg some (e.eq_symm_apply.mpr (h i)))

abbrev FixedShape := {m : WideShape A B // m.1.1 = forcedOuter p c d hd}

def fixedLabel (m : FixedShape p c d hd) : CompatibleLabels A B p c d :=
  ⟨shapeLabels m.1,fun x ↦ by
    have h := (forcedOuter_iff p c d hd m.val).mp m.property x.1
    have e := Option.some.inj ((activeLabelTarget _ m.val.2.1 x.1).2.symm.trans
      (shapeLabels_outer m.val x))
    exact h.symm.trans (congrArg d e)⟩

def insertLabels (e : CompatibleLabels A B p c d) : LabelShape A B :=
  ⟨⟨forcedOuter p c d hd,forcedOuter_active p c d hd⟩,e.1,
    fun x ↦ congrArg some ((Equiv.ofBijective d hd).symm_apply_eq.mpr (e.2 x))⟩

theorem insert_fixed (m : FixedShape p c d hd) :
    insertLabels p c d hd (fixedLabel p c d hd m) = labelShape m.1 := by
  have h : (⟨forcedOuter p c d hd,forcedOuter_active p c d hd⟩ :
      {α : A.1 ⟶ B.1 // α.toFun ⁻¹' {none} = {none}}) = ⟨m.1.1.1,m.1.2.1⟩ :=
    Subtype.ext m.2.symm
  refine Sigma.ext h ?_
  exact Subtype.heq_iff_coe_eq (by
    intro x
    change (∀ i, (forcedOuter p c d hd).toFun (some i.1) = some (x i).1) ↔
      ∀ i, m.1.1.1.toFun (some i.1) = some (x i).1
    rw [m.2]) |>.mpr rfl

def fixedLabelEquiv : FixedShape p c d hd ≃ CompatibleLabels A B p c d :=
  Equiv.ofBijective (fixedLabel p c d hd) ⟨by
    intro m n h
    apply Subtype.ext
    apply labelShape_injective
    rw [← insert_fixed p c d hd m,← insert_fixed p c d hd n,h],by
    intro e
    obtain ⟨m,hm⟩ := (wideLabelEquiv A B).surjective (insertLabels p c d hd e)
    have h : m.1.1 = forcedOuter p c d hd := congrArg (fun a ↦ a.1.1) hm
    exact ⟨⟨m,h⟩,Subtype.ext (congrArg (fun a : LabelShape A B ↦ a.2.val) hm)⟩⟩

end
end CompatibleShapeSection

section FixedArrowChartSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section

def sigmaIndexChart {I : Type u} {Y : I → Type u} [∀ i, TopologicalSpace (Y i)] (P : I → Prop) :
    {x : Sigma Y // P x.1} ≃ₜ Σ i : Subtype P, Y i.val :=
  ((Homeomorph.refl (Sigma Y)).subtype
    (p := fun x ↦ P x.1) (q := fun x ↦ P x.1 ∧ True) (fun _ ↦ ⟨fun h ↦ ⟨h,True.intro⟩,And.left⟩)).trans
    ((sigmaRestrictedHomeomorph P (fun _ _ ↦ True)).trans
      (sigmaStratumHomeomorph fun _ ↦
        { toEquiv := Equiv.subtypeUnivEquiv (fun _ ↦ True.intro)
          continuous_toFun := continuous_subtype_val
          continuous_invFun := continuous_id.subtype_mk _ }))

variable {A B : WObj.{u}} (p : IntervalPartitionPoset.{u}) (c : ComponentChoice A p)
  (d : ComponentChoice B p) (hd : Function.Bijective d) (k : ℕ)
abbrev FixedArrow := {v : WideArrow k A B // v.1.1.1 = forcedOuter p c d hd}
abbrev OuterHom {M N : FinitePointed.{u}} (α : M ⟶ N) := ∀ j, Rect 1 (fiber α j)

def wideArrowChart (k : ℕ) (A B : WObj.{u}) :
    WideArrow k A B ≃ₜ Σ m : WideShape A B, OuterHom m.val.1 × WideInner m k :=
  sigmaIndexChart (Y := fun m : WMap A B ↦ OuterHom m.1 ×
    (∀ j i b, Rect k (fiber (m.2 j i) b))) (fun m ↦
      m.1.toFun ⁻¹' {none} = {none} ∧ IsIso (totalMapOf m))

def fixedArrowStrata :
    FixedArrow p c d hd k ≃ₜ Σ m : FixedShape p c d hd, OuterHom m.val.val.1 × WideInner m.val k :=
  ((wideArrowChart k A B).subtype (p := fun v ↦ v.1.1.1 = forcedOuter p c d hd)
    (q := fun x ↦ x.1.1.1 = forcedOuter p c d hd) (fun _ ↦ Iff.rfl)).trans
    (sigmaIndexChart (fun m : WideShape A B ↦ m.1.1 = forcedOuter p c d hd))

def outerHomCast {M N : FinitePointed.{u}} {α β : M ⟶ N} (h : α = β) :
    OuterHom α ≃ₜ OuterHom β := by subst β; exact Homeomorph.refl _

def fixedArrowChart :
    FixedArrow p c d hd k ≃ₜ OuterHom (forcedOuter p c d hd) × InnerMapData A B p c d k :=
  (fixedArrowStrata p c d hd k).trans
    ((sigmaStratumHomeomorph fun m ↦
      ((outerHomCast m.property).prodCongr (wideInnerChart m.val k)).trans
        (Homeomorph.prodComm _ _)).trans
      (Homeomorph.sigmaProdDistrib.symm.trans
        ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr
          (reindexSummands (fixedLabelEquiv p c d hd) (fun _ ↦ AllLabels A → OneBox k))))))

theorem fixedArrowChart_inner (v : FixedArrow p c d hd k) :
    (fixedArrowChart p c d hd k v).2 =
      ⟨fixedLabel p c d hd ⟨shapeOf v.1,v.2⟩,boxesOf v.1⟩ := rfl

theorem fixedArrowChart_outer (v : FixedArrow p c d hd k) :
    (fixedArrowChart p c d hd k v).1 = (v.2 ▸ v.1.1.2.1) := by
  have aux {M N : FinitePointed.{u}} {α β : M ⟶ N} (h : α = β) (x : OuterHom α) :
      outerHomCast h x = (h ▸ x) := by subst β; rfl
  exact aux v.2 v.1.1.2.1

end
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} (p : IntervalPartitionPoset.{u}) (f : OuterRect (idx A.1) p)
  (d : ComponentChoice B p) (hd : Function.Bijective d) (k : ℕ)
local notation "C" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C

theorem forcedOuter_comp : unitOuter A p C ≫
    forcedOuter (A := L) p (regroupComponent p) d hd = forcedOuter p C d hd := by
  apply Pointed.Hom.ext
  funext s
  cases s with
  | none => rfl
  | some i =>
    change some ((Equiv.ofBijective d hd).symm
      ((intervalComponentLabel p).symm (intervalComponentLabel p (C i)))) = _
    rw [Equiv.symm_apply_apply]
    rfl

abbrev RegroupedFixed := FixedArrow (A := L) p (regroupComponent p) d hd k

def fixedPrecomp (v : RegroupedFixed p f d hd k) : FixedArrow p C d hd k :=
  ⟨wideComp (wideUnit A p f k) v.1, (congrArg (unitOuter A p C ≫ ·) v.2).trans
    (forcedOuter_comp p f d hd)⟩

theorem fixedPrecomp_inner (v : RegroupedFixed p f d hd k) :
    (fixedArrowChart p C d hd k (fixedPrecomp p f d hd k v)).2 =
      regroupInnerMapData p f d k (fixedArrowChart (A := L) p (regroupComponent p) d hd k v).2 := by
  obtain ⟨h₁,h₂⟩ := wideUnit_precomp p f v.1
  exact Sigma.ext (Subtype.ext h₁) (heq_of_eq h₂)

end
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)

def evaluateWide (v : WideArrow k A B) : WreathRectPiece k A (wreathApex n) p :=
  ⟨wComp k (v.1,y.1),wreathValue_precomp v.1 y.1 v.2 y.2.1,
    wreathIntervalRestriction_precomp p v.1 y.1 v.2.2 y.2.2⟩

theorem fixedPostcomp (hd : Function.Bijective d) :
    ∃ e : FixedArrow p c d hd k ≃ₕ (OuterFiber A p c × InnerMapData A B p c d k),
      ∀ v, (e v).1.1 = wreathForgetInnerOrdinary k n A p (evaluateWide p y v.1) ∧
        (e v).2 = (fixedArrowChart p c d hd k v).2 := by
  let α := forcedOuter p c d hd
  let ha := forcedOuter_active p c d hd
  obtain ⟨u,hu⟩ := outerWComp_equiv (A := A) p α ha y hd
  have he : d ∘ outerTarget α ha = c := funext (forcedOuter_target p c d hd)
  let l : OuterFiber A p (d ∘ outerTarget α ha) ≃ₜ OuterFiber A p c :=
    (Homeomorph.refl _).subtype (fun _ ↦ by rw [he]; exact Iff.rfl)
  refine ⟨(fixedArrowChart p c d hd k).toHomotopyEquiv.trans
    ((u.trans l.toHomotopyEquiv).prodCongr (HomotopyEquiv.refl _)),?_⟩
  intro v
  refine ⟨?_,rfl⟩
  change (u (fixedArrowChart p c d hd k v).1).1 = _
  rw [fixedArrowChart_outer]
  exact hu v.1.1 v.2 (evaluateWide p y v.1) rfl

end
end FixedArrowChartSection

section EvalInnerEvaluationSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)
variable (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)))
abbrev ComponentPiece (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) (c : ComponentChoice A p) :=
  {x : WreathRectPiece k A (wreathApex n) p // outerRectComponent p (wreathForgetInnerOrdinary k n A p x) = c}

def evalFixed (v : FixedArrow p c d hd k) : ComponentPiece k n A p c :=
  ⟨evaluateWide p y v.1, by
    obtain ⟨e,he⟩ := fixedPostcomp p c y hd
    rw [← (he v).1]
    exact (e v).1.property⟩

theorem continuous_evalFixed : Continuous (evalFixed p c y hd) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (wCompCont k A B (wreathApex n)).comp
    ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const)

def evalInner (v : FixedArrow p c d hd k) : HorizontalSum k n A p c :=
  (wreathForgetInnerProduct k n A p c (evalFixed p c y hd v)).2

theorem evalInner_congr (v w : FixedArrow p c d hd k)
    (h : (fixedArrowChart p c d hd k v).2 = (fixedArrowChart p c d hd k w).2) :
    evalInner p c y hd v = evalInner p c y hd w := by
  have h₁ : (⟨shapeOf v.val,v.2⟩ : FixedShape p c d hd) = ⟨shapeOf w.val,w.2⟩ :=
    (fixedLabelEquiv p c d hd).injective (congrArg Sigma.fst h)
  have h₂ : boxesOf v.1 = boxesOf w.1 :=
    congrArg (fun z : InnerMapData A B p c d k ↦ z.2) h
  have hm : v.1.1.1 = w.1.1.1 := congrArg (fun z ↦ z.1.1) h₁
  rcases v with ⟨⟨⟨m,v₀,v₁⟩,hv⟩,hv'⟩
  rcases w with ⟨⟨⟨l,w₀,w₁⟩,hw⟩,hw'⟩
  change m = l at hm
  subst l
  have hi : v₁ = w₁ := (wideInnerChart (A := A) (B := B) ⟨m,hv⟩ k).injective h₂
  subst w₁
  rfl

end
end EvalInnerEvaluationSection

section EvalFactorSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)
variable (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)))

private theorem factor_chart {X Y Z U V : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace U] [TopologicalSpace V] (r : X ≃ₜ Y × Z)
    (t : U × Z → X) (ht : Continuous t) (u : U)
    (g : X → V) (hg : Continuous g) (h : ∀ x y, (r x).2 = (r y).2 → g x = g y) :
    ∃ l : C(Z,V), ∀ x, l (r x).2 = g x := by
  let s (z : Z) := r.symm ((r (t (u,z))).1,z)
  have hs : Continuous s := r.symm.continuous.comp
    ((continuous_fst.comp (r.continuous.comp (ht.comp
      (continuous_const.prodMk continuous_id)))).prodMk continuous_id)
  refine ⟨⟨g ∘ s,hg.comp hs⟩,fun x ↦ h (s (r x).2) x ?_⟩
  unfold s
  rw [r.apply_symm_apply]

theorem evalInner_factor (f : OuterFiber A p c) :
    ∃ g : C(InnerMapData A B p c d k, HorizontalSum k n A p c),
      ∀ v, g (fixedArrowChart p c d hd k v).2 = evalInner p c y hd v := by
  obtain ⟨e,_⟩ := fixedPostcomp p c y hd
  exact factor_chart (fixedArrowChart p c d hd k) e.invFun e.invFun.continuous f
    (evalInner p c y hd)
    (continuous_snd.comp ((wreathForgetInnerProduct k n A p c).continuous.comp
      (continuous_evalFixed p c y hd))) (evalInner_congr p c y hd)

end
end EvalFactorSection

section InnerNaturalitySection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B D : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})

def rawInner (v : WHomType k A B) :=
  (⟨v.1,v.2.2⟩ : Σ m : WMap A B, ∀ j i b, Rect k (fiber (m.2 j i) b))

theorem rawInner_comp (u : WHomType k A B) {v w : WHomType k B D} (h : rawInner v = rawInner w) :
    rawInner (wComp k (u,v)) = rawInner (wComp k (u,w)) := by
  rcases v with ⟨m,v₀,v₁⟩
  rcases w with ⟨l,w₀,w₁⟩
  obtain ⟨rfl,h'⟩ := Sigma.mk.inj h
  cases eq_of_heq h'
  rfl

def secondFactor (c : ComponentChoice A p) (x : ComponentPiece k n A p c) :=
  (wreathForgetInnerProduct k n A p c x).2

theorem secondFactor_congr (c : ComponentChoice A p) (x y : ComponentPiece k n A p c)
    (h : rawInner x.1.1 = rawInner y.1.1) : secondFactor p c x = secondFactor p c y := by
  rcases x with ⟨⟨⟨m,u,v⟩,hu⟩,h₁⟩
  rcases y with ⟨⟨⟨l,w,z⟩,hw⟩,h₂⟩
  obtain ⟨rfl,h'⟩ := Sigma.mk.inj h
  cases eq_of_heq h'
  rfl

theorem rawInner_reset (c : ComponentChoice A p) (x : ComponentPiece k n A p c)
    (f : OuterRect (idx A.1) p) (hf : outerRectComponent p f = c) :
    rawInner ((pointHorizontal k n A p c f hf).symm (secondFactor p c x)).1.1 =
      rawInner x.1.1 := by
  let e := wreathForgetInnerProduct k n A p c
  obtain ⟨⟨z,⟨m,h⟩⟩,rfl⟩ := e.symm.surjective x
  unfold secondFactor
  change rawInner ((pointHorizontal k n A p c f hf).symm (e (e.symm (z,⟨m,h⟩))).2).1.1 = _
  rw [e.apply_symm_apply]
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext j
  have ej : j = (⟨0, by decide⟩ : idx (FinitePointed.obj.{u} 1)) := Subsingleton.elim _ _
  subst j
  rfl

variable (f : OuterRect (idx A.1) p)
local notation "C" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C

theorem secondFactor_unit
    (y : ComponentPiece k n L p (regroupComponent p))
    (x : ComponentPiece k n A p C) (h : x.1.1 = wComp k (regroupUnit A p f k,y.1.1)) :
    secondFactor p C x = regroupHorizontalSum k n A p C (secondFactor (A := L) (k := k) (n := n) p (regroupComponent p) y) := by
  let e := pointHorizontal k n L p (regroupComponent p) (regroupOuterRect p)
    (outerRectComponent_regroupOuterRect p)
  let z := e.symm (secondFactor (A := L) (k := k) (n := n) p (regroupComponent p) y)
  let t := regroupPointFiber k n A p f z
  let w : ComponentPiece k n A p C := ⟨t.val,congrArg (outerRectComponent p) t.property⟩
  have he : rawInner z.1.1 = rawInner y.1.1 :=
    rawInner_reset (A := L) p _ y _ (outerRectComponent_regroupOuterRect p)
  have hw : rawInner w.1.1 = rawInner x.1.1 := by
    change rawInner (regroupPointFiber k n A p f z).1.1 = _
    rw [regroupPointFiber_apply,h]
    exact rawInner_comp _ he
  rw [secondFactor_congr p C w x hw |>.symm]
  let g := pointHorizontal k n A p C f rfl
  change g (g.symm (regroupHorizontalSum k n A p C (e (e.symm _)))) = _
  rw [e.apply_symm_apply,g.apply_symm_apply]

end
end InnerNaturalitySection

section EvalUnitSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)
variable (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)))
variable (f : OuterRect (idx A.1) p)
local notation "C₀" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C₀

theorem evalInner_unit (v : RegroupedFixed p f d hd k) :
    evalInner p C₀ y hd (fixedPrecomp p f d hd k v) =
      regroupHorizontalSum k n A p C₀ (evalInner (A := L) p (regroupComponent p) y hd v) :=
  secondFactor_unit p f (evalFixed (A := L) p (regroupComponent p) y hd v)
    (evalFixed p C₀ y hd (fixedPrecomp p f d hd k v))
    (wComp_assoc k (regroupUnit A p f k) v.1.1 y.1)

theorem evalInner_square :
    ∃ g : C(InnerMapData A B p C₀ d k, HorizontalSum k n A p C₀),
      (∀ v, g (fixedArrowChart p C₀ d hd k v).2 = evalInner p C₀ y hd v) ∧
      ∀ v, g (regroupInnerMapData p f d k
        (fixedArrowChart (A := L) p (regroupComponent p) d hd k v).2) =
        regroupHorizontalSum k n A p C₀ (evalInner (A := L) p (regroupComponent p) y hd v) := by
  obtain ⟨g,hg⟩ := evalInner_factor p C₀ y hd ⟨f,rfl⟩
  refine ⟨g,hg,fun v ↦ ?_⟩
  rw [← fixedPrecomp_inner p f d hd k v, hg, evalInner_unit]

end
end EvalUnitSection

section EvalProductSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)
variable (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)))

theorem evalProduct {Z V : Type u} [TopologicalSpace Z] [TopologicalSpace V]
    (r : InnerMapData A B p c d k ≃ₜ Z) (s : HorizontalSum k n A p c ≃ₜ V)
    (g : C(Z,V))
    (hg : ∀ v, g (r (fixedArrowChart p c d hd k v).2) = s (evalInner p c y hd v)) :
    ∃ e : FixedArrow p c d hd k ≃ₕ (OuterFiber A p c × Z),
    ∃ l : ComponentPiece k n A p c ≃ₜ (OuterFiber A p c × V),
      (∀ v, (e v).2 = r (fixedArrowChart p c d hd k v).2) ∧
      (∀ x, (l x).2 = s (secondFactor p c x)) ∧
      ∀ v, l (evalFixed p c y hd v) = ((e v).1, g (e v).2) := by
  obtain ⟨e,he⟩ := fixedPostcomp p c y hd
  refine ⟨e.trans ((HomotopyEquiv.refl _).prodCongr r.toHomotopyEquiv),
    (wreathForgetInnerProduct k n A p c).trans ((Homeomorph.refl _).prodCongr s),
    fun v ↦ congrArg r (he v).2, fun _ ↦ rfl, fun v ↦ Prod.ext ?_ ?_⟩
  · exact Subtype.ext (he v).1.symm
  · change s (evalInner p c y hd v) = g (r (e v).2)
    rw [(he v).2,hg]

end
end EvalProductSection

section FixedSingularSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)
variable (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)))
open HigherToposTheory

def evalFixedMap : TopCat.of (FixedArrow p c d hd k) ⟶ TopCat.of (ComponentPiece k n A p c) :=
  TopCat.ofHom ⟨evalFixed p c y hd,continuous_evalFixed p c y hd⟩

def fixedProjection {Z : Type u} [TopologicalSpace Z]
    (r : InnerMapData A B p c d k ≃ₜ Z) : TopCat.of (FixedArrow p c d hd k) ⟶ TopCat.of Z :=
  TopCat.ofHom ⟨fun v ↦ r (fixedArrowChart p c d hd k v).2,
    r.continuous.comp (continuous_snd.comp (fixedArrowChart p c d hd k).continuous)⟩

def componentProjection {V : Type u} [TopologicalSpace V]
    (s : HorizontalSum k n A p c ≃ₜ V) : TopCat.of (ComponentPiece k n A p c) ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x ↦ s (secondFactor p c x),
    s.continuous.comp (continuous_snd.comp (wreathForgetInnerProduct k n A p c).continuous)⟩

def FixedCartesian {Z V : Type u} [TopologicalSpace Z] [TopologicalSpace V]
    (r : InnerMapData A B p c d k ≃ₜ Z) (s : HorizontalSum k n A p c ≃ₜ V)
    (g : C(Z,V)) : Prop :=
  IsHomotopyCartesian (TopCat.toSSet.map (evalFixedMap p c y hd))
    (TopCat.toSSet.map (fixedProjection p c y hd r))
    (TopCat.toSSet.map (componentProjection p c s))
    (TopCat.toSSet.map (TopCat.ofHom g : TopCat.of Z ⟶ TopCat.of V))

theorem fixedCartesian_of_factor {Z V : Type u} [TopologicalSpace Z] [TopologicalSpace V]
    (r : InnerMapData A B p c d k ≃ₜ Z) (s : HorizontalSum k n A p c ≃ₜ V)
    (g : C(Z,V))
    (hg : ∀ v, g (r (fixedArrowChart p c d hd k v).2) = s (evalInner p c y hd v)) :
    FixedCartesian p c y hd r s g := by
  obtain ⟨e,l,he,hl,h⟩ := evalProduct p c y hd r s g hg
  exact singularEval (X := TopCat.of (FixedArrow p c d hd k)) (Y := TopCat.of (ComponentPiece k n A p c))
    (Z := TopCat.of Z) (V := TopCat.of V) (F := TopCat.of (OuterFiber A p c)) e l (evalFixedMap p c y hd)
    (fixedProjection p c y hd r) (componentProjection p c s)
    (TopCat.ofHom g : TopCat.of Z ⟶ TopCat.of V) h (fun v ↦ (he v).symm) (fun x ↦ (hl x).symm)

variable (f : OuterRect (idx A.1) p)
local notation "C₀" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C₀

theorem fixedCartesian_unit :
    ∃ g : C(InnerMapData A B p C₀ d k, HorizontalSum k n A p C₀),
      FixedCartesian p C₀ y hd (Homeomorph.refl _) (Homeomorph.refl _) g ∧
      FixedCartesian (A := L) p (regroupComponent p) y hd (regroupInnerMapData p f d k)
        (regroupHorizontalSum k n A p C₀) g := by
  obtain ⟨g,h,h'⟩ := evalInner_square p y hd f
  exact ⟨g,fixedCartesian_of_factor p C₀ y hd _ _ g h,
    fixedCartesian_of_factor (A := L) p (regroupComponent p) y hd _ _ g h'⟩

end
end FixedSingularSection

section EvalComponentSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)
variable (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)))

theorem evaluateWide_component (v : WideArrow k A B) (hy : Function.Bijective d) :
    outerRectComponent p (wreathForgetInnerOrdinary k n A p (evaluateWide p y v)) =
      d ∘ outerTarget v.1.1.1 v.2.1 := by
  obtain ⟨e,he⟩ := outerWComp_equiv (A := A) p v.1.1.1 v.2.1 y hy
  rw [← he v.1 rfl (evaluateWide p y v) rfl]
  exact (e v.1.2.1).property

theorem evaluateWide_mem_iff (v : WideArrow k A B) :
    outerRectComponent p (wreathForgetInnerOrdinary k n A p (evaluateWide p y v)) = c ↔
      v.1.1.1 = forcedOuter p c d hd := by
  rw [evaluateWide_component p y v hd]
  exact funext_iff.trans (forcedOuter_iff p c d hd (shapeOf v)).symm

variable (f : OuterRect (idx A.1) p)
local notation "C₀" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C₀

def unitComponent (z : ComponentPiece k n L p (regroupComponent p)) :
    ComponentPiece k n A p C₀ :=
  ⟨evaluateWide p z.1 (wideUnit A p f k), by
    have hz : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n L p z.1)) :=
      z.property.symm ▸ (intervalComponentLabel p).symm.bijective
    rw [evaluateWide_component p z.1 (wideUnit A p f k) hz,z.property]
    funext i
    exact (unitOuter_component A p C₀
      ⟨i,(activeLabelTarget _ (unitOuter_active A p C₀) i).2⟩).symm⟩

theorem continuous_unitComponent : Continuous (unitComponent (k := k) (n := n) p f) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (wCompCont k A L (wreathApex n)).comp
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))

end
end EvalComponentSection

section UnitSquareSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)
variable (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)))
variable (f : OuterRect (idx A.1) p)
local notation "C₀" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C₀

def unitArrowMap : TopCat.of (RegroupedFixed p f d hd k) ⟶ TopCat.of (FixedArrow p C₀ d hd k) :=
  TopCat.ofHom ⟨fixedPrecomp p f d hd k,by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (wCompCont k A L B).comp
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))⟩

def unitValueMap : TopCat.of (ComponentPiece k n L p (regroupComponent p)) ⟶
    TopCat.of (ComponentPiece k n A p C₀) :=
  TopCat.ofHom ⟨unitComponent p f,continuous_unitComponent p f⟩

theorem unit_eval :
    unitArrowMap p y hd f ≫ evalFixedMap p C₀ y hd =
      evalFixedMap (A := L) p (regroupComponent p) y hd ≫ unitValueMap p f := by
  apply ConcreteCategory.hom_ext
  intro v
  exact Subtype.ext (Subtype.ext (wComp_assoc k (regroupUnit A p f k) v.1.1 y.1))

theorem unit_arrow :
    unitArrowMap p y hd f ≫ fixedProjection p C₀ y hd (Homeomorph.refl _) =
      fixedProjection (A := L) p (regroupComponent p) y hd (regroupInnerMapData p f d k) := by
  apply ConcreteCategory.hom_ext
  intro v
  exact fixedPrecomp_inner p f d hd k v

theorem unit_value :
    unitValueMap (k := k) (n := n) p f ≫ componentProjection p C₀ (Homeomorph.refl _) =
      componentProjection (A := L) p (regroupComponent p) (regroupHorizontalSum k n A p C₀) := by
  apply ConcreteCategory.hom_ext
  intro z
  exact secondFactor_unit p f z (unitComponent p f z) rfl

end
end UnitSquareSection

section UnitCartesianSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)
variable (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)))
variable (f : OuterRect (idx A.1) p)
local notation "C₀" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C₀
open HigherToposTheory
attribute [local instance] singularSet_kanComplex

theorem unitCartesian :
    IsHomotopyCartesian (TopCat.toSSet.map (unitArrowMap p y hd f))
      (TopCat.toSSet.map (evalFixedMap (A := L) p (regroupComponent p) y hd))
      (TopCat.toSSet.map (evalFixedMap p C₀ y hd))
      (TopCat.toSSet.map (unitValueMap p f)) := by
  obtain ⟨g,h,h'⟩ := fixedCartesian_unit p y hd f
  unfold FixedCartesian at h h'
  refine cancelEval ?_ h.flip ?_
  · constructor
    rw [← Functor.map_comp,← Functor.map_comp,unit_eval]
  · rw [← Functor.map_comp,← Functor.map_comp,unit_arrow,unit_value]
    exact h'.flip

end
end UnitCartesianSection

section FullEvalSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)
variable (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)))
open HigherToposTheory
open HomotopicalAlgebra Limits
open scoped SSet.modelCategoryQuillen

def evalWideMap : TopCat.of (WideArrow k A B) ⟶ TopCat.of (WreathRectPiece k A (wreathApex n) p) :=
  TopCat.ofHom ⟨evaluateWide p y,by
    apply Continuous.subtype_mk
    exact (wCompCont k A B (wreathApex n)).comp (continuous_subtype_val.prodMk continuous_const)⟩

abbrev componentIncl (k n : ℕ) :=
  subIncl (fun x : WreathRectPiece k A (wreathApex n) p ↦
    outerRectComponent p (wreathForgetInnerOrdinary k n A p x) = c)
abbrev arrowIncl :=
  subIncl (fun v : WideArrow k A B ↦ v.1.1.1 = forcedOuter p c d hd)

theorem evalWide_pullback :
    IsPullback (evalFixedMap p c y hd) (arrowIncl p c y hd) (componentIncl p c k n)
      (evalWideMap (A := A) p y) := by
  have w : evalFixedMap p c y hd ≫ componentIncl p c k n =
      arrowIncl p c y hd ≫ evalWideMap p y := rfl
  refine ⟨⟨w⟩,⟨PullbackCone.IsLimit.mk w (fun t ↦ ?_) ?_ ?_ ?_⟩⟩
  · have h (x : t.pt) : (t.snd x).1.1.1 = forcedOuter p c d hd := by
      apply (evaluateWide_mem_iff p c y hd (t.snd x)).mp
      have e : (t.fst x).val = evaluateWide p y (t.snd x) := ConcreteCategory.congr_hom t.condition x
      rw [← e]
      exact (t.fst x).property
    exact TopCat.ofHom ⟨fun x ↦ ⟨t.snd x,h x⟩,t.snd.hom.continuous.subtype_mk h⟩
  · intro t
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom t.condition x).symm
  · intro t
    rfl
  · intro t l _ hl
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom hl x)

theorem evalWide_cartesian :
    IsHomotopyCartesian (TopCat.toSSet.map (evalFixedMap p c y hd))
      (TopCat.toSSet.map (arrowIncl p c y hd)) (TopCat.toSSet.map (componentIncl p c k n))
      (TopCat.toSSet.map (evalWideMap (A := A) p y)) := by
  have : Fibration (TopCat.toSSet.map (componentIncl p c k n)) :=
    fibration_stratum (fun x ↦ outerRectComponent p (wreathForgetInnerOrdinary k n A p x))
      (fun i ↦ (outerRectComponent_isOpen p i).preimage (wreathForgetInnerOrdinary k n A p).continuous) c
  exact isHomotopyCartesian_of_isPullback ((evalWide_pullback p c y hd).map TopCat.toSSet)

end
end FullEvalSection

section UnitFullSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)
variable (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)))
variable (f : OuterRect (idx A.1) p)
local notation "C₀" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C₀
open HigherToposTheory
attribute [local instance] singularSet_kanComplex

def allUnitArrows : TopCat.of (WideArrow k L B) ⟶ TopCat.of (WideArrow k A B) :=
  TopCat.ofHom ⟨wideComp (wideUnit A p f k),Continuous.subtype_mk
    ((wCompCont k A L B).comp (continuous_const.prodMk continuous_subtype_val)) _⟩

def allUnitValues : TopCat.of (WreathRectPiece k L (wreathApex n) p) ⟶
    TopCat.of (WreathRectPiece k A (wreathApex n) p) :=
  TopCat.ofHom ⟨fun z ↦ evaluateWide p z (wideUnit A p f k),Continuous.subtype_mk
    ((wCompCont k A L (wreathApex n)).comp (continuous_const.prodMk continuous_subtype_val)) _⟩

theorem unitFull :
    IsHomotopyCartesian
      (TopCat.toSSet.map (arrowIncl (A := L) p (regroupComponent p) y hd) ≫
        TopCat.toSSet.map (allUnitArrows p f))
      (TopCat.toSSet.map (evalFixedMap (A := L) p (regroupComponent p) y hd))
      (TopCat.toSSet.map (evalWideMap (A := A) p y))
      (TopCat.toSSet.map (componentIncl (A := L) p (regroupComponent p) k n) ≫
        TopCat.toSSet.map (allUnitValues p f)) := by
  have s := unitCartesian p y hd f
  have t := (pasteEval_iff s.toCommSq (evalWide_cartesian p C₀ y hd).flip).mp s
  rw [← Functor.map_comp,← Functor.map_comp] at t ⊢
  exact t

end
end UnitFullSection

section UnitFibersSection
open CategoryTheory HigherAlgebra HigherAlgebra.Topology ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
variable {A B : WObj.{u}} {k n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (y : WreathRectPiece k B (wreathApex n) p)
local notation "d" => outerRectComponent p (wreathForgetInnerOrdinary k n B p y)
variable (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)))
variable (f : OuterRect (idx A.1) p)
local notation "C₀" => outerRectComponent p f
local notation "L" => regroupWreathObject A p C₀
open HigherToposTheory
attribute [local instance] singularSet_kanComplex

theorem allUnit_comm :
    allUnitArrows (B := B) (k := k) p f ≫ evalWideMap (A := A) p y =
      evalWideMap (A := L) p y ≫ allUnitValues p f := by
  apply ConcreteCategory.hom_ext
  intro v
  exact Subtype.ext (wComp_assoc k (regroupUnit A p f k) v.1 y.1)

include hd in
theorem unit_comparesFibers :
    ComparesFibers (TopCat.toSSet.map (evalWideMap (A := L) p y))
      (TopCat.toSSet.map (evalWideMap (A := A) p y))
      (TopCat.toSSet.map (allUnitArrows p f)) (TopCat.toSSet.map (allUnitValues p f))
      (TopCat.toSSet.map (componentIncl (A := L) p (regroupComponent p) k n)) :=
  comparesFibers (⟨by rw [← Functor.map_comp,← Functor.map_comp,allUnit_comm]⟩)
    (evalWide_cartesian (A := L) p (regroupComponent p) y hd).flip (unitFull p y hd f)

end
end UnitFibersSection

section WreathRepresentedSection
open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory MonoidalCategory
open HASpec.WreathOvercategoryEquivSpec
noncomputable section
open HigherAlgebra.SimplicialCategory
variable {k n : ℕ} {A B : WObj.{u}} (p : IntervalPartitionPoset.{u})
    (y : WreathRectPiece k B (wreathApex n) p)
local notation "T" => wreathIntervalPresheaf k n p

def wideSingIso (k : ℕ) (A B : WObj.{u}) :
    cgSingular.obj ((represented (W₀ k) B).obj A) ≅ TopCat.toSSet.obj (TopCat.of (WideArrow k A B)) :=
  cgSubspaceSingularIso (WHomSpace k A B) ((wreathArrows k).arrows A B)

def valueSingIso (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    cgSingular.obj ((wreathIntervalPresheaf k n p).obj A) ≅
      TopCat.toSSet.obj (TopCat.of (WreathRectPiece k A (wreathApex n) p)) :=
  cgSubspaceSingularIso (WHomSpace k A (wreathApex n)) (Set.ofPred fun v ↦
    (v.1.1.toFun ⁻¹' {none} = {none} ∧ (totalMap v).toFun ⁻¹' {none} = {none}) ∧
      wreathIntervalRestriction p v)

theorem wideSingIso_eval :
    cgSingular.map ((representedEval (W₀ k) T B y).app A) ≫ (valueSingIso k n A p).hom =
      (wideSingIso k A B).hom ≫ TopCat.toSSet.map (evalWideMap (A := A) p y) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro σ
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro t
  change (((valueSingIso k n A p).hom.app d
      ((cgSingular.map ((representedEval (W₀ k) T B y).app A)).app d σ)).down.hom t) =
    evaluateWide p y (((wideSingIso k A B).hom.app d σ).down.hom t)
  unfold valueSingIso wideSingIso
  erw [cgSubspaceSingularIso_apply,singEval_map,cgSubspaceSingularIso_apply]
  rfl

end
end WreathRepresentedSection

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


private theorem wideSingIso_actAt_unit {k : ℕ} {A B : HASpec.WreathOvercategoryEquivSpec.WObj}
    (p : IntervalPartitionPoset.{u})
    (f : OuterRect (HASpec.WreathOvercategoryEquivSpec.idx A.1) p) :
    (wideSingIso k (regroupWreathObject A p (outerRectComponent p f)) B).inv ≫
      cgSingular.map (actAt (W₀ k) (represented (W₀ k) B) (wideUnit A p f k)) ≫
      (wideSingIso k A B).hom =
    TopCat.toSSet.map (allUnitArrows p f) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro σ
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro u
  rfl

private theorem valueSingIso_actAt_unit {k n : ℕ} {A : HASpec.WreathOvercategoryEquivSpec.WObj}
    (p : IntervalPartitionPoset.{u})
    (f : OuterRect (HASpec.WreathOvercategoryEquivSpec.idx A.1) p) :
    (valueSingIso k n (regroupWreathObject A p (outerRectComponent p f)) p).inv ≫
      cgSingular.map (actAt (W₀ k) (wreathIntervalPresheaf k n p) (wideUnit A p f k)) ≫
      (valueSingIso k n A p).hom =
    TopCat.toSSet.map (allUnitValues p f) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro σ
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro u
  rfl


/-! ### 5. Full subcategory property on `WreathTotal` and pointwise reflection (Step 4) -/

/-- The object property on `(WreathTotal k n p).HomotopyCategory` selecting vertices lying over
`X = wreathComponentBijectiveSubcategory k p` under `χ = overOfPresheafMap (wreathForgetInner k n p)`. -/
def wreathTotalBijectiveProperty (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    ObjectProperty (WreathTotal k n p).HomotopyCategory :=
  fun x ↦
    componentBijectiveVertex k p
      ((overOfPresheafMap (wreathForgetInner k n p)).app (op ⦋0⦌)
        (SSet.HomotopyCategory.objEquiv x))

theorem bijective_outerRectComponent_of_wreathTotalBijectiveProperty
    (k n : ℕ) (p : IntervalPartitionPoset.{u})
    (t : (WreathTotal k n p) _⦋0⦌)
    (ht : wreathTotalBijectiveProperty k n p (SSet.HomotopyCategory.mk t)) :
    let B := presheafTotalVertexBase (W₀ k) (wreathIntervalPresheaf k n p) t
    let y := presheafTotalVertexValue (W₀ k) (wreathIntervalPresheaf k n p) t
    Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y)) := by
  intro B y
  let χ := overOfPresheafMap (wreathForgetInner k n p)
  let w : (WreathOuterTotal k p) _⦋0⦌ := χ.app (op ⦋0⦌) t
  have hw_symm : SSet.yonedaEquiv.symm w = SSet.yonedaEquiv.symm t ≫ χ := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let y' := cgUnderlyingMap ((wreathForgetInner k n p).app B) y
  have he : coneData (W₀ k) (wreathOuterPresheaf k p) (SSet.yonedaEquiv.symm w) =
      valueData (W₀ k) (wreathOuterPresheaf k p) B y' := by
    rw [hw_symm, coneData_map, coneData_vertex]
    rfl
  have he' : valueData (W₀ k) (wreathOuterPresheaf k p)
      (presheafTotalVertexBase (W₀ k) (wreathOuterPresheaf k p) w)
      (presheafTotalVertexValue (W₀ k) (wreathOuterPresheaf k p) w) =
      valueData (W₀ k) (wreathOuterPresheaf k p) B y' :=
    (coneData_vertex (W₀ k) (wreathOuterPresheaf k p) w).symm.trans he
  have eq :
      (⟨presheafTotalVertexBase (W₀ k) (wreathOuterPresheaf k p) w,
        presheafTotalVertexValue (W₀ k) (wreathOuterPresheaf k p) w⟩ :
        Σ A₀, ((wreathOuterPresheaf k p).obj A₀).obj) = ⟨B, y'⟩ :=
    valueData_injective (W₀ k) (wreathOuterPresheaf k p) he'
  have hbij' : Function.Bijective (outerComponentChoice p y') := by
    have hP : Function.Bijective
        (outerComponentChoice p
          (presheafTotalVertexValue (W₀ k) (wreathOuterPresheaf k p) w)) := ht
    exact congrArg (fun z : Σ A₀, ((wreathOuterPresheaf k p).obj A₀).obj ↦
      Function.Bijective (outerComponentChoice p z.2)) eq ▸ hP
  exact congrArg (fun a ↦ Function.Bijective (outerRectComponent p a))
    (wreathForgetInner_chart k n B p y) ▸ hbij'

theorem quasicategory_wreathTotal (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    (WreathTotal k n p).Quasicategory := by
  let : (topologicalNerve (W₀ k)).Quasicategory := topologicalNerve_quasicategory (W₀ k)
  let π_F := (overOfPresheaf (W₀ k) (wreathIntervalPresheaf k n p)).hom
  have hπ : IsRightFibration π_F :=
    (isRightFibration_iff_rightFibrations π_F).2
      (rightFibrations_overOfPresheaf (W₀ k) (wreathIntervalPresheaf k n p))
  let : InnerFibration π_F := ⟨by
    rintro _ _ _ @⟨m, j, hj, _⟩
    exact hπ (m + 1) j hj⟩
  exact SSet.quasicategory_of_innerFibration π_F

private theorem yonedaEquiv_stdSimplex_δ_one_comp {X : SSet.{u}} (s : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ s) =
      s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

private theorem yonedaEquiv_stdSimplex_δ_zero_comp {X : SSet.{u}} (s : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ s) =
      s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

private theorem yonedaEquiv_symm_comp_iso_inv {X Y : SSet.{u}} (e : X ≅ Y) (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (e.hom.app (op ⦋0⦌) x) ≫ e.inv = SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (e.hom ≫ e.inv).app (op ⦋0⦌) x = x
  rw [Iso.hom_inv_id]
  rfl

private theorem evaluationFamily_fiberMap_comm
    (C : TopologicalCategory.{u, u}) (F₁ F₂ : TopPresheaf C) (A' : C.Obj)
    (τ : TopPresheafMap (𝟙 C) F₁ F₂)
    {v_D : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (sliceDiscrete C A')}
    {v_C : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C}
    (hv_DC : v_D ≫ topologicalNerveMap (sliceForget C A') = v_C) :
    let D := sliceDiscrete C A'
    let G₁ := constantValues D (F₁.obj A')
    let G₂ := constantValues D (F₂.obj A')
    let κ : TopPresheafMap (𝟙 D) G₁ G₂ := constantValuesMap D (τ.app A')
    let Q₁ := (overOfPresheaf D G₁).hom
    let Q₂ := (overOfPresheaf D G₂).hom
    let P₁ := (overOfPresheaf C F₁).hom
    let P₂ := (overOfPresheaf C F₂).hom
    let sq₁ : CommSq (overOfPresheafMap (evaluationFamily C F₁ A')) Q₁ P₁
      (topologicalNerveMap (sliceForget C A')) :=
      CommSq.mk (overOfPresheafMap_w (evaluationFamily C F₁ A'))
    let sq₂ : CommSq (overOfPresheafMap (evaluationFamily C F₂ A')) Q₂ P₂
      (topologicalNerveMap (sliceForget C A')) :=
      CommSq.mk (overOfPresheafMap_w (evaluationFamily C F₂ A'))
    CommSq (fiberMapOfCommSq sq₁ hv_DC)
      (vertexFiberMap Q₁ Q₂ (overOfPresheafMap κ) (overOfPresheafMap_w κ) v_D)
      (vertexFiberMap P₁ P₂ (overOfPresheafMap τ) (overOfPresheafMap_w τ) v_C)
      (fiberMapOfCommSq sq₂ hv_DC) := by
  intro D G₁ G₂ κ Q₁ Q₂ P₁ P₂ sq₁ sq₂
  refine ⟨pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  let m₁ := fiberMapOfCommSq sq₁ hv_DC
  let m₂ := fiberMapOfCommSq sq₂ hv_DC
  let f_C := vertexFiberMap P₁ P₂ (overOfPresheafMap τ) (overOfPresheafMap_w τ) v_C
  let f_D := vertexFiberMap Q₁ Q₂ (overOfPresheafMap κ) (overOfPresheafMap_w κ) v_D
  have hL : (m₁ ≫ f_C) ≫ pullback.fst P₂ v_C =
      pullback.fst Q₁ v_D ≫
        (overOfPresheafMap (evaluationFamily C F₁ A') ≫ overOfPresheafMap τ) :=
    (Category.assoc m₁ f_C _).trans
      ((congrArg (m₁ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.assoc m₁ _ _).symm.trans
          ((congrArg (· ≫ overOfPresheafMap τ) (pullback.lift_fst _ _ _)).trans
            (Category.assoc _ _ _))))
  have hR : (f_D ≫ m₂) ≫ pullback.fst P₂ v_C =
      pullback.fst Q₁ v_D ≫
        (overOfPresheafMap κ ≫ overOfPresheafMap (evaluationFamily C F₂ A')) :=
    (Category.assoc f_D m₂ _).trans
      ((congrArg (f_D ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.assoc f_D _ _).symm.trans
          ((congrArg (· ≫ overOfPresheafMap (evaluationFamily C F₂ A')) (pullback.lift_fst _ _ _)).trans
            (Category.assoc _ _ _))))
  exact hL.trans ((congrArg (pullback.fst Q₁ v_D ≫ ·) (family_natural C F₁ A' τ)).trans hR.symm)

private theorem point_comp_presheafFiberComparison_eq_sectionEval
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A' : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] A').obj) (x' : (F.obj A').obj)
    (he_D1 : stdSimplex.δ (1 : Fin 2) ≫ sliceConstantBaseEdge C F A' v x' =
      SSet.const (topNerveVertex (sliceDiscrete C A') (sliceStart C A' v)))
    (p₀ : (Δ[0] : SSet.{u}) ⟶ cgSingular.obj (F.obj A'))
    (hp₀ : p₀ ≫ presheafFiberComparison (sliceDiscrete C A')
        (constantValues (sliceDiscrete C A') (F.obj A')) (sliceStart C A' v) =
      pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ sliceConstantSection C F A' v x')
        (𝟙 (Δ[0] : SSet.{u}))
        (by rw [Category.id_comp, Category.assoc]; exact he_D1)) :
    let D := sliceDiscrete C A'
    let G_F := constantValues D (F.obj A')
    let Q_F := (overOfPresheaf D G_F).hom
    let s_const := sliceConstantSection C F A' v x'
    let e_D := sliceConstantBaseEdge C F A' v x'
    p₀ ≫ presheafFiberComparison D G_F (sliceStart C A' v) ≫
        eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D ↦ pullback Q_F u)
          he_D1.symm) =
      sectionDiagramPoint Q_F s_const ≫ edgeSectionEvaluation Q_F e_D 1 := by
  intro D G_F Q_F s_const e_D
  have hsec := sectionDiagramPoint_pointSectionEvaluation Q_F s_const (stdSimplex.δ (1 : Fin 2))
  have hLHS : p₀ ≫ presheafFiberComparison D G_F (sliceStart C A' v) ≫
        eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D ↦ pullback Q_F u)
          he_D1.symm) =
      pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ s_const) (𝟙 (Δ[0] : SSet.{u}))
        (by rw [Category.id_comp, Category.assoc]; exact he_D1) ≫
        eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D ↦ pullback Q_F u)
          he_D1.symm) :=
    (Category.assoc p₀ (presheafFiberComparison D G_F (sliceStart C A' v)) _).symm.trans
      (congrArg (· ≫ _) hp₀)
  have hw_const_base : (stdSimplex.δ (1 : Fin 2) ≫ s_const) ≫ Q_F =
      SSet.const (topNerveVertex D (sliceStart C A' v)) :=
    (Category.assoc (stdSimplex.δ (1 : Fin 2)) s_const Q_F).trans he_D1
  have hcast : ∀ {u₁ u₂ : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D}
      (hu₁ : (stdSimplex.δ (1 : Fin 2) ≫ s_const) ≫ Q_F = u₁) (hu₂ : u₁ = u₂),
      pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ s_const) (𝟙 (Δ[0] : SSet.{u}))
          (by rw [Category.id_comp]; exact hu₁) ≫
        eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D ↦ pullback Q_F u) hu₂) =
      vertexDiagramPoint Q_F (stdSimplex.δ (1 : Fin 2) ≫ s_const) ≫
        eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D ↦ pullback Q_F u)
          (hu₁.trans hu₂)) := by
    rintro _ _ rfl rfl
    simp [vertexDiagramPoint]
  exact (hLHS.trans (hcast hw_const_base he_D1.symm)).trans hsec.symm

private theorem presheaf_vertexFiber_commSq
    {C : TopologicalCategory.{u, u}} {F₁ F₂ : TopPresheaf C}
    (τ : TopPresheafMap (𝟙 C) F₁ F₂) (A : C.Obj)
    {u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C}
    (hu : u = SSet.const (topNerveVertex C A))
    {X₁ X₂ : TopCat.{u}}
    (e₁ : cgSingular.obj (F₁.obj A) ≅ TopCat.toSSet.obj X₁)
    (e₂ : cgSingular.obj (F₂.obj A) ≅ TopCat.toSSet.obj X₂)
    (g : X₁ ⟶ X₂)
    (hg : cgSingular.map (τ.app A) ≫ e₂.hom = e₁.hom ≫ TopCat.toSSet.map g) :
    CommSq
      (e₁.inv ≫ presheafFiberComparison C F₁ A ≫
        eqToHom (congrArg (fun w : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C ↦
          pullback (overOfPresheaf C F₁).hom w) hu.symm))
      (TopCat.toSSet.map g)
      (vertexFiberMap (overOfPresheaf C F₁).hom (overOfPresheaf C F₂).hom
        (overOfPresheafMap τ) (overOfPresheafMap_w τ) u)
      (e₂.inv ≫ presheafFiberComparison C F₂ A ≫
        eqToHom (congrArg (fun w : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C ↦
          pullback (overOfPresheaf C F₂).hom w) hu.symm)) := by
  subst hu
  refine ⟨?_⟩
  have h1 : (e₁.inv ≫ presheafFiberComparison C F₁ A ≫
      eqToHom (congrArg (fun w : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C ↦
        pullback (overOfPresheaf C F₁).hom w) rfl)) =
      e₁.inv ≫ presheafFiberComparison C F₁ A := by simp
  have h2 : (e₂.inv ≫ presheafFiberComparison C F₂ A ≫
      eqToHom (congrArg (fun w : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C ↦
        pullback (overOfPresheaf C F₂).hom w) rfl)) =
      e₂.inv ≫ presheafFiberComparison C F₂ A := by simp
  have hev : e₁.inv ≫ cgSingular.map (τ.app A) = TopCat.toSSet.map g ≫ e₂.inv :=
    (Iso.eq_comp_inv e₂).2
      ((Category.assoc e₁.inv _ e₂.hom).trans
        ((congrArg (e₁.inv ≫ ·) hg).trans
          ((Category.assoc e₁.inv e₁.hom _).symm.trans
            (by rw [Iso.inv_hom_id, Category.id_comp]))))
  exact (congrArg (· ≫ _) h1).trans
    ((Category.assoc e₁.inv (presheafFiberComparison C F₁ A) _).trans
      ((congrArg (e₁.inv ≫ ·) (presheafFiberComparison_naturality_overId τ A)).trans
        ((Category.assoc e₁.inv (cgSingular.map (τ.app A)) _).symm.trans
          (((congrArg (· ≫ _) hev).trans (Category.assoc _ e₂.inv _)).trans
            (congrArg (TopCat.toSSet.map g ≫ ·) h2.symm)))))

private theorem presheaf_fiberMap_comm
    {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D}
    (τ : TopPresheafMap Φ F G) (A : C.Obj)
    {u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C}
    {w : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D}
    (hu : u = SSet.const (topNerveVertex C A))
    (hw : w = SSet.const (topNerveVertex D (Φ.obj A)))
    (huw : u ≫ topologicalNerveMap Φ = w)
    {X₁ X₂ : TopCat.{u}}
    (e₁ : cgSingular.obj (F.obj A) ≅ TopCat.toSSet.obj X₁)
    (e₂ : cgSingular.obj (G.obj (Φ.obj A)) ≅ TopCat.toSSet.obj X₂)
    (g : X₁ ⟶ X₂)
    (hg : e₁.inv ≫ cgSingular.map (τ.app A) ≫ e₂.hom = TopCat.toSSet.map g) :
    (e₁.inv ≫ presheafFiberComparison C F A ≫
        eqToHom (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C ↦
          pullback (overOfPresheaf C F).hom z) hu.symm)) ≫
      fiberMapOfCommSq (CommSq.mk (overOfPresheafMap_w τ)) huw =
    TopCat.toSSet.map g ≫
      (e₂.inv ≫ presheafFiberComparison D G (Φ.obj A) ≫
        eqToHom (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D ↦
          pullback (overOfPresheaf D G).hom z) hw.symm)) := by
  have hcomp := fiberMapOfCommSq_presheaf_comp τ A hu huw
  have hev : e₁.inv ≫ cgSingular.map (τ.app A) = TopCat.toSSet.map g ≫ e₂.inv :=
    (Iso.eq_comp_inv e₂).2 ((Category.assoc e₁.inv _ e₂.hom).trans hg)
  refine (Category.assoc e₁.inv _ _).trans ?_
  refine (congrArg (e₁.inv ≫ ·) hcomp).trans ?_
  refine (Category.assoc e₁.inv (cgSingular.map (τ.app A)) _).symm.trans ?_
  exact (congrArg (· ≫ _) hev).trans (Category.assoc (TopCat.toSSet.map g) e₂.inv _)

private def unitEvalXFib1 (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (A' B : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] A').obj)
    (x' : (F.obj A').obj) (y : (F.obj B).obj) :
    pullback (overOfPresheaf (sliceDiscrete C A')
        (constantValues (sliceDiscrete C A') ((represented C B).obj A'))).hom
      (stdSimplex.δ (1 : Fin 2) ≫ sliceConstantBaseEdge C F A' v x') ⟶
    pullback (overOfPresheaf (sliceDiscrete C A')
        (constantValues (sliceDiscrete C A') (F.obj A'))).hom
      (stdSimplex.δ (1 : Fin 2) ≫ sliceConstantBaseEdge C F A' v x') :=
  let D := sliceDiscrete C A'
  let κ_y := constantValuesMap D ((representedEval C F B y).app A')
  vertexFiberMap _ _ (overOfPresheafMap κ_y) (overOfPresheafMap_w κ_y)
    (stdSimplex.δ (1 : Fin 2) ≫ sliceConstantBaseEdge C F A' v x')

private def unitEvalYFib1 (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (A' B : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] A').obj)
    (x' : (F.obj A').obj) (y : (F.obj B).obj) :
    pullback (overOfPresheaf C (represented C B)).hom
      (stdSimplex.δ (1 : Fin 2) ≫
        ((sliceConstantSection C F A' v x' ≫ overOfPresheafMap (evaluationFamily C F A')) ≫
          (overOfPresheaf C F).hom)) ⟶
    pullback (overOfPresheaf C F).hom
      (stdSimplex.δ (1 : Fin 2) ≫
        ((sliceConstantSection C F A' v x' ≫ overOfPresheafMap (evaluationFamily C F A')) ≫
          (overOfPresheaf C F).hom)) :=
  let τ_y := representedEval C F B y
  vertexFiberMap _ _ (overOfPresheafMap τ_y) (overOfPresheafMap_w τ_y) _

private def unitEvalFibMapR1 (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (A' B : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] A').obj)
    (x' : (F.obj A').obj) :
    pullback (overOfPresheaf (sliceDiscrete C A')
        (constantValues (sliceDiscrete C A') ((represented C B).obj A'))).hom
      (stdSimplex.δ (1 : Fin 2) ≫ sliceConstantBaseEdge C F A' v x') ⟶
    pullback (overOfPresheaf C (represented C B)).hom
      (stdSimplex.δ (1 : Fin 2) ≫
        ((sliceConstantSection C F A' v x' ≫ overOfPresheafMap (evaluationFamily C F A')) ≫
          (overOfPresheaf C F).hom)) :=
  let he_DC := (sliceConstantBaseEdge_original C F A' v x').1
  fiberMapOfCommSq (CommSq.mk (overOfPresheafMap_w (evaluationFamily C (represented C B) A')))
    ((Category.assoc (stdSimplex.δ (1 : Fin 2)) (sliceConstantBaseEdge C F A' v x') _).trans
      (congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) he_DC))

private def unitEvalFibMapF1 (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (A' : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] A').obj)
    (x' : (F.obj A').obj) :
    pullback (overOfPresheaf (sliceDiscrete C A')
        (constantValues (sliceDiscrete C A') (F.obj A'))).hom
      (stdSimplex.δ (1 : Fin 2) ≫ sliceConstantBaseEdge C F A' v x') ⟶
    pullback (overOfPresheaf C F).hom
      (stdSimplex.δ (1 : Fin 2) ≫
        ((sliceConstantSection C F A' v x' ≫ overOfPresheafMap (evaluationFamily C F A')) ≫
          (overOfPresheaf C F).hom)) :=
  let he_DC := (sliceConstantBaseEdge_original C F A' v x').1
  fiberMapOfCommSq (CommSq.mk (overOfPresheafMap_w (evaluationFamily C F A')))
    ((Category.assoc (stdSimplex.δ (1 : Fin 2)) (sliceConstantBaseEdge C F A' v x') _).trans
      (congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) he_DC))

private def unitEvalTailVD (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (A' : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] A').obj)
    (x' : (F.obj A').obj) :
    cgSingular.obj (F.obj A') ⟶
      pullback (overOfPresheaf (sliceDiscrete C A')
          (constantValues (sliceDiscrete C A') (F.obj A'))).hom
        (stdSimplex.δ (1 : Fin 2) ≫ sliceConstantBaseEdge C F A' v x') :=
  presheafFiberComparison (sliceDiscrete C A')
      (constantValues (sliceDiscrete C A') (F.obj A')) (sliceStart C A' v) ≫
    eqToHom (congrArg
      (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (sliceDiscrete C A') ↦
        pullback (overOfPresheaf (sliceDiscrete C A')
          (constantValues (sliceDiscrete C A') (F.obj A'))).hom u)
      (sliceConstantSection_base_endpoints C F A' v x').1.symm)

private def UnitEvalSpanGapCondition (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (A' B : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] A').obj)
    (x' : (F.obj A').obj) (y : (F.obj B).obj) : Prop :=
  ∃ (R₁ : KanFibrationReplacement (unitEvalXFib1 C F A' B v x' y))
    (T₁ : KanFibrationReplacement (unitEvalYFib1 C F A' B v x' y))
    (m₁ : R₁.obj ⟶ T₁.obj)
    (s₁ : CommSq m₁ R₁.p T₁.p (unitEvalFibMapF1 C F A' v x')),
    R₁.i ≫ m₁ = unitEvalFibMapR1 C F A' B v x' ≫ T₁.i ∧
    HasSimplicialHomotopyInverse
      (spanGap s₁
        (sectionDiagramPoint
            (overOfPresheaf (sliceDiscrete C A')
              (constantValues (sliceDiscrete C A') (F.obj A'))).hom
            (sliceConstantSection C F A' v x') ≫
          edgeSectionEvaluation
            (overOfPresheaf (sliceDiscrete C A')
              (constantValues (sliceDiscrete C A') (F.obj A'))).hom
            (sliceConstantBaseEdge C F A' v x') 1))

private theorem exists_sliceConstantSection_source_lift
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) (A' : C.Obj) {A : C.Obj}
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] A').obj) (x' : (F.obj A').obj) :
    let Q_F := (overOfPresheaf (sliceDiscrete C A')
      (constantValues (sliceDiscrete C A') (F.obj A'))).hom
    ∃ σ₀ : (cgSingular.obj (F.obj A')) _⦋0⦌,
      (∀ u : SimplexCategory.toTop.{u}.obj ⦋0⦌, singEval σ₀ u = x') ∧
      SSet.yonedaEquiv.symm σ₀ ≫ unitEvalTailVD C F A' v x' =
        sectionDiagramPoint Q_F (sliceConstantSection C F A' v x') ≫
          edgeSectionEvaluation Q_F (sliceConstantBaseEdge C F A' v x') 1 := by
  intro Q_F
  let D := sliceDiscrete C A'
  let G_F := constantValues D (F.obj A')
  let s_const := sliceConstantSection C F A' v x'
  have he_D1 := (sliceConstantSection_base_endpoints C F A' v x').1
  have hw_const_base : (stdSimplex.δ (1 : Fin 2) ≫ s_const) ≫ Q_F =
      SSet.const (topNerveVertex D (sliceStart C A' v)) :=
    (Category.assoc (stdSimplex.δ (1 : Fin 2)) s_const Q_F).trans he_D1
  have hw_const_data : coneData D G_F (stdSimplex.δ (1 : Fin 2) ≫ s_const) =
      valueData D G_F (sliceStart C A' v) x' :=
    (strictTotalEdge_faces D G_F (sliceStep C A' v) x' s_const
      (sliceConstantSection_chart C F A' v x')).1
  obtain ⟨σ₀, hσ₀_eval, hσ₀_comp⟩ :=
    exists_singular_zero_lift_of_coneData D G_F (sliceStart C A' v) x'
      (stdSimplex.δ (1 : Fin 2) ≫ s_const) hw_const_base hw_const_data
  exact ⟨σ₀, hσ₀_eval,
    point_comp_presheafFiberComparison_eq_sectionEval C F A' v x' he_D1
      (SSet.yonedaEquiv.symm σ₀) hσ₀_comp⟩

private theorem generic_unit_comparesFibers
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (A A' B : C.Obj)
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] A').obj)
    (x' : (F.obj A').obj) (y : (F.obj B).obj)
    {X_UD X_VD X_UC X_VC P_top Q_top : TopCat.{u}}
    (e_UD : cgSingular.obj ((represented C B).obj A') ≅ TopCat.toSSet.obj X_UD)
    (e_VD : cgSingular.obj (F.obj A') ≅ TopCat.toSSet.obj X_VD)
    (e_UC : cgSingular.obj ((represented C B).obj A) ≅ TopCat.toSSet.obj X_UC)
    (e_VC : cgSingular.obj (F.obj A) ≅ TopCat.toSSet.obj X_VC)
    (ev_D : X_UD ⟶ X_VD) (ev_C : X_UC ⟶ X_VC)
    (act_U : X_UD ⟶ X_UC) (act_V : X_VD ⟶ X_VC)
    (a_top : P_top ⟶ X_UD) (p_top : P_top ⟶ Q_top) (b_top : Q_top ⟶ X_VD)
    (hev_D : cgSingular.map ((representedEval C F B y).app A') ≫ e_VD.hom =
      e_UD.hom ≫ TopCat.toSSet.map ev_D)
    (hev_C : cgSingular.map ((representedEval C F B y).app A) ≫ e_VC.hom =
      e_UC.hom ≫ TopCat.toSSet.map ev_C)
    (hact_U : e_UD.inv ≫ cgSingular.map (actAt C (represented C B) v) ≫ e_UC.hom =
      TopCat.toSSet.map act_U)
    (hact_V : e_VD.inv ≫ cgSingular.map (actAt C F v) ≫ e_VC.hom =
      TopCat.toSSet.map act_V)
    (h_top1 : IsHomotopyCartesian (TopCat.toSSet.map a_top) (TopCat.toSSet.map p_top)
      (TopCat.toSSet.map ev_D) (TopCat.toSSet.map b_top))
    (h_top2 : IsHomotopyCartesian (TopCat.toSSet.map a_top ≫ TopCat.toSSet.map act_U)
      (TopCat.toSSet.map p_top) (TopCat.toSSet.map ev_C)
      (TopCat.toSSet.map b_top ≫ TopCat.toSSet.map act_V)) :
    ComparesFibers
      (unitEvalXFib1 C F A' B v x' y)
      (unitEvalYFib1 C F A' B v x' y)
      (unitEvalFibMapR1 C F A' B v x')
      (unitEvalFibMapF1 C F A' v x')
      (TopCat.toSSet.map b_top ≫ (e_VD.inv ≫ unitEvalTailVD C F A' v x')) := by
  let D := sliceDiscrete C A'
  let R_B := represented C B
  let τ_y := representedEval C F B y
  let G_R := constantValues D (R_B.obj A')
  let G_F := constantValues D (F.obj A')
  let κ_y : TopPresheafMap (𝟙 D) G_R G_F := constantValuesMap D (τ_y.app A')
  let Q_R := (overOfPresheaf D G_R).hom
  let Q_F := (overOfPresheaf D G_F).hom
  let P_R := (overOfPresheaf C R_B).hom
  let π_F := (overOfPresheaf C F).hom
  let s_const := sliceConstantSection C F A' v x'
  let e_D := sliceConstantBaseEdge C F A' v x'
  let s := s_const ≫ overOfPresheafMap (evaluationFamily C F A')
  let e_C := s ≫ π_F
  obtain ⟨he_DC, he_C1, _⟩ := sliceConstantBaseEdge_original C F A' v x'
  have he_D1 := (sliceConstantSection_base_endpoints C F A' v x').1
  have he_DC1 : (stdSimplex.δ (1 : Fin 2) ≫ e_D) ≫ topologicalNerveMap (sliceForget C A') =
      stdSimplex.δ (1 : Fin 2) ≫ e_C :=
    (Category.assoc (stdSimplex.δ (1 : Fin 2)) e_D _).trans
      (congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) he_DC)
  let x_Dfib1 := unitEvalXFib1 C F A' B v x' y
  let y_fib1 := unitEvalYFib1 C F A' B v x' y
  let fibMap_R1 := unitEvalFibMapR1 C F A' B v x'
  let fibMap_F1 := unitEvalFibMapF1 C F A' v x'
  let φ_VD : TopCat.toSSet.obj X_VD ⟶ pullback Q_F (stdSimplex.δ (1 : Fin 2) ≫ e_D) :=
    e_VD.inv ≫ unitEvalTailVD C F A' v x'
  let a₀ := TopCat.toSSet.map a_top
  let p₀ := TopCat.toSSet.map p_top
  let b₀ := TopCat.toSSet.map b_top
  have hQ_R : rightFibrations Q_R := rightFibrations_overOfPresheaf D G_R
  have hQ_F : rightFibrations Q_F := rightFibrations_overOfPresheaf D G_F
  have hP_R : rightFibrations P_R := rightFibrations_overOfPresheaf C R_B
  have hπ_F : rightFibrations π_F := rightFibrations_overOfPresheaf C F
  let : (pullback Q_R (stdSimplex.δ (1 : Fin 2) ≫ e_D)).KanComplex :=
    kanComplex_pullback_of_rightFibrations Q_R hQ_R _
  let : (pullback Q_F (stdSimplex.δ (1 : Fin 2) ≫ e_D)).KanComplex :=
    kanComplex_pullback_of_rightFibrations Q_F hQ_F _
  let : (pullback P_R (stdSimplex.δ (1 : Fin 2) ≫ e_C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations P_R hP_R _
  let : (pullback π_F (stdSimplex.δ (1 : Fin 2) ≫ e_C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations π_F hπ_F _
  have sq_eval1_comm : CommSq fibMap_R1 x_Dfib1 y_fib1 fibMap_F1 :=
    evaluationFamily_fiberMap_comm C R_B F A' τ_y he_DC1
  let d₁ := sliceStart C A' v
  let φ_UD : TopCat.toSSet.obj X_UD ⟶ pullback Q_R (stdSimplex.δ (1 : Fin 2) ≫ e_D) :=
    e_UD.inv ≫ presheafFiberComparison D G_R d₁ ≫
      eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve D ↦ pullback Q_R u)
        he_D1.symm)
  let φ_UC : TopCat.toSSet.obj X_UC ⟶ pullback P_R (stdSimplex.δ (1 : Fin 2) ≫ e_C) :=
    e_UC.inv ≫ presheafFiberComparison C R_B A ≫
      eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C ↦ pullback P_R u)
        he_C1.symm)
  let φ_VC : TopCat.toSSet.obj X_VC ⟶ pullback π_F (stdSimplex.δ (1 : Fin 2) ≫ e_C) :=
    e_VC.inv ≫ presheafFiberComparison C F A ≫
      eqToHom (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C ↦ pullback π_F u)
        he_C1.symm)
  have hφ_UD_we : simplicialGeometricWeakEquivalences φ_UD :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences_presheafFiberComparison D G_R d₁)
        (simplicialGeometricWeakEquivalences.of_isIso _))
  have hφ_VD_we : simplicialGeometricWeakEquivalences φ_VD :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences_presheafFiberComparison D G_F d₁)
        (simplicialGeometricWeakEquivalences.of_isIso _))
  have hφ_UC_we : simplicialGeometricWeakEquivalences φ_UC :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences_presheafFiberComparison C R_B A)
        (simplicialGeometricWeakEquivalences.of_isIso _))
  have hφ_VC_we : simplicialGeometricWeakEquivalences φ_VC :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences_presheafFiberComparison C F A)
        (simplicialGeometricWeakEquivalences.of_isIso _))
  have hcube_left : CommSq φ_UD (TopCat.toSSet.map ev_D) x_Dfib1 φ_VD :=
    presheaf_vertexFiber_commSq κ_y d₁ he_D1 e_UD e_VD ev_D hev_D
  have hcube_right : CommSq φ_UC (TopCat.toSSet.map ev_C) y_fib1 φ_VC :=
    presheaf_vertexFiber_commSq τ_y A he_C1 e_UC e_VC ev_C hev_C
  have hcube_top : φ_UD ≫ fibMap_R1 = TopCat.toSSet.map act_U ≫ φ_UC :=
    presheaf_fiberMap_comm (evaluationFamily C R_B A') d₁ he_D1 he_C1 he_DC1
      e_UD e_UC act_U
      ((congrArg (e_UD.inv ≫ · ≫ e_UC.hom)
        (congrArg cgSingular.map (family_start C R_B A' v))).trans hact_U)
  have hcube_bot : φ_VD ≫ fibMap_F1 = TopCat.toSSet.map act_V ≫ φ_VC :=
    presheaf_fiberMap_comm (evaluationFamily C F A') d₁ he_D1 he_C1 he_DC1
      e_VD e_VC act_V
      ((congrArg (e_VD.inv ≫ · ≫ e_VC.hom)
        (congrArg cgSingular.map (family_start C F A' v))).trans hact_V)
  have h_VD : IsHomotopyCartesian (a₀ ≫ φ_UD) p₀ x_Dfib1 (b₀ ≫ φ_VD) :=
    (pasteEval_iff h_top1.toCommSq
      (isHomotopyCartesian_of_horizontal_we hcube_left hφ_UD_we hφ_VD_we)).1 h_top1
  have h_VC : IsHomotopyCartesian ((a₀ ≫ φ_UD) ≫ fibMap_R1) p₀ y_fib1
      ((b₀ ≫ φ_VD) ≫ fibMap_F1) := by
    have hpasted := (pasteEval_iff h_top2.toCommSq
      (isHomotopyCartesian_of_horizontal_we hcube_right hφ_UC_we hφ_VC_we)).1 h_top2
    have htop_eq : (a₀ ≫ TopCat.toSSet.map act_U) ≫ φ_UC =
        (a₀ ≫ φ_UD) ≫ fibMap_R1 :=
      (Category.assoc _ _ _).trans ((congrArg (a₀ ≫ ·) hcube_top.symm).trans
        (Category.assoc _ _ _).symm)
    have hbot_eq : (b₀ ≫ TopCat.toSSet.map act_V) ≫ φ_VC =
        (b₀ ≫ φ_VD) ≫ fibMap_F1 :=
      (Category.assoc _ _ _).trans ((congrArg (b₀ ≫ ·) hcube_bot.symm).trans
        (Category.assoc _ _ _).symm)
    exact isHomotopyCartesian_congr htop_eq hbot_eq hpasted
  exact comparesFibers sq_eval1_comm h_VD h_VC

private theorem regroup_unit_comparesFibers
    (k n : ℕ) (p : IntervalPartitionPoset.{u})
    (A B : HASpec.WreathOvercategoryEquivSpec.WObj)
    (f : OuterRect (HASpec.WreathOvercategoryEquivSpec.idx A.1) p)
    (x' : ((wreathIntervalPresheaf k n p).obj
      (regroupWreathObject A p (outerRectComponent p f))).obj)
    (y : ((wreathIntervalPresheaf k n p).obj B).obj)
    (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y))) :
    ComparesFibers
      (unitEvalXFib1 (W₀ k) (wreathIntervalPresheaf k n p)
        (regroupWreathObject A p (outerRectComponent p f)) B (wideUnit A p f k) x' y)
      (unitEvalYFib1 (W₀ k) (wreathIntervalPresheaf k n p)
        (regroupWreathObject A p (outerRectComponent p f)) B (wideUnit A p f k) x' y)
      (unitEvalFibMapR1 (W₀ k) (wreathIntervalPresheaf k n p)
        (regroupWreathObject A p (outerRectComponent p f)) B (wideUnit A p f k) x')
      (unitEvalFibMapF1 (W₀ k) (wreathIntervalPresheaf k n p)
        (regroupWreathObject A p (outerRectComponent p f)) (wideUnit A p f k) x')
      (TopCat.toSSet.map
          (componentIncl (A := regroupWreathObject A p (outerRectComponent p f)) p
            (regroupComponent p) k n) ≫
        ((valueSingIso k n (regroupWreathObject A p (outerRectComponent p f)) p).inv ≫
          unitEvalTailVD (W₀ k) (wreathIntervalPresheaf k n p)
            (regroupWreathObject A p (outerRectComponent p f)) (wideUnit A p f k) x')) :=
  generic_unit_comparesFibers (W₀ k) (wreathIntervalPresheaf k n p)
    A (regroupWreathObject A p (outerRectComponent p f)) B
    (wideUnit A p f k) x' y
    (wideSingIso k (regroupWreathObject A p (outerRectComponent p f)) B)
    (valueSingIso k n (regroupWreathObject A p (outerRectComponent p f)) p)
    (wideSingIso k A B)
    (valueSingIso k n A p)
    (evalWideMap p y) (evalWideMap p y)
    (allUnitArrows p f) (allUnitValues p f)
    (arrowIncl (A := regroupWreathObject A p (outerRectComponent p f)) p (regroupComponent p) y hd)
    (evalFixedMap (A := regroupWreathObject A p (outerRectComponent p f)) p (regroupComponent p) y hd)
    (componentIncl (A := regroupWreathObject A p (outerRectComponent p f)) p (regroupComponent p) k n)
    (wideSingIso_eval p y)
    (wideSingIso_eval p y)
    (wideSingIso_actAt_unit (k := k) (A := A) (B := B) p f)
    (valueSingIso_actAt_unit (k := k) (n := n) (A := A) p f)
    (evalWide_cartesian (A := regroupWreathObject A p (outerRectComponent p f)) p
      (regroupComponent p) y hd).flip
    (unitFull p y hd f)

private theorem valueSingIso_hom_eval {k n : ℕ} {A₀ : HASpec.WreathOvercategoryEquivSpec.WObj}
    (p : IntervalPartitionPoset.{u}) (d : SimplexCategoryᵒᵖ)
    (σ : (cgSingular.obj ((wreathIntervalPresheaf k n p).obj A₀)).obj d)
    (u : SimplexCategory.toTop.{u}.obj d.unop) :
    (((valueSingIso k n A₀ p).hom.app d σ).down.hom u) = singEval σ u := by
  unfold valueSingIso
  exact cgSubspaceSingularIso_apply _ _ d σ u

/-- Given `A, B : WObj`, an outer configuration `f` on `A`, a regrouped lift `x'` on `A'`,
and a bijective-component target `y` on `B`, the vertex-fiber comparison square at `sliceStart`
compares homotopy fibers over `sectionDiagramPoint Q_F s_const ≫ edgeSectionEvaluation Q_F e_D 1`. -/
private theorem regroup_unit_fiber_spanGap
    (k n : ℕ) (p : IntervalPartitionPoset.{u})
    (A B : HASpec.WreathOvercategoryEquivSpec.WObj)
    (f : OuterRect (HASpec.WreathOvercategoryEquivSpec.idx A.1) p)
    (x' : ((wreathIntervalPresheaf k n p).obj
      (regroupWreathObject A p (outerRectComponent p f))).obj)
    (hx'_forget : wreathForgetInnerOrdinary k n
      (regroupWreathObject A p (outerRectComponent p f)) p x' = regroupOuterRect p)
    (y : ((wreathIntervalPresheaf k n p).obj B).obj)
    (hd : Function.Bijective (outerRectComponent p (wreathForgetInnerOrdinary k n B p y))) :
    UnitEvalSpanGapCondition (W₀ k) (wreathIntervalPresheaf k n p)
      (regroupWreathObject A p (outerRectComponent p f)) B (wideUnit A p f k) x' y := by
  dsimp only [UnitEvalSpanGapCondition]
  let C := W₀ k
  let F := wreathIntervalPresheaf k n p
  let A' := regroupWreathObject A p (outerRectComponent p f)
  let v := wideUnit A p f k
  let tail_VD := unitEvalTailVD C F A' v x'
  let φ_VD := (valueSingIso k n A' p).inv ≫ tail_VD
  let b₀ := TopCat.toSSet.map (componentIncl (A := A') p (regroupComponent p) k n)
  let hlift := exists_sliceConstantSection_source_lift C F A' v x'
  let σ₀ := hlift.choose
  have hσ₀_eval := hlift.choose_spec.1
  have hσ₀_tail := hlift.choose_spec.2
  have hx'_comp : outerRectComponent p (wreathForgetInnerOrdinary k n A' p x') =
      regroupComponent p := by
    rw [hx'_forget]
    exact outerRectComponent_regroupOuterRect p
  let τ₀ : (TopCat.toSSet.obj ↧(WreathRectPiece k A' (wreathApex n) p)) _⦋0⦌ :=
    (valueSingIso k n A' p).hom.app (op ⦋0⦌) σ₀
  let q₀ : (TopCat.toSSet.obj
      ↧{ z : WreathRectPiece k A' (wreathApex n) p //
        outerRectComponent p (wreathForgetInnerOrdinary k n A' p z) = regroupComponent p }) _⦋0⦌ :=
    ULift.up (TopCat.ofHom (ContinuousMap.const _ ⟨x', hx'_comp⟩))
  have hq₀_b₀ : SSet.yonedaEquiv.symm q₀ ≫ b₀ = SSet.yonedaEquiv.symm τ₀ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro u
    exact (hσ₀_eval u).symm.trans (valueSingIso_hom_eval p (op ⦋0⦌) σ₀ u).symm
  have hτ₀_inv : SSet.yonedaEquiv.symm τ₀ ≫ (valueSingIso k n A' p).inv =
      SSet.yonedaEquiv.symm σ₀ :=
    yonedaEquiv_symm_comp_iso_inv (valueSingIso k n A' p) σ₀
  let pt_Q0 := SSet.yonedaEquiv.symm q₀
  have hpt_Q0_eq : pt_Q0 ≫ (b₀ ≫ φ_VD) =
      sectionDiagramPoint
          (overOfPresheaf (sliceDiscrete C A')
            (constantValues (sliceDiscrete C A') (F.obj A'))).hom
          (sliceConstantSection C F A' v x') ≫
        edgeSectionEvaluation
          (overOfPresheaf (sliceDiscrete C A')
            (constantValues (sliceDiscrete C A') (F.obj A'))).hom
          (sliceConstantBaseEdge C F A' v x') 1 :=
    ((Category.assoc pt_Q0 b₀ φ_VD).symm.trans
      ((congrArg (· ≫ φ_VD) hq₀_b₀).trans
        ((Category.assoc (SSet.yonedaEquiv.symm τ₀) (valueSingIso k n A' p).inv tail_VD).symm.trans
          (congrArg (· ≫ tail_VD) hτ₀_inv)))).trans hσ₀_tail
  obtain ⟨R₁, T₁, m₁, s₁, hm₁, hspan₁⟩ := regroup_unit_comparesFibers k n p A B f x' y hd
  exact ⟨R₁, T₁, m₁, s₁, hm₁,
    hasSimplicialHomotopyInverse_spanGap_congr s₁ hpt_Q0_eq (hspan₁ pt_Q0)⟩

/-- Generic section-evaluation homotopy equivalence for any presheaf `F` on `C` given a
vertex-fiber comparison at `sliceStart`. -/
private theorem generic_edgeSectionEvaluation_homotopyInverse
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C)
    (A A' B : C.Obj) [IsIso (foldSlice C B)]
    (v : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] A').obj)
    (x' : (F.obj A').obj)
    (t : (TotalAt C F) _⦋0⦌) (y : (F.obj B).obj)
    (ht_cone : coneData C F (SSet.yonedaEquiv.symm t) = valueData C F B y)
    (h_unit_span : UnitEvalSpanGapCondition C F A' B v x' y) :
    let s := sliceConstantSection C F A' v x' ≫ overOfPresheafMap (evaluationFamily C F A')
    let q_t := simplicialOvercategoryProjection
      (SSet.const t : (Δ[0] : SSet.{u}) ⟶ TotalAt C F)
    HasSimplicialHomotopyInverse (edgeSectionEvaluation q_t s (1 : Fin 2)) := by
  intro s q_t
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let R_B := represented C B
  let τ_y := representedEval C F B y
  let P_R := (overOfPresheaf C R_B).hom
  let π_F := (overOfPresheaf C F).hom
  let e_C := s ≫ π_F
  let y_sec := sectionSpacePostcompose P_R π_F (overOfPresheafMap τ_y) (overOfPresheafMap_w τ_y) e_C
  let y_fib1 := vertexFiberMap P_R π_F (overOfPresheafMap τ_y) (overOfPresheafMap_w τ_y)
    (stdSimplex.δ (1 : Fin 2) ≫ e_C)
  obtain ⟨T_sec, T_fib, m_rep, sq_rep, hm_rep, hiff_rep⟩ :=
    exists_represented_slice_replacements C F B y t ht_cone s (1 : Fin 2)
  rw [hiff_rep]
  let D := sliceDiscrete C A'
  let G_R := constantValues D (R_B.obj A')
  let G_F := constantValues D (F.obj A')
  let κ_y : TopPresheafMap (𝟙 D) G_R G_F := constantValuesMap D (τ_y.app A')
  let Q_R := (overOfPresheaf D G_R).hom
  let Q_F := (overOfPresheaf D G_F).hom
  let s_const := sliceConstantSection C F A' v x'
  let e_D := sliceConstantBaseEdge C F A' v x'
  have hQ_R : rightFibrations Q_R := rightFibrations_overOfPresheaf D G_R
  have hQ_F : rightFibrations Q_F := rightFibrations_overOfPresheaf D G_F
  have hP_R : rightFibrations P_R := rightFibrations_overOfPresheaf C R_B
  have hπ_F : rightFibrations π_F := rightFibrations_overOfPresheaf C F
  obtain ⟨he_DC, _, _⟩ := sliceConstantBaseEdge_original C F A' v x'
  obtain ⟨he_D1, he_D0⟩ := sliceConstantSection_base_endpoints C F A' v x'
  let sq_evalR : CommSq (overOfPresheafMap (evaluationFamily C R_B A')) Q_R P_R
      (topologicalNerveMap (sliceForget C A')) :=
    CommSq.mk (overOfPresheafMap_w (evaluationFamily C R_B A'))
  let sq_evalF : CommSq (overOfPresheafMap (evaluationFamily C F A')) Q_F π_F
      (topologicalNerveMap (sliceForget C A')) :=
    CommSq.mk (overOfPresheafMap_w (evaluationFamily C F A'))
  let secMap_R : sectionSpace Q_R e_D ⟶ sectionSpace P_R e_C :=
    sectionMapOfCommSq sq_evalR he_DC
  let secMap_F : sectionSpace Q_F e_D ⟶ sectionSpace π_F e_C :=
    sectionMapOfCommSq sq_evalF he_DC
  let x_Dsec : sectionSpace Q_R e_D ⟶ sectionSpace Q_F e_D :=
    sectionSpacePostcompose Q_R Q_F (overOfPresheafMap κ_y) (overOfPresheafMap_w κ_y) e_D
  have hsec_comm : CommSq secMap_R x_Dsec y_sec secMap_F := ⟨by
    apply pullback.hom_ext
    · have hL : (secMap_R ≫ y_sec) ≫ pullback.fst ((ihom (Δ[1] : SSet.{u})).map π_F)
          (functionSpaceDiagramPoint e_C) =
          pullback.fst ((ihom (Δ[1] : SSet.{u})).map Q_R) (functionSpaceDiagramPoint e_D) ≫
            (ihom (Δ[1] : SSet.{u})).map
              (overOfPresheafMap (evaluationFamily C R_B A') ≫ overOfPresheafMap τ_y) :=
        (Category.assoc _ _ _).trans
          ((congrArg (secMap_R ≫ ·) (pullback.lift_fst _ _ _)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
                ((Category.assoc _ _ _).trans
                  (congrArg (_ ≫ ·) ((ihom (Δ[1] : SSet.{u})).map_comp _ _).symm)))))
      have hR : (x_Dsec ≫ secMap_F) ≫ pullback.fst ((ihom (Δ[1] : SSet.{u})).map π_F)
          (functionSpaceDiagramPoint e_C) =
          pullback.fst ((ihom (Δ[1] : SSet.{u})).map Q_R) (functionSpaceDiagramPoint e_D) ≫
            (ihom (Δ[1] : SSet.{u})).map
              (overOfPresheafMap κ_y ≫ overOfPresheafMap (evaluationFamily C F A')) :=
        (Category.assoc _ _ _).trans
          ((congrArg (x_Dsec ≫ ·) (pullback.lift_fst _ _ _)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
                ((Category.assoc _ _ _).trans
                  (congrArg (_ ≫ ·) ((ihom (Δ[1] : SSet.{u})).map_comp _ _).symm)))))
      exact hL.trans
        ((congrArg (_ ≫ (ihom (Δ[1] : SSet.{u})).map ·) (family_natural C R_B A' τ_y)).trans
          hR.symm)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let pt_D : (Δ[0] : SSet.{u}) ⟶ sectionSpace Q_F e_D := sectionDiagramPoint Q_F s_const
  have hpt_sec : pt_D ≫ secMap_F = sectionDiagramPoint π_F s := by
    apply pullback.hom_ext
    · dsimp only [pt_D, secMap_F, sectionDiagramPoint, sectionMapOfCommSq, s]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        functionSpaceDiagramPoint_post, pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let : (sectionSpace Q_R e_D).KanComplex := sectionSpace_kanComplex_of_rightFibration Q_R hQ_R e_D
  let : (sectionSpace Q_F e_D).KanComplex := sectionSpace_kanComplex_of_rightFibration Q_F hQ_F e_D
  let : (sectionSpace P_R e_C).KanComplex := sectionSpace_kanComplex_of_rightFibration P_R hP_R e_C
  let : (sectionSpace π_F e_C).KanComplex := sectionSpace_kanComplex_of_rightFibration π_F hπ_F e_C
  let : (pullback Q_R (stdSimplex.δ (0 : Fin 2) ≫ e_D)).KanComplex :=
    kanComplex_pullback_of_rightFibrations Q_R hQ_R _
  let : (pullback Q_F (stdSimplex.δ (0 : Fin 2) ≫ e_D)).KanComplex :=
    kanComplex_pullback_of_rightFibrations Q_F hQ_F _
  let : (pullback P_R (stdSimplex.δ (0 : Fin 2) ≫ e_C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations P_R hP_R _
  let : (pullback π_F (stdSimplex.δ (0 : Fin 2) ≫ e_C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations π_F hπ_F _
  let : (pullback Q_R (stdSimplex.δ (1 : Fin 2) ≫ e_D)).KanComplex :=
    kanComplex_pullback_of_rightFibrations Q_R hQ_R _
  let : (pullback Q_F (stdSimplex.δ (1 : Fin 2) ≫ e_D)).KanComplex :=
    kanComplex_pullback_of_rightFibrations Q_F hQ_F _
  let : (pullback P_R (stdSimplex.δ (1 : Fin 2) ≫ e_C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations P_R hP_R _
  let : (pullback π_F (stdSimplex.δ (1 : Fin 2) ≫ e_C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations π_F hπ_F _
  obtain ⟨d⟩ := KanFibrationReplacement.nonempty pt_D
  let Q := d.obj
  let : Q.KanComplex := d.kanComplex_obj
  let : Fibration d.p := d.fibration
  let P := pullback x_Dsec d.p
  let : Fibration (pullback.fst x_Dsec d.p) := kanFibration_pullback_fst x_Dsec d.p
  let : P.KanComplex := isFibrant_of_fibration (pullback.fst x_Dsec d.p)
  let a_D : P ⟶ sectionSpace Q_R e_D := pullback.fst x_Dsec d.p
  let p_map : P ⟶ Q := pullback.snd x_Dsec d.p
  have h_Dsec : IsHomotopyCartesian a_D p_map x_Dsec d.p :=
    (isHomotopyCartesian_of_isPullback (IsPullback.of_hasPullback x_Dsec d.p).flip).flip
  let x_Dfib0 := vertexFiberMap Q_R Q_F (overOfPresheafMap κ_y) (overOfPresheafMap_w κ_y)
    (stdSimplex.δ (0 : Fin 2) ≫ e_D)
  let y_fib0 := vertexFiberMap P_R π_F (overOfPresheafMap τ_y) (overOfPresheafMap_w τ_y)
    (stdSimplex.δ (0 : Fin 2) ≫ e_C)
  have sq_D0_comm : CommSq (edgeSectionEvaluation Q_R e_D 0) x_Dsec x_Dfib0
      (edgeSectionEvaluation Q_F e_D 0) :=
    ⟨(sectionSpacePostcompose_edgeSectionEvaluation Q_R Q_F (overOfPresheafMap κ_y)
      (overOfPresheafMap_w κ_y) e_D 0).symm⟩
  have h_sq_D0 : IsHomotopyCartesian (edgeSectionEvaluation Q_R e_D 0) x_Dsec x_Dfib0
      (edgeSectionEvaluation Q_F e_D 0) :=
    isHomotopyCartesian_of_horizontal_homotopyInverse sq_D0_comm
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations Q_R hQ_R e_D))
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations Q_F hQ_F e_D))
  have he_DC0 : (stdSimplex.δ (0 : Fin 2) ≫ e_D) ≫ topologicalNerveMap (sliceForget C A') =
      stdSimplex.δ (0 : Fin 2) ≫ e_C :=
    (Category.assoc (stdSimplex.δ (0 : Fin 2)) e_D _).trans
      (congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) he_DC)
  let fibMap_R0 := fiberMapOfCommSq sq_evalR he_DC0
  let fibMap_F0 := fiberMapOfCommSq sq_evalF he_DC0
  have sq_eval0_comm : CommSq fibMap_R0 x_Dfib0 y_fib0 fibMap_F0 :=
    evaluationFamily_fiberMap_comm C R_B F A' τ_y he_DC0
  have hfib_R0_we : simplicialGeometricWeakEquivalences fibMap_R0 := by
    refine fiberMapOfCommSq_presheaf_we (evaluationFamily C R_B A') (sliceEnd C A') he_D0 he_DC0 ?_
    have hid : cgSingular.map ((evaluationFamily C R_B A').app (sliceEnd C A')) =
        𝟙 (cgSingular.obj (R_B.obj A')) :=
      (congrArg cgSingular.map (family_end C R_B A')).trans (cgSingular.map_id (R_B.obj A'))
    rw [hid]
    exact MorphismProperty.id_mem _ _
  have hfib_F0_we : simplicialGeometricWeakEquivalences fibMap_F0 := by
    refine fiberMapOfCommSq_presheaf_we (evaluationFamily C F A') (sliceEnd C A') he_D0 he_DC0 ?_
    have hid : cgSingular.map ((evaluationFamily C F A').app (sliceEnd C A')) =
        𝟙 (cgSingular.obj (F.obj A')) :=
      (congrArg cgSingular.map (family_end C F A')).trans (cgSingular.map_id (F.obj A'))
    rw [hid]
    exact MorphismProperty.id_mem _ _
  have h_sq_eval0 : IsHomotopyCartesian fibMap_R0 x_Dfib0 y_fib0 fibMap_F0 :=
    isHomotopyCartesian_of_horizontal_we sq_eval0_comm hfib_R0_we hfib_F0_we
  have sq_C0_comm : CommSq (edgeSectionEvaluation P_R e_C 0) y_sec y_fib0
      (edgeSectionEvaluation π_F e_C 0) :=
    ⟨(sectionSpacePostcompose_edgeSectionEvaluation P_R π_F (overOfPresheafMap τ_y)
      (overOfPresheafMap_w τ_y) e_C 0).symm⟩
  have h_sq_C0 : IsHomotopyCartesian (edgeSectionEvaluation P_R e_C 0) y_sec y_fib0
      (edgeSectionEvaluation π_F e_C 0) :=
    isHomotopyCartesian_of_horizontal_homotopyInverse sq_C0_comm
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations P_R hP_R e_C))
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations π_F hπ_F e_C))
  have hA : IsHomotopyCartesian (a_D ≫ secMap_R) p_map y_sec (d.p ≫ secMap_F) := by
    have h1 := (pasteEval_iff h_Dsec.toCommSq h_sq_D0).1 h_Dsec
    have h2 := (pasteEval_iff h1.toCommSq h_sq_eval0).1 h1
    have htop : (a_D ≫ edgeSectionEvaluation Q_R e_D 0) ≫ fibMap_R0 =
        (a_D ≫ secMap_R) ≫ edgeSectionEvaluation P_R e_C 0 :=
      (Category.assoc _ _ _).trans
        ((congrArg (a_D ≫ ·)
          (sectionMapOfCommSq_pointSectionEvaluation sq_evalR he_DC
            (stdSimplex.δ (0 : Fin 2))).symm).trans
          (Category.assoc _ _ _).symm)
    have hbot : (d.p ≫ edgeSectionEvaluation Q_F e_D 0) ≫ fibMap_F0 =
        (d.p ≫ secMap_F) ≫ edgeSectionEvaluation π_F e_C 0 :=
      (Category.assoc _ _ _).trans
        ((congrArg (d.p ≫ ·)
          (sectionMapOfCommSq_pointSectionEvaluation sq_evalF he_DC
            (stdSimplex.δ (0 : Fin 2))).symm).trans
          (Category.assoc _ _ _).symm)
    have h2' : IsHomotopyCartesian ((a_D ≫ secMap_R) ≫ edgeSectionEvaluation P_R e_C 0) p_map
        y_fib0 ((d.p ≫ secMap_F) ≫ edgeSectionEvaluation π_F e_C 0) :=
      isHomotopyCartesian_congr htop hbot h2
    have hleft_comm : CommSq (a_D ≫ secMap_R) p_map y_sec (d.p ≫ secMap_F) :=
      ⟨by rw [Category.assoc, hsec_comm.w, ← Category.assoc, h_Dsec.w, Category.assoc]⟩
    exact (pasteEval_iff hleft_comm h_sq_C0).2 h2'
  let x_Dfib1 := vertexFiberMap Q_R Q_F (overOfPresheafMap κ_y) (overOfPresheafMap_w κ_y)
    (stdSimplex.δ (1 : Fin 2) ≫ e_D)
  have sq_D1_comm : CommSq (edgeSectionEvaluation Q_R e_D 1) x_Dsec x_Dfib1
      (edgeSectionEvaluation Q_F e_D 1) :=
    ⟨(sectionSpacePostcompose_edgeSectionEvaluation Q_R Q_F (overOfPresheafMap κ_y)
      (overOfPresheafMap_w κ_y) e_D 1).symm⟩
  have h_sq_D1 : IsHomotopyCartesian (edgeSectionEvaluation Q_R e_D 1) x_Dsec x_Dfib1
      (edgeSectionEvaluation Q_F e_D 1) :=
    isHomotopyCartesian_of_horizontal_we sq_D1_comm
      (constantValues_edgeSectionEvaluation_we D (R_B.obj A') e_D
        ⟨sliceEnd C A', he_D0⟩ ⟨sliceStart C A' v, he_D1⟩ 1)
      (constantValues_edgeSectionEvaluation_we D (F.obj A') e_D
        ⟨sliceEnd C A', he_D0⟩ ⟨sliceStart C A' v, he_D1⟩ 1)
  have h_D1 : IsHomotopyCartesian (a_D ≫ edgeSectionEvaluation Q_R e_D 1) p_map x_Dfib1
      (d.p ≫ edgeSectionEvaluation Q_F e_D 1) :=
    (pasteEval_iff h_Dsec.toCommSq h_sq_D1).1 h_Dsec
  have he_DC1 : (stdSimplex.δ (1 : Fin 2) ≫ e_D) ≫ topologicalNerveMap (sliceForget C A') =
      stdSimplex.δ (1 : Fin 2) ≫ e_C :=
    (Category.assoc (stdSimplex.δ (1 : Fin 2)) e_D _).trans
      (congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) he_DC)
  let fibMap_R1 := fiberMapOfCommSq sq_evalR he_DC1
  let fibMap_F1 := fiberMapOfCommSq sq_evalF he_DC1
  have sq_eval1_comm : CommSq fibMap_R1 x_Dfib1 y_fib1 fibMap_F1 :=
    evaluationFamily_fiberMap_comm C R_B F A' τ_y he_DC1
  obtain ⟨R₁, T₁, m₁, s₁, hm₁, hspan_pt⟩ := h_unit_span
  have hpt_eq : sectionDiagramPoint Q_F s_const ≫ edgeSectionEvaluation Q_F e_D 1 =
      d.i ≫ (d.p ≫ edgeSectionEvaluation Q_F e_D 1) := by
    rw [← Category.assoc d.i, d.fac]
  have hspan_di : HasSimplicialHomotopyInverse
      (spanGap s₁ (d.i ≫ (d.p ≫ edgeSectionEvaluation Q_F e_D 1))) :=
    hasSimplicialHomotopyInverse_spanGap_congr s₁ hpt_eq hspan_pt
  have hspan_b1 : HasSimplicialHomotopyInverse
      (spanGap s₁ (d.p ≫ edgeSectionEvaluation Q_F e_D 1)) :=
    hasSimplicialHomotopyInverse_spanGap_of_precomp R₁ T₁ s₁
      (d.p ≫ edgeSectionEvaluation Q_F e_D 1) d.i d.hasSimplicialHomotopyInverse hspan_di
  have hB_raw : IsHomotopyCartesian ((a_D ≫ edgeSectionEvaluation Q_R e_D 1) ≫ fibMap_R1) p_map
      y_fib1 ((d.p ≫ edgeSectionEvaluation Q_F e_D 1) ≫ fibMap_F1) :=
    isHomotopyCartesian_comp_of_spanGap sq_eval1_comm h_D1 R₁ T₁ s₁ hm₁ hspan_b1
  have htop1 : (a_D ≫ edgeSectionEvaluation Q_R e_D 1) ≫ fibMap_R1 =
      (a_D ≫ secMap_R) ≫ edgeSectionEvaluation P_R e_C 1 :=
    (Category.assoc _ _ _).trans
      ((congrArg (a_D ≫ ·)
        (sectionMapOfCommSq_pointSectionEvaluation sq_evalR he_DC
          (stdSimplex.δ (1 : Fin 2))).symm).trans
        (Category.assoc _ _ _).symm)
  have hbot1 : (d.p ≫ edgeSectionEvaluation Q_F e_D 1) ≫ fibMap_F1 =
      (d.p ≫ secMap_F) ≫ edgeSectionEvaluation π_F e_C 1 :=
    (Category.assoc _ _ _).trans
      ((congrArg (d.p ≫ ·)
        (sectionMapOfCommSq_pointSectionEvaluation sq_evalF he_DC
          (stdSimplex.δ (1 : Fin 2))).symm).trans
        (Category.assoc _ _ _).symm)
  have hB : IsHomotopyCartesian ((a_D ≫ secMap_R) ≫ edgeSectionEvaluation P_R e_C 1) p_map
      y_fib1 ((d.p ≫ secMap_F) ≫ edgeSectionEvaluation π_F e_C 1) :=
    isHomotopyCartesian_congr htop1 hbot1 hB_raw
  have hspan_final :=
    replacedFiber_equiv hA hB T_sec T_fib sq_rep hm_rep d.i
  have hd_sec : d.i ≫ (d.p ≫ secMap_F) = sectionDiagramPoint π_F s := by
    rw [← Category.assoc, d.fac, hpt_sec]
  exact hasSimplicialHomotopyInverse_spanGap_congr sq_rep hd_sec hspan_final

/-- **Step 4**: Every vertex `z` of `E = WreathTotal k n p` admits a strict regrouping edge
`s : Δ[1] ⟶ E` starting at `z` which is a localization morphism into `E_X`
(`IsLocalizationMorphism (wreathTotalBijectiveProperty k n p) s`). -/
theorem exists_regroup_isLocalizationMorphism
    (k n : ℕ) (p : IntervalPartitionPoset.{u})
    (z : (WreathTotal k n p) _⦋0⦌) :
    ∃ s : (Δ[1] : SSet.{u}) ⟶ WreathTotal k n p,
      s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = z ∧
      IsLocalizationMorphism (wreathTotalBijectiveProperty k n p) s := by
  let C := W₀ k
  let F := wreathIntervalPresheaf k n p
  let E := WreathTotal k n p
  let : E.Quasicategory := quasicategory_wreathTotal k n p
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let A : HASpec.WreathOvercategoryEquivSpec.WObj := presheafTotalVertexBase C F z
  let x := presheafTotalVertexValue C F z
  let f := wreathForgetInnerOrdinary k n A p x
  let A' := regroupWreathObject A p (outerRectComponent p f)
  let v := wideUnit A p f k
  let x'_sub := (exists_strict_regroup k n A p f ⟨x, rfl⟩).choose
  have hx'_act : HASpec.WreathOvercategoryEquivSpec.wComp k (regroupUnit A p f k, x'_sub.val.val) =
      x.val :=
    (exists_strict_regroup k n A p f ⟨x, rfl⟩).choose_spec.1
  let x' : (F.obj A').obj := x'_sub.val
  have hx'_forget : wreathForgetInnerOrdinary k n A' p x' = regroupOuterRect p :=
    x'_sub.property
  let s : (Δ[1] : SSet.{u}) ⟶ E :=
    sliceConstantSection C F A' v x' ≫ overOfPresheafMap (evaluationFamily C F A')
  have hs_chart : chart (totalCone C F s) = strictConeTriangle C F v x' :=
    sliceConstantSection_evaluationFamily_chart C F A' v x'
  obtain ⟨h₁, h₀⟩ := strictTotalEdge_faces C F v x' s hs_chart
  have hs_δ1 : stdSimplex.δ (1 : Fin 2) ≫ s = SSet.yonedaEquiv.symm z := by
    apply coneData_injective C F
    exact h₁.trans ((congrArg (valueData C F A) (Subtype.ext hx'_act)).trans
      (coneData_vertex C F z).symm)
  have hs_src : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = z := by
    rw [← yonedaEquiv_stdSimplex_δ_one_comp s, hs_δ1, Equiv.apply_symm_apply]
  have hs_tgt : wreathTotalBijectiveProperty k n p
      (SSet.HomotopyCategory.mk (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
    have hbij_x' : Function.Bijective
        (outerRectComponent p (wreathForgetInnerOrdinary k n A' p x')) := by
      rw [hx'_forget]
      exact outerRectComponent_regroupOuterRect_bijective p
    have hX := target_in_X k n p (stdSimplex.δ (0 : Fin 2) ≫ s) A' x' h₀ hbij_x'
    have heq_w : SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2) ≫ s) ≫
        overOfPresheafMap (wreathForgetInner k n p)) =
        (overOfPresheafMap (wreathForgetInner k n p)).app (op ⦋0⦌)
          (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_stdSimplex_δ_zero_comp]
    rwa [heq_w] at hX
  refine ⟨s, hs_src, (isLocalizationMorphism_iff (wreathTotalBijectiveProperty k n p) s).2
    ⟨hs_tgt, fun t ht_X ↦ ?_⟩⟩
  rw [← map_edgePrecomp_eq_eHomWhiskerRight]
  refine (isIso_map_edgePrecomp_iff_representableSectionRestriction s t).2 ?_
  let q_t := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ E)
  have hq_t : rightFibrations q_t :=
    (isRightFibration_iff_rightFibrations q_t).1
      (isRightFibration_simplicialOvercategoryProjection _)
  let : (sectionSpace q_t s).KanComplex := sectionSpace_kanComplex_of_rightFibration q_t hq_t s
  let : (sectionSpace q_t (stdSimplex.δ (1 : Fin 2) ≫ s)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration q_t hq_t (stdSimplex.δ (1 : Fin 2) ≫ s)
  let : (pullback q_t (stdSimplex.δ (1 : Fin 2) ≫ s)).KanComplex :=
    kanComplex_pullback_of_rightFibrations q_t hq_t (stdSimplex.δ (1 : Fin 2) ≫ s)
  have : IsIso (foldSlice C (presheafTotalVertexBase C F t)) :=
    isIso_foldSlice (wreathArrows k) (presheafTotalVertexBase C F t)
  have hev1 : HasSimplicialHomotopyInverse (edgeSectionEvaluation q_t s (1 : Fin 2)) :=
    generic_edgeSectionEvaluation_homotopyInverse C F A A'
      (presheafTotalVertexBase C F t) v x' t
      (presheafTotalVertexValue C F t)
      (coneData_vertex C F t)
      (regroup_unit_fiber_spanGap k n p A (presheafTotalVertexBase C F t) f x' hx'_forget
        (presheafTotalVertexValue C F t)
        (bijective_outerRectComponent_of_wreathTotalBijectiveProperty k n p t ht_X))
  have hfac : edgeSectionEvaluation q_t s (1 : Fin 2) =
      sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) q_t s ≫
        (pointSectionSpaceIso q_t (stdSimplex.δ (1 : Fin 2) ≫ s)).hom := rfl
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hev1 ⊢
  rw [hfac, Functor.map_comp, isIso_comp_right_iff] at hev1
  exact hev1

/-! ### 6. Step 5: Cofinality and weak homotopy equivalence of `E_X ↪ E` -/

private theorem isWeaklyContractible_of_isInitial {X : SSet.{u}} {x : X _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsInitial X x) :
    HigherToposTheory.IsWeaklyContractible X := by
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map]
  have h₁ : IsIso (toKanHomotopyCategory.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions
        (LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
          hx.leftAnodyneExtensions_point))
  have h₂ : IsIso (toKanHomotopyCategory.map
      ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ stdSimplex.isTerminalObj₀.from X)) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext
      ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ stdSimplex.isTerminalObj₀.from X) (𝟙 _),
      CategoryTheory.Functor.map_id]
    infer_instance
  rw [Functor.map_comp] at h₂
  exact IsIso.of_isIso_comp_left
    (toKanHomotopyCategory.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
    (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from X))

/-- If every vertex `z` of a quasicategory `C` admits a localization morphism `s : z → s(1)` into
the full subcategory `C₀ = fullSubcategory C P`, then `C₀ ↪ C` is cofinal (`HigherToposTheory.IsCofinal`,
the variance tested by right fibrations in HTT 4.1.1.1 / 4.1.3.1), since each coslice
`C₀ ×_C C_{z/}` has the strongly initial object `s`. -/
theorem isCofinal_fullSubcategory_of_forall_exists_isLocalizationMorphism
    {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    (hLoc : ∀ z : C _⦋0⦌, ∃ s : (Δ[1] : SSet.{u}) ⟶ C,
      s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = z ∧
      IsLocalizationMorphism P s) :
    IsCofinal (fullSubcategory C P).ι := by
  rw [isCofinal_iff_isWeaklyContractible_pullback]
  intro z
  obtain ⟨s, hs0, hsLoc⟩ := hLoc z
  let hd := hsLoc.1
  have hInit : LeanFormalizations.Quasicategories.IsInitial
      (localizationUndercategory C P (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      (localizationUndercategoryVertex P s hd) :=
    (isLocalizationMorphism_iff_isInitial P s hd).1 hsLoc
  have hWC : HigherToposTheory.IsWeaklyContractible (localizationUndercategory C P z) := by
    rw [← hs0]
    exact isWeaklyContractible_of_isInitial hInit
  exact (isWeaklyContractible_iff_of_iso (pullbackSymmetry _ _)).2 hWC

theorem isCofinal_wreathTotalBijectiveSubcategory
    (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    IsCofinal (fullSubcategory (WreathTotal k n p) (wreathTotalBijectiveProperty k n p)).ι := by
  let : (WreathTotal k n p).Quasicategory := quasicategory_wreathTotal k n p
  exact isCofinal_fullSubcategory_of_forall_exists_isLocalizationMorphism
    (wreathTotalBijectiveProperty k n p)
    (exists_regroup_isLocalizationMorphism k n p)

theorem simplicialGeometricWeakEquivalences_wreathTotalBijectiveSubcategory_ι
    (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    simplicialGeometricWeakEquivalences
      (fullSubcategory (WreathTotal k n p) (wreathTotalBijectiveProperty k n p)).ι :=
  simplicialGeometricWeakEquivalences_of_isCofinal
    (isCofinal_wreathTotalBijectiveSubcategory k n p)

theorem preimage_wreathComponentBijectiveSubcategory
    (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    (wreathComponentBijectiveSubcategory k p).preimage
        (overOfPresheafMap (wreathForgetInner k n p)) =
      fullSubcategory (WreathTotal k n p) (wreathTotalBijectiveProperty k n p) := by
  ext d x
  let χ := overOfPresheafMap (wreathForgetInner k n p)
  change (∀ v : ⦋0⦌ ⟶ d.unop,
      componentBijectiveVertex k p ((WreathOuterTotal k p).map v.op (χ.app d x))) ↔
    (∀ v : ⦋0⦌ ⟶ d.unop,
      componentBijectiveVertex k p (χ.app (op ⦋0⦌) ((WreathTotal k n p).map v.op x)))
  refine forall_congr' fun v ↦ ?_
  rw [← NatTrans.naturality_apply]

def wreathBijectivePullbackIso
    (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    (fullSubcategory (WreathTotal k n p) (wreathTotalBijectiveProperty k n p) : SSet.{u}) ≅
      pullback (overOfPresheafMap (wreathForgetInner k n p))
        (wreathComponentBijectiveSubcategory k p).ι :=
  Subcomplex.eqToIso (preimage_wreathComponentBijectiveSubcategory k n p).symm ≪≫
    (wreathComponentBijectiveSubcategory k p).preimageIsoPullback
      (overOfPresheafMap (wreathForgetInner k n p))

theorem wreathBijectivePullbackIso_hom_fst
    (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    (wreathBijectivePullbackIso k n p).hom ≫
        pullback.fst (overOfPresheafMap (wreathForgetInner k n p))
          (wreathComponentBijectiveSubcategory k p).ι =
      (fullSubcategory (WreathTotal k n p) (wreathTotalBijectiveProperty k n p)).ι := by
  dsimp only [wreathBijectivePullbackIso, Iso.trans_hom]
  rw [Category.assoc, SSet.Subcomplex.preimageIsoPullback_hom_fst]
  have hsub : ∀ {Y : SSet.{u}} {S₁ S₂ : Y.Subcomplex} (h : S₁ = S₂),
      (Subcomplex.eqToIso h).hom ≫ S₂.ι = S₁.ι := by
    rintro _ _ _ rfl; exact Category.id_comp _
  exact hsub (preimage_wreathComponentBijectiveSubcategory k n p).symm

theorem simplicialGeometricWeakEquivalences_wreathBijectivePullback_fst
    (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (overOfPresheafMap (wreathForgetInner k n p))
        (wreathComponentBijectiveSubcategory k p).ι) := by
  have hι := simplicialGeometricWeakEquivalences_wreathTotalBijectiveSubcategory_ι k n p
  rw [← wreathBijectivePullbackIso_hom_fst k n p] at hι
  exact simplicialGeometricWeakEquivalences.of_precomp
    (wreathBijectivePullbackIso k n p).hom _
    (simplicialGeometricWeakEquivalences.of_isIso _) hι

theorem simplicialGeometricWeakEquivalences_wreathBijectivePullback_snd
    (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    simplicialGeometricWeakEquivalences
      (pullback.snd (wreathComponentBijectiveSubcategory k p).ι
        (overOfPresheafMap (wreathForgetInner k n p))) := by
  have hfst := simplicialGeometricWeakEquivalences_wreathBijectivePullback_fst k n p
  have hsymm : (pullbackSymmetry (wreathComponentBijectiveSubcategory k p).ι
      (overOfPresheafMap (wreathForgetInner k n p))).hom ≫
      pullback.fst (overOfPresheafMap (wreathForgetInner k n p))
        (wreathComponentBijectiveSubcategory k p).ι =
      pullback.snd (wreathComponentBijectiveSubcategory k p).ι
        (overOfPresheafMap (wreathForgetInner k n p)) :=
    pullbackSymmetry_hom_comp_fst _ _
  rw [← hsymm]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) hfst

end


end WreathReflectionEquivSection

section WreathCutSection

open CategoryTheory EnrichedCategory HigherToposTheory Opposite SSet
open HigherAlgebra.SimplicialCategory (simplexBasepoint singEval singularToDiscrete_baseMap_apply)
open HASpec.WreathOvercategoryEquivSpec
open scoped Simplicial



noncomputable section


private def onWreathLabels {k : ℕ} (A B : W.{u} k)
    (P : (A.1 ⟶ B.1) → Prop) (Q : (totalObj A ⟶ totalObj B) → Prop) :
    Set (WHomType k A B) :=
  { f | P f.1.1 ∧ Q (totalMap f) }

private def onCubesLabels {k : ℕ} (A B : tE.{u} k) (P : ((show HigherAlgebra.FinitePointed from A) ⟶ (show HigherAlgebra.FinitePointed from B)) → Prop) :
    Set (HomType k A B) :=
  { f | P f.1 }

private abbrev endpoint {C : SmallSimplicialCategory.{u}} {n : ℕ}
    (σ : thickenedSimplex.{u} n ⟶ C) (a b : thickenedSimplex.{u} n) (hab : a.as ≤ b.as) :=
  (σ.map a b).app (op ⦋0⦌)
    ((nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm
      (thickeningEndpointPath a.as b.as hab))

theorem range_wreathHom_of_endpoint {k n : ℕ} (σ : thickenedSimplex.{u} n ⟶ Sing (W k))
    (a b : thickenedSimplex.{u} n) (P : ((σ.obj a).1 ⟶ (σ.obj b).1) → Prop)
    (Q : (totalObj (σ.obj a) ⟶ totalObj (σ.obj b)) → Prop)
    (he : ∀ hab : a.as ≤ b.as, singEval (endpoint σ a b hab) (simplexBasepoint ⦋0⦌) ∈
      onWreathLabels (σ.obj a) (σ.obj b) P Q) :
    Subcomplex.range (σ.map a b) ≤ Subcomplex.range (cgSingular.map
      (cgSubspaceInclusion _ (onWreathLabels (σ.obj a) (σ.obj b) P Q))) := by
  refine homMap_range_le_of_endpoint σ a b _ ?_ he ?_
  · intro hab d x t h
    have hp := label_eq_endpoint (tProjW1 k ≫ tForget 1) σ a b hab x t
    have hq := label_eq_endpoint (tTheta k ≫ tForget (k + 1)) σ a b hab x t
    change P (singEval ((σ.map a b).app d x) t).1.1 ∧
      Q (totalMap (singEval ((σ.map a b).app d x) t))
    change (singEval ((σ.map a b).app d x) t).1.1 =
      (singEval (endpoint σ a b hab) (simplexBasepoint ⦋0⦌)).1.1 at hp
    change totalMap (singEval ((σ.map a b).app d x) t) =
      totalMap (singEval (endpoint σ a b hab) (simplexBasepoint ⦋0⦌)) at hq
    erw [hp, hq]
    exact h
  · intro d x t t' h
    have hp := singularToDiscrete_baseMap_apply (tProjW1 k ≫ tForget 1) x t
    have hp' := singularToDiscrete_baseMap_apply (tProjW1 k ≫ tForget 1) x t'
    have hq := singularToDiscrete_baseMap_apply (tTheta k ≫ tForget (k + 1)) x t
    have hq' := singularToDiscrete_baseMap_apply (tTheta k ≫ tForget (k + 1)) x t'
    have ho : (singEval x t).1.1 = (singEval x t').1.1 := hp.trans hp'.symm
    have ht : totalMap (singEval x t) = totalMap (singEval x t') := hq.trans hq'.symm
    change P (singEval x t').1.1 ∧ Q (totalMap (singEval x t'))
    erw [← ho, ← ht]
    exact h

theorem range_cubesHom_of_endpoint {k n : ℕ} (σ : thickenedSimplex.{u} n ⟶ Sing (tE k))
    (a b : thickenedSimplex.{u} n) (P : ∀ {A B : HigherAlgebra.FinitePointed.{u}}, (A ⟶ B) → Prop)
    (he : ∀ hab : a.as ≤ b.as, singEval (endpoint σ a b hab) (simplexBasepoint ⦋0⦌) ∈
      onCubesLabels (σ.obj a) (σ.obj b) P) :
    Subcomplex.range (σ.map a b) ≤ Subcomplex.range (cgSingular.map
      (cgSubspaceInclusion _ (onCubesLabels (σ.obj a) (σ.obj b) P))) := by
  refine homMap_range_le_of_endpoint σ a b _ ?_ he ?_
  · intro hab d x t h
    have e : (singEval ((σ.map a b).app d x) t).1 =
      (singEval (endpoint σ a b hab) (simplexBasepoint ⦋0⦌)).1 :=
      label_eq_endpoint (tForget k) σ a b hab x t
    change P (singEval ((σ.map a b).app d x) t).1
    erw [e]
    exact h
  · intro d x t t' h
    have e : (singEval x t).1 = (singEval x t').1 :=
      (singularToDiscrete_baseMap_apply (tForget k) x t).trans
        (singularToDiscrete_baseMap_apply (tForget k) x t').symm
    change P (singEval x t').1
    erw [← e]
    exact h


end

end WreathCutSection

section BaseTupleEquivSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherToposTheory HomotopicalAlgebra Limits
  MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.TopologicalCategory (discreteSpace discreteTopologicalCategory
  discreteHomotopyFunctor)
open HigherAlgebra.SimplicialCategory (simplexBasepoint singEval singMk singEval_singMk
  singEval_discrete_const singEval_ext singEval_map singEval_simplicialMap
  topologicalToNerve_eq_toNerve singularToDiscrete singularToDiscrete_baseMap_apply)
open HigherAlgebra.Topology
open HigherAlgebra.FinitePointed (active_comp active_iso)
open HASpec.WreathOvercategoryEquivSpec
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


structure EIsoCat where
  obj : FinitePointed.{u}

instance smallCategory_EIsoCat : SmallCategory EIsoCat.{u} where
  Hom M N := { α : M.obj ⟶ N.obj // IsIso α }
  id M := ⟨𝟙 M.obj, inferInstance⟩
  comp f g := ⟨f.1 ≫ g.1, by
    let : IsIso f.1 := f.2
    let : IsIso g.1 := g.2
    infer_instance⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

instance isGroupoid_EIsoCat : IsGroupoid EIsoCat.{u} where
  all_isIso {M N} f := by
    let : IsIso f.1 := f.2
    exact ⟨⟨⟨inv f.1, inferInstance⟩,
      Subtype.ext (IsIso.hom_inv_id f.1),
      Subtype.ext (IsIso.inv_hom_id f.1)⟩⟩

def idCubesOfIso (k : ℕ) {M N : FinitePointed.{u}} (α : M ⟶ N) (hα : IsIso α) :
    HomType k M N :=
  ⟨α, fun j ↦ ⟨fun _ _ ↦ (1, 0), by
    refine ⟨fun _ _ ↦ by norm_num, fun q₁ q₂ h ↦ ?_⟩
    have hfib : q₁.2 = q₂.2 := by
      apply Subtype.ext
      let : IsIso α := hα
      have h1 := congrArg (inv α).toFun (q₁.2.2.trans q₂.2.2.symm)
      have hL : (inv α).toFun (α.toFun (some q₁.2.1)) = some q₁.2.1 :=
        congrArg (fun g : M ⟶ M ↦ g.toFun (some q₁.2.1)) (IsIso.hom_inv_id α)
      have hR : (inv α).toFun (α.toFun (some q₂.2.1)) = some q₂.2.1 :=
        congrArg (fun g : M ⟶ M ↦ g.toFun (some q₂.2.1)) (IsIso.hom_inv_id α)
      exact Option.some.inj (hL.symm.trans (h1.trans hR))
    refine Prod.ext (funext fun i ↦ Subtype.ext ?_) hfib
    have hi := congrFun h i
    linarith⟩⟩

private theorem idCubesOfIso_id (k : ℕ) (M : FinitePointed.{u}) :
    idCubesOfIso k (𝟙 M) inferInstance = idRect k M :=
  homType_ext rfl fun _ _ _ ↦ rfl

private theorem idCubesOfIso_comp (k : ℕ) {L M N : FinitePointed.{u}}
    (α : L ⟶ M) (hα : IsIso α) (β : M ⟶ N) (hβ : IsIso β) :
    compRect k (idCubesOfIso k α hα, idCubesOfIso k β hβ) =
      idCubesOfIso k (α ≫ β) (by
        let : IsIso α := hα
        let : IsIso β := hβ
        infer_instance) := by
  refine homType_ext rfl fun _ _ _ ↦ ?_
  dsimp [compRect, idCubesOfIso]
  apply Prod.ext <;> norm_num

private theorem subsingleton_fiber_of_isIso {M N : FinitePointed.{u}}
    (α : M ⟶ N) (hα : IsIso α) (j : idx N) :
    Subsingleton (fiber α j) :=
  ⟨fun x y ↦ Subtype.ext <| by
    let : IsIso α := hα
    have h1 := congrArg (inv α).toFun (x.2.trans y.2.symm)
    have hL : (inv α).toFun (α.toFun (some x.1)) = some x.1 :=
      congrArg (fun g : M ⟶ M ↦ g.toFun (some x.1)) (IsIso.hom_inv_id α)
    have hR : (inv α).toFun (α.toFun (some y.1)) = some y.1 :=
      congrArg (fun g : M ⟶ M ↦ g.toFun (some y.1)) (IsIso.hom_inv_id α)
    exact Option.some.inj (hL.symm.trans (h1.trans hR))⟩

private theorem subsingleton_innerFiber_of_wideIso {A B : WObj.{u}}
    (m : WMap A B) (h₁ : IsIso m.1) (h₂ : IsIso (totalMapOf m))
    (j : idx B.1) (i : fiber m.1 j) (b : idx (B.2 j)) :
    Subsingleton (fiber (m.2 j i) b) :=
  ⟨fun x y ↦ Subtype.ext <| by
    let : IsIso m.1 := h₁
    let ws : WideShape A B := ⟨m, active_iso _ _ (asIso m.1), h₂⟩
    obtain ⟨bx, hbx, hshx⟩ := shapeLabels_inner ws j i x.1
    obtain ⟨by_, hby, hshy⟩ := shapeLabels_inner ws j i y.1
    have hxb : bx = b := Option.some.inj (hbx.symm.trans x.2)
    have hyb : by_ = b := Option.some.inj (hby.symm.trans y.2)
    subst hxb; subst hyb
    have hpair : (⟨i.1, x.1⟩ : AllLabels A) = ⟨i.1, y.1⟩ :=
      (shapeLabels ws).injective (hshx.trans hshy.symm)
    exact eq_of_heq (Sigma.mk.inj hpair).2⟩

def idWreathOfIso (k : ℕ) {A B : WObj.{u}} (m : WMap A B)
    (h₁ : IsIso m.1) (h₂ : IsIso (totalMapOf m)) :
    WHomType k A B :=
  ⟨m,
    fun j ↦ ⟨fun _ _ ↦ (1, 0), by
      let : Subsingleton (fiber m.1 j) := subsingleton_fiber_of_isIso m.1 h₁ j
      refine ⟨fun _ _ ↦ by norm_num, fun q₁ q₂ h ↦ ?_⟩
      have hfib : q₁.2 = q₂.2 := Subsingleton.elim _ _
      refine Prod.ext (funext fun r ↦ Subtype.ext ?_) hfib
      have hr := congrFun h r
      linarith⟩,
    fun j i b ↦ ⟨fun _ _ ↦ (1, 0), by
      let : Subsingleton (fiber (m.2 j i) b) := subsingleton_innerFiber_of_wideIso m h₁ h₂ j i b
      refine ⟨fun _ _ ↦ by norm_num, fun q₁ q₂ h ↦ ?_⟩
      have hfib : q₁.2 = q₂.2 := Subsingleton.elim _ _
      refine Prod.ext (funext fun r ↦ Subtype.ext ?_) hfib
      have hr := congrFun h r
      linarith⟩⟩

private theorem whoms_eq_of_wmap_eq_idBox (k : ℕ) {A B : WObj.{u}}
    (f g : WHomType k A B)
    (hm : f.1 = g.1)
    (hf₁ : ∀ j x r, ((f.2.1 j).1 x r) = (1, 0))
    (hg₁ : ∀ j x r, ((g.2.1 j).1 x r) = (1, 0))
    (hf₂ : ∀ j i b x r, ((f.2.2 j i b).1 x r) = (1, 0))
    (hg₂ : ∀ j i b x r, ((g.2.2 j i b).1 x r) = (1, 0)) :
    f = g := by
  rcases f with ⟨mf, df₁, df₂⟩
  rcases g with ⟨mg, dg₁, dg₂⟩
  dsimp only at hm hf₁ hg₁ hf₂ hg₂
  subst hm
  congr 1
  apply Prod.ext
  · funext j; apply Subtype.ext; funext x r
    exact (hf₁ j x r).trans (hg₁ j x r).symm
  · funext j i b; apply Subtype.ext; funext x r
    exact (hf₂ j i b x r).trans (hg₂ j i b x r).symm

private theorem idWreathOfIso_id (k : ℕ) (A : WObj.{u}) :
    idWreathOfIso k (wId k A).1
      (show IsIso (𝟙 A.1) from inferInstance)
      (by rw [show totalMapOf (wId k A).1 = totalMap (wId k A) from rfl, totalMap_id]; infer_instance) =
      wId k A := by
  refine whoms_eq_of_wmap_eq_idBox k _ _ rfl
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) fun j i b x r ↦ ?_
  rcases i with ⟨i₁, hi₂⟩
  have hi : i₁ = j := Option.some.inj hi₂
  subst hi
  rfl

private theorem idWreathOfIso_comp (k : ℕ) {A B D : WObj.{u}}
    (m₁ : WMap A B) (h₁₁ : IsIso m₁.1) (h₁₂ : IsIso (totalMapOf m₁))
    (m₂ : WMap B D) (h₂₁ : IsIso m₂.1) (h₂₂ : IsIso (totalMapOf m₂)) :
    wComp k (idWreathOfIso k m₁ h₁₁ h₁₂, idWreathOfIso k m₂ h₂₁ h₂₂) =
      idWreathOfIso k (wComp k (idWreathOfIso k m₁ h₁₁ h₁₂, idWreathOfIso k m₂ h₂₁ h₂₂)).1
        (by
          change IsIso (m₁.1 ≫ m₂.1)
          let : IsIso m₁.1 := h₁₁
          let : IsIso m₂.1 := h₂₁
          infer_instance)
        (by
          change IsIso (totalMap (wComp k (idWreathOfIso k m₁ h₁₁ h₁₂, idWreathOfIso k m₂ h₂₁ h₂₂)))
          rw [totalMap_comp]
          let : IsIso (totalMap (idWreathOfIso k m₁ h₁₁ h₁₂)) := h₁₂
          let : IsIso (totalMap (idWreathOfIso k m₂ h₂₁ h₂₂)) := h₂₂
          infer_instance) := by
  refine whoms_eq_of_wmap_eq_idBox k _ _ rfl
    (fun j x r ↦ by dsimp [wComp, compRect, idWreathOfIso]; apply Prod.ext <;> norm_num)
    (fun _ _ _ ↦ rfl)
    (fun j i b x r ↦ by dsimp [wComp, wComponent, compRect, idWreathOfIso]; apply Prod.ext <;> norm_num)
    (fun _ _ _ _ _ ↦ rfl)

private theorem idWreathOfIso_wmap_comp_indep (k : ℕ) {A B D : WObj.{u}}
    (m₁ : WMap A B) (h₁₁ : IsIso m₁.1) (h₁₂ : IsIso (totalMapOf m₁))
    (m₂ : WMap B D) (h₂₁ : IsIso m₂.1) (h₂₂ : IsIso (totalMapOf m₂)) :
    (wComp k (idWreathOfIso k m₁ h₁₁ h₁₂, idWreathOfIso k m₂ h₂₁ h₂₂)).1 =
      (wComp 0 (idWreathOfIso 0 m₁ h₁₁ h₁₂, idWreathOfIso 0 m₂ h₂₁ h₂₂)).1 :=
  rfl

structure WIsoCat where
  obj : WObj.{u}

instance smallCategory_WIsoCat : SmallCategory WIsoCat.{u} where
  Hom A B := { m : WMap A.obj B.obj // IsIso m.1 ∧ IsIso (totalMapOf m) }
  id A := ⟨(wId 0 A.obj).1,
    show IsIso (𝟙 A.obj.1) from inferInstance,
    by rw [show totalMapOf (wId 0 A.obj).1 = totalMap (wId 0 A.obj) from rfl, totalMap_id]; infer_instance⟩
  comp f g := ⟨(wComp 0 (idWreathOfIso 0 f.1 f.2.1 f.2.2, idWreathOfIso 0 g.1 g.2.1 g.2.2)).1,
    by
      change IsIso (f.1.1 ≫ g.1.1)
      let : IsIso f.1.1 := f.2.1
      let : IsIso g.1.1 := g.2.1
      infer_instance,
    by
      change IsIso (totalMap (wComp 0 (idWreathOfIso 0 f.1 f.2.1 f.2.2, idWreathOfIso 0 g.1 g.2.1 g.2.2)))
      rw [totalMap_comp]
      let : IsIso (totalMap (idWreathOfIso 0 f.1 f.2.1 f.2.2)) := f.2.2
      let : IsIso (totalMap (idWreathOfIso 0 g.1 g.2.1 g.2.2)) := g.2.2
      infer_instance⟩
  id_comp {A B} f := Subtype.ext <| by
    change (wComp 0 (idWreathOfIso 0 (wId 0 A.obj).1 _ _, idWreathOfIso 0 f.1 f.2.1 f.2.2)).1 = f.1
    rw [idWreathOfIso_id 0 A.obj]
    exact congrArg Sigma.fst (wComp_id_left 0 (idWreathOfIso 0 f.1 f.2.1 f.2.2))
  comp_id {A B} f := Subtype.ext <| by
    change (wComp 0 (idWreathOfIso 0 f.1 f.2.1 f.2.2, idWreathOfIso 0 (wId 0 B.obj).1 _ _)).1 = f.1
    rw [idWreathOfIso_id 0 B.obj]
    exact congrArg Sigma.fst (wComp_id_right 0 (idWreathOfIso 0 f.1 f.2.1 f.2.2))
  assoc {A B C D} f g h := Subtype.ext <| by
    let wf := idWreathOfIso 0 f.1 f.2.1 f.2.2
    let wg := idWreathOfIso 0 g.1 g.2.1 g.2.2
    let wh := idWreathOfIso 0 h.1 h.2.1 h.2.2
    change (wComp 0 (idWreathOfIso 0 (wComp 0 (wf, wg)).1 _ _, wh)).1 =
      (wComp 0 (wf, idWreathOfIso 0 (wComp 0 (wg, wh)).1 _ _)).1
    rw [← idWreathOfIso_comp 0 f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2,
      ← idWreathOfIso_comp 0 g.1 g.2.1 g.2.2 h.1 h.2.1 h.2.2,
      wComp_assoc 0 wf wg wh]

private theorem wMap_eq_of_outer_and_total {A B : WObj.{u}}
    (m₁ m₂ : WMap A B)
    (h₁_act : m₁.1.toFun ⁻¹' {none} = {none}) (h₁_tot : IsIso (totalMapOf m₁))
    (h₂_act : m₂.1.toFun ⁻¹' {none} = {none}) (h₂_tot : IsIso (totalMapOf m₂))
    (hout : m₁.1 = m₂.1) (htot : totalMapOf m₁ = totalMapOf m₂) :
    m₁ = m₂ := by
  let ws₁ : WideShape A B := ⟨m₁, h₁_act, h₁_tot⟩
  let ws₂ : WideShape A B := ⟨m₂, h₂_act, h₂_tot⟩
  have hsh : shapeLabels ws₁ = shapeLabels ws₂ := by
    apply Equiv.ext; intro x
    apply (allLabelsEquiv B).injective
    apply Option.some.inj
    rw [← shapeLabels_total ws₁ x, ← shapeLabels_total ws₂ x, htot]
  have hls : labelShape ws₁ = labelShape ws₂ := by
    refine Sigma.ext (Subtype.ext hout) ?_
    have haux : ∀ (α₁ α₂ : {β : A.1 ⟶ B.1 // β.toFun ⁻¹' {none} = {none}})
        (_ : α₁ = α₂)
        (e₁ : {e : AllLabels A ≃ AllLabels B // ∀ x, α₁.val.toFun (some x.1) = some (e x).1})
        (e₂ : {e : AllLabels A ≃ AllLabels B // ∀ x, α₂.val.toFun (some x.1) = some (e x).1})
        (_ : e₁.1 = e₂.1), HEq e₁ e₂ := by
      rintro _ _ rfl _ _ he; exact heq_of_eq (Subtype.ext he)
    exact haux _ _ (Subtype.ext hout) _ _ hsh
  exact congrArg Subtype.val (labelShape_injective hls)

instance isGroupoid_WIsoCat : IsGroupoid WIsoCat.{u} where
  all_isIso {A B} f := by
    let : IsIso f.1.1 := f.2.1
    let : IsIso (totalMapOf f.1) := f.2.2
    let ws : WideShape A.obj B.obj := ⟨f.1, active_iso _ _ (asIso f.1.1), f.2.2⟩
    let ls : LabelShape A.obj B.obj := labelShape ws
    have hcompat_inv : ∀ y : AllLabels B.obj,
        (inv f.1.1).toFun (some y.1) = some (ls.2.1.symm y).1 := by
      intro y
      let x := ls.2.1.symm y
      have hy : ls.2.1 x = y := Equiv.apply_symm_apply _ y
      have hx : f.1.1.toFun (some x.1) = some y.1 := (ls.2.2 x).trans (congrArg (fun z ↦ some z.1) hy)
      have hcomp := congrArg (inv f.1.1).toFun hx
      have hL : (inv f.1.1).toFun (f.1.1.toFun (some x.1)) = some x.1 :=
        congrArg (fun g : A.obj.1 ⟶ A.obj.1 ↦ g.toFun (some x.1)) (IsIso.hom_inv_id f.1.1)
      exact hcomp.symm.trans hL
    let ls_inv : LabelShape B.obj A.obj :=
      ⟨⟨inv f.1.1, active_iso _ _ (asIso (inv f.1.1))⟩, ⟨ls.2.1.symm, hcompat_inv⟩⟩
    let g_map : WMap B.obj A.obj := shapeOfLabels ls_inv
    have hg₁ : IsIso g_map.1 := inferInstanceAs (IsIso (inv f.1.1))
    have hg₂ : IsIso (totalMapOf g_map) := totalLabels_iso ls_inv
    let g : B ⟶ A := ⟨g_map, hg₁, hg₂⟩
    have htot_g : ∀ z : idx (totalObj B.obj),
        (totalMapOf g_map).toFun (some z) =
          some ((allLabelsEquiv A.obj) (ls.2.1.symm ((allLabelsEquiv B.obj).symm z))) :=
      totalLabels_some ls_inv
    have htot_fg : totalMapOf f.1 ≫ totalMapOf g_map = 𝟙 (totalObj A.obj) := by
      apply Pointed.Hom.ext; funext u
      cases u with
      | none => rfl
      | some z =>
        let x := (allLabelsEquiv A.obj).symm z
        have hz : allLabelsEquiv A.obj x = z := Equiv.apply_symm_apply _ z
        change (totalMapOf g_map).toFun ((totalMapOf f.1).toFun (some z)) = some z
        rw [← hz, shapeLabels_total ws x, htot_g, Equiv.symm_apply_apply]
        exact congrArg (fun w ↦ some (allLabelsEquiv A.obj w)) (Equiv.symm_apply_apply ls.2.1 x)
    have htot_gf : totalMapOf g_map ≫ totalMapOf f.1 = 𝟙 (totalObj B.obj) := by
      apply Pointed.Hom.ext; funext u
      cases u with
      | none => rfl
      | some z =>
        change (totalMapOf f.1).toFun ((totalMapOf g_map).toFun (some z)) = some z
        rw [htot_g, shapeLabels_total ws]
        change some (allLabelsEquiv B.obj (ls.2.1 (ls.2.1.symm ((allLabelsEquiv B.obj).symm z)))) =
          some z
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine ⟨⟨g, Subtype.ext ?_, Subtype.ext ?_⟩⟩
    · let : IsIso (Subtype.val (f ≫ g)).1 := (Subtype.prop (f ≫ g)).1
      refine wMap_eq_of_outer_and_total (Subtype.val (f ≫ g)) (Subtype.val (𝟙 A))
        (active_iso _ _ (asIso (Subtype.val (f ≫ g)).1)) (Subtype.prop (f ≫ g)).2
        rfl (Subtype.prop (𝟙 A)).2 (IsIso.hom_inv_id f.1.1) ?_
      change totalMap (wComp 0 (idWreathOfIso 0 f.1 f.2.1 f.2.2, idWreathOfIso 0 g_map hg₁ hg₂)) =
        totalMap (wId 0 A.obj)
      rw [totalMap_comp, totalMap_id]
      exact htot_fg
    · let : IsIso (Subtype.val (g ≫ f)).1 := (Subtype.prop (g ≫ f)).1
      refine wMap_eq_of_outer_and_total (Subtype.val (g ≫ f)) (Subtype.val (𝟙 B))
        (active_iso _ _ (asIso (Subtype.val (g ≫ f)).1)) (Subtype.prop (g ≫ f)).2
        rfl (Subtype.prop (𝟙 B)).2 (IsIso.inv_hom_id f.1.1) ?_
      change totalMap (wComp 0 (idWreathOfIso 0 g_map hg₁ hg₂, idWreathOfIso 0 f.1 f.2.1 f.2.2)) =
        totalMap (wId 0 B.obj)
      rw [totalMap_comp, totalMap_id]
      exact htot_gf

def WIsoToEIso : WIsoCat.{u} ⥤ EIsoCat.{u} where
  obj A := ⟨totalObj A.obj⟩
  map f := ⟨totalMapOf f.1, f.2.2⟩
  map_id A := Subtype.ext (totalMap_id 0 A.obj)
  map_comp f g := Subtype.ext (totalMap_comp
    (idWreathOfIso 0 f.1 f.2.1 f.2.2) (idWreathOfIso 0 g.1 g.2.1 g.2.2))

def cubesTuplePresheaf (p : IntervalPartitionPoset.{u}) : EIsoCat.{u}ᵒᵖ ⥤ Type u where
  obj M := { l : M.unop.obj ⟶ intervalComponentApex p // l.toFun ⁻¹' {none} = {none} }
  map {M N} f := TypeCat.ofHom fun l ↦
    ⟨f.unop.1 ≫ l.1, by
      let : IsIso f.unop.1 := f.unop.2
      exact active_comp _ _ _ _ _ (active_iso _ _ (asIso f.unop.1)) l.2⟩
  map_id M := by
    apply ConcreteCategory.hom_ext; intro l
    exact Subtype.ext (Category.id_comp l.1)
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro l
    exact Subtype.ext (Category.assoc g.unop.1 f.unop.1 l.1)

private theorem ordinaryIso_apply_some {M N : FinitePointed.{u}}
    (α : M ⟶ N) (hα : IsIso α) (i : idx M) :
    α.toFun (some i) = some (ordinaryIso α hα i) := by
  let : IsIso α := hα
  exact (activeLabelTarget α (active_iso _ _ (asIso α)) i).2

private theorem ordinaryIso_id (M : FinitePointed.{u}) :
    ordinaryIso (𝟙 M) inferInstance = Equiv.refl (idx M) := by
  apply Equiv.ext; intro i
  apply Option.some.inj
  exact (ordinaryIso_apply_some (𝟙 M) inferInstance i).symm

private theorem ordinaryIso_comp {L M N : FinitePointed.{u}}
    (α : L ⟶ M) (hα : IsIso α) (β : M ⟶ N) (hβ : IsIso β) :
    ordinaryIso (α ≫ β) (by let : IsIso α := hα; let : IsIso β := hβ; infer_instance) =
      (ordinaryIso α hα).trans (ordinaryIso β hβ) := by
  apply Equiv.ext; intro i
  apply Option.some.inj
  rw [← ordinaryIso_apply_some (α ≫ β) _ i]
  change β.toFun (α.toFun (some i)) = some (ordinaryIso β hβ (ordinaryIso α hα i))
  rw [ordinaryIso_apply_some α hα i, ordinaryIso_apply_some β hβ]

private theorem totalOuterIndex_allLabelsEquiv (A : WObj.{u}) (q : AllLabels A) :
    totalOuterIndex A (allLabelsEquiv A q) = q.1 := by
  dsimp [totalOuterIndex, allLabelsEquiv]
  rw [Equiv.symm_apply_apply]

def wreathBijectivePresheaf (p : IntervalPartitionPoset.{u}) : WIsoCat.{u}ᵒᵖ ⥤ Type u where
  obj A := { c : idx A.unop.obj.1 → ConnectedComponents ↥p.down.carrier.1 // Function.Bijective c }
  map {A B} f := TypeCat.ofHom fun c ↦
    ⟨c.1 ∘ ordinaryIso f.unop.1.1 f.unop.2.1,
      c.2.comp (ordinaryIso f.unop.1.1 f.unop.2.1).bijective⟩
  map_id A := by
    apply ConcreteCategory.hom_ext; intro c
    apply Subtype.ext; funext i
    exact congrArg (fun e : idx A.unop.obj.1 ≃ idx A.unop.obj.1 ↦ c.1 (e i))
      (ordinaryIso_id A.unop.obj.1)
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro c
    apply Subtype.ext; funext i
    exact congrArg (fun e : idx _ ≃ idx _ ↦ c.1 (e i))
      (ordinaryIso_comp g.unop.1.1 g.unop.2.1 f.unop.1.1 f.unop.2.1)

def wreathToCubesNatTrans (p : IntervalPartitionPoset.{u}) :
    wreathBijectivePresheaf p ⟶ WIsoToEIso.op ⋙ cubesTuplePresheaf p where
  app A := TypeCat.ofHom fun c ↦
    ⟨pointedMapOfComponentChoice A.unop.obj p c.1,
      pointedMapOfComponentChoice_active A.unop.obj p c.1⟩
  naturality {A B} f := by
    apply ConcreteCategory.hom_ext; intro c
    apply Subtype.ext
    apply Pointed.Hom.ext; funext u
    cases u with
    | none => rfl
    | some z =>
      let : IsIso f.unop.1.1 := f.unop.2.1
      let ws : WideShape B.unop.obj A.unop.obj :=
        ⟨f.unop.1, active_iso _ _ (asIso f.unop.1.1), f.unop.2.2⟩
      let x := (allLabelsEquiv B.unop.obj).symm z
      have hz : allLabelsEquiv B.unop.obj x = z := Equiv.apply_symm_apply _ z
      have htot := shapeLabels_total ws x
      rw [hz] at htot
      have hout := shapeLabels_outer ws x
      have ho_eq : ordinaryIso f.unop.1.1 f.unop.2.1 x.1 = (shapeLabels ws x).1 :=
        Option.some.inj ((ordinaryIso_apply_some f.unop.1.1 f.unop.2.1 x.1).symm.trans hout)
      have hidx_B : totalOuterIndex B.unop.obj z = x.1 := by
        rw [← hz]
        exact totalOuterIndex_allLabelsEquiv B.unop.obj x
      have hidx_A : totalOuterIndex A.unop.obj (allLabelsEquiv A.unop.obj (shapeLabels ws x)) =
          (shapeLabels ws x).1 :=
        totalOuterIndex_allLabelsEquiv A.unop.obj (shapeLabels ws x)
      change some (intervalComponentLabel p
          (c.1 (ordinaryIso f.unop.1.1 f.unop.2.1 (totalOuterIndex B.unop.obj z)))) =
        (pointedMapOfComponentChoice A.unop.obj p c.1).toFun ((totalMapOf f.unop.1).toFun (some z))
      rw [htot, hidx_B, ho_eq]
      change _ = some (intervalComponentLabel p
        (c.1 (totalOuterIndex A.unop.obj (allLabelsEquiv A.unop.obj (shapeLabels ws x)))))
      rw [hidx_A]

private theorem isIso_pointed_of_equiv {M N : FinitePointed.{u}} (e : idx M ≃ idx N) :
    IsIso (show M ⟶ N from ⟨fun u ↦ u.map e, rfl⟩) :=
  ⟨⟨(show N ⟶ M from ⟨fun u ↦ u.map e.symm, rfl⟩),
    Pointed.Hom.ext (funext fun u ↦ by
      cases u with
      | none => rfl
      | some i => exact congrArg some (e.symm_apply_apply i)),
    Pointed.Hom.ext (funext fun u ↦ by
      cases u with
      | none => rfl
      | some j => exact congrArg some (e.apply_symm_apply j))⟩⟩

instance isEquivalence_elementsOpMap_wreathToCubes (p : IntervalPartitionPoset.{u}) :
    (elementsOpMap WIsoToEIso (wreathBijectivePresheaf p) (cubesTuplePresheaf p)
      (wreathToCubesNatTrans p)).IsEquivalence := by
  let Φ := elementsOpMap WIsoToEIso (wreathBijectivePresheaf p) (cubesTuplePresheaf p)
    (wreathToCubesNatTrans p)
  have hfull : Φ.Full :=
    { map_surjective := fun {x y} g ↦ by
        let A : WObj.{u} := x.unop.obj.unop.obj
        let B : WObj.{u} := y.unop.obj.unop.obj
        let cA := x.unop.val
        let cB := y.unop.val
        let τ : totalObj A ⟶ totalObj B := g.unop.hom.unop.1
        have hτ_iso : IsIso τ := g.unop.hom.unop.2
        have hτ_comm : τ ≫ pointedMapOfComponentChoice B p cB.1 =
            pointedMapOfComponentChoice A p cA.1 :=
          congrArg Subtype.val g.unop.map_val
        let e_tot : AllLabels A ≃ AllLabels B :=
          (allLabelsEquiv A).trans ((ordinaryIso τ hτ_iso).trans (allLabelsEquiv B).symm)
        let eA : idx A.1 ≃ ConnectedComponents ↥p.down.carrier.1 := Equiv.ofBijective cA.1 cA.2
        let eB : idx B.1 ≃ ConnectedComponents ↥p.down.carrier.1 := Equiv.ofBijective cB.1 cB.2
        let e_out : idx A.1 ≃ idx B.1 := eA.trans eB.symm
        let α_out : A.1 ⟶ B.1 := ⟨fun u ↦ u.map e_out, rfl⟩
        have hα_act : α_out.toFun ⁻¹' {none} = {none} := by
          ext u; cases u
          · exact iff_of_true rfl rfl
          · exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)
        have hα_iso : IsIso α_out := isIso_pointed_of_equiv e_out
        have hcompat : ∀ q : AllLabels A, α_out.toFun (some q.1) = some (e_tot q).1 := by
          intro q
          let zA := allLabelsEquiv A q
          let zB := ordinaryIso τ hτ_iso zA
          have hzB : allLabelsEquiv B (e_tot q) = zB := by
            dsimp [e_tot, zA, zB]
            rw [Equiv.apply_symm_apply]
          have h1 := congrArg (fun k : totalObj A ⟶ intervalComponentApex p ↦ k.toFun (some zA)) hτ_comm
          change (pointedMapOfComponentChoice B p cB.1).toFun (τ.toFun (some zA)) =
            some (intervalComponentLabel p (cA.1 (totalOuterIndex A zA))) at h1
          rw [ordinaryIso_apply_some τ hτ_iso zA] at h1
          change some (intervalComponentLabel p (cB.1 (totalOuterIndex B zB))) =
            some (intervalComponentLabel p (cA.1 (totalOuterIndex A zA))) at h1
          have hc_eq : cB.1 (e_tot q).1 = cA.1 q.1 := by
            have h2 := (intervalComponentLabel p).injective (Option.some.inj h1)
            have htA : totalOuterIndex A zA = q.1 := totalOuterIndex_allLabelsEquiv A q
            have htB : totalOuterIndex B zB = (e_tot q).1 := by
              rw [← hzB]
              exact totalOuterIndex_allLabelsEquiv B (e_tot q)
            rwa [htB, htA] at h2
          change some (eB.symm (cA.1 q.1)) = some (e_tot q).1
          rw [← hc_eq]
          exact congrArg some (eB.symm_apply_apply (e_tot q).1)
        let ls : LabelShape A B := ⟨⟨α_out, hα_act⟩, ⟨e_tot, hcompat⟩⟩
        let wmap : WMap A B := shapeOfLabels ls
        have htot_eq : totalMapOf wmap = τ := by
          apply Pointed.Hom.ext; funext u
          cases u with
          | none => exact τ.map_point.symm
          | some z =>
            rw [totalLabels_some ls z, ordinaryIso_apply_some τ hτ_iso z]
            dsimp [totalLabels, ls, e_tot]
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hw_iso₂ : IsIso (totalMapOf wmap) := htot_eq.symm ▸ hτ_iso
        let mW : (⟨A⟩ : WIsoCat.{u}) ⟶ ⟨B⟩ := ⟨wmap, hα_iso, hw_iso₂⟩
        have hmW_val : (wreathBijectivePresheaf p).map
            (show y.unop.obj ⟶ x.unop.obj from mW.op) cB = cA := by
          apply Subtype.ext; funext i
          change cB.1 (ordinaryIso α_out hα_iso i) = cA.1 i
          have ho : ordinaryIso α_out hα_iso i = e_out i :=
            Option.some.inj ((ordinaryIso_apply_some α_out hα_iso i).symm)
          rw [ho]
          exact eB.apply_symm_apply (cA.1 i)
        let f_el : y.unop ⟶ x.unop :=
          Functor.Elements.homMk (x := y.unop) (y := x.unop)
            (show y.unop.obj ⟶ x.unop.obj from mW.op) hmW_val
        refine ⟨f_el.op, ?_⟩
        apply Quiver.Hom.unop_inj
        apply Functor.Elements.hom_ext
        apply Quiver.Hom.unop_inj
        exact Subtype.ext htot_eq }
  have hfaith : Φ.Faithful :=
    { map_injective := fun {x y} f₁ f₂ h ↦ by
        let A : WObj.{u} := x.unop.obj.unop.obj
        let B : WObj.{u} := y.unop.obj.unop.obj
        let cA := x.unop.val
        let cB := y.unop.val
        have htot : totalMapOf f₁.unop.hom.unop.1 = totalMapOf f₂.unop.hom.unop.1 :=
          congrArg Subtype.val (congrArg Quiver.Hom.unop
            (congrArg (Functor.Elements.π (cubesTuplePresheaf p)).map (Quiver.Hom.op_inj h)))
        have hc₁ : cB.1 ∘ ordinaryIso f₁.unop.hom.unop.1.1 f₁.unop.hom.unop.2.1 = cA.1 :=
          congrArg Subtype.val f₁.unop.map_val
        have hc₂ : cB.1 ∘ ordinaryIso f₂.unop.hom.unop.1.1 f₂.unop.hom.unop.2.1 = cA.1 :=
          congrArg Subtype.val f₂.unop.map_val
        have hout : f₁.unop.hom.unop.1.1 = f₂.unop.hom.unop.1.1 := by
          apply Pointed.Hom.ext; funext u
          cases u with
          | none => exact f₁.unop.hom.unop.1.1.map_point.trans f₂.unop.hom.unop.1.1.map_point.symm
          | some i =>
            rw [ordinaryIso_apply_some f₁.unop.hom.unop.1.1 f₁.unop.hom.unop.2.1 i,
              ordinaryIso_apply_some f₂.unop.hom.unop.1.1 f₂.unop.hom.unop.2.1 i]
            exact congrArg some (cB.2.1 ((congrFun hc₁ i).trans (congrFun hc₂ i).symm))
        let : IsIso f₁.unop.hom.unop.1.1 := f₁.unop.hom.unop.2.1
        let : IsIso f₂.unop.hom.unop.1.1 := f₂.unop.hom.unop.2.1
        have hw : f₁.unop.hom.unop.1 = f₂.unop.hom.unop.1 :=
          wMap_eq_of_outer_and_total _ _
            (active_iso _ _ (asIso f₁.unop.hom.unop.1.1)) f₁.unop.hom.unop.2.2
            (active_iso _ _ (asIso f₂.unop.hom.unop.1.1)) f₂.unop.hom.unop.2.2
            hout htot
        apply Quiver.Hom.unop_inj
        apply Functor.Elements.hom_ext
        apply Quiver.Hom.unop_inj
        exact Subtype.ext hw }
  have hess : Φ.EssSurj :=
    { mem_essImage := fun z ↦ by
        let M : FinitePointed.{u} := z.unop.obj.unop.obj
        let l := z.unop.val
        let J := idx (intervalComponentApex p)
        let : ∀ j : J, Fintype (fiber l.1 j) := fun _ ↦ Fintype.ofFinite _
        let A₀ : WObj.{u} :=
          ⟨intervalComponentApex p, fun j ↦ FinitePointed.obj (Fintype.card (fiber l.1 j))⟩
        let c₀ : (wreathBijectivePresheaf p).obj (op (⟨A₀⟩ : WIsoCat.{u})) :=
          ⟨regroupComponent p, (intervalComponentLabel p).symm.bijective⟩
        let x₀ : (wreathBijectivePresheaf p).Elementsᵒᵖ :=
          op ((wreathBijectivePresheaf p).elementsMk (op (⟨A₀⟩ : WIsoCat.{u})) c₀)
        let e_fib (j : J) : fiber l.1 j ≃ idx (A₀.2 j) :=
          (Fintype.equivFin (fiber l.1 j)).trans Equiv.ulift.symm
        let e_all : idx M ≃ AllLabels A₀ :=
          { toFun := fun i ↦
              let t := activeLabelTarget l.1 l.2 i
              ⟨t.1, e_fib t.1 ⟨i, t.2⟩⟩
            invFun := fun q ↦ ((e_fib q.1).symm q.2).1
            left_inv := fun i ↦ by
              dsimp only
              rw [Equiv.symm_apply_apply]
            right_inv := by
              rintro ⟨j, b⟩
              let u := (e_fib j).symm b
              have hj : (activeLabelTarget l.1 l.2 u.1).1 = j :=
                Option.some.inj ((activeLabelTarget l.1 l.2 u.1).2.symm.trans u.2)
              refine Sigma.ext hj ?_
              have haux : ∀ (j' : J) (hu : l.1.toFun (some u.1) = some j') (_ : j' = j),
                  HEq (e_fib j' ⟨u.1, hu⟩) b := by
                rintro j' hu hjj
                subst j'
                have hu_eq : (⟨u.1, hu⟩ : fiber l.1 j) = u := Subtype.ext rfl
                rw [hu_eq]
                exact heq_of_eq ((e_fib j).apply_symm_apply b)
              exact haux _ _ hj }
        let e_idx : idx (totalObj A₀) ≃ idx M :=
          (allLabelsEquiv A₀).symm.trans e_all.symm
        let α_iso : totalObj A₀ ⟶ M := ⟨fun u ↦ u.map e_idx, rfl⟩
        have hα_iso : IsIso α_iso := isIso_pointed_of_equiv e_idx
        have hα_comm : α_iso ≫ l.1 = pointedMapOfComponentChoice A₀ p c₀.1 := by
          apply Pointed.Hom.ext; funext u
          cases u with
          | none => exact l.1.map_point
          | some z =>
            let q := (allLabelsEquiv A₀).symm z
            have hz : allLabelsEquiv A₀ q = z := Equiv.apply_symm_apply _ z
            have hq : totalOuterIndex A₀ z = q.1 := by
              rw [← hz]
              exact totalOuterIndex_allLabelsEquiv A₀ q
            change l.1.toFun (some (((e_fib q.1).symm q.2).1)) =
              some (intervalComponentLabel p ((intervalComponentLabel p).symm (totalOuterIndex A₀ z)))
            rw [hq, Equiv.apply_symm_apply]
            exact ((e_fib q.1).symm q.2).2
        let mE : (⟨totalObj A₀⟩ : EIsoCat.{u}) ⟶ ⟨M⟩ := ⟨α_iso, hα_iso⟩
        let : IsIso mE := inferInstance
        let isoE : (⟨totalObj A₀⟩ : EIsoCat.{u}) ≅ ⟨M⟩ := asIso mE
        have hhom_val : (cubesTuplePresheaf p).map
            (show z.unop.obj ⟶ (Φ.obj x₀).unop.obj from isoE.hom.op) l =
            (Φ.obj x₀).unop.val :=
          Subtype.ext hα_comm
        have hinv_val : (cubesTuplePresheaf p).map
            (show (Φ.obj x₀).unop.obj ⟶ z.unop.obj from isoE.inv.op) (Φ.obj x₀).unop.val = l := by
          rw [← hhom_val, ← ConcreteCategory.comp_apply, ← (cubesTuplePresheaf p).map_comp]
          have hid : (show z.unop.obj ⟶ (Φ.obj x₀).unop.obj from isoE.hom.op) ≫
              (show (Φ.obj x₀).unop.obj ⟶ z.unop.obj from isoE.inv.op) = 𝟙 z.unop.obj := by
            change isoE.hom.op ≫ isoE.inv.op = 𝟙 (op (⟨M⟩ : EIsoCat.{u}))
            rw [← op_comp, isoE.inv_hom_id, op_id]
          rw [hid, (cubesTuplePresheaf p).map_id]
          rfl
        let hom_el : z.unop ⟶ (Φ.obj x₀).unop :=
          Functor.Elements.homMk (x := z.unop) (y := (Φ.obj x₀).unop)
            (show z.unop.obj ⟶ (Φ.obj x₀).unop.obj from isoE.hom.op) hhom_val
        let inv_el : (Φ.obj x₀).unop ⟶ z.unop :=
          Functor.Elements.homMk (x := (Φ.obj x₀).unop) (y := z.unop)
            (show (Φ.obj x₀).unop.obj ⟶ z.unop.obj from isoE.inv.op) hinv_val
        let iso_el : (Φ.obj x₀).unop ≅ z.unop :=
          { hom := inv_el
            inv := hom_el
            hom_inv_id := Functor.Elements.hom_ext (by
              change isoE.inv.op ≫ isoE.hom.op = 𝟙 (op (⟨totalObj A₀⟩ : EIsoCat.{u}))
              rw [← op_comp, isoE.hom_inv_id, op_id])
            inv_hom_id := Functor.Elements.hom_ext (by
              change isoE.hom.op ≫ isoE.inv.op = 𝟙 (op (⟨M⟩ : EIsoCat.{u}))
              rw [← op_comp, isoE.inv_hom_id, op_id]) }
        exact ⟨x₀, ⟨iso_el.symm.op⟩⟩ }
  exact { faithful := hfaith, full := hfull, essSurj := hess }

/-! ### 4. Sections `secE` and `secW`, geometric equivalences, and Kan complex instances -/

def wreathIsoArrows (k : ℕ) : HigherAlgebra.Topology.WideRestriction (W.{u} k) where
  arrows A B := Set.ofPred (fun f : WHomType k A B ↦ IsIso f.1.1 ∧ IsIso (totalMap f))
  id_mem A _ := by
    let A₀ : WObj.{u} := A
    change IsIso (𝟙 A₀.1) ∧ IsIso (totalMap (wId k A₀))
    rw [totalMap_id]
    exact ⟨inferInstance, inferInstance⟩
  comp_mem A B D f g hf hg := by
    let A₀ : WObj.{u} := A
    let B₀ : WObj.{u} := B
    let D₀ : WObj.{u} := D
    let f₀ : WHomType k A₀ B₀ := f
    let g₀ : WHomType k B₀ D₀ := g
    change IsIso (f₀.1.1 ≫ g₀.1.1) ∧ IsIso (totalMap (wComp k (f₀, g₀)))
    rw [totalMap_comp]
    let : IsIso f₀.1.1 := hf.1
    let : IsIso g₀.1.1 := hg.1
    let : IsIso (totalMap f₀) := hf.2
    let : IsIso (totalMap g₀) := hg.2
    exact ⟨inferInstance, inferInstance⟩

abbrev WIsoTopCat (k : ℕ) : TopologicalCategory.{u, u} :=
  HigherAlgebra.Topology.WideRestriction.category (wreathIsoArrows.{u} k)

def wIsoIncl (k : ℕ) : WIsoTopCat.{u} k ⟶ W₀.{u} k :=
  HigherAlgebra.Topology.WideRestriction.map (wreathIsoArrows k) (wreathArrows k) (𝟙 (W k)) fun _ _ f hf ↦ by
    let : IsIso f.1.1 := hf.1
    exact ⟨active_iso _ _ (asIso f.1.1), hf.2⟩

def secE (k : ℕ) : discreteTopologicalCategory EIsoCat.{u} ⟶ E₀.{u} (k + 1) where
  obj M := M.obj
  map M N := (cgSubspaceHomEquiv
      (discreteSpace ((show EIsoCat.{u} from M) ⟶ (show EIsoCat.{u} from N)))
      (HomSpace (k + 1) M.obj N.obj)
      ((cubesArrows (k + 1)).arrows M.obj N.obj)).symm
    ⟨fun f ↦ ⟨idCubesOfIso (k + 1) f.1 f.2, f.2⟩,
      (continuous_of_discreteTopology :
        Continuous (fun f : (discreteSpace
          ((show EIsoCat.{u} from M) ⟶ (show EIsoCat.{u} from N))).obj ↦
          (⟨idCubesOfIso (k + 1) f.1 f.2, f.2⟩ :
            ↥((cubesArrows (k + 1)).arrows M.obj N.obj))))⟩
  map_id M := by
    apply cgHom_ext; intro _
    exact Subtype.ext (idCubesOfIso_id (k + 1) M.obj).symm
  map_comp L M N := by
    apply cgHom_ext; intro p
    exact Subtype.ext (idCubesOfIso_comp (k + 1) p.1.1 p.1.2 p.2.1 p.2.2).symm

def secW (k : ℕ) : discreteTopologicalCategory WIsoCat.{u} ⟶ WIsoTopCat.{u} k where
  obj A := A.obj
  map A B := (cgSubspaceHomEquiv
      (discreteSpace ((show WIsoCat.{u} from A) ⟶ (show WIsoCat.{u} from B)))
      (WHomSpace k A.obj B.obj)
      ((wreathIsoArrows k).arrows A.obj B.obj)).symm
    ⟨fun f ↦ ⟨idWreathOfIso k f.1 f.2.1 f.2.2, f.2.1, f.2.2⟩,
      (continuous_of_discreteTopology :
        Continuous (fun f : (discreteSpace
          ((show WIsoCat.{u} from A) ⟶ (show WIsoCat.{u} from B))).obj ↦
          (⟨idWreathOfIso k f.1 f.2.1 f.2.2, f.2.1, f.2.2⟩ :
            ↥((wreathIsoArrows k).arrows A.obj B.obj))))⟩
  map_id A := by
    let A₀ : WIsoCat.{u} := A
    apply cgHom_ext; intro _
    exact Subtype.ext (idWreathOfIso_id k A₀.obj)
  map_comp A B D := by
    let A₀ : WIsoCat.{u} := A
    let B₀ : WIsoCat.{u} := B
    let D₀ : WIsoCat.{u} := D
    apply cgHom_ext; intro p
    let f : A₀ ⟶ B₀ := p.1
    let g : B₀ ⟶ D₀ := p.2
    exact Subtype.ext
      ((whoms_eq_of_wmap_eq_idBox k _ _
        (idWreathOfIso_wmap_comp_indep k f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2).symm
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)).trans
        (idWreathOfIso_comp k f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2).symm)

theorem secW_comp_wIsoIncl_comp_xi₀ (k : ℕ) :
    secW.{u} k ≫ wIsoIncl k ≫ xi₀ k =
      discreteTopologicalFunctor WIsoToEIso ≫ secE k := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun A B ↦ ?_
  apply cgHom_ext
  intro m
  change (⟨thetaRect k (idWreathOfIso k m.1 m.2.1 m.2.2), m.2.2⟩ :
      ↥((cubesArrows (k + 1)).arrows (totalObj A.obj) (totalObj B.obj))) =
    ⟨idCubesOfIso (k + 1) (totalMapOf m.1) m.2.2, m.2.2⟩
  apply Subtype.ext
  refine homType_ext rfl fun c x d ↦ ?_
  cases d using Fin.cases with
  | zero => rfl
  | succ _ => rfl

private theorem sigmaStratumProj_eq_of_fst {I : Type u} [DecidableEq I] {σ : I → Type u}
    (a₀ : I) (d₀ : σ a₀) (x : Σ i : I, σ i) (hx : x.1 = a₀) :
    (if h : x.1 = a₀ then cast (congrArg σ h) x.2 else d₀) = cast (congrArg σ hx) x.2 := by
  split_ifs; rfl

private theorem continuous_sigmaStratumProj {I : Type u} [DecidableEq I] {σ : I → Type u}
    [∀ i, TopologicalSpace (σ i)] (a₀ : I) (d₀ : σ a₀) :
    Continuous (fun x : Σ i : I, σ i ↦
      if h : x.1 = a₀ then cast (congrArg σ h) x.2 else d₀) := by
  refine continuous_sigma fun i ↦ ?_
  by_cases h : i = a₀
  · subst h
    have hEq : (fun r : σ i ↦ if h' : (⟨i, r⟩ : Σ j, σ j).1 = i then
        cast (congrArg σ h') (⟨i, r⟩ : Σ j, σ j).2 else d₀) = id := by
      funext r
      simp only [↓reduceDIte, cast_eq, id_eq]
    rw [hEq]
    exact continuous_id
  · have hEq : (fun r : σ i ↦ if h' : (⟨i, r⟩ : Σ j, σ j).1 = a₀ then
        cast (congrArg σ h') (⟨i, r⟩ : Σ j, σ j).2 else d₀) = fun _ ↦ d₀ := by
      funext r
      simp only [h, ↓reduceDIte]
    rw [hEq]
    exact continuous_const

theorem isGeometricEquivalence_secE (k : ℕ) :
    TopologicalCategory.IsGeometricEquivalence (secE.{u} k) := by
  rw [TopologicalCategory.isGeometricEquivalence_iff_weakHomotopyEquivalence]
  refine ⟨fun M N ↦ ?_, fun M ↦ ⟨⟨M⟩, ⟨Iso.refl (TopologicalCategory.toHo (C := E₀.{u} (k + 1)) M)⟩⟩⟩
  rw [← cgWeakEquivalences_iff, ← cgSingular_weakEquivalence_iff]
  let M₀ : EIsoCat.{u} := M
  let N₀ : EIsoCat.{u} := N
  let T := M₀ ⟶ N₀
  let S := (cubesArrows (k + 1)).arrows M₀.obj N₀.obj
  let π : ↥S → T := fun f ↦ ⟨f.1.1, f.2⟩
  have hπ_cont : Continuous (fun f : ↥S ↦ (show TopCat.discrete.obj T from π f)) := by
    have hfst : Continuous (fun g : HomType (k + 1) M₀.obj N₀.obj ↦
        (show TopCat.discrete.obj (M₀.obj ⟶ N₀.obj) from g.1)) :=
      continuous_sigma fun _ ↦ continuous_const
    apply continuous_discrete_rng.2
    intro t₀
    have hEq : π ⁻¹' ({t₀} : Set T) = (fun f : ↥S ↦ f.1.1) ⁻¹' ({t₀.1} : Set (M₀.obj ⟶ N₀.obj)) := by
      ext f; exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    change IsOpen (π ⁻¹' ({t₀} : Set T))
    rw [hEq]
    have hval : Continuous (fun f : ↥S ↦ (f.1 : HomType (k + 1) M₀.obj N₀.obj)) :=
      continuous_subtype_val
    exact (@isOpen_discrete (TopCat.discrete.obj (M₀.obj ⟶ N₀.obj)) _ _
      ({t₀.1} : Set (TopCat.discrete.obj (M₀.obj ⟶ N₀.obj)))).preimage (hfst.comp hval)
  refine simplicialGeometricWeakEquivalences_discreteToSubspace_of_contractibleFibers
    (fun t : T ↦ (⟨idCubesOfIso (k + 1) t.1 t.2, t.2⟩ : ↥S))
    π hπ_cont (fun _ ↦ rfl) fun t ↦ ?_
  let σ (α : M₀.obj ⟶ N₀.obj) := ∀ j : idx N₀.obj, RectilinearEmbedding (k + 1) (fiber α j)
  let d₀ : σ t.1 := (idCubesOfIso (k + 1) t.1 t.2).2
  let : DecidableEq (M₀.obj ⟶ N₀.obj) := Classical.decEq _
  have hsub_e : Continuous (fun f : ↥(π ⁻¹' {t}) ↦ (f.1.1 : HomType (k + 1) M₀.obj N₀.obj)) := by
    have h1 : Continuous (fun f : ↥(π ⁻¹' {t}) ↦ f.1) := continuous_subtype_val
    have h2 : Continuous (fun g : ↥S ↦ (g.1 : HomType (k + 1) M₀.obj N₀.obj)) :=
      continuous_subtype_val
    exact h2.comp h1
  let e_fib : ↥(π ⁻¹' {t}) ≃ₜ σ t.1 :=
    { toFun := fun f ↦
        cast (congrArg σ (congrArg Subtype.val (show π f.1 = t from f.2))) f.1.1.2
      invFun := fun r ↦ ⟨⟨⟨t.1, r⟩, t.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨α, r⟩, hα⟩, ht⟩ ↦ by
        have hα_eq : α = t.1 := congrArg Subtype.val ht
        subst hα_eq; rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by
        have hEq : (fun f : ↥(π ⁻¹' {t}) ↦
            cast (congrArg σ (congrArg Subtype.val (show π f.1 = t from f.2))) f.1.1.2) =
          (fun x : Σ α : M₀.obj ⟶ N₀.obj, σ α ↦
            if h : x.1 = t.1 then cast (congrArg σ h) x.2 else d₀) ∘
            (fun f : ↥(π ⁻¹' {t}) ↦ (f.1.1 : HomType (k + 1) M₀.obj N₀.obj)) := by
          funext f
          have hf : f.1.1.1 = t.1 := congrArg Subtype.val (show π f.1 = t from f.2)
          exact (sigmaStratumProj_eq_of_fst t.1 d₀ f.1.1 hf).symm
        rw [hEq]
        exact (continuous_sigmaStratumProj t.1 d₀).comp hsub_e
      continuous_invFun := by
        have h1 : Continuous (fun r : σ t.1 ↦
            (⟨t.1, r⟩ : ((show tE (k + 1) from M₀.obj) ⟶[CompactlyGeneratedWeakHausdorff.{u}]
              (show tE (k + 1) from N₀.obj)).obj)) :=
          continuous_sigmaMk (σ := σ)
        exact (h1.subtype_mk _).subtype_mk _ }
  let : ∀ j : idx N₀.obj, Subsingleton (fiber t.1 j) :=
    fun j ↦ subsingleton_fiber_of_isIso t.1 t.2 j
  let : ∀ j : idx N₀.obj, ContractibleSpace (RectilinearEmbedding (k + 1) (fiber t.1 j)) :=
    fun j ↦ contractibleSpace_rectilinearEmbedding_subsingleton (k + 1) (fiber t.1 j)
  let : ContractibleSpace (σ t.1) := contractibleSpace_pi
  exact e_fib.contractibleSpace

theorem isGeometricEquivalence_secW (k : ℕ) :
    TopologicalCategory.IsGeometricEquivalence (secW.{u} k) := by
  rw [TopologicalCategory.isGeometricEquivalence_iff_weakHomotopyEquivalence]
  refine ⟨fun A B ↦ ?_, fun A ↦ ⟨⟨A⟩, ⟨Iso.refl (TopologicalCategory.toHo (C := WIsoTopCat.{u} k) A)⟩⟩⟩
  rw [← cgWeakEquivalences_iff, ← cgSingular_weakEquivalence_iff]
  let A₀ : WIsoCat.{u} := A
  let B₀ : WIsoCat.{u} := B
  let T := A₀ ⟶ B₀
  let S := (wreathIsoArrows k).arrows A₀.obj B₀.obj
  let π : ↥S → T := fun f ↦ ⟨f.1.1, f.2⟩
  have hπ_cont : Continuous (fun f : ↥S ↦ (show TopCat.discrete.obj T from π f)) := by
    have hfst : Continuous (fun g : WHomType k A₀.obj B₀.obj ↦
        (show TopCat.discrete.obj (WMap A₀.obj B₀.obj) from g.1)) :=
      continuous_sigma fun _ ↦ continuous_const
    apply continuous_discrete_rng.2
    intro t₀
    have hEq : π ⁻¹' ({t₀} : Set T) = (fun f : ↥S ↦ f.1.1) ⁻¹' ({t₀.1} : Set (WMap A₀.obj B₀.obj)) := by
      ext f; exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    change IsOpen (π ⁻¹' ({t₀} : Set T))
    rw [hEq]
    have hval : Continuous (fun f : ↥S ↦ (f.1 : WHomType k A₀.obj B₀.obj)) :=
      continuous_subtype_val
    exact (@isOpen_discrete (TopCat.discrete.obj (WMap A₀.obj B₀.obj)) _ _
      ({t₀.1} : Set (TopCat.discrete.obj (WMap A₀.obj B₀.obj)))).preimage (hfst.comp hval)
  refine simplicialGeometricWeakEquivalences_discreteToSubspace_of_contractibleFibers
    (fun t : T ↦ (⟨idWreathOfIso k t.1 t.2.1 t.2.2, t.2.1, t.2.2⟩ : ↥S))
    π hπ_cont (fun _ ↦ rfl) fun t ↦ ?_
  let σ (m : WMap A₀.obj B₀.obj) :=
    (∀ j : idx B₀.obj.1, RectilinearEmbedding 1 (fiber m.1 j)) ×
    (∀ (j : idx B₀.obj.1) (i : fiber m.1 j) (b : idx (B₀.obj.2 j)),
      RectilinearEmbedding k (fiber (m.2 j i) b))
  let d₀ : σ t.1 := (idWreathOfIso k t.1 t.2.1 t.2.2).2
  let : DecidableEq (WMap A₀.obj B₀.obj) := Classical.decEq _
  have hsub_w : Continuous (fun f : ↥(π ⁻¹' {t}) ↦ (f.1.1 : WHomType k A₀.obj B₀.obj)) := by
    have h1 : Continuous (fun f : ↥(π ⁻¹' {t}) ↦ f.1) := continuous_subtype_val
    have h2 : Continuous (fun g : ↥S ↦ (g.1 : WHomType k A₀.obj B₀.obj)) :=
      continuous_subtype_val
    exact h2.comp h1
  let e_fib : ↥(π ⁻¹' {t}) ≃ₜ σ t.1 :=
    { toFun := fun f ↦
        cast (congrArg σ (congrArg Subtype.val (show π f.1 = t from f.2))) f.1.1.2
      invFun := fun r ↦ ⟨⟨⟨t.1, r⟩, t.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨m, r⟩, hm⟩, ht⟩ ↦ by
        have hm_eq : m = t.1 := congrArg Subtype.val ht
        subst hm_eq; rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by
        have hEq : (fun f : ↥(π ⁻¹' {t}) ↦
            cast (congrArg σ (congrArg Subtype.val (show π f.1 = t from f.2))) f.1.1.2) =
          (fun x : Σ m : WMap A₀.obj B₀.obj, σ m ↦
            if h : x.1 = t.1 then cast (congrArg σ h) x.2 else d₀) ∘
            (fun f : ↥(π ⁻¹' {t}) ↦ (f.1.1 : WHomType k A₀.obj B₀.obj)) := by
          funext f
          have hf : f.1.1.1 = t.1 := congrArg Subtype.val (show π f.1 = t from f.2)
          exact (sigmaStratumProj_eq_of_fst t.1 d₀ f.1.1 hf).symm
        rw [hEq]
        exact (continuous_sigmaStratumProj t.1 d₀).comp hsub_w
      continuous_invFun := by
        have h1 : Continuous (fun r : σ t.1 ↦
            (⟨t.1, r⟩ : ((show W k from A₀.obj) ⟶[CompactlyGeneratedWeakHausdorff.{u}]
              (show W k from B₀.obj)).obj)) :=
          continuous_sigmaMk (σ := σ)
        exact (h1.subtype_mk _).subtype_mk _ }
  let : ∀ j : idx B₀.obj.1, Subsingleton (fiber t.1.1 j) :=
    fun j ↦ subsingleton_fiber_of_isIso t.1.1 t.2.1 j
  let : ∀ j : idx B₀.obj.1, ContractibleSpace (RectilinearEmbedding 1 (fiber t.1.1 j)) :=
    fun j ↦ contractibleSpace_rectilinearEmbedding_subsingleton 1 (fiber t.1.1 j)
  let : ContractibleSpace (∀ j : idx B₀.obj.1, RectilinearEmbedding 1 (fiber t.1.1 j)) :=
    contractibleSpace_pi
  let : ∀ (j : idx B₀.obj.1) (i : fiber t.1.1 j) (b : idx (B₀.obj.2 j)),
      Subsingleton (fiber (t.1.2 j i) b) :=
    fun j i b ↦ subsingleton_innerFiber_of_wideIso t.1 t.2.1 t.2.2 j i b
  let : ∀ (j : idx B₀.obj.1) (i : fiber t.1.1 j) (b : idx (B₀.obj.2 j)),
      ContractibleSpace (RectilinearEmbedding k (fiber (t.1.2 j i) b)) :=
    fun j i b ↦ contractibleSpace_rectilinearEmbedding_subsingleton k (fiber (t.1.2 j i) b)
  let : ∀ (j : idx B₀.obj.1) (i : fiber t.1.1 j),
      ContractibleSpace (∀ b : idx (B₀.obj.2 j), RectilinearEmbedding k (fiber (t.1.2 j i) b)) :=
    fun _ _ ↦ contractibleSpace_pi
  let : ∀ j : idx B₀.obj.1,
      ContractibleSpace (∀ (i : fiber t.1.1 j) (b : idx (B₀.obj.2 j)),
        RectilinearEmbedding k (fiber (t.1.2 j i) b)) :=
    fun _ ↦ contractibleSpace_pi
  let : ContractibleSpace (∀ (j : idx B₀.obj.1) (i : fiber t.1.1 j) (b : idx (B₀.obj.2 j)),
      RectilinearEmbedding k (fiber (t.1.2 j i) b)) :=
    contractibleSpace_pi
  let : ContractibleSpace (σ t.1) := inferInstance
  exact e_fib.contractibleSpace

instance kanComplex_topologicalNerve_E₀_succ (k : ℕ) :
    (topologicalNerve (E₀.{u} (k + 1))).KanComplex := by
  let : (topologicalNerve (discreteTopologicalCategory EIsoCat.{u})).KanComplex :=
    kanComplex_topologicalNerve_discrete_of_isGroupoid EIsoCat.{u}
  exact kanComplex_topologicalNerve_codomain_of_isGeometricEquivalence
    (isGeometricEquivalence_secE k)

instance kanComplex_topologicalNerve_WIsoTopCat (k : ℕ) :
    (topologicalNerve (WIsoTopCat.{u} k)).KanComplex := by
  let : (topologicalNerve (discreteTopologicalCategory WIsoCat.{u})).KanComplex :=
    kanComplex_topologicalNerve_discrete_of_isGroupoid WIsoCat.{u}
  exact kanComplex_topologicalNerve_codomain_of_isGeometricEquivalence
    (isGeometricEquivalence_secW k)

theorem kanComplex_cubesComponentTotal (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    (TotalAt (E₀.{u} (k + 1)) (cubesComponentPresheaf (k + 1) p)).KanComplex :=
  kanComplex_totalAt_of_kanComplex_base (E₀.{u} (k + 1)) (cubesComponentPresheaf (k + 1) p)

/-! ### 5. Identification of `wreathComponentBijectiveSubcategory` with `bijectiveOuterPresheaf` -/


abbrev BijectiveOuterOnlyValue (k : ℕ) (p : IntervalPartitionPoset.{u}) (A : WObj.{u}) :
    Set (WHomSpace k A (wreathApex 0)).obj :=
  Set.ofPred fun f : WHomType k A (wreathApex 0) ↦
    ∃ h : f.1.1.toFun ⁻¹' {none} = {none} ∧ wreathIntervalRestriction p f,
      Function.Bijective (outerComponentChoice p ⟨f, h⟩)

private theorem outerComponentChoice_precomp_iso {k : ℕ} {A B : WObj.{u}}
    (p : IntervalPartitionPoset.{u}) (f : WHomType k A B) (g : OnlyOuterRectPiece k B p)
    (h₁ : IsIso f.1.1) (h₂ : IsIso (totalMap f)) :
    outerComponentChoice p
      ⟨wComp k (f, g.val),
        active_comp _ _ _ _ _ (by let : IsIso f.1.1 := h₁; exact active_iso _ _ (asIso f.1.1)) g.2.1,
        wreathIntervalRestriction_precomp p f g.val h₂ g.2.2⟩ =
      outerComponentChoice p g ∘ ordinaryIso f.1.1 h₁ := by
  let : IsIso f.1.1 := h₁
  have h₁_act : f.1.1.toFun ⁻¹' {none} = {none} := active_iso _ _ (asIso f.1.1)
  funext i
  let j := ordinaryIso f.1.1 h₁ i
  have hij : f.1.1.toFun (some i) = some j := ordinaryIso_apply_some f.1.1 h₁ i
  have h_eval : outerComponentChoice p
      ⟨wComp k (f, g.val), active_comp _ _ _ _ _ h₁_act g.2.1,
        wreathIntervalRestriction_precomp p f g.val h₂ g.2.2⟩ i =
      outerComponentChoice p g j := by
    have hj : g.1.1.1.toFun (some j) = some ⟨0⟩ := by
      have ha := activePointedMap_eq_constant g.1.1.1 g.2.1
      exact congrArg (fun q : B.1 ⟶ FinitePointed.obj 1 ↦ q.toFun (some j)) ha
    have hi : (wComp k (f, g.val)).1.1.toFun (some i) = some ⟨0⟩ :=
      (congrArg g.1.1.1.toFun hij).trans hj
    let a : fiber (f.1.1 ≫ g.1.1.1) ⟨0⟩ := ⟨i, hi⟩
    let m := mid f.1.1 g.1.1.1 a
    have hm : m.1 = ⟨j, hj⟩ := Subtype.ext
      (Option.some.inj ((mid_alpha f.1.1 g.1.1.1 a).symm.trans hij))
    let x := zeroCube 1
    let y := evaluatedCube (f.2.1 m.1.1) m.2 x
    have hEval : evalCoordinate ((wComp k (f, g.val)).2.1 ⟨0⟩) a x 0 =
        evalCoordinate (g.1.2.1 ⟨0⟩) m.1 y 0 :=
      eval_compRect (⟨f.1.1, f.2.1⟩ : HomType 1 A.1 B.1)
        (⟨g.1.1.1, g.1.2.1⟩ : HomType 1 B.1 (FinitePointed.obj 1)) ⟨0⟩ a x 0
    have hL : outerComponentChoice p
        ⟨wComp k (f, g.val), active_comp _ _ _ _ _ h₁_act g.2.1,
          wreathIntervalRestriction_precomp p f g.val h₂ g.2.2⟩ i =
        outerComponent ((wComp k (f, g.val)).2.1 ⟨0⟩) p.down.carrier
          ((wreathIntervalRestriction_precomp p f g.val h₂ g.2.2) ⟨0⟩).choose a := rfl
    have hR : outerComponentChoice p g j =
        outerComponent (g.1.2.1 ⟨0⟩) p.down.carrier (g.2.2 ⟨0⟩).choose ⟨j, hj⟩ := rfl
    rw [hL, hR]
    exact (outerComponent_eval _ _ _ x).symm.trans
      ((congrArg ConnectedComponents.mk (Subtype.ext hEval)).trans
        ((outerComponent_eval _ _ _ y).trans (congrArg _ hm)))
  exact h_eval

private theorem bijectiveOuterOnlyValue_precomp {k : ℕ} (p : IntervalPartitionPoset.{u})
    (A B : W.{u} k) (f : WHomType k A B) (g : WHomType k B (wreathApex 0))
    (hf : f ∈ (wreathIsoArrows k).arrows A B)
    (hg : g ∈ BijectiveOuterOnlyValue k p B) :
    wComp k (f, g) ∈ BijectiveOuterOnlyValue k p A := by
  obtain ⟨hg₀, hgbij⟩ := hg
  let : IsIso f.1.1 := hf.1
  have hf_act : f.1.1.toFun ⁻¹' {none} = {none} := active_iso _ _ (asIso f.1.1)
  refine ⟨⟨active_comp _ _ _ _ _ hf_act hg₀.1,
    wreathIntervalRestriction_precomp p f g hf.2 hg₀.2⟩, ?_⟩
  rw [outerComponentChoice_precomp_iso p f ⟨g, hg₀⟩ hf.1 hf.2]
  exact hgbij.comp (ordinaryIso f.1.1 hf.1).bijective

def bijectiveOuterPresheaf (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    TopPresheaf (WIsoTopCat.{u} k) :=
  HigherAlgebra.Topology.WideRestriction.restrictedRepresentable (wreathIsoArrows k) (wreathApex 0)
    (BijectiveOuterOnlyValue k p) (bijectiveOuterOnlyValue_precomp p)

private abbrev OuterOnlyValueSet (k : ℕ) (p : IntervalPartitionPoset.{u}) (A : W.{u} k) :
    Set (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] (wreathApex 0 : W.{u} k)).obj :=
  Set.ofPred (fun f : WHomType k A (wreathApex 0) ↦
    f.1.1.toFun ⁻¹' {none} = {none} ∧ wreathIntervalRestriction p f)

private theorem outerOnlyValueSet_precomp {k : ℕ} (p : IntervalPartitionPoset.{u})
    (A B : W.{u} k) (f : WHomType k A B) (g : WHomType k B (wreathApex 0))
    (hf : f ∈ (wreathArrows k).arrows A B) (hg : g ∈ OuterOnlyValueSet k p B) :
    wComp k (f, g) ∈ OuterOnlyValueSet k p A :=
  ⟨active_comp _ _ _ _ _ hf.1 hg.1, wreathIntervalRestriction_precomp p f g hf.2 hg.2⟩

def bijOuterInclMap (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    TopPresheafMap (wIsoIncl.{u} k) (bijectiveOuterPresheaf k p) (wreathOuterPresheaf k p) :=
  HigherAlgebra.Topology.WideRestriction.restrictedRepresentableMap
    (wreathIsoArrows k) (wreathApex 0) (BijectiveOuterOnlyValue k p)
    (bijectiveOuterOnlyValue_precomp p)
    (wreathArrows k) (𝟙 (W k))
    (fun _ _ f hf ↦ by
      let : IsIso f.1.1 := hf.1
      exact ⟨active_iso _ _ (asIso f.1.1), hf.2⟩)
    (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)
    (fun _ _ hf ↦ hf.1)

private theorem bijOuterInclMap_comp_totalToSlice (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    overOfPresheafMap (bijOuterInclMap k p) ≫
      HigherAlgebra.Topology.WideRestriction.totalToSlice (wreathArrows k) (wreathApex 0)
        (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p) =
      HigherAlgebra.Topology.WideRestriction.totalToSlice (wreathIsoArrows k) (wreathApex 0)
        (BijectiveOuterOnlyValue k p) (bijectiveOuterOnlyValue_precomp p) := by
  have hnat := HigherAlgebra.Topology.WideRestriction.totalToSlice_natural
    (wreathIsoArrows k) (wreathApex 0) (BijectiveOuterOnlyValue k p)
    (bijectiveOuterOnlyValue_precomp p)
    (wreathArrows k) (𝟙 (W k))
    (fun _ _ f hf ↦ by
      let : IsIso f.1.1 := hf.1
      exact ⟨active_iso _ _ (asIso f.1.1), hf.2⟩)
    (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)
    (fun _ _ hf ↦ hf.1)
  have hover_id : HigherAlgebra.Quasicategory.overcategoryMap
      ((SSet.const_comp (X := (Δ[0] : SSet.{u})) (topNerveVertex (W k) (wreathApex 0))
          (topologicalNerveMap (𝟙 (W k)))).trans
        (congrArg (SSet.const (X := (Δ[0] : SSet.{u})))
          (topNerveMap_vertex (𝟙 (W k)) (wreathApex 0)))) =
      𝟙 _ := by
    unfold HigherAlgebra.Quasicategory.overcategoryMap
    have hu : Under.homMk
        (U := Under.mk (SSet.const (topNerveVertex (W k) (wreathApex 0)) :
          (Δ[0] : SSet.{u}) ⟶ topologicalNerve (W k)))
        (V := Under.mk (SSet.const (topNerveVertex (W k) (wreathApex 0)) :
          (Δ[0] : SSet.{u}) ⟶ topologicalNerve (W k)))
        (topologicalNerveMap (𝟙 (W k)))
        ((SSet.const_comp (X := (Δ[0] : SSet.{u})) (topNerveVertex (W k) (wreathApex 0))
            (topologicalNerveMap (𝟙 (W k)))).trans
          (congrArg (SSet.const (X := (Δ[0] : SSet.{u})))
            (topNerveMap_vertex (𝟙 (W k)) (wreathApex 0)))) =
        𝟙 _ := by
      ext1
      exact topologicalNerveFunctor.map_id (W k)
    have hmap : yoneda.map (Under.homMk
        (U := Under.mk (SSet.const (topNerveVertex (W k) (wreathApex 0)) :
          (Δ[0] : SSet.{u}) ⟶ topologicalNerve (W k)))
        (V := Under.mk (SSet.const (topNerveVertex (W k) (wreathApex 0)) :
          (Δ[0] : SSet.{u}) ⟶ topologicalNerve (W k)))
        (topologicalNerveMap (𝟙 (W k)))
        ((SSet.const_comp (X := (Δ[0] : SSet.{u})) (topNerveVertex (W k) (wreathApex 0))
            (topologicalNerveMap (𝟙 (W k)))).trans
          (congrArg (SSet.const (X := (Δ[0] : SSet.{u})))
            (topNerveMap_vertex (𝟙 (W k)) (wreathApex 0))))) = 𝟙 _ :=
      (congrArg yoneda.map hu).trans (CategoryTheory.Functor.map_id yoneda _)
    exact (congrArg (SSet.stdSimplex ⋙ simplicialJoinUnderRight (Δ[0] : SSet.{u})).op.whiskerLeft
      hmap).trans (CategoryTheory.Functor.whiskerLeft_id _)
  exact hnat.trans ((congrArg (_ ≫ ·) hover_id).trans (Category.comp_id _))

instance mono_overOfPresheafMap_bijOuterInclMap (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    Mono (overOfPresheafMap (bijOuterInclMap k p)) :=
  ⟨fun {Z} g₁ g₂ hg ↦ by
    let : Mono (HigherAlgebra.Topology.WideRestriction.totalToSlice (wreathIsoArrows k) (wreathApex 0)
        (BijectiveOuterOnlyValue k p) (bijectiveOuterOnlyValue_precomp p)) :=
      mono_totalToSlice (wreathIsoArrows k) (wreathApex 0)
        (BijectiveOuterOnlyValue k p) (bijectiveOuterOnlyValue_precomp p)
    apply (cancel_mono (HigherAlgebra.Topology.WideRestriction.totalToSlice (wreathIsoArrows k) (wreathApex 0)
      (BijectiveOuterOnlyValue k p) (bijectiveOuterOnlyValue_precomp p))).1
    have hcomp := bijOuterInclMap_comp_totalToSlice k p
    exact (congrArg (g₁ ≫ ·) hcomp.symm).trans
      ((Category.assoc g₁ _ _).symm.trans
        ((congrArg (· ≫ _) hg).trans
          ((Category.assoc g₂ _ _).trans (congrArg (g₂ ≫ ·) hcomp))))⟩

private theorem outerComponentChoice_discrete_continuous {k : ℕ} {A : WObj.{u}}
    (p : IntervalPartitionPoset.{u}) :
    Continuous (fun f : OnlyOuterRectPiece k A p ↦
      (show TopCat.discrete.obj (idx A.1 → ConnectedComponents ↥p.down.carrier.1) from
        outerComponentChoice p f)) := by
  let g : OuterRect (idx A.1) p →
      TopCat.discrete.obj (idx A.1 → ConnectedComponents ↥p.down.carrier.1) :=
    outerRectComponent p
  have hg : Continuous g := continuous_discrete_rng.2 (fun c ↦ outerRectComponent_isOpen p c)
  exact hg.comp (wreathOuterValueChart k A p).continuous

private def outerComponentChoiceCGHom {k : ℕ} (A : W.{u} k) (p : IntervalPartitionPoset.{u}) :
    (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable (wreathArrows k) (wreathApex 0)
        (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)).obj A ⟶
      discreteSpace (idx A.1 → ConnectedComponents ↥p.down.carrier.1) :=
  let fn_sub : ↥(OuterOnlyValueSet k p A) →
      TopCat.discrete.obj (idx A.1 → ConnectedComponents ↥p.down.carrier.1) :=
    fun f ↦ outerComponentChoice p ⟨f.1, f.2⟩
  have hval : Continuous (fun f : ↥(OuterOnlyValueSet k p A) ↦
      (f.1 : WHomType k A (wreathApex 0))) := continuous_subtype_val
  have hfn_sub : Continuous fn_sub :=
    (outerComponentChoice_discrete_continuous p).comp (hval.subtype_mk _)
  cgHom (X := (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable (wreathArrows k) (wreathApex 0)
      (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)).obj A)
    (Y := discreteSpace (idx A.1 → ConnectedComponents ↥p.down.carrier.1))
    ⟨fn_sub, continuous_le_dom (compactGeneration_refines _) hfn_sub⟩

private theorem mem_wreathComponentBijectiveSubcategory_iff {k n : ℕ}
    (p : IntervalPartitionPoset.{u}) (q : (Δ[n] : SSet.{u}) ⟶ WreathOuterTotal k p) :
    SSet.yonedaEquiv q ∈ (wreathComponentBijectiveSubcategory k p).obj (op ⦋n⦌) ↔
      ∀ i : ⦋0⦌ ⟶ ⦋n⦌,
        componentBijectiveVertex k p (SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ q)) := by
  rw [wreathComponentBijectiveSubcategory, mem_fullSubcategory_obj]
  refine forall_congr' fun i ↦ ?_
  rw [← SSet.HomotopyCategory.objEquiv_symm_apply, Equiv.apply_symm_apply]
  have h : (WreathOuterTotal k p).map i.op (SSet.yonedaEquiv q) =
      SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ q) := by
    rw [← SSet.yonedaEquiv_naturality]
  rw [h]

private theorem coneEndpoint_eq_presheafTotalVertexValue
    {C : TopologicalCategory.{u, u}} {F : TopPresheaf C} {n : ℕ}
    (q : (Δ[n] : SSet.{u}) ⟶ TotalAt C F) (i : Fin (n + 1)) :
    let ι : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
    let v : (TotalAt C F) _⦋0⦌ := SSet.yonedaEquiv (SSet.stdSimplex.map ι ≫ q)
    let L : thickenedSimplex.{u} (n + 1) ⟶ cgSingularEnrichmentFunctor.obj (ConeCat C F) :=
      chart (Z := coneNone C F)
        (q ≫ pullback.fst
          (simplicialOvercategoryProjection (SSet.const (coneApex C F)))
          (topologicalNerveMap (coneIncl C F)))
    let a : thickenedSimplex.{u} (n + 1) := thickenedSimplexObj (n + 1) ⟨i.castSucc⟩
    let tip : thickenedSimplex.{u} (n + 1) := thickenedSimplexObj (n + 1) ⟨Fin.last (n + 1)⟩
    (⟨L.obj a, L.obj tip,
      singEval (endpointVertex L a tip (Fin.le_last i.castSucc)) (simplexBasepoint ⦋0⦌)⟩ :
      ArrowData (ConeCat C F)) =
      valueData C F (presheafTotalVertexBase C F v) (presheafTotalVertexValue C F v) := by
  intro ι v L a tip
  have h_vert := coneData_vertex C F v
  erw [Equiv.symm_apply_apply] at h_vert
  rw [← h_vert]
  unfold coneData totalCone
  have hL : sliceCone (SSet.const (coneApex C F))
      (q ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const (coneApex C F)))
        (topologicalNerveMap (coneIncl C F))) = SSet.yonedaEquiv.symm L :=
    (SSet.yonedaEquiv.eq_symm_apply).mpr rfl
  erw [Category.assoc, sliceCone_naturality, hL,
    edgeData_face (ConeCat C F) L (AugmentedSimplexCategory.tensorHomOf ι (𝟙 ⦋0⦌))]
  have h0 : (AugmentedSimplexCategory.tensorHomOf ι (𝟙 ⦋0⦌)).toOrderHom 0 = i.castSucc :=
    joinPointMap_castSucc ι 0
  have h1 : (AugmentedSimplexCategory.tensorHomOf ι (𝟙 ⦋0⦌)).toOrderHom 1 = Fin.last (n + 1) :=
    joinPointMap_last ι
  have ha_eq : thickenedSimplexObj (n + 1)
      ⟨(AugmentedSimplexCategory.tensorHomOf ι (𝟙 ⦋0⦌)).toOrderHom 0⟩ = a := by
    dsimp only [a]; rw [h0]
  have ht_eq : thickenedSimplexObj (n + 1)
      ⟨(AugmentedSimplexCategory.tensorHomOf ι (𝟙 ⦋0⦌)).toOrderHom 1⟩ = tip := by
    dsimp only [tip]; rw [h1]
  have haux : ∀ (a' t' : thickenedSimplex.{u} (n + 1)) (ha' : a' = a) (ht' : t' = tip)
      (hle : a'.as ≤ t'.as),
      (⟨L.obj a', L.obj t', singEval (endpointVertex L a' t' hle) (simplexBasepoint ⦋0⦌)⟩ :
        ArrowData (ConeCat C F)) =
      ⟨L.obj a, L.obj tip,
        singEval (endpointVertex L a tip (Fin.le_last i.castSucc)) (simplexBasepoint ⦋0⦌)⟩ := by
    rintro _ _ rfl rfl _
    rfl
  exact (haux _ _ ha_eq ht_eq _).symm

private theorem coneChart_triangle_discrete_eq
    (C : TopologicalCategory.{u, u}) (F : TopPresheaf C) {L_type : Type u} {n : ℕ}
    (L_cone : thickenedSimplex.{u} (n + 1) ⟶ cgSingularEnrichmentFunctor.obj (ConeCat C F))
    (a b : thickenedSimplex.{u} (n + 1)) (hab : a.as ≤ b.as)
    {A_a A_b : C} {η_a : (F.obj A_a).obj} {η_b : (F.obj A_b).obj}
    (hTip : L_cone.obj ⟨⟨Fin.last (n + 1)⟩⟩ =
      (show cgSingularEnrichmentFunctor.obj (ConeCat C F) from coneNone C F))
    (hda : (⟨L_cone.obj a, L_cone.obj ⟨⟨Fin.last (n + 1)⟩⟩,
      singEval (endpointVertex L_cone a ⟨⟨Fin.last (n + 1)⟩⟩ (Fin.le_last a.as.down))
        (simplexBasepoint ⦋0⦌)⟩ : ArrowData (ConeCat C F)) = valueData C F A_a η_a)
    (hdb : (⟨L_cone.obj b, L_cone.obj ⟨⟨Fin.last (n + 1)⟩⟩,
      singEval (endpointVertex L_cone b ⟨⟨Fin.last (n + 1)⟩⟩ (Fin.le_last b.as.down))
        (simplexBasepoint ⦋0⦌)⟩ : ArrowData (ConeCat C F)) = valueData C F A_b η_b)
    (g : F.obj A_a ⟶ discreteSpace L_type) :
    ∃ f₀ : (A_a ⟶[CompactlyGeneratedWeakHausdorff.{u}] A_b).obj,
      (⟨L_cone.obj a, L_cone.obj b,
        singEval (endpointVertex L_cone a b hab) (simplexBasepoint ⦋0⦌)⟩ :
        ArrowData (ConeCat C F)) =
        ⟨coneSome C F A_a, coneSome C F A_b, f₀⟩ ∧
      cgUnderlyingMap g η_a =
        cgUnderlyingMap g (cgUnderlyingMap (F.act A_a A_b) (f₀, η_b)) := by
  let tip : thickenedSimplex.{u} (n + 1) := ⟨⟨Fin.last (n + 1)⟩⟩
  have hLa : L_cone.obj a = (show cgSingularEnrichmentFunctor.obj (ConeCat C F) from coneSome C F A_a) :=
    congrArg Sigma.fst hda
  have hLb : L_cone.obj b = (show cgSingularEnrichmentFunctor.obj (ConeCat C F) from coneSome C F A_b) :=
    congrArg Sigma.fst hdb
  let hat : a.as ≤ tip.as := Fin.le_last a.as.down
  let hbt : b.as ≤ tip.as := Fin.le_last b.as.down
  let v_ab : (a ⟶[SSet.{u}] b) _⦋0⦌ := (nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm
    (thickeningEndpointPath a.as b.as hab)
  let v_bt : (b ⟶[SSet.{u}] tip) _⦋0⦌ := (nerveEquiv (C := SimplicialThickening.Path b.as tip.as)).symm
    (thickeningEndpointPath b.as tip.as hbt)
  let v_at : (a ⟶[SSet.{u}] tip) _⦋0⦌ := (nerveEquiv (C := SimplicialThickening.Path a.as tip.as)).symm
    (thickeningEndpointPath a.as tip.as hat)
  let p_ab : (⟨a.as⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2)))) ⟶ ⟨b.as⟩ :=
    thickeningEndpointPath a.as b.as hab
  let p_bt : (⟨b.as⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2)))) ⟶ ⟨tip.as⟩ :=
    thickeningEndpointPath b.as tip.as hbt
  let p_comp : SimplicialThickening.Path a.as tip.as := p_ab ≫ p_bt
  let v_comp : (a ⟶[SSet.{u}] tip) _⦋0⦌ :=
    (nerveEquiv (C := SimplicialThickening.Path a.as tip.as)).symm p_comp
  have h_edge_thick : ∃ e : (L_cone.obj a ⟶[SSet.{u}] L_cone.obj tip) _⦋1⦌,
      (L_cone.obj a ⟶[SSet.{u}] L_cone.obj tip).δ 1 e = (L_cone.map a tip).app (op ⦋0⦌) v_at ∧
      (L_cone.obj a ⟶[SSet.{u}] L_cone.obj tip).δ 0 e = (L_cone.map a tip).app (op ⦋0⦌) v_comp := by
    let f_path : thickeningEndpointPath a.as tip.as hat ⟶ p_comp :=
      InducedCategory.homMk
        (homOfLE (Set.insert_subset p_comp.left (Set.singleton_subset_iff.mpr p_comp.right)))
    let e_map := (CategoryTheory.nerve.edgeMk f_path).map (L_cone.map a tip)
    exact ⟨e_map.edge, e_map.src_eq, e_map.tgt_eq⟩
  have h_cmp_thick : (L_cone.map a tip).app (op ⦋0⦌) v_comp =
      (eComp SSet.{u} (L_cone.obj a) (L_cone.obj b) (L_cone.obj tip)).app (op ⦋0⦌)
        (((L_cone.map a b).app (op ⦋0⦌) v_ab, (L_cone.map b tip).app (op ⦋0⦌) v_bt) :
          ((L_cone.obj a ⟶[SSet.{u}] L_cone.obj b) ⊗
            (L_cone.obj b ⟶[SSet.{u}] L_cone.obj tip)) _⦋0⦌) := by
    have hv_comp : v_comp = (eComp SSet.{u} a b tip).app (op ⦋0⦌)
        ((v_ab, v_bt) : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] tip)) _⦋0⦌) := by
      apply (nerveEquiv (C := SimplicialThickening.Path a.as tip.as)).injective
      rw [Equiv.apply_symm_apply]
      change p_comp =
        (show (⟨a.as⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2)))) ⟶ ⟨b.as⟩ from
          nerveEquiv v_ab) ≫
        (show (⟨b.as⟩ : SimplicialThickening (ULift.{u} (Fin (n + 2)))) ⟶ ⟨tip.as⟩ from
          nerveEquiv v_bt)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hv_comp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (L_cone.map_comp a b tip) (op ⦋0⦌))
      ((v_ab, v_bt) : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] tip)) _⦋0⦌)
  have haux : ∀ (x_a x_b x_t : cgSingularEnrichmentFunctor.obj (ConeCat C F))
      (_ : x_a = (show cgSingularEnrichmentFunctor.obj (ConeCat C F) from coneSome C F A_a))
      (_ : x_b = (show cgSingularEnrichmentFunctor.obj (ConeCat C F) from coneSome C F A_b))
      (_ : x_t = (show cgSingularEnrichmentFunctor.obj (ConeCat C F) from coneNone C F))
      (σ_ab : (x_a ⟶[SSet.{u}] x_b) _⦋0⦌)
      (σ_bt : (x_b ⟶[SSet.{u}] x_t) _⦋0⦌)
      (σ_at : (x_a ⟶[SSet.{u}] x_t) _⦋0⦌)
      (σ_comp : (x_a ⟶[SSet.{u}] x_t) _⦋0⦌)
      (_ : ∃ e : (x_a ⟶[SSet.{u}] x_t) _⦋1⦌,
        (x_a ⟶[SSet.{u}] x_t).δ 1 e = σ_at ∧ (x_a ⟶[SSet.{u}] x_t).δ 0 e = σ_comp)
      (_ : σ_comp = (eComp SSet.{u} x_a x_b x_t).app (op ⦋0⦌) (σ_ab, σ_bt))
      (_ : (⟨x_a, x_t, singEval σ_at (simplexBasepoint ⦋0⦌)⟩ : ArrowData (ConeCat C F)) =
        valueData C F A_a η_a)
      (_ : (⟨x_b, x_t, singEval σ_bt (simplexBasepoint ⦋0⦌)⟩ : ArrowData (ConeCat C F)) =
        valueData C F A_b η_b),
      ∃ f₀ : (A_a ⟶[CompactlyGeneratedWeakHausdorff.{u}] A_b).obj,
        (⟨x_a, x_b, singEval σ_ab (simplexBasepoint ⦋0⦌)⟩ : ArrowData (ConeCat C F)) =
          ⟨coneSome C F A_a, coneSome C F A_b, f₀⟩ ∧
        cgUnderlyingMap g η_a = cgUnderlyingMap g (cgUnderlyingMap (F.act A_a A_b) (f₀, η_b)) := by
    rintro _ _ _ rfl rfl rfl σ_ab σ_bt σ_at σ_comp ⟨e, he1, he0⟩ h_cmp h_at_val h_bt_val
    have hηa : singEval σ_at (simplexBasepoint ⦋0⦌) = η_a :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h_at_val).2)).2
    have hηb : singEval σ_bt (simplexBasepoint ⦋0⦌) = η_b :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h_bt_val).2)).2
    let f₀ : (A_a ⟶[CompactlyGeneratedWeakHausdorff.{u}] A_b).obj := singEval σ_ab (simplexBasepoint ⦋0⦌)
    refine ⟨f₀, rfl, ?_⟩
    let e_disc := (cgSingular.map g).app (op ⦋1⦌) e
    have h_d1 : (cgSingular.map g).app (op ⦋0⦌) σ_at =
        (cgSingular.obj (discreteSpace L_type)).δ 1 e_disc := by
      rw [← he1]
      exact (ConcreteCategory.congr_hom ((cgSingular.map g).naturality
        (SimplexCategory.δ 1).op) e).symm
    have h_d0 : (cgSingular.map g).app (op ⦋0⦌) σ_comp =
        (cgSingular.obj (discreteSpace L_type)).δ 0 e_disc := by
      rw [← he0]
      exact (ConcreteCategory.congr_hom ((cgSingular.map g).naturality
        (SimplexCategory.δ 0).op) e).symm
    have h1 := singEval_map g σ_at (simplexBasepoint ⦋0⦌)
    have h0 := singEval_map g σ_comp (simplexBasepoint ⦋0⦌)
    have hc_const : cgUnderlyingMap g (singEval σ_at (simplexBasepoint ⦋0⦌)) =
        cgUnderlyingMap g (singEval σ_comp (simplexBasepoint ⦋0⦌)) := by
      rw [← h1, ← h0, h_d1, h_d0]
      change singEval ((cgSingular.obj (discreteSpace L_type)).map (SimplexCategory.δ 1).op e_disc)
          (simplexBasepoint ⦋0⦌) =
        singEval ((cgSingular.obj (discreteSpace L_type)).map (SimplexCategory.δ 0).op e_disc)
          (simplexBasepoint ⦋0⦌)
      rw [singEval_simplicialMap, singEval_simplicialMap]
      exact singEval_discrete_const e_disc _ _
    have h_cmp_eval : singEval σ_comp (simplexBasepoint ⦋0⦌) =
        cgUnderlyingMap (F.act A_a A_b) (f₀, η_b) :=
      (congrArg (fun z ↦ singEval z (simplexBasepoint ⦋0⦌)) h_cmp).trans
        ((HigherAlgebra.SimplicialCategory.singEval_comp (C := ConeCat C F)
          (A := coneSome C F A_a) (B := coneSome C F A_b) (D := coneNone C F)
          σ_ab σ_bt (simplexBasepoint ⦋0⦌)).trans
          (congrArg (fun y ↦ cgUnderlyingMap (F.act A_a A_b) (f₀, y)) hηb))
    exact (congrArg (cgUnderlyingMap g) hηa.symm).trans
      (hc_const.trans (congrArg (cgUnderlyingMap g) h_cmp_eval))
  exact haux (L_cone.obj a) (L_cone.obj b) (L_cone.obj tip) hLa hLb hTip
    ((L_cone.map a b).app (op ⦋0⦌) v_ab)
    ((L_cone.map b tip).app (op ⦋0⦌) v_bt)
    ((L_cone.map a tip).app (op ⦋0⦌) v_at)
    ((L_cone.map a tip).app (op ⦋0⦌) v_comp)
    h_edge_thick h_cmp_thick hda hdb

private theorem pathHom_discrete_const
    {n : ℕ} {a b : thickenedSimplex.{u} n} (hab : a.as ≤ b.as)
    {Y : CompactlyGeneratedWeakHausdorff.{u}} {L_type : Type u}
    (m : (a ⟶[SSet.{u}] b) ⟶ cgSingular.obj Y)
    (g : Y ⟶ discreteSpace L_type)
    {d : SimplexCategoryᵒᵖ}
    (x : (a ⟶[SSet.{u}] b).obj d)
    (t : SimplexCategory.toTop.{u}.obj d.unop) :
    cgUnderlyingMap g (singEval (m.app d x) t) =
      cgUnderlyingMap g (singEval
        (m.app (op ⦋0⦌) ((nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm
          (thickeningEndpointPath a.as b.as hab)))
        (simplexBasepoint ⦋0⦌)) := by
  let i : ⦋0⦌ ⟶ d.unop := SimplexCategory.const _ _ 0
  let v : (nerve (SimplicialThickening.Path a.as b.as)) _⦋0⦌ := (a ⟶[SSet.{u}] b).map i.op x
  let p : SimplicialThickening.Path a.as b.as := nerveEquiv v
  let ep := thickeningEndpointPath a.as b.as hab
  let f : ep ⟶ p := InducedCategory.homMk
    (homOfLE (Set.insert_subset p.left (Set.singleton_subset_iff.mpr p.right)))
  let e := (CategoryTheory.nerve.edgeMk f).map (m ≫ cgSingular.map g)
  have hv : (m ≫ cgSingular.map g).app (op ⦋0⦌) v =
      (cgSingular.obj (discreteSpace L_type)).map i.op ((m ≫ cgSingular.map g).app d x) :=
    NatTrans.naturality_apply (m ≫ cgSingular.map g) i.op x
  have hp : (nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm p = v :=
    Equiv.symm_apply_apply _ _
  calc
    cgUnderlyingMap g (singEval (m.app d x) t)
      = singEval ((m ≫ cgSingular.map g).app d x) t :=
          (singEval_map g (m.app d x) t).symm
    _ = singEval ((m ≫ cgSingular.map g).app d x)
          ((SimplexCategory.toTop.{u}.map i).hom (simplexBasepoint ⦋0⦌)) :=
          singEval_discrete_const ((m ≫ cgSingular.map g).app d x) _ _
    _ = singEval ((cgSingular.obj (discreteSpace L_type)).map i.op
          ((m ≫ cgSingular.map g).app d x)) (simplexBasepoint ⦋0⦌) :=
          (singEval_simplicialMap i.op ((m ≫ cgSingular.map g).app d x) (simplexBasepoint ⦋0⦌)).symm
    _ = singEval ((m ≫ cgSingular.map g).app (op ⦋0⦌) v) (simplexBasepoint ⦋0⦌) :=
          congrArg (fun z ↦ singEval z (simplexBasepoint ⦋0⦌)) hv.symm
    _ = singEval ((m ≫ cgSingular.map g).app (op ⦋0⦌)
          ((nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm p)) (simplexBasepoint ⦋0⦌) :=
          congrArg (fun y ↦ singEval ((m ≫ cgSingular.map g).app (op ⦋0⦌) y) (simplexBasepoint ⦋0⦌)) hp.symm
    _ = singEval ((cgSingular.obj (discreteSpace L_type)).δ 0 e.edge) (simplexBasepoint ⦋0⦌) :=
          congrArg (fun z ↦ singEval z (simplexBasepoint ⦋0⦌)) e.tgt_eq.symm
    _ = singEval ((cgSingular.obj (discreteSpace L_type)).δ 1 e.edge) (simplexBasepoint ⦋0⦌) :=
          (singEval_simplicialMap (SimplexCategory.δ 0).op e.edge (simplexBasepoint ⦋0⦌)).trans
            ((singEval_discrete_const e.edge _ _).trans
              (singEval_simplicialMap (SimplexCategory.δ 1).op e.edge (simplexBasepoint ⦋0⦌)).symm)
    _ = singEval ((m ≫ cgSingular.map g).app (op ⦋0⦌)
          ((nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm ep)) (simplexBasepoint ⦋0⦌) :=
          congrArg (fun z ↦ singEval z (simplexBasepoint ⦋0⦌)) e.src_eq
    _ = cgUnderlyingMap g (singEval
          (m.app (op ⦋0⦌) ((nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm ep))
          (simplexBasepoint ⦋0⦌)) :=
          singEval_map g _ _

private theorem sset_comp_app {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (d : SimplexCategoryᵒᵖ) (x : A.obj d) :
    (f ≫ g).app d x = g.app d (f.app d x) := rfl

private theorem range_comp_subspaceInclusion_le_of_forall
    {X : CompactlyGeneratedWeakHausdorff.{u}} {S₁ S₂ : Set X.obj} {K : SSet.{u}}
    (m : K ⟶ cgSingular.obj (cgSubspace X S₁))
    (hm : ∀ {d : SimplexCategoryᵒᵖ} (x : K.obj d) (t : SimplexCategory.toTop.{u}.obj d.unop),
      (singEval (m.app d x) t).1 ∈ S₂) :
    Subcomplex.range (m ≫ cgSingular.map (cgSubspaceInclusion X S₁)) ≤
      Subcomplex.range (cgSingular.map (cgSubspaceInclusion X S₂)) := by
  rintro d _ ⟨x, rfl⟩
  rw [sset_comp_app]
  let x' : (cgSingular.obj X).obj d :=
    (cgSingular.map (cgSubspaceInclusion X S₁)).app d (m.app d x)
  have hx' : ∀ t, singEval x' t ∈ S₂ := fun t ↦ by
    rw [singEval_map (cgSubspaceInclusion X S₁) (m.app d x) t]
    exact hm x t
  let f_top : C(SimplexCategory.toTop.{u}.obj d.unop, ↥S₂) :=
    ⟨fun t ↦ ⟨singEval x' t, hx' t⟩,
      (HigherAlgebra.SimplicialCategory.singEval_continuous x').subtype_mk hx'⟩
  let τ₂ : (TopCat.toSSet.obj (TopCat.of ↥S₂)).obj d := ⟨TopCat.ofHom f_top⟩
  refine ⟨cgSubspaceSingularIn X S₂ τ₂, ?_⟩
  apply singEval_ext; intro t
  rw [singEval_map]
  unfold cgSubspaceSingularIn
  rw [singEval_singMk]
  rfl

private theorem isIso_outer_of_bijective_outerComponentChoice
    {k : ℕ} {A_a A_b : WObj.{u}} {p : IntervalPartitionPoset.{u}}
    (f₀ : (wreathArrows k).arrows A_a A_b)
    (η_a : OnlyOuterRectPiece k A_a p) (η_b : OnlyOuterRectPiece k A_b p)
    (hbij_a : Function.Bijective (outerComponentChoice p η_a))
    (hbij_b : Function.Bijective (outerComponentChoice p η_b))
    (hc_eq : outerComponentChoice p η_a =
      outerComponentChoice p
        ⟨wComp k (f₀.1, η_b.1),
          active_comp _ _ _ _ _ f₀.2.1 η_b.2.1,
          wreathIntervalRestriction_precomp p f₀.1 η_b.1 f₀.2.2 η_b.2.2⟩) :
    IsIso f₀.1.1.1 ∧ IsIso (totalMap f₀.1) := by
  refine ⟨?_, f₀.2.2⟩
  let out_fn : idx A_a.1 → idx A_b.1 := fun i ↦ (activeLabelTarget f₀.1.1.1 f₀.2.1 i).1
  have hout_comp : outerComponentChoice p η_a = outerComponentChoice p η_b ∘ out_fn := by
    rw [hc_eq]
    funext i
    let η' : OnlyOuterRectPiece k A_a p :=
      ⟨wComp k (f₀.1, η_b.1),
        active_comp _ _ _ _ _ f₀.2.1 η_b.2.1,
        wreathIntervalRestriction_precomp p f₀.1 η_b.1 f₀.2.2 η_b.2.2⟩
    let j := activeLabelTarget f₀.1.1.1 f₀.2.1 i
    have hj : η_b.1.1.1.toFun (some j.1) = some ⟨0⟩ := by
      have ha' := activePointedMap_eq_constant η_b.1.1.1 η_b.2.1
      exact congrArg (fun q : A_b.1 ⟶ FinitePointed.obj 1 ↦ q.toFun (some j.1)) ha'
    have hi : η'.1.1.1.toFun (some i) = some ⟨0⟩ :=
      (congrArg η_b.1.1.1.toFun j.2).trans hj
    let a_fib : fiber (f₀.1.1.1 ≫ η_b.1.1.1) ⟨0⟩ := ⟨i, hi⟩
    let m_mid := mid f₀.1.1.1 η_b.1.1.1 a_fib
    have hm_mid : m_mid.1 = ⟨j.1, hj⟩ := Subtype.ext
      (Option.some.inj ((mid_alpha f₀.1.1.1 η_b.1.1.1 a_fib).symm.trans j.2))
    let x := zeroCube 1
    let y := evaluatedCube (f₀.1.2.1 m_mid.1.1) m_mid.2 x
    have hEval' : evalCoordinate (η'.1.2.1 ⟨0⟩) a_fib x 0 =
        evalCoordinate (η_b.1.2.1 ⟨0⟩) m_mid.1 y 0 :=
      eval_compRect (⟨f₀.1.1.1, f₀.1.2.1⟩ : HomType 1 A_a.1 A_b.1)
        (⟨η_b.1.1.1, η_b.1.2.1⟩ : HomType 1 A_b.1 (FinitePointed.obj 1)) ⟨0⟩ a_fib x 0
    calc
      outerComponentChoice p η' i =
          outerComponent (η'.1.2.1 ⟨0⟩) p.down.carrier (η'.2.2 ⟨0⟩).choose a_fib := rfl
      _ = outerComponent (η_b.1.2.1 ⟨0⟩) p.down.carrier (η_b.2.2 ⟨0⟩).choose m_mid.1 :=
          (outerComponent_eval _ _ _ x).symm.trans
            ((congrArg ConnectedComponents.mk (Subtype.ext hEval')).trans
              (outerComponent_eval _ _ _ y))
      _ = outerComponentChoice p η_b (out_fn i) := congrArg _ hm_mid
  have hout_bij : Function.Bijective out_fn := by
    have h_eq : out_fn =
        (Equiv.ofBijective _ hbij_b).symm ∘ (Equiv.ofBijective _ hbij_a) := by
      funext i
      apply (Equiv.ofBijective _ hbij_b).injective
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      exact (congrFun hout_comp i).symm
    rw [h_eq]
    exact ((Equiv.ofBijective _ hbij_a).trans (Equiv.ofBijective _ hbij_b).symm).bijective
  have hf_fn : f₀.1.1.1 = ⟨fun u ↦ u.map (Equiv.ofBijective out_fn hout_bij), rfl⟩ := by
    apply Pointed.Hom.ext; funext u
    cases u with
    | none => exact f₀.1.1.1.map_point
    | some i => exact (activeLabelTarget f₀.1.1.1 f₀.2.1 i).2
  rw [hf_fn]
  exact isIso_pointed_of_equiv (Equiv.ofBijective out_fn hout_bij)

private theorem eval_arrowData_eq_of_coneChart
    {C : TopologicalCategory.{u, u}} (R : HigherAlgebra.Topology.WideRestriction C)
    (Z : C) (V : ∀ A : C, Set (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj)
    (pre : ∀ (A B : C) (f : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj) (g : (B ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj),
      f ∈ R.arrows A B → g ∈ V B → cgUnderlyingMap (eComp CompactlyGeneratedWeakHausdorff.{u} A B Z) (f, g) ∈ V A)
    {n : ℕ}
    (L_cone : thickenedSimplex.{u} (n + 1) ⟶
      cgSingularEnrichmentFunctor.obj
        (ConeCat (HigherAlgebra.Topology.WideRestriction.category R) (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre)))
    (L_chart : thickenedSimplex.{u} (n + 1) ⟶ cgSingularEnrichmentFunctor.obj C)
    (hEval : L_cone ≫ cgSingularEnrichmentFunctor.map (HigherAlgebra.Topology.WideRestriction.evaluation R Z V pre) = L_chart)
    (a b : thickenedSimplex.{u} (n + 1)) (hab : a.as ≤ b.as)
    {A_a A_b : C}
    (f₀ : R.arrows A_a A_b)
    (hf₀ : (⟨L_cone.obj a, L_cone.obj b,
      singEval (endpointVertex L_cone a b hab) (simplexBasepoint ⦋0⦌)⟩ :
      ArrowData (ConeCat (HigherAlgebra.Topology.WideRestriction.category R)
        (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre))) =
      ⟨coneSome (HigherAlgebra.Topology.WideRestriction.category R)
        (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre) A_a,
        coneSome (HigherAlgebra.Topology.WideRestriction.category R)
          (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre) A_b, f₀⟩) :
    (⟨L_chart.obj a, L_chart.obj b,
      singEval (endpointVertex L_chart a b hab) (simplexBasepoint ⦋0⦌)⟩ : ArrowData C) =
      ⟨A_a, A_b, f₀.1⟩ := by
  subst hEval
  have haux : ∀ (x_a x_b : cgSingularEnrichmentFunctor.obj
      (ConeCat (HigherAlgebra.Topology.WideRestriction.category R) (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre)))
      (σ : (x_a ⟶[SSet.{u}] x_b) _⦋0⦌)
      (_ : (⟨x_a, x_b, singEval σ (simplexBasepoint ⦋0⦌)⟩ :
        ArrowData (ConeCat (HigherAlgebra.Topology.WideRestriction.category R)
          (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre))) =
        ⟨coneSome (HigherAlgebra.Topology.WideRestriction.category R)
          (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre) A_a,
          coneSome (HigherAlgebra.Topology.WideRestriction.category R)
            (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre) A_b, f₀⟩),
      (⟨(HigherAlgebra.Topology.WideRestriction.evaluation R Z V pre).obj x_a,
        (HigherAlgebra.Topology.WideRestriction.evaluation R Z V pre).obj x_b,
        singEval (((cgSingularEnrichmentFunctor.map
          (HigherAlgebra.Topology.WideRestriction.evaluation R Z V pre)).map x_a x_b).app (op ⦋0⦌) σ)
          (simplexBasepoint ⦋0⦌)⟩ : ArrowData C) =
        ⟨A_a, A_b, f₀.1⟩ := by
    rintro _ _ σ hσ
    have hxa : _ = coneSome (HigherAlgebra.Topology.WideRestriction.category R)
        (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre) A_a := congrArg Sigma.fst hσ
    have hxb : _ = coneSome (HigherAlgebra.Topology.WideRestriction.category R)
        (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre) A_b := congrArg (fun d ↦ d.2.1) hσ
    subst hxa; subst hxb
    have hval : singEval σ (simplexBasepoint ⦋0⦌) = f₀ :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hσ).2)).2
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    exact (singEval_map (cgSubspaceInclusion (A_a ⟶[CompactlyGeneratedWeakHausdorff.{u}] A_b) (R.arrows A_a A_b))
      σ (simplexBasepoint ⦋0⦌)).trans (congrArg Subtype.val hval)
  exact haux (L_cone.obj a) (L_cone.obj b) (endpointVertex L_cone a b hab) hf₀

private theorem eval_coneMap_discrete_of_coneChart
    {C : TopologicalCategory.{u, u}} (R : HigherAlgebra.Topology.WideRestriction C)
    (Z : C) (V : ∀ A : C, Set (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj)
    (pre : ∀ (A B : C) (f : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj) (g : (B ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj),
      f ∈ R.arrows A B → g ∈ V B → cgUnderlyingMap (eComp CompactlyGeneratedWeakHausdorff.{u} A B Z) (f, g) ∈ V A)
    {L_type : Type u} {n : ℕ}
    (L_cone : thickenedSimplex.{u} (n + 1) ⟶
      cgSingularEnrichmentFunctor.obj
        (ConeCat (HigherAlgebra.Topology.WideRestriction.category R) (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre)))
    (L_chart : thickenedSimplex.{u} (n + 1) ⟶ cgSingularEnrichmentFunctor.obj C)
    (hEval : L_cone ≫ cgSingularEnrichmentFunctor.map (HigherAlgebra.Topology.WideRestriction.evaluation R Z V pre) = L_chart)
    (hChTip : L_chart.obj ⟨⟨Fin.last (n + 1)⟩⟩ = (show cgSingularEnrichmentFunctor.obj C from Z))
    (a : thickenedSimplex.{u} (n + 1))
    {A_a : C} {η_a : V A_a}
    (hTip : L_cone.obj ⟨⟨Fin.last (n + 1)⟩⟩ = (show cgSingularEnrichmentFunctor.obj
      (ConeCat (HigherAlgebra.Topology.WideRestriction.category R) (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre)) from
      coneNone (HigherAlgebra.Topology.WideRestriction.category R)
        (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre)))
    (hda : (⟨L_cone.obj a, L_cone.obj ⟨⟨Fin.last (n + 1)⟩⟩,
      singEval (endpointVertex L_cone a ⟨⟨Fin.last (n + 1)⟩⟩ (Fin.le_last a.as.down))
        (simplexBasepoint ⦋0⦌)⟩ :
      ArrowData (ConeCat (HigherAlgebra.Topology.WideRestriction.category R)
        (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre))) =
      valueData (HigherAlgebra.Topology.WideRestriction.category R)
        (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre) A_a η_a)
    (g : (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre).obj A_a ⟶ discreteSpace L_type)
    (P_lbl : L_type → Prop)
    (hη_lbl : P_lbl (cgUnderlyingMap g η_a))
    (V' : ∀ A : C, Set (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj)
    (hV' : ∀ (v : V A_a), P_lbl (cgUnderlyingMap g v) → v.1 ∈ V' A_a) :
    Subcomplex.range (L_chart.map a ⟨⟨Fin.last (n + 1)⟩⟩ ≫
      eqToHom (congrArg (fun b : cgSingularEnrichmentFunctor.obj C ↦ L_chart.obj a ⟶[SSet.{u}] b) hChTip)) ≤
      Subcomplex.range (cgSingular.map (cgSubspaceInclusion _ (V' (L_chart.obj a)))) := by
  subst hEval
  let tip : thickenedSimplex.{u} (n + 1) := ⟨⟨Fin.last (n + 1)⟩⟩
  have hLa : L_cone.obj a = (show cgSingularEnrichmentFunctor.obj
      (ConeCat (HigherAlgebra.Topology.WideRestriction.category R) (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre)) from
      coneSome (HigherAlgebra.Topology.WideRestriction.category R)
        (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre) A_a) :=
    congrArg Sigma.fst hda
  have haux : ∀ (x_a x_t : cgSingularEnrichmentFunctor.obj
      (ConeCat (HigherAlgebra.Topology.WideRestriction.category R) (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre)))
      (_ : x_a = (show cgSingularEnrichmentFunctor.obj
        (ConeCat (HigherAlgebra.Topology.WideRestriction.category R) (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre)) from
        coneSome (HigherAlgebra.Topology.WideRestriction.category R)
          (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre) A_a))
      (_ : x_t = (show cgSingularEnrichmentFunctor.obj
        (ConeCat (HigherAlgebra.Topology.WideRestriction.category R) (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre)) from
        coneNone (HigherAlgebra.Topology.WideRestriction.category R)
          (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre)))
      (m₀ : (a ⟶[SSet.{u}] tip) ⟶ (x_a ⟶[SSet.{u}] x_t))
      (_ : (⟨x_a, x_t,
        singEval (m₀.app (op ⦋0⦌)
          ((nerveEquiv (C := SimplicialThickening.Path a.as tip.as)).symm
            (thickeningEndpointPath a.as tip.as (Fin.le_last a.as.down))))
          (simplexBasepoint ⦋0⦌)⟩ :
        ArrowData (ConeCat (HigherAlgebra.Topology.WideRestriction.category R)
          (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre))) =
        valueData (HigherAlgebra.Topology.WideRestriction.category R)
          (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre) A_a η_a)
      (hCh' : (show cgSingularEnrichmentFunctor.obj C from
        (HigherAlgebra.Topology.WideRestriction.evaluation R Z V pre).obj x_t) =
        (show cgSingularEnrichmentFunctor.obj C from Z)),
      Subcomplex.range ((m₀ ≫
        ((cgSingularEnrichmentFunctor.map (HigherAlgebra.Topology.WideRestriction.evaluation R Z V pre)).map x_a x_t)) ≫
        eqToHom (congrArg (fun b : cgSingularEnrichmentFunctor.obj C ↦
          (show cgSingularEnrichmentFunctor.obj C from
            (HigherAlgebra.Topology.WideRestriction.evaluation R Z V pre).obj x_a) ⟶[SSet.{u}] b) hCh')) ≤
        Subcomplex.range (cgSingular.map (cgSubspaceInclusion _
          (V' ((HigherAlgebra.Topology.WideRestriction.evaluation R Z V pre).obj x_a)))) := by
    rintro _ _ rfl rfl m₀ hd₀ hCh'
    have heq : (m₀ ≫
        ((cgSingularEnrichmentFunctor.map (HigherAlgebra.Topology.WideRestriction.evaluation R Z V pre)).map
          (coneSome (HigherAlgebra.Topology.WideRestriction.category R)
            (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre) A_a)
          (coneNone (HigherAlgebra.Topology.WideRestriction.category R)
            (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable R Z V pre)))) ≫
        eqToHom (congrArg (fun b : cgSingularEnrichmentFunctor.obj C ↦
          (show cgSingularEnrichmentFunctor.obj C from A_a) ⟶[SSet.{u}] b) hCh') =
        m₀ ≫ cgSingular.map (cgSubspaceInclusion (A_a ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z) (V A_a)) :=
      Category.comp_id _
    refine (congrArg Subcomplex.range heq).symm ▸
      range_comp_subspaceInclusion_le_of_forall m₀ fun x t ↦ ?_
    apply hV'
    have h_const := pathHom_discrete_const (Fin.le_last a.as.down) m₀ g x t
    have h_ep : singEval
        (m₀.app (op ⦋0⦌) ((nerveEquiv (C := SimplicialThickening.Path a.as tip.as)).symm
          (thickeningEndpointPath a.as tip.as (Fin.le_last a.as.down))))
        (simplexBasepoint ⦋0⦌) = η_a :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hd₀).2)).2
    exact (congrArg P_lbl (h_const.trans (congrArg (cgUnderlyingMap g) h_ep))).mpr hη_lbl
  exact haux (L_cone.obj a) (L_cone.obj tip) hLa hTip (L_cone.map a tip) hda hChTip

private theorem range_bijOuterInclMap_eq (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    Subcomplex.range (overOfPresheafMap (bijOuterInclMap k p)) =
      wreathComponentBijectiveSubcategory k p := by
  refine range_eq_of_std (overOfPresheafMap (bijOuterInclMap k p))
    (wreathComponentBijectiveSubcategory k p) (fun n p_s ↦ ?_) (fun n q hq ↦ ?_)
  · rw [mem_wreathComponentBijectiveSubcategory_iff]
    intro i
    let z₀ : (TotalAt (WIsoTopCat k) (bijectiveOuterPresheaf k p)) _⦋0⦌ :=
      SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ p_s)
    let z : (WreathOuterTotal k p) _⦋0⦌ :=
      SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ p_s ≫ overOfPresheafMap (bijOuterInclMap k p))
    have hz_eq : SSet.yonedaEquiv.symm z =
        SSet.yonedaEquiv.symm z₀ ≫ overOfPresheafMap (bijOuterInclMap k p) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        ← SSet.yonedaEquiv_comp, Category.assoc]
    have hcd : valueData (W₀ k) (wreathOuterPresheaf k p)
        (presheafTotalVertexBase (W₀ k) (wreathOuterPresheaf k p) z)
        (presheafTotalVertexValue (W₀ k) (wreathOuterPresheaf k p) z) =
        mapArrowData (coneMap (bijOuterInclMap k p))
          (valueData (WIsoTopCat k) (bijectiveOuterPresheaf k p)
            (presheafTotalVertexBase (WIsoTopCat k) (bijectiveOuterPresheaf k p) z₀)
            (presheafTotalVertexValue (WIsoTopCat k) (bijectiveOuterPresheaf k p) z₀)) := by
      rw [← coneData_vertex (W₀ k) (wreathOuterPresheaf k p) z,
        ← coneData_vertex (WIsoTopCat k) (bijectiveOuterPresheaf k p) z₀, hz_eq]
      exact coneData_map (WIsoTopCat k) (bijectiveOuterPresheaf k p) (bijOuterInclMap k p)
        (SSet.yonedaEquiv.symm z₀)
    let A₀ : WObj.{u} :=
      presheafTotalVertexBase (WIsoTopCat k) (bijectiveOuterPresheaf k p) z₀
    let val₀ : BijectiveOuterOnlyValue k p A₀ :=
      presheafTotalVertexValue (WIsoTopCat k) (bijectiveOuterPresheaf k p) z₀
    have hbase : presheafTotalVertexBase (W₀ k) (wreathOuterPresheaf k p) z = A₀ :=
      Option.some.inj (congrArg Sigma.fst hcd)
    have haux : ∀ (A' : WObj.{u}) (v' : OnlyOuterRectPiece k A' p)
        (hA : A' = A₀)
        (hcd' : valueData (W₀ k) (wreathOuterPresheaf k p) A' v' =
          valueData (W₀ k) (wreathOuterPresheaf k p) A₀ ⟨val₀.1, val₀.2.1⟩),
        Function.Bijective (outerComponentChoice p v') := by
      rintro _ v' rfl hcd'
      have hv : v' = ⟨val₀.1, val₀.2.1⟩ :=
        eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hcd').2)).2
      rw [hv]
      exact val₀.2.2
    exact haux _ _ hbase hcd
  · rw [mem_wreathComponentBijectiveSubcategory_iff] at hq
    let tip : thickenedSimplex.{u} (n + 1) := ⟨⟨Fin.last (n + 1)⟩⟩
    have hLift : ∀ (s : (Δ[n] : SSet.{u}) ⟶
          simplicialOvercategory (SSet.const (topNerveVertex (W k) (wreathApex 0))))
        (L_cone : thickenedSimplex.{u} (n + 1) ⟶
          cgSingularEnrichmentFunctor.obj
            (ConeCat (HigherAlgebra.Topology.WideRestriction.category (wreathArrows k))
              (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable (wreathArrows k) (wreathApex 0)
                (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p))))
        (_ : L_cone ≫ cgSingularEnrichmentFunctor.map
          (HigherAlgebra.Topology.WideRestriction.evaluation (wreathArrows k) (wreathApex 0)
            (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)) = chart s)
        (_ : L_cone.obj tip =
          coneNone (HigherAlgebra.Topology.WideRestriction.category (wreathArrows k))
            (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable (wreathArrows k) (wreathApex 0)
              (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)))
        (_ : ∀ (a : thickenedSimplex.{u} (n + 1)), a ≠ tip →
          ∃ (A_a : (W.{u} k).Obj) (η_a : OuterOnlyValueSet k p A_a),
            (⟨L_cone.obj a, L_cone.obj tip,
              singEval (endpointVertex L_cone a tip (Fin.le_last a.as.down))
                (simplexBasepoint ⦋0⦌)⟩ :
              ArrowData (ConeCat (HigherAlgebra.Topology.WideRestriction.category (wreathArrows k))
                (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable (wreathArrows k) (wreathApex 0)
                  (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)))) =
              valueData (HigherAlgebra.Topology.WideRestriction.category (wreathArrows k))
                (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable (wreathArrows k) (wreathApex 0)
                  (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)) A_a η_a ∧
            Function.Bijective (outerComponentChoice p η_a)),
        ∃ p_s : (Δ[n] : SSet.{u}) ⟶ TotalAt (WIsoTopCat.{u} k) (bijectiveOuterPresheaf k p),
          p_s ≫ HigherAlgebra.Topology.WideRestriction.totalToSlice (wreathIsoArrows k) (wreathApex 0)
            (BijectiveOuterOnlyValue k p) (bijectiveOuterOnlyValue_precomp p) = s := by
      intro s L_cone hEval hTip_cone hVertexVal
      exact exists_totalLift_of_ranges
        (wreathIsoArrows k) (wreathApex 0) (BijectiveOuterOnlyValue k p)
        (bijectiveOuterOnlyValue_precomp p) s
        (fun a b ha hb ↦ by
          refine range_wreathHom_of_endpoint (chart s) a b
            (fun α ↦ IsIso α) (fun τ ↦ IsIso τ) fun hab ↦ ?_
          obtain ⟨A_a, η_a, h_da, hbij_a⟩ := hVertexVal a ha
          obtain ⟨A_b, η_b, h_db, hbij_b⟩ := hVertexVal b hb
          obtain ⟨f₀, hf₀_arrow, hc_eq⟩ := coneChart_triangle_discrete_eq
            (HigherAlgebra.Topology.WideRestriction.category (wreathArrows k))
            (HigherAlgebra.Topology.WideRestriction.restrictedRepresentable (wreathArrows k) (wreathApex 0)
              (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p))
            (L_type := idx A_a.1 → ConnectedComponents ↥p.down.carrier.1)
            L_cone a b hab hTip_cone h_da h_db (outerComponentChoiceCGHom (k := k) A_a p)
          have h_iso := isIso_outer_of_bijective_outerComponentChoice f₀ η_a η_b hbij_a hbij_b hc_eq
          have h_chart_ab := eval_arrowData_eq_of_coneChart
            (wreathArrows k) (wreathApex 0) (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)
            L_cone (chart s) hEval a b hab f₀ hf₀_arrow
          have haux_iso : ∀ {X₁ X₂ : WObj.{u}} {g : WHomType k X₁ X₂}
              (_ : (⟨X₁, X₂, g⟩ : ArrowData (W k)) = ⟨A_a, A_b, f₀.1⟩),
              IsIso g.1.1 ∧ IsIso (totalMap g) := by
            intro X₁ X₂ g hg
            have hX₁ : X₁ = A_a := congrArg Sigma.fst hg
            have hX₂ : X₂ = A_b := congrArg (fun d ↦ d.2.1) hg
            subst hX₁; subst hX₂
            have hg_eq : g = f₀.1 := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hg).2)).2
            rw [hg_eq]
            exact h_iso
          exact haux_iso h_chart_ab)
        (fun a ha ↦ by
          obtain ⟨A_a, η_a, h_da, hbij_a⟩ := hVertexVal a ha
          exact eval_coneMap_discrete_of_coneChart
            (wreathArrows k) (wreathApex 0) (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)
            (L_type := idx A_a.1 → ConnectedComponents ↥p.down.carrier.1)
            L_cone (chart s) hEval (chart_last (C := W k) (wreathApex 0) n s) a hTip_cone h_da
            (outerComponentChoiceCGHom (k := k) A_a p) Function.Bijective hbij_a
            (fun A : W.{u} k ↦ BijectiveOuterOnlyValue k p A) fun v hv ↦ ⟨v.2, hv⟩)
    obtain ⟨p_s, hp_s⟩ := hLift
      (q ≫ HigherAlgebra.Topology.WideRestriction.totalToSlice (wreathArrows k) (wreathApex 0)
        (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p))
      (chart (Z := coneNone (W₀ k) (wreathOuterPresheaf k p))
        (q ≫ pullback.fst
          (simplicialOvercategoryProjection (SSet.const (coneApex (W₀ k) (wreathOuterPresheaf k p))))
          (topologicalNerveMap (coneIncl (W₀ k) (wreathOuterPresheaf k p)))))
      (totalChart_eval (wreathArrows k) (wreathApex 0) (OuterOnlyValueSet k p)
        (outerOnlyValueSet_precomp p) q)
      (totalChart_apex (wreathArrows k) (wreathApex 0) (OuterOnlyValueSet k p)
        (outerOnlyValueSet_precomp p) q)
      (fun a ha ↦ by
        have ha_ne : a.as.down ≠ Fin.last (n + 1) := fun he ↦
          ha (by cases a; exact congrArg SimplicialThickening.mk (ULift.down_injective he))
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 ha_ne
        have ha_eq : a = thickenedSimplexObj (n + 1) ⟨i.castSucc⟩ := by
          cases a
          exact congrArg SimplicialThickening.mk (ULift.down_injective hi.symm)
        subst ha_eq
        let ι : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
        let v : (WreathOuterTotal k p) _⦋0⦌ := SSet.yonedaEquiv (SSet.stdSimplex.map ι ≫ q)
        exact ⟨presheafTotalVertexBase (W₀ k) (wreathOuterPresheaf k p) v,
          presheafTotalVertexValue (W₀ k) (wreathOuterPresheaf k p) v,
          coneEndpoint_eq_presheafTotalVertexValue q i, hq ι⟩)
    refine ⟨p_s, ?_⟩
    let : Mono (HigherAlgebra.Topology.WideRestriction.totalToSlice (wreathArrows k) (wreathApex 0)
        (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)) :=
      mono_totalToSlice (wreathArrows k) (wreathApex 0)
        (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p)
    apply (cancel_mono (HigherAlgebra.Topology.WideRestriction.totalToSlice (wreathArrows k) (wreathApex 0)
      (OuterOnlyValueSet k p) (outerOnlyValueSet_precomp p))).1
    exact (Category.assoc p_s _ _).trans
      ((congrArg (p_s ≫ ·) (bijOuterInclMap_comp_totalToSlice k p)).trans hp_s)

def bijectiveOuterTotalIso (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    TotalAt (WIsoTopCat.{u} k) (bijectiveOuterPresheaf k p) ≅
      (wreathComponentBijectiveSubcategory k p : SSet.{u}) :=
  isoOfRange (overOfPresheafMap (bijOuterInclMap k p))
    (wreathComponentBijectiveSubcategory k p) (range_bijOuterInclMap_eq k p)

@[reassoc] theorem bijectiveOuterTotalIso_hom_ι (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    (bijectiveOuterTotalIso k p).hom ≫ (wreathComponentBijectiveSubcategory k p).ι =
      overOfPresheafMap (bijOuterInclMap k p) :=
  isoOfRange_hom_ι (overOfPresheafMap (bijOuterInclMap k p))
    (wreathComponentBijectiveSubcategory k p) (range_bijOuterInclMap_eq k p)

instance kanComplex_wreathComponentBijectiveSubcategory
    (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    (wreathComponentBijectiveSubcategory k p : SSet.{u}).KanComplex := by
  let : (TotalAt (WIsoTopCat.{u} k) (bijectiveOuterPresheaf k p)).KanComplex :=
    kanComplex_totalAt_of_kanComplex_base (WIsoTopCat.{u} k) (bijectiveOuterPresheaf k p)
  exact HigherToposTheory.CartesianSectionComparison.kanComplex_of_iso (bijectiveOuterTotalIso k p).symm

/-! ### 6. Section presheaf maps and weak homotopy equivalence of `F₀` -/

def secETopPresheafMap (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    TopPresheafMap (secE.{u} k)
      (discreteTopPresheaf (cubesTuplePresheaf p))
      (cubesComponentPresheaf (k + 1) p) where
  app M := (cgSubspaceHomEquiv
      (discreteSpace ((cubesTuplePresheaf p).obj (op (show EIsoCat.{u} from M))))
      (discreteSpace ((show EIsoCat.{u} from M).obj ⟶ intervalComponentApex p))
      (Set.ofPred fun l : (show EIsoCat.{u} from M).obj ⟶ intervalComponentApex p ↦
        l.toFun ⁻¹' {none} = {none})).symm
    ⟨fun l ↦ ⟨l.1, l.2⟩, continuous_of_discreteTopology⟩
  naturality M N := by
    apply cgHom_ext; intro _
    rfl

private def canonicalBijectiveOuterPiece (k : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : { c : idx A.1 → ConnectedComponents ↥p.down.carrier.1 // Function.Bijective c }) :
    BijectiveOuterOnlyValue k p A := by
  let e : idx A.1 ≃ idx (intervalComponentApex p) :=
    (Equiv.ofBijective c.1 c.2).trans (intervalComponentLabel p)
  let r : OuterRect (idx A.1) p := outerRectRelabel e p (regroupOuterRect p)
  let g : OnlyOuterRectPiece k A p := (wreathOuterValueChart k A p).symm r
  have hc : outerComponentChoice p g = c.1 := by
    unfold outerComponentChoice
    rw [Homeomorph.apply_symm_apply]
    funext i
    change outerRectComponent p (regroupOuterRect p) (e i) = c.1 i
    rw [outerRectComponent_regroupOuterRect]
    exact (intervalComponentLabel p).symm_apply_apply (c.1 i)
  exact ⟨g.1, g.2, hc.symm ▸ c.2⟩

private theorem canonicalBijectiveOuterPiece_choice (k : ℕ) (A : WObj.{u})
    (p : IntervalPartitionPoset.{u})
    (c : { c : idx A.1 → ConnectedComponents ↥p.down.carrier.1 // Function.Bijective c }) :
    outerComponentChoice p ⟨(canonicalBijectiveOuterPiece k A p c).1,
      (canonicalBijectiveOuterPiece k A p c).2.1⟩ = c.1 := by
  change outerComponentChoice p
    ((wreathOuterValueChart k A p).symm
      (outerRectRelabel ((Equiv.ofBijective c.1 c.2).trans (intervalComponentLabel p)) p
        (regroupOuterRect p))) = c.1
  unfold outerComponentChoice
  rw [Homeomorph.apply_symm_apply]
  funext i
  change outerRectComponent p (regroupOuterRect p) _ = c.1 i
  rw [outerRectComponent_regroupOuterRect]
  exact (intervalComponentLabel p).symm_apply_apply (c.1 i)

def secWTopPresheafMap (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    TopPresheafMap (secW.{u} k)
      (discreteTopPresheaf (wreathBijectivePresheaf p))
      (bijectiveOuterPresheaf k p) where
  app A := (cgSubspaceHomEquiv
      (discreteSpace ((wreathBijectivePresheaf p).obj (op (show WIsoCat.{u} from A))))
      (WHomSpace k A.obj (wreathApex 0))
      (BijectiveOuterOnlyValue k p A.obj)).symm
    ⟨fun c ↦ canonicalBijectiveOuterPiece k A.obj p c,
      (continuous_of_discreteTopology :
        Continuous (fun c : (discreteSpace
          ((wreathBijectivePresheaf p).obj (op (show WIsoCat.{u} from A)))).obj ↦
          canonicalBijectiveOuterPiece k A.obj p c))⟩
  naturality A B := by
    apply cgHom_ext
    intro q
    let f : (show WIsoCat.{u} from A) ⟶ (show WIsoCat.{u} from B) := q.1
    let cB : (wreathBijectivePresheaf p).obj (op (show WIsoCat.{u} from B)) := q.2
    let cA := (wreathBijectivePresheaf p).map f.op cB
    apply Subtype.ext
    let lhs : OnlyOuterRectPiece k A.obj p :=
      ⟨(canonicalBijectiveOuterPiece k A.obj p cA).1,
        (canonicalBijectiveOuterPiece k A.obj p cA).2.1⟩
    let wf := idWreathOfIso k f.1 f.2.1 f.2.2
    let gB : OnlyOuterRectPiece k B.obj p :=
      ⟨(canonicalBijectiveOuterPiece k B.obj p cB).1,
        (canonicalBijectiveOuterPiece k B.obj p cB).2.1⟩
    let : IsIso f.1.1 := f.2.1
    let rhs : OnlyOuterRectPiece k A.obj p :=
      ⟨wComp k (wf, gB.1),
        active_comp _ _ _ _ _ (active_iso _ _ (asIso f.1.1)) gB.2.1,
        wreathIntervalRestriction_precomp p wf gB.1 f.2.2 gB.2.2⟩
    change lhs.1 = rhs.1
    suffices h : wreathOuterValueChart k A.obj p lhs = wreathOuterValueChart k A.obj p rhs by
      exact congrArg Subtype.val ((wreathOuterValueChart k A.obj p).injective h)
    apply Subtype.ext; apply Subtype.ext; funext i d
    have hd : d = 0 := Subsingleton.elim d 0
    subst hd
    have hL : (wreathOuterValueChart k A.obj p lhs).1.1 i 0 =
        (regroupIntervalScale p (intervalComponentLabel p (cB.1 (ordinaryIso f.1.1 f.2.1 i))),
         regroupIntervalCenter p (intervalComponentLabel p (cB.1 (ordinaryIso f.1.1 f.2.1 i)))) := by
      dsimp [lhs, canonicalBijectiveOuterPiece]
      rw [Homeomorph.apply_symm_apply]
      change (regroupOuterRect p).1.1
        (intervalComponentLabel p ((Equiv.ofBijective cA.1 cA.2) i)) 0 = _
      rfl
    have hR : (wreathOuterValueChart k A.obj p rhs).1.1 i 0 =
        (regroupIntervalScale p (intervalComponentLabel p (cB.1 (ordinaryIso f.1.1 f.2.1 i))),
         regroupIntervalCenter p (intervalComponentLabel p (cB.1 (ordinaryIso f.1.1 f.2.1 i)))) := by
      let j := ordinaryIso f.1.1 f.2.1 i
      have hij : f.1.1.toFun (some i) = some j := ordinaryIso_apply_some f.1.1 f.2.1 i
      have hj : gB.1.1.1.toFun (some j) = some ⟨0⟩ := by
        have ha := activePointedMap_eq_constant gB.1.1.1 gB.2.1
        exact congrArg (fun u : B.obj.1 ⟶ FinitePointed.obj 1 ↦ u.toFun (some j)) ha
      have hi : (f.1.1 ≫ gB.1.1.1).toFun (some i) = some ⟨0⟩ :=
        (congrArg gB.1.1.1.toFun hij).trans hj
      change ((rhs.1.2.1 ⟨0⟩).1 ⟨i, hi⟩ 0) = _
      dsimp only [rhs, wComp, compRect, wf, idWreathOfIso]
      rw [mid_eq f.1.1 gB.1.1.1 ⟨i, hi⟩ j hij]
      have hgB : (gB.1.2.1 ⟨0⟩).1 ⟨j, hj⟩ 0 =
          (regroupIntervalScale p (intervalComponentLabel p (cB.1 j)),
           regroupIntervalCenter p (intervalComponentLabel p (cB.1 j))) := by
        have h2 : gB.1.1.1 = constantActivePointedMap B.obj.1 :=
          activePointedMap_eq_constant gB.1.1.1 gB.2.1
        have haux : ∀ (α : B.obj.1 ⟶ FinitePointed.obj 1)
            (hα : α = constantActivePointedMap B.obj.1)
            (r : ∀ o, Rect 1 (fiber α o))
            (hr : ∀ (h : α = constantActivePointedMap B.obj.1) (a : fiber (constantActivePointedMap B.obj.1) ⟨0⟩),
              (r ⟨0⟩).1 ⟨a.1, h.symm ▸ a.2⟩ 0 =
                (regroupIntervalScale p (intervalComponentLabel p (cB.1 a.1)),
                 regroupIntervalCenter p (intervalComponentLabel p (cB.1 a.1))))
            (hj' : α.toFun (some j) = some ⟨0⟩),
            (r ⟨0⟩).1 ⟨j, hj'⟩ 0 =
              (regroupIntervalScale p (intervalComponentLabel p (cB.1 j)),
               regroupIntervalCenter p (intervalComponentLabel p (cB.1 j))) := by
          rintro _ rfl r hr hj'
          exact hr rfl ⟨j, hj'⟩
        exact haux gB.1.1.1 h2 gB.1.2.1 (fun _ a ↦ rfl) hj
      rw [hgB]
      apply Prod.ext <;> ring
    exact hL.trans hR.symm

theorem simplicialGeometricWeakEquivalences_secETopPresheafMap
    (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    simplicialGeometricWeakEquivalences (overOfPresheafMap (secETopPresheafMap k p)) := by
  let : (topologicalNerve (discreteTopologicalCategory EIsoCat.{u})).KanComplex :=
    kanComplex_topologicalNerve_discrete_of_isGroupoid EIsoCat.{u}
  refine simplicialGeometricWeakEquivalences_overOfPresheafMap_of_kanBase
    (secETopPresheafMap k p)
    (simplicialGeometricWeakEquivalences_topologicalNerveMap_of_isGeometricEquivalence
      (isGeometricEquivalence_secE k))
    fun M ↦ ?_
  let M₀ : EIsoCat.{u} := M
  let T := (cubesTuplePresheaf p).obj (op M₀)
  let S : Set (discreteSpace (M₀.obj ⟶ intervalComponentApex p)).obj :=
    Set.ofPred fun l : M₀.obj ⟶ intervalComponentApex p ↦ l.toFun ⁻¹' {none} = {none}
  let sec_fn : T → ↥S := fun l ↦ ⟨l.1, l.2⟩
  let π_fn : ↥S → T := fun l ↦ ⟨l.1, l.2⟩
  refine simplicialGeometricWeakEquivalences_discreteToSubspace_of_contractibleFibers
    (T := T) (X := discreteSpace (M₀.obj ⟶ intervalComponentApex p)) (S := S)
    sec_fn π_fn
    (by
      let : DiscreteTopology (discreteSpace (M₀.obj ⟶ intervalComponentApex p)).obj :=
        inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _))
      let : DiscreteTopology ↥S := DiscreteTopology.of_continuous_injective
        continuous_subtype_val Subtype.val_injective
      exact continuous_of_discreteTopology)
    (fun _ ↦ rfl)
    fun t ↦ by
      let : Nonempty ↥(π_fn ⁻¹' {t}) := ⟨⟨sec_fn t, rfl⟩⟩
      let : Subsingleton ↥(π_fn ⁻¹' {t}) :=
        ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val (ha.trans hb.symm)))⟩
      infer_instance

theorem simplicialGeometricWeakEquivalences_secWTopPresheafMap
    (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    simplicialGeometricWeakEquivalences (overOfPresheafMap (secWTopPresheafMap k p)) := by
  let : (topologicalNerve (discreteTopologicalCategory WIsoCat.{u})).KanComplex :=
    kanComplex_topologicalNerve_discrete_of_isGroupoid WIsoCat.{u}
  refine simplicialGeometricWeakEquivalences_overOfPresheafMap_of_kanBase
    (secWTopPresheafMap k p)
    (simplicialGeometricWeakEquivalences_topologicalNerveMap_of_isGeometricEquivalence
      (isGeometricEquivalence_secW k))
    fun A ↦ ?_
  let A₀ : WIsoCat.{u} := A
  let T := (wreathBijectivePresheaf p).obj (op A₀)
  let S := BijectiveOuterOnlyValue k p A₀.obj
  let π : ↥S → T := fun f ↦ ⟨outerComponentChoice p ⟨f.1, f.2.1⟩, f.2.2⟩
  have hπ_cont : Continuous (fun f : ↥S ↦ (show TopCat.discrete.obj T from π f)) := by
    apply continuous_discrete_rng.2
    intro c₀
    have hEq : (fun f : ↥S ↦ (show TopCat.discrete.obj T from π f)) ⁻¹' ({c₀} : Set T) =
        (fun f : ↥S ↦ outerRectComponent p (wreathOuterValueChart k A₀.obj p ⟨f.1, f.2.1⟩)) ⁻¹'
          ({c₀.1} : Set _) := by
      ext f; exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    erw [hEq]
    have hcont_sub : Continuous (fun f : ↥S ↦ (⟨f.1, f.2.1⟩ : OnlyOuterRectPiece k A₀.obj p)) :=
      continuous_subtype_val.subtype_mk _
    exact (outerRectComponent_isOpen p c₀.1).preimage
      ((wreathOuterValueChart k A₀.obj p).continuous.comp hcont_sub)
  refine simplicialGeometricWeakEquivalences_discreteToSubspace_of_contractibleFibers
    (canonicalBijectiveOuterPiece k A₀.obj p)
    π hπ_cont
    (fun c ↦ Subtype.ext (canonicalBijectiveOuterPiece_choice k A₀.obj p c))
    fun c ↦ ?_
  let Box (i : idx A₀.obj.1) :=
    { d : ℝ × ℝ // 0 < d.1 ∧ Clo p c.1 i ≤ d.2 - d.1 ∧ d.2 + d.1 ≤ Chi p c.1 i }
  have hdisj : ∀ (d : ∀ i : idx A₀.obj.1, Box i) (i j : idx A₀.obj.1), i ≠ j →
      ∃ r : Fin 1, ((d i).1.2 + (d i).1.1 ≤ (d j).1.2 - (d j).1.1 ∨
        (d j).1.2 + (d j).1.1 ≤ (d i).1.2 - (d i).1.1) := by
    intro d i j hij
    refine ⟨0, ?_⟩
    by_contra h
    push Not at h
    let lo_max := max ((d i).1.2 - (d i).1.1) ((d j).1.2 - (d j).1.1)
    let hi_min := min ((d i).1.2 + (d i).1.1) ((d j).1.2 + (d j).1.1)
    have hlt : lo_max < hi_min := by
      simp only [lo_max, hi_min, max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith [(d i).2.1], h.1⟩, ⟨h.2, by linarith [(d j).2.1]⟩⟩
    let x := (lo_max + hi_min) / 2
    have hxi : x ∈ Set.Ioo (Clo p c.1 i) (Chi p c.1 i) := by
      have h1 : (d i).1.2 - (d i).1.1 ≤ lo_max := le_max_left _ _
      have h2 : hi_min ≤ (d i).1.2 + (d i).1.1 := min_le_left _ _
      dsimp only [x]
      exact ⟨by linarith [(d i).2.2.1, h1, hlt], by linarith [(d i).2.2.2, h2, hlt]⟩
    have hxj : x ∈ Set.Ioo (Clo p c.1 j) (Chi p c.1 j) := by
      have h1 : (d j).1.2 - (d j).1.1 ≤ lo_max := le_max_right _ _
      have h2 : hi_min ≤ (d j).1.2 + (d j).1.1 := min_le_right _ _
      dsimp only [x]
      exact ⟨by linarith [(d j).2.2.1, h1, hlt], by linarith [(d j).2.2.2, h2, hlt]⟩
    obtain ⟨hmem_i, hci⟩ := (componentBounds_mem_iff (c.1 i) x).1 hxi
    obtain ⟨hmem_j, hcj⟩ := (componentBounds_mem_iff (c.1 j) x).1 hxj
    have hcc : c.1 i = c.1 j := hci.symm.trans hcj
    exact hij (c.2.1 hcc)
  let e_box : GraphRect 1 (fun i _ ↦ Clo p c.1 i) (fun i _ ↦ Chi p c.1 i) (· ≠ ·) ≃ₜ
      ∀ i : idx A₀.obj.1, Box i :=
    { toFun := fun g i ↦ ⟨g.1 i 0, g.2.1 i 0⟩
      invFun := fun d ↦
        ⟨fun i _ ↦ (d i).1,
          fun i r ↦ by
            have hr : r = 0 := Subsingleton.elim r 0
            subst hr; exact (d i).2,
          fun i j hij ↦ hdisj d i j hij⟩
      left_inv := fun g ↦ Subtype.ext (funext fun i ↦ funext fun r ↦ by
        have hr : r = 0 := Subsingleton.elim r 0
        subst hr; rfl)
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_pi fun i ↦
        Continuous.subtype_mk
          (show Continuous (fun g : GraphRect 1 (fun i _ ↦ Clo p c.1 i)
              (fun i _ ↦ Chi p c.1 i) (· ≠ ·) ↦ g.1 i 0) from
            (continuous_apply (0 : Fin 1)).comp
              ((continuous_apply i).comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun i ↦ continuous_pi fun _ ↦
          (continuous_subtype_val : Continuous (Subtype.val : Box i → ℝ × ℝ)).comp
            (continuous_apply i)) _ }
  have hsub_to : Continuous (fun f : ↥(π ⁻¹' {c}) ↦
      (⟨f.1.1, f.1.2.1⟩ : OnlyOuterRectPiece k A₀.obj p)) := by
    have h1 : Continuous (fun f : ↥(π ⁻¹' {c}) ↦ f.1) := continuous_subtype_val
    have h2 : Continuous (fun g : ↥S ↦ (⟨g.1, g.2.1⟩ : OnlyOuterRectPiece k A₀.obj p)) :=
      continuous_subtype_val.subtype_mk _
    exact h2.comp h1
  have hsub_from : Continuous
      (fun (r : { r : OuterRect (idx A₀.obj.1) p // outerRectComponent p r = c.1 }) ↦
        (let g := (wreathOuterValueChart k A₀.obj p).symm r.1
         have hg : outerComponentChoice p g = c.1 := by
           unfold outerComponentChoice
           rw [Homeomorph.apply_symm_apply]
           exact r.2
         (⟨⟨g.1, g.2, hg.symm ▸ c.2⟩, Subtype.ext hg⟩ : ↥(π ⁻¹' {c})))) := by
    have h1 : Continuous
        (fun (r : { r : OuterRect (idx A₀.obj.1) p // outerRectComponent p r = c.1 }) ↦
          (((wreathOuterValueChart k A₀.obj p).symm r.1).1 :
            (WHomSpace k A₀.obj (wreathApex 0)).obj)) :=
      continuous_subtype_val.comp ((wreathOuterValueChart k A₀.obj p).symm.continuous.comp
        continuous_subtype_val)
    exact (h1.subtype_mk _).subtype_mk _
  let e_outer : ↥(π ⁻¹' {c}) ≃ₜ
      { r : OuterRect (idx A₀.obj.1) p // outerRectComponent p r = c.1 } :=
    { toFun := fun f ↦
        ⟨wreathOuterValueChart k A₀.obj p ⟨f.1.1, f.1.2.1⟩,
          congrArg Subtype.val (show π f.1 = c from f.2)⟩
      invFun := fun r ↦
        let g := (wreathOuterValueChart k A₀.obj p).symm r.1
        have hg : outerComponentChoice p g = c.1 := by
          unfold outerComponentChoice
          rw [Homeomorph.apply_symm_apply]
          exact r.2
        ⟨⟨g.1, g.2, hg.symm ▸ c.2⟩, Subtype.ext hg⟩
      left_inv := fun f ↦ by
        apply Subtype.ext; apply Subtype.ext
        change ((wreathOuterValueChart k A₀.obj p).symm
          ((wreathOuterValueChart k A₀.obj p) ⟨f.1.1, f.1.2.1⟩)).1 = f.1.1
        exact congrArg Subtype.val
          ((wreathOuterValueChart k A₀.obj p).symm_apply_apply ⟨f.1.1, f.1.2.1⟩)
      right_inv := fun r ↦ Subtype.ext
        ((wreathOuterValueChart k A₀.obj p).apply_symm_apply r.1)
      continuous_toFun :=
        Continuous.subtype_mk ((wreathOuterValueChart k A₀.obj p).continuous.comp hsub_to) _
      continuous_invFun := hsub_from }
  let : ∀ i : idx A₀.obj.1, ContractibleSpace (Box i) := fun i ↦
    contractibleSpace_singleIntervalRect (componentBounds p.down.carrier (c.1 i)).2.2.1
  let : ContractibleSpace (∀ i : idx A₀.obj.1, Box i) := contractibleSpace_pi
  exact (e_outer.trans ((outerRectFiberChart p c.1).trans e_box)).contractibleSpace

/-- Base equivalence `F₀` of HA 5.1.2.18: `X ↪ A ⟶ B` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_thetaOuterBijective
    (k : ℕ) (p : IntervalPartitionPoset.{u}) :
    simplicialGeometricWeakEquivalences
      ((wreathComponentBijectiveSubcategory k p).ι ≫
        overOfPresheafMap (thetaOuterComponentMap k p)) := by
  have hsq : overOfPresheafMap (secWTopPresheafMap k p) ≫
      (bijectiveOuterTotalIso k p).hom ≫
      (wreathComponentBijectiveSubcategory k p).ι ≫
      overOfPresheafMap (thetaOuterComponentMap k p) =
      overOfPresheafMap
        (discreteTopPresheafMap WIsoToEIso (wreathBijectivePresheaf p) (cubesTuplePresheaf p)
          (wreathToCubesNatTrans p)) ≫
      overOfPresheafMap (secETopPresheafMap k p) := by
    rw [bijectiveOuterTotalIso_hom_ι_assoc,
      ← overOfPresheafMap_comp, ← overOfPresheafMap_comp, ← overOfPresheafMap_comp]
    refine overOfPresheafMap_congr _ _ (secW_comp_wIsoIncl_comp_xi₀ k) fun A ↦ ?_
    let A₀ : WIsoCat.{u} := A
    apply cgHom_ext
    intro c
    apply Subtype.ext
    change pointedMapOfComponentChoice A₀.obj p
        (outerComponentChoice p ⟨(canonicalBijectiveOuterPiece k A₀.obj p c).1,
          (canonicalBijectiveOuterPiece k A₀.obj p c).2.1⟩) =
      pointedMapOfComponentChoice A₀.obj p c.1
    exact congrArg (pointedMapOfComponentChoice A₀.obj p)
      (canonicalBijectiveOuterPiece_choice k A₀.obj p c)
  have h_disc : simplicialGeometricWeakEquivalences
      (overOfPresheafMap
        (discreteTopPresheafMap WIsoToEIso (wreathBijectivePresheaf p) (cubesTuplePresheaf p)
          (wreathToCubesNatTrans p))) :=
    simplicialGeometricWeakEquivalences_discreteTopPresheafMap_of_elementsEquiv
      WIsoToEIso (wreathBijectivePresheaf p) (cubesTuplePresheaf p) (wreathToCubesNatTrans p)
  have h_RHS : simplicialGeometricWeakEquivalences
      (overOfPresheafMap
        (discreteTopPresheafMap WIsoToEIso (wreathBijectivePresheaf p) (cubesTuplePresheaf p)
          (wreathToCubesNatTrans p)) ≫
        overOfPresheafMap (secETopPresheafMap k p)) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ h_disc
      (simplicialGeometricWeakEquivalences_secETopPresheafMap k p)
  rw [← hsq] at h_RHS
  have h_pre : simplicialGeometricWeakEquivalences
      (overOfPresheafMap (secWTopPresheafMap k p) ≫ (bijectiveOuterTotalIso k p).hom) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_secWTopPresheafMap k p)
      (simplicialGeometricWeakEquivalences.of_isIso _)
  rw [← Category.assoc (overOfPresheafMap (secWTopPresheafMap k p))] at h_RHS
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ h_pre h_RHS

end



end BaseTupleEquivSection

section ThetaForgetfulSquareSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
open HASpec.WreathOvercategoryEquivSpec



noncomputable section

private theorem thetaComponents_atLabel {k n : ℕ} {A : WObj.{u}} (p : IntervalPartitionPoset.{u})
    (f : WreathRectPiece k A (wreathApex n) p)
    (a : idx (wreathApex.{u} n).1) (i : idx (totalObj A))
    (hi : f.1.1.1.toFun (some (totalOuterIndex A i)) = some a) :
    outerComponentChoice p (cgUnderlyingMap ((wreathForgetInner k n p).app A) f) (totalOuterIndex A i) =
      outerComponent (f.1.2.1 a) p.down.carrier (f.2.2 a).choose ⟨totalOuterIndex A i, hi⟩ := by
  let o : idx (FinitePointed.obj.{u} 1) := ⟨0⟩
  have e : a = o := Subsingleton.elim _ _
  subst a
  exact congrArg (fun x ↦ outerRectComponent p x (totalOuterIndex A i))
    (wreathForgetInner_chart k n A p f)

private theorem thetaForgetful_pointwise (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (f : WreathRectPiece k A (wreathApex n) p) :
    cubesComponentPointedMap p
        (cgUnderlyingMap ((thetaIntervalPresheafMap k n p).app A) f) =
      pointedMapOfComponentChoice A p (outerComponentChoice p
        (cgUnderlyingMap ((wreathForgetInner k n p).app A) f)) := by
  let g : CubesRectPiece k (totalObj A) (totalObj (wreathApex n)) p :=
    cgUnderlyingMap ((thetaIntervalPresheafMap k n p).app A) f
  apply Pointed.Hom.ext
  funext i
  cases i with
  | none => rfl
  | some i =>
    let b := activeLabelTarget (totalMap f.val) f.2.1.2 i
    let a := totalOuterIndex (wreathApex n) b.val
    let j : fiber (totalMap f.val) b.val := ⟨i, b.2⟩
    have ha : f.1.1.1.toFun (some (totalOuterIndex A i)) = some a :=
      splitTotal_fst f.1.1 b.val j
    have h : outerComponent (g.1.2 b.val) p.down.carrier (g.2.2 b.val).choose j =
        outerComponent (f.1.2.1 a) p.down.carrier (f.2.2 a).choose ⟨totalOuterIndex A i, ha⟩ := rfl
    exact (cubesComponentPointedMap_apply_of_label p g i b.val b.2).trans
      (congrArg (fun c ↦ some (intervalComponentLabel p c))
        (h.trans (thetaComponents_atLabel p f a i ha).symm))

/-- The local total-cube comparison commutes strictly with both forgetful maps. -/
theorem thetaForgetfulSquare (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    overOfPresheafMap (thetaIntervalPresheafMap k n p) ≫
        overOfPresheafMap (cubesForgetRectangles k (totalObj (wreathApex n)) p) =
      overOfPresheafMap (wreathForgetInner k n p) ≫
        overOfPresheafMap (thetaOuterComponentMap k p) := by
  rw [← overOfPresheafMap_comp, ← overOfPresheafMap_comp]
  apply overOfPresheafMap_congr _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
  intro A
  apply cgHom_ext
  intro f
  apply Subtype.ext
  have h : (xi₀ k ≫ 𝟙 (E₀ (k + 1))) = (𝟙 (W₀ k) ≫ xi₀ k) :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  -- The two functors have the same object map; the explicit transport is the identity.
  have ho : ((cubesComponentPresheaf (k + 1) p).obj ((𝟙 (W₀ k) ≫ xi₀ k).obj A)) =
      ((cubesComponentPresheaf (k + 1) p).obj ((xi₀ k ≫ 𝟙 (E₀ (k + 1))).obj A)) := rfl
  rw [show eqToHom (by rw [h] : _ = _) = eqToHom ho from rfl, show eqToHom ho = 𝟙 _ from rfl]
  exact thetaForgetful_pointwise k n A p f


end
end ThetaForgetfulSquareSection

section WreathForgetfulFibrationSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
  HomotopicalAlgebra Limits
open HigherAlgebra.SimplicialCategory (singEval singEval_map)
open HASpec.WreathOvercategoryEquivSpec
open LeanFormalizations.Quasicategories (rightFibrations)
open scoped SSet.modelCategoryQuillen



noncomputable section

private abbrev wreathPieceSet (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    Set (WHomSpace k A (wreathApex n)).obj :=
  Set.ofPred fun f ↦
    (f.1.1.toFun ⁻¹' {none} = {none} ∧ (totalMap f).toFun ⁻¹' {none} = {none}) ∧
      wreathIntervalRestriction p f

private abbrev outerPieceSet (k : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    Set (WHomSpace k A (wreathApex 0)).obj :=
  Set.ofPred fun f ↦ f.1.1.toFun ⁻¹' {none} = {none} ∧ wreathIntervalRestriction p f

private def ordinaryForgetful (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    TopCat.of (WreathRectPiece k A (wreathApex n) p) ⟶ TopCat.of (OuterRect (idx A.1) p) :=
  TopCat.ofHom (wreathForgetInnerOrdinary k n A p)

theorem fibration_wreathForgetInner_ordinary (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    Fibration (TopCat.toSSet.map (ordinaryForgetful k n A p)) := by
  let s (c : ComponentChoice A p) := outerRectComponent p ⁻¹' {c}
  apply fibration_topSingular_of_openPartition (ordinaryForgetful k n A p) s
  · exact outerRectComponent_isOpen p
  · intro y
    exact ⟨outerRectComponent p y, rfl⟩
  · intro i j y hi hj
    exact hi.symm.trans hj
  · intro c
    let chart := wreathForgetInnerProduct k n A p c
    apply fibration_topSingular_of_productChart _
      (TopCat.of (Σ m : ActiveWreathMap A (wreathApex n), HorizontalChart k p m c)) chart
    intro x
    exact Subtype.ext rfl

theorem fibration_wreathForgetInner_app (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    Fibration (cgSingular.map ((wreathForgetInner k n p).app A)) := by
  let f := cgSingular.map ((wreathForgetInner k n p).app A)
  let e := cgSubspaceSingularIso (WHomSpace k A (wreathApex n)) (wreathPieceSet k n A p)
  let e₀ := cgSubspaceSingularIso (WHomSpace k A (wreathApex 0)) (outerPieceSet k A p) ≪≫
    TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := TopCat.of (OnlyOuterRectPiece k A p))
      (Y := TopCat.of (OuterRect (idx A.1) p)) (wreathOuterValueChart k A p))
  let g := TopCat.toSSet.map (ordinaryForgetful k n A p)
  have hcomm : f ≫ e₀.hom = e.hom ≫ g := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro σ
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    change wreathOuterValueChart k A p
        (((cgSubspaceSingularIso _ _).hom.app d (f.app d σ)).down.hom t) =
      wreathForgetInnerOrdinary k n A p (((cgSubspaceSingularIso _ _).hom.app d σ).down.hom t)
    erw [cgSubspaceSingularIso_apply, singEval_map, cgSubspaceSingularIso_apply]
    exact wreathForgetInner_chart k n A p _
  have hcancel : (f ≫ e₀.hom) ≫ e₀.inv = f :=
    (Category.assoc f e₀.hom e₀.inv).trans
      ((congrArg (fun h ↦ f ≫ h) e₀.hom_inv_id).trans (Category.comp_id f))
  have he : f = e.hom ≫ g ≫ e₀.inv :=
    hcancel.symm.trans ((congrArg (· ≫ e₀.inv) hcomm).trans (Category.assoc e.hom g e₀.inv))
  have hg := (HomotopicalAlgebra.fibration_iff g).1 (fibration_wreathForgetInner_ordinary k n A p)
  let P := HomotopicalAlgebra.fibrations SSet.{u}
  have hg₀ : P (g ≫ e₀.inv) := P.comp_mem g e₀.inv hg (P.of_isIso e₀.inv)
  exact (congrArg (fun h ↦ Fibration h) he).mpr ((HomotopicalAlgebra.fibration_iff _).2
    (P.comp_mem e.hom (g ≫ e₀.inv) (P.of_isIso e.hom) hg₀))

theorem rightFibrations_wreathForgetInner (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    rightFibrations (overOfPresheafMap (wreathForgetInner k n p)) :=
  rightFibrations_overOfPresheafForgetful _ (fun A ↦ fibration_wreathForgetInner_app k n A p)


end
end WreathForgetfulFibrationSection

section LocalIntervalFiberSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
  HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherAlgebra.SimplicialCategory (simplexBasepoint simplexZero_eq_basepoint singEval
  singEval_map)
open HASpec.WreathOvercategoryEquivSpec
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

private abbrev oApex : idx (FinitePointed.obj.{u} 1) := ⟨0⟩

private abbrev ActivePointedHom' (M N : FinitePointed.{u}) :=
  { α : M ⟶ N // α.toFun ⁻¹' {none} = {none} }

private abbrev ActiveComponentLabeling (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :=
  { l : TopCat.discrete.obj (totalObj A ⟶ intervalComponentApex p) //
    l.toFun ⁻¹' {none} = {none} }

private abbrev WreathTopFiber (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (η₀ : OuterRect (idx A.1) p) :=
  { f : WreathRectPiece k A (wreathApex n) p // wreathForgetInnerOrdinary k n A p f = η₀ }

private abbrev CubesTopFiber (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) :=
  { q : CubesRectPiece k (totalObj A) (totalObj (wreathApex n)) p //
    (⟨cubesComponentPointedMap p q, cubesComponentPointedMap_active p q⟩ :
      ActiveComponentLabeling A p) =
    ⟨pointedMapOfComponentChoice A p c, pointedMapOfComponentChoice_active A p c⟩ }

private def ordinaryCubesForgetfulMap (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    C(CubesRectPiece k (totalObj A) (totalObj (wreathApex n)) p, ActiveComponentLabeling A p) :=
  ⟨fun q ↦ ⟨cubesComponentPointedMap p q, cubesComponentPointedMap_active p q⟩, by
    let e := cubesRectPieceStrata k (totalObj A) (totalObj (wreathApex n)) p
    have hf : Continuous (fun x ↦
        (show TopCat.discrete.obj (totalObj A ⟶ intervalComponentApex p) from
          cubesComponentPointedMap p (e.symm x))) := by
      apply continuous_sigma
      intro α
      apply continuous_discrete_rng.2
      intro l₀
      let b := activeLabelTarget α.1 α.2
      let h (i : idx (totalObj A))
          (x : ∀ j : idx (totalObj (wreathApex n)), CubeIntervalPiece k (fiber α.1 j) p) : ℝ :=
        ((x (b i).1).1.1 ⟨i, (b i).2⟩ 0).2
      have hmem (i) (x) : h i x ∈ p.down.carrier.1 := by
        have hx := (x (b i).1).2.choose ⟨i, (b i).2⟩ (zeroCube (k + 1))
        change _ * 0 + h i x ∈ _ at hx
        rwa [mul_zero, zero_add] at hx
      let c' (x : ∀ j : idx (totalObj (wreathApex n)), CubeIntervalPiece k (fiber α.1 j) p)
          (i : idx (totalObj A)) : ConnectedComponents ↥p.down.carrier.1 :=
        ConnectedComponents.mk ⟨h i x, hmem i x⟩
      have hfun (x) : cubesComponentPointedMap p (e.symm (Sigma.mk α x)) =
          (show totalObj A ⟶ intervalComponentApex p from
            ⟨fun y ↦ y.map (fun i ↦ intervalComponentLabel p (c' x i)), rfl⟩) := rfl
      have hop (l : idx (totalObj A) → ConnectedComponents ↥p.down.carrier.1) :
          IsOpen (c' ⁻¹' {l}) :=
        isOpen_component_fiber p.down.carrier h
          (fun i ↦ continuous_snd.comp ((continuous_apply (0 : Fin (k + 1))).comp
            ((continuous_apply (⟨i, (b i).2⟩ : fiber α.1 (b i).1)).comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp
                (continuous_apply (b i).1)))))) hmem l
      let L := { l : idx (totalObj A) → ConnectedComponents ↥p.down.carrier.1 //
        (⟨fun y ↦ y.map (fun i ↦ intervalComponentLabel p (l i)), rfl⟩ :
          totalObj A ⟶ intervalComponentApex p) = l₀ }
      have he : (fun x ↦ (show TopCat.discrete.obj (totalObj A ⟶ intervalComponentApex p) from
          cubesComponentPointedMap p (e.symm (Sigma.mk α x)))) ⁻¹' {l₀} =
          ⋃ l : L, c' ⁻¹' {l.val} := by
        ext x
        constructor
        · intro hx
          exact Set.mem_iUnion.2 ⟨⟨c' x, (hfun x).symm.trans hx⟩, rfl⟩
        · intro hx
          obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx
          change c' x = l.val at hl
          exact (hfun x).trans (hl.symm ▸ l.property)
      rw [he]
      exact isOpen_iUnion fun l ↦ hop l.val
    have he : (fun q : CubesRectPiece k (totalObj A) (totalObj (wreathApex n)) p ↦
        (show TopCat.discrete.obj (totalObj A ⟶ intervalComponentApex p) from
          cubesComponentPointedMap p q)) =
        (fun x ↦ (show TopCat.discrete.obj (totalObj A ⟶ intervalComponentApex p) from
          cubesComponentPointedMap p (e.symm x))) ∘ e := by
      funext q
      exact congrArg (cubesComponentPointedMap p) (e.symm_apply_apply q).symm
    exact (he ▸ hf.comp e.continuous).subtype_mk _⟩

private def ordinaryThetaMap (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    C(WreathRectPiece k A (wreathApex n) p,
      CubesRectPiece k (totalObj A) (totalObj (wreathApex n)) p) :=
  ⟨fun f ↦ ⟨thetaRect k f.1, f.2.1.2, thetaRect_preserves_interval p f.1 f.2.2⟩,
    ((thetaCont k A (wreathApex n)).comp continuous_subtype_val).subtype_mk _⟩

private theorem ordinaryThetaMap_component (k n : ℕ) (A : WObj.{u})
    (p : IntervalPartitionPoset.{u}) (f : WreathRectPiece k A (wreathApex n) p) :
    cubesComponentPointedMap p (ordinaryThetaMap k n A p f) =
      pointedMapOfComponentChoice A p
        (outerRectComponent p (wreathForgetInnerOrdinary k n A p f)) := by
  let g := ordinaryThetaMap k n A p f
  apply Pointed.Hom.ext
  funext i
  cases i with
  | none => rfl
  | some i =>
    let b := activeLabelTarget (totalMap f.1) f.2.1.2 i
    let a := totalOuterIndex (wreathApex n) b.1
    let j : fiber (totalMap f.1) b.1 := ⟨i, b.2⟩
    have ha : f.1.1.1.toFun (some (totalOuterIndex A i)) = some a :=
      splitTotal_fst f.1.1 b.1 j
    have h1 : outerComponent (g.1.2 b.1) p.down.carrier (g.2.2 b.1).choose j =
        outerComponent (f.1.2.1 a) p.down.carrier (f.2.2 a).choose ⟨totalOuterIndex A i, ha⟩ :=
      rfl
    have h2 : outerComponent (f.1.2.1 a) p.down.carrier (f.2.2 a).choose
        ⟨totalOuterIndex A i, ha⟩ =
        outerRectComponent p (wreathForgetInnerOrdinary k n A p f) (totalOuterIndex A i) := by
      have ea : a = oApex := Subsingleton.elim _ _
      have haux : ∀ (a' : idx (wreathApex.{u} n).1) (_ : a' = oApex)
          (ha' : f.1.1.1.toFun (some (totalOuterIndex A i)) = some a'),
          outerComponent (f.1.2.1 a') p.down.carrier (f.2.2 a').choose
            ⟨totalOuterIndex A i, ha'⟩ =
            outerRectComponent p (wreathForgetInnerOrdinary k n A p f) (totalOuterIndex A i) := by
        rintro _ rfl _
        rfl
      exact haux a ea ha
    exact (cubesComponentPointedMap_apply_of_label p g i b.1 b.2).trans
      (congrArg (fun c ↦ some (intervalComponentLabel p c)) (h1.trans h2))

private def gammaTopMap (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (η₀ : OuterRect (idx A.1) p) :
    C(WreathTopFiber k n A p η₀, CubesTopFiber k n A p (outerRectComponent p η₀)) :=
  ⟨fun z ↦ ⟨ordinaryThetaMap k n A p z.1,
    Subtype.ext ((ordinaryThetaMap_component k n A p z.1).trans
      (congrArg (fun r ↦ pointedMapOfComponentChoice A p (outerRectComponent p r)) z.2))⟩,
    ((ordinaryThetaMap k n A p).continuous.comp continuous_subtype_val).subtype_mk _⟩

private def wreathTopFiberChart (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (η₀ : OuterRect (idx A.1) p) :
    WreathTopFiber k n A p η₀ ≃ₜ
      (Σ m : ActiveWreathMap A (wreathApex n),
        HorizontalChart k p m (outerRectComponent p η₀)) := by
  let c := outerRectComponent p η₀
  let chart := wreathForgetInnerProduct k n A p c
  have hfst : ∀ x : { f : WreathRectPiece k A (wreathApex n) p //
      outerRectComponent p (wreathForgetInnerOrdinary k n A p f) = c },
      (chart x).1.1 = wreathForgetInnerOrdinary k n A p x.1 := fun _ ↦ rfl
  let fwd (z : WreathTopFiber k n A p η₀) :
      Σ m : ActiveWreathMap A (wreathApex n),
        HorizontalChart k p m (outerRectComponent p η₀) :=
    (chart ⟨z.1, congrArg (outerRectComponent p) z.2⟩).2
  let bwd (y : Σ m : ActiveWreathMap A (wreathApex n),
      HorizontalChart k p m (outerRectComponent p η₀)) :
      WreathTopFiber k n A p η₀ :=
    let x := chart.symm (⟨η₀, rfl⟩, y)
    ⟨x.1, (hfst x).symm.trans (congrArg Subtype.val (congrArg Prod.fst
      (chart.apply_symm_apply (⟨η₀, rfl⟩, y))))⟩
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun z ↦ Subtype.ext <| by
        let z' : { f : WreathRectPiece k A (wreathApex n) p //
          outerRectComponent p (wreathForgetInnerOrdinary k n A p f) = c } :=
          ⟨z.1, congrArg (outerRectComponent p) z.2⟩
        have hpair : (⟨η₀, rfl⟩, (chart z').2) = chart z' :=
          Prod.ext (Subtype.ext z.2.symm) rfl
        have hx : chart.symm (⟨η₀, rfl⟩, (chart z').2) = z' :=
          (congrArg chart.symm hpair).trans (chart.symm_apply_apply z')
        exact congrArg (fun u : { f : WreathRectPiece k A (wreathApex n) p //
          outerRectComponent p (wreathForgetInnerOrdinary k n A p f) = c } ↦ u.1) hx
      right_inv := fun y ↦ congrArg Prod.snd (chart.apply_symm_apply (⟨η₀, rfl⟩, y))
      continuous_toFun :=
        continuous_snd.comp (chart.continuous.comp (continuous_subtype_val.subtype_mk _))
      continuous_invFun :=
        (continuous_subtype_val.comp
          (chart.symm.continuous.comp
            (show Continuous fun y ↦ ((⟨η₀, rfl⟩ : OuterFiber A p c), y) from
              continuous_const.prodMk continuous_id))).subtype_mk _ }

private abbrev cFibOf {A : WObj.{u}} {n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (α : totalObj A ⟶ totalObj (wreathApex n))
    (b' : idx (totalObj (wreathApex n))) (x : fiber α b') :
    ConnectedComponents ↥p.down.carrier.1 :=
  c (totalOuterIndex A x.1)

private abbrev relationOfLocal {S : Type u} (p : IntervalPartitionPoset.{u})
    (c : S → ConnectedComponents ↥p.down.carrier.1) (i j : S) : Prop :=
  i ≠ j ∧ p.down.rel (c i) (c j)

private abbrev CubesVerticalFactor {A : WObj.{u}} {n : ℕ} (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (α : totalObj A ⟶ totalObj (wreathApex n))
    (b' : idx (totalObj (wreathApex n))) :=
  GraphRect 1 (fun x _ ↦ Clo p (cFibOf p c α b') x)
    (fun x _ ↦ Chi p (cFibOf p c α b') x) (fun _ _ ↦ False)

private abbrev CubesHorizontalFactor {A : WObj.{u}} {n : ℕ} (k : ℕ)
    (p : IntervalPartitionPoset.{u}) (c : ComponentChoice A p)
    (α : totalObj A ⟶ totalObj (wreathApex n)) (b' : idx (totalObj (wreathApex n))) :=
  GraphRect k (fun _ _ ↦ -1) (fun _ _ ↦ 1) (relationOfLocal p (cFibOf p c α b'))

private theorem cubesTopFiber_iff (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p)
    (q : CubesRectPiece k (totalObj A) (totalObj (wreathApex n)) p) :
    ((⟨cubesComponentPointedMap p q, cubesComponentPointedMap_active p q⟩ :
        ActiveComponentLabeling A p) =
      ⟨pointedMapOfComponentChoice A p c, pointedMapOfComponentChoice_active A p c⟩) ↔
      ∀ b' : idx (totalObj (wreathApex n)),
        cubeIntervalComponent p
          ((cubesRectPieceStrata k (totalObj A) (totalObj (wreathApex n)) p q).2 b') =
        cFibOf p c q.1.1 b' := by
  rw [Subtype.ext_iff]
  constructor
  · intro h b'
    funext x
    have hx := congrArg (fun l : totalObj A ⟶ intervalComponentApex p ↦ l.toFun (some x.1)) h
    have hL := cubesComponentPointedMap_apply_of_label p q x.1 b' x.2
    rw [hL] at hx
    exact (intervalComponentLabel p).injective (Option.some.inj hx)
  · intro h
    apply Pointed.Hom.ext
    funext z
    cases z with
    | none => rfl
    | some i =>
      let b' := activeLabelTarget q.1.1 q.2.1 i
      have hL := cubesComponentPointedMap_apply_of_label p q i b'.1 b'.2
      have hi := congrFun (h b'.1) ⟨i, b'.2⟩
      exact hL.trans (congrArg (fun comp ↦ some (intervalComponentLabel p comp)) hi)

private def sigmaTrueLocal {I : Type u} {X : I → Type u} [∀ i, TopologicalSpace (X i)] :
    (Σ i : { _i : I // True }, X i.val) ≃ₜ Σ i : I, X i where
  toFun x := ⟨x.1.val, x.2⟩
  invFun x := ⟨⟨x.1, True.intro⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ ↦ continuous_sigmaMk
  continuous_invFun := continuous_sigma fun (i : I) ↦
    @continuous_sigmaMk { _i : I // True } (fun i ↦ X i.val) (fun _ ↦ inferInstance)
      ⟨i, True.intro⟩

private def cubesTopFiberChart (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) :
    CubesTopFiber k n A p c ≃ₜ
      (Σ α : ActivePointedHom' (totalObj A) (totalObj (wreathApex n)),
        ∀ b' : idx (totalObj (wreathApex n)),
          CubesVerticalFactor p c α.1 b' × CubesHorizontalFactor k p c α.1 b') :=
  let e := cubesRectPieceStrata k (totalObj A) (totalObj (wreathApex n)) p
  let Q (α : ActivePointedHom' (totalObj A) (totalObj (wreathApex n)))
      (g : ∀ b' : idx (totalObj (wreathApex n)), CubeIntervalPiece k (fiber α.1 b') p) : Prop :=
    ∀ b', cubeIntervalComponent p (g b') = cFibOf p c α.1 b'
  (((e.subtype
    (p := fun q ↦ (⟨cubesComponentPointedMap p q, cubesComponentPointedMap_active p q⟩ :
        ActiveComponentLabeling A p) =
      ⟨pointedMapOfComponentChoice A p c, pointedMapOfComponentChoice_active A p c⟩)
    (q := fun x ↦ True ∧ Q x.1 x.2)
    (fun q ↦ ⟨fun h ↦ ⟨True.intro, (cubesTopFiber_iff k n A p c q).1 h⟩,
      fun h ↦ (cubesTopFiber_iff k n A p c q).2 h.2⟩)).trans
    (sigmaRestrictedHomeomorph (fun _ ↦ True) Q)).trans
    (sigmaTrueLocal (I := ActivePointedHom' (totalObj A) (totalObj (wreathApex n)))
      (X := fun α ↦ { x // Q α x }))).trans
    (sigmaStratumHomeomorph fun (α : ActivePointedHom' (totalObj A) (totalObj (wreathApex n))) ↦
      (piRestrictedHomeomorph fun b' (f : CubeIntervalPiece k (fiber α.1 b') p) ↦
        cubeIntervalComponent p f = cFibOf p c α.1 b').trans
        (Homeomorph.piCongrRight fun b' ↦
          cubeIntervalFiberGraphChart p (cFibOf p c α.1 b')))

private theorem totalMapOf_allLabelsEquiv {A : WObj.{u}} {n : ℕ} (m : WMap A (wreathApex n))
    (x : AllLabels A) (j : idx (wreathApex n).1) (hj : m.1.toFun (some x.1) = some j) :
    (totalMapOf m).toFun (some (allLabelsEquiv A x)) =
      ((m.2 j ⟨x.1, hj⟩).toFun (some x.2)).map fun b ↦
        allLabelsEquiv (wreathApex n) ⟨j, b⟩ := by
  let z := allLabelsEquiv A x
  have hz : x = (allLabelsEquiv A).symm z := ((allLabelsEquiv A).symm_apply_apply x).symm
  have haux : ∀ (y : AllLabels A), y = (allLabelsEquiv A).symm z →
      ∀ hj' : m.1.toFun (some y.1) = some j,
      (totalMapOf m).toFun (some z) =
        ((m.2 j ⟨y.1, hj'⟩).toFun (some y.2)).map fun b ↦
          allLabelsEquiv (wreathApex n) ⟨j, b⟩ := by
    rintro _ rfl hj'
    exact totalMapOf_some_some m z j hj'
  exact haux x hz hj

private abbrev jOfApex {n : ℕ} (c' : idx (totalObj (wreathApex.{u} n))) :
    idx (wreathApex.{u} n).1 :=
  ⟨(finSigmaFinEquiv.symm c'.down).1⟩

private abbrev bOfApex {n : ℕ} (c' : idx (totalObj (wreathApex.{u} n))) :
    idx (FinitePointed.obj.{u} n) :=
  ⟨(finSigmaFinEquiv.symm c'.down).2⟩

private def apexTotalIdxEquiv (n : ℕ) :
    idx (totalObj (wreathApex.{u} n)) ≃ idx (FinitePointed.obj.{u} n) where
  toFun := bOfApex
  invFun b := allLabelsEquiv (wreathApex n) ⟨oApex, b⟩
  left_inv c' := by
    have hj : jOfApex c' = oApex := Subsingleton.elim _ _
    change allLabelsEquiv (wreathApex n) ⟨oApex, bOfApex c'⟩ = c'
    rw [← hj]
    exact (allLabelsEquiv (wreathApex n)).apply_symm_apply c'
  right_inv b := by
    have h := (allLabelsEquiv (wreathApex n)).symm_apply_apply ⟨oApex, b⟩
    exact eq_of_heq (Sigma.ext_iff.mp h).2

private def apexActiveMapEquiv (A : WObj.{u}) (n : ℕ) :
    ActiveWreathMap A (wreathApex n) ≃ ActivePointedHom' (totalObj A) (totalObj (wreathApex n)) where
  toFun m := ⟨totalMapOf m.1, m.2.2⟩
  invFun α :=
    let m : WMap A (wreathApex n) :=
      ⟨constantActivePointedMap A.1, fun _ a ↦
        ⟨fun s ↦ match s with
          | none => none
          | some i => (α.1.toFun (some (allLabelsEquiv A ⟨a.1, i⟩))).map (apexTotalIdxEquiv n),
        rfl⟩⟩
    have htot : totalMapOf m = α.1 := by
      apply Pointed.Hom.ext; funext z
      cases z with
      | none => exact (totalMapOf m).map_point.trans α.1.map_point.symm
      | some z =>
        have h1 := totalMapOf_some_some m z oApex rfl
        rw [h1]
        change ((α.1.toFun (some (allLabelsEquiv A ((allLabelsEquiv A).symm z)))).map
            (apexTotalIdxEquiv n)).map (apexTotalIdxEquiv n).symm = α.1.toFun (some z)
        rw [(allLabelsEquiv A).apply_symm_apply z]
        cases α.1.toFun (some z) with
        | none => rfl
        | some c' =>
          change some ((apexTotalIdxEquiv n).symm (apexTotalIdxEquiv n c')) = some c'
          rw [(apexTotalIdxEquiv n).symm_apply_apply]
    ⟨m, ⟨by
      ext s; cases s
      · exact iff_of_true rfl rfl
      · exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _),
      htot.symm ▸ α.2⟩⟩
  left_inv m := by
    rcases m with ⟨⟨β, inner⟩, hβ, htot⟩
    have eβ : β = constantActivePointedMap A.1 := activePointedMap_eq_constant β hβ
    subst eβ
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j a
    have ej : j = oApex := Subsingleton.elim _ _
    subst ej
    apply Pointed.Hom.ext; funext s
    cases s with
    | none => exact (inner oApex a).map_point.symm
    | some i =>
      change ((totalMapOf ⟨constantActivePointedMap A.1, inner⟩).toFun
          (some (allLabelsEquiv A ⟨a.1, i⟩))).map (apexTotalIdxEquiv n) =
        (inner oApex a).toFun (some i)
      rw [totalMapOf_allLabelsEquiv ⟨constantActivePointedMap A.1, inner⟩ ⟨a.1, i⟩ oApex a.2]
      cases (inner oApex a).toFun (some i) with
      | none => rfl
      | some b =>
        change some (apexTotalIdxEquiv n ((apexTotalIdxEquiv n).symm b)) = some b
        rw [(apexTotalIdxEquiv n).apply_symm_apply]
  right_inv α := by
    apply Subtype.ext
    apply Pointed.Hom.ext; funext z
    cases z with
    | none => exact α.1.map_point.symm
    | some z =>
      let m : WMap A (wreathApex n) :=
        ⟨constantActivePointedMap A.1, fun _ a ↦
          ⟨fun s ↦ match s with
            | none => none
            | some i => (α.1.toFun (some (allLabelsEquiv A ⟨a.1, i⟩))).map (apexTotalIdxEquiv n),
          rfl⟩⟩
      change (totalMapOf m).toFun (some z) = α.1.toFun (some z)
      rw [totalMapOf_some_some m z oApex rfl]
      change ((α.1.toFun (some (allLabelsEquiv A ((allLabelsEquiv A).symm z)))).map
          (apexTotalIdxEquiv n)).map (apexTotalIdxEquiv n).symm = α.1.toFun (some z)
      rw [(allLabelsEquiv A).apply_symm_apply z]
      cases α.1.toFun (some z) with
      | none => rfl
      | some c' =>
        change some ((apexTotalIdxEquiv n).symm (apexTotalIdxEquiv n c')) = some c'
        rw [(apexTotalIdxEquiv n).symm_apply_apply]

private def directFiberEquiv {A : WObj.{u}} {n : ℕ} (m : ActiveWreathMap A (wreathApex n))
    (c' : idx (totalObj (wreathApex n))) :
    (Σ a : fiber m.1.1 (jOfApex c'), InnerLabels m.1 (jOfApex c') a (bOfApex c')) ≃
      fiber (totalMapOf m.1) c' where
  toFun s :=
    ⟨allLabelsEquiv A ⟨s.1.1, s.2.1⟩, by
      rw [totalMapOf_allLabelsEquiv m.1 ⟨s.1.1, s.2.1⟩ (jOfApex c') s.1.2, s.2.2]
      exact congrArg some ((allLabelsEquiv (wreathApex n)).apply_symm_apply c')⟩
  invFun x :=
    ⟨⟨⟨(finSigmaFinEquiv.symm x.1.down).1⟩, splitTotal_fst m.1 c' x⟩,
     ⟨⟨(finSigmaFinEquiv.symm x.1.down).2⟩, splitTotal_snd m.1 c' x⟩⟩
  left_inv s := by
    let z := allLabelsEquiv A ⟨s.1.1, s.2.1⟩
    have hz : (allLabelsEquiv A).symm z = ⟨s.1.1, s.2.1⟩ :=
      (allLabelsEquiv A).symm_apply_apply ⟨s.1.1, s.2.1⟩
    have haux : ∀ (y : AllLabels A), y = ⟨s.1.1, s.2.1⟩ →
        ∀ (h1 : m.1.1.toFun (some y.1) = some (jOfApex c'))
          (h2 : (m.1.2 (jOfApex c') ⟨y.1, h1⟩).toFun (some y.2) = some (bOfApex c')),
        (⟨⟨y.1, h1⟩, ⟨y.2, h2⟩⟩ :
          Σ a : fiber m.1.1 (jOfApex c'), InnerLabels m.1 (jOfApex c') a (bOfApex c')) = s := by
      rintro _ rfl _ _
      rcases s with ⟨⟨a₁, ha₁⟩, ⟨i₁, hi₁⟩⟩
      rfl
    exact haux ((allLabelsEquiv A).symm z) hz _ _
  right_inv x := Subtype.ext ((allLabelsEquiv A).apply_symm_apply x.1)

private def graphRectRelabel {S T : Type u} (k : ℕ) (e : S ≃ T)
    {R : S → S → Prop} {R' : T → T → Prop}
    (hR : ∀ s₁ s₂, R s₁ s₂ ↔ R' (e s₁) (e s₂)) :
    GraphRect k (fun _ _ ↦ -1) (fun _ _ ↦ 1) R ≃ₜ
      GraphRect k (fun _ _ ↦ -1) (fun _ _ ↦ 1) R' where
  toFun g :=
    ⟨fun t ↦ g.1 (e.symm t),
      fun t r ↦ g.2.1 (e.symm t) r,
      fun t₁ t₂ ht ↦ g.2.2 (e.symm t₁) (e.symm t₂) ((hR _ _).2 (by
        rwa [e.apply_symm_apply, e.apply_symm_apply]))⟩
  invFun g :=
    ⟨fun s ↦ g.1 (e s),
      fun s r ↦ g.2.1 (e s) r,
      fun s₁ s₂ hs ↦ g.2.2 (e s₁) (e s₂) ((hR s₁ s₂).1 hs)⟩
  left_inv g := Subtype.ext (funext fun s ↦ congrArg g.1 (e.symm_apply_apply s))
  right_inv g := Subtype.ext (funext fun t ↦ congrArg g.1 (e.apply_symm_apply t))
  continuous_toFun :=
    (continuous_pi fun t ↦ (continuous_apply (e.symm t)).comp
      (show Continuous (fun g : GraphRect k (fun _ _ ↦ -1) (fun _ _ ↦ 1) R ↦ g.1) from
        continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun s ↦ (continuous_apply (e s)).comp
      (show Continuous (fun g : GraphRect k (fun _ _ ↦ -1) (fun _ _ ↦ 1) R' ↦ g.1) from
        continuous_subtype_val)).subtype_mk _

private def groupedRectTransportApex {A : WObj.{u}} {k n : ℕ}
    (p : IntervalPartitionPoset.{u}) (c : ComponentChoice A p)
    (m : ActiveWreathMap A (wreathApex n))
    {j : idx (wreathApex.{u} n).1} (hj : j = oApex) (b : idx (FinitePointed.obj.{u} n)) :
    GroupedRect k (fun a : fiber m.1.1 oApex ↦ InnerLabels m.1 oApex a b)
      (fun a a' ↦ p.down.rel (c a.1) (c a'.1)) ≃ₜ
    GroupedRect k (fun a : fiber m.1.1 j ↦ InnerLabels m.1 j a b)
      (fun a a' ↦ p.down.rel (c a.1) (c a'.1)) :=
  hj ▸ Homeomorph.refl _

private def piApexReindexHomeomorph {n : ℕ}
    (Y : idx (FinitePointed.obj.{u} n) → Type u) [∀ b, TopologicalSpace (Y b)] :
    (∀ b : idx (FinitePointed.obj.{u} n), Y b) ≃ₜ
      (∀ c' : idx (totalObj (wreathApex.{u} n)), Y (bOfApex c')) where
  toFun f c' := f (bOfApex c')
  invFun g b :=
    cast (congrArg Y ((apexTotalIdxEquiv n).right_inv b)) (g ((apexTotalIdxEquiv n).symm b))
  left_inv f := funext fun b ↦ by
    have haux : ∀ (b' : idx (FinitePointed.obj.{u} n)) (hb : b' = b),
        cast (congrArg Y hb) (f b') = f b := by
      rintro _ rfl; rfl
    exact haux _ ((apexTotalIdxEquiv n).right_inv b)
  right_inv g := funext fun c' ↦ by
    have haux : ∀ (c'' : idx (totalObj (wreathApex.{u} n))) (_ : c'' = c')
        (hb : bOfApex c'' = bOfApex c'),
        cast (congrArg Y hb) (g c'') = g c' := by
      rintro _ rfl _; rfl
    exact haux ((apexTotalIdxEquiv n).symm (bOfApex c'))
      ((apexTotalIdxEquiv n).left_inv c')
      ((apexTotalIdxEquiv n).right_inv (bOfApex c'))
  continuous_toFun := continuous_pi fun c' ↦ continuous_apply (bOfApex c')
  continuous_invFun := continuous_pi fun b ↦ by
    have hcont : Continuous (fun y : Y (bOfApex ((apexTotalIdxEquiv n).symm b)) ↦
        cast (congrArg Y ((apexTotalIdxEquiv n).right_inv b)) y) := by
      have haux : ∀ (b' : idx (FinitePointed.obj.{u} n)) (hb : b' = b),
          Continuous (fun y : Y b' ↦ cast (congrArg Y hb) y) := by
        rintro _ rfl; exact continuous_id
      exact haux _ ((apexTotalIdxEquiv n).right_inv b)
    exact hcont.comp (continuous_apply ((apexTotalIdxEquiv n).symm b))

private def horizontalChartEquiv (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u})
    (c : ComponentChoice A p) (m : ActiveWreathMap A (wreathApex n)) :
    HorizontalChart k p m c ≃ₜ
      (∀ c' : idx (totalObj (wreathApex n)),
        CubesHorizontalFactor k p c (totalMapOf m.1) c') :=
  (piApexReindexHomeomorph fun b : idx (FinitePointed.obj n) ↦
      GroupedRect k (fun a : fiber m.1.1 oApex ↦ InnerLabels m.1 oApex a b)
        (fun a a' ↦ p.down.rel (c a.1) (c a'.1))).trans
    (Homeomorph.piCongrRight fun c' ↦
      (groupedRectTransportApex p c m (Subsingleton.elim (jOfApex c') oApex) (bOfApex c')).trans
        ((groupedRectChart (fun a ↦ p.down.equiv.refl (c a.1))).trans
          (graphRectRelabel k (directFiberEquiv m c') fun s₁ s₂ ↦ by
            constructor
            · rintro ⟨hne, hrel⟩
              refine ⟨(directFiberEquiv m c').injective.ne hne, ?_⟩
              have h1 : totalOuterIndex A ((directFiberEquiv m c') s₁).1 = s₁.1.1 :=
                congrArg Sigma.fst ((allLabelsEquiv A).symm_apply_apply ⟨s₁.1.1, s₁.2.1⟩)
              have h2 : totalOuterIndex A ((directFiberEquiv m c') s₂).1 = s₂.1.1 :=
                congrArg Sigma.fst ((allLabelsEquiv A).symm_apply_apply ⟨s₂.1.1, s₂.2.1⟩)
              change p.down.rel (c (totalOuterIndex A ((directFiberEquiv m c') s₁).1))
                (c (totalOuterIndex A ((directFiberEquiv m c') s₂).1))
              rwa [h1, h2]
            · rintro ⟨hne, hrel⟩
              refine ⟨fun h ↦ hne (congrArg (directFiberEquiv m c') h), ?_⟩
              have h1 : totalOuterIndex A ((directFiberEquiv m c') s₁).1 = s₁.1.1 :=
                congrArg Sigma.fst ((allLabelsEquiv A).symm_apply_apply ⟨s₁.1.1, s₁.2.1⟩)
              have h2 : totalOuterIndex A ((directFiberEquiv m c') s₂).1 = s₂.1.1 :=
                congrArg Sigma.fst ((allLabelsEquiv A).symm_apply_apply ⟨s₂.1.1, s₂.2.1⟩)
              change p.down.rel (c (totalOuterIndex A ((directFiberEquiv m c') s₁).1))
                (c (totalOuterIndex A ((directFiberEquiv m c') s₂).1)) at hrel
              rwa [h1, h2] at hrel)))

private def verticalGraphOfOuter {A : WObj.{u}} {n : ℕ} (p : IntervalPartitionPoset.{u})
    (η₀ : OuterRect (idx A.1) p) (α : totalObj A ⟶ totalObj (wreathApex n))
    (b' : idx (totalObj (wreathApex n))) :
    CubesVerticalFactor p (outerRectComponent p η₀) α b' :=
  let v_base := outerRectFiberChart p (outerRectComponent p η₀) ⟨η₀, rfl⟩
  ⟨fun x _ ↦ η₀.1.1 (totalOuterIndex A x.1) 0,
    fun x r ↦ by
      have hr : r = 0 := Subsingleton.elim _ _
      subst hr
      exact v_base.2.1 (totalOuterIndex A x.1) 0,
    fun _ _ h ↦ h.elim⟩

private def insertVerticalHomotopyEquiv {S : Type u} {lo hi : S → ℝ}
    (v₀ : GraphRect 1 (fun i _ ↦ lo i) (fun i _ ↦ hi i) (fun _ _ ↦ False))
    (H : Type u) [TopologicalSpace H] :
    ContinuousMap.HomotopyEquiv H
      (GraphRect 1 (fun i _ ↦ lo i) (fun i _ ↦ hi i) (fun _ _ ↦ False) × H) := by
  let V := GraphRect 1 (fun i _ ↦ lo i) (fun i _ ↦ hi i) (fun _ _ ↦ False)
  let ins : C(H, V × H) := ⟨fun w ↦ (v₀, w), continuous_const.prodMk continuous_id⟩
  let prj : C(V × H, H) := ContinuousMap.snd
  have hleft : ContinuousMap.Homotopy (prj.comp ins) (ContinuousMap.id H) :=
    ContinuousMap.Homotopy.refl (ContinuousMap.id H)
  have hright_symm : ContinuousMap.Homotopy (ContinuousMap.id (V × H)) (ins.comp prj) :=
    { toFun := fun ⟨t, vw⟩ ↦
        (⟨fun i r ↦
            ((1 - (t : ℝ)) * (vw.1.1 i r).1 + (t : ℝ) * (v₀.1 i r).1,
             (1 - (t : ℝ)) * (vw.1.1 i r).2 + (t : ℝ) * (v₀.1 i r).2),
          fun i r ↦ by
            have ht0 : 0 ≤ (t : ℝ) := t.2.1
            have hv := vw.1.2.1 i r
            have hv0 := v₀.2.1 i r
            have hpos : 0 < (1 - (t : ℝ)) * (vw.1.1 i r).1 + (t : ℝ) * (v₀.1 i r).1 := by
              rcases eq_or_lt_of_le ht0 with h0 | h0
              · rw [← h0]; linarith [hv.1]
              · nlinarith [hv.1, hv0.1, t.2.2]
            have hlo_le : lo i ≤
                ((1 - (t : ℝ)) * (vw.1.1 i r).2 + (t : ℝ) * (v₀.1 i r).2) -
                ((1 - (t : ℝ)) * (vw.1.1 i r).1 + (t : ℝ) * (v₀.1 i r).1) := by
              have h1 : (1 - (t : ℝ)) * lo i ≤ (1 - (t : ℝ)) * ((vw.1.1 i r).2 - (vw.1.1 i r).1) :=
                mul_le_mul_of_nonneg_left hv.2.1 (by linarith [t.2.2])
              have h2 : (t : ℝ) * lo i ≤ (t : ℝ) * ((v₀.1 i r).2 - (v₀.1 i r).1) :=
                mul_le_mul_of_nonneg_left hv0.2.1 ht0
              linarith
            have hhi_le :
                ((1 - (t : ℝ)) * (vw.1.1 i r).2 + (t : ℝ) * (v₀.1 i r).2) +
                ((1 - (t : ℝ)) * (vw.1.1 i r).1 + (t : ℝ) * (v₀.1 i r).1) ≤ hi i := by
              have h1 : (1 - (t : ℝ)) * ((vw.1.1 i r).2 + (vw.1.1 i r).1) ≤ (1 - (t : ℝ)) * hi i :=
                mul_le_mul_of_nonneg_left hv.2.2 (by linarith [t.2.2])
              have h2 : (t : ℝ) * ((v₀.1 i r).2 + (v₀.1 i r).1) ≤ (t : ℝ) * hi i :=
                mul_le_mul_of_nonneg_left hv0.2.2 ht0
              linarith
            exact ⟨hpos, hlo_le, hhi_le⟩,
          fun _ _ h ↦ h.elim⟩,
         vw.2)
      continuous_toFun := by
        refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
        refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun r ↦ ?_) _
        have ht : Continuous (fun p : unitInterval × (V × H) ↦ (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have ha : Continuous (fun p : unitInterval × (V × H) ↦ (p.2.1.1 i r).1) :=
          continuous_fst.comp ((continuous_apply r).comp ((continuous_apply i).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
        have hb : Continuous (fun p : unitInterval × (V × H) ↦ (p.2.1.1 i r).2) :=
          continuous_snd.comp ((continuous_apply r).comp ((continuous_apply i).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
        exact (((continuous_const.sub ht).mul ha).add (ht.mul continuous_const)).prodMk
          (((continuous_const.sub ht).mul hb).add (ht.mul continuous_const))
      map_zero_left := fun ⟨v, w⟩ ↦ by
        apply Prod.ext
        · apply Subtype.ext; funext i r; apply Prod.ext <;> simp
        · rfl
      map_one_left := fun ⟨v, w⟩ ↦ by
        apply Prod.ext
        · apply Subtype.ext; funext i r; apply Prod.ext <;> simp [ins, prj]
        · rfl }
  exact ⟨ins, prj, ⟨hleft⟩, ⟨hright_symm.symm⟩⟩

private def sigmaReindexHomeomorph {I J : Type u} (e : I ≃ J)
    {Y : J → Type u} [∀ j, TopologicalSpace (Y j)] :
    (Σ i : I, Y (e i)) ≃ₜ (Σ j : J, Y j) where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, cast (congrArg Y (e.apply_symm_apply y.1).symm) y.2⟩
  left_inv x := by
    rcases x with ⟨i, yi⟩
    have haux : ∀ (i' : I) (_ : i' = i) (he : e i = e i'),
        (⟨i', cast (congrArg Y he) yi⟩ : Σ k : I, Y (e k)) = ⟨i, yi⟩ := by
      rintro _ rfl _; rfl
    exact haux (e.symm (e i)) (e.symm_apply_apply i) (e.apply_symm_apply (e i)).symm
  right_inv y := by
    rcases y with ⟨j, yj⟩
    refine Sigma.ext (e.apply_symm_apply j) ?_
    exact cast_heq (congrArg Y (e.apply_symm_apply j).symm) yj
  continuous_toFun := continuous_sigma fun i ↦
    @continuous_sigmaMk J Y (fun _ ↦ inferInstance) (e i)
  continuous_invFun := continuous_sigma fun j ↦ by
    have hcont : Continuous (fun yj : Y j ↦
        cast (congrArg Y (e.apply_symm_apply j).symm) yj) := by
      have haux : ∀ (j' : J) (hj : j = j'),
          Continuous (fun yj : Y j ↦ cast (congrArg Y hj) yj) := by
        rintro _ rfl; exact continuous_id
      exact haux (e (e.symm j)) (e.apply_symm_apply j).symm
    exact (@continuous_sigmaMk I (fun i ↦ Y (e i)) (fun _ ↦ inferInstance) (e.symm j)).comp hcont

private def wreathToCubesFiberHomotopyEquiv (k n : ℕ) (A : WObj.{u})
    (p : IntervalPartitionPoset.{u}) (η₀ : OuterRect (idx A.1) p) :
    ContinuousMap.HomotopyEquiv
      (WreathTopFiber k n A p η₀)
      (CubesTopFiber k n A p (outerRectComponent p η₀)) :=
  let c := outerRectComponent p η₀
  let Y (α : ActivePointedHom' (totalObj A) (totalObj (wreathApex n))) :=
    ∀ c' : idx (totalObj (wreathApex n)), CubesHorizontalFactor k p c α.1 c'
  let e1 := (wreathTopFiberChart k n A p η₀).toHomotopyEquiv
  let e2 := (sigmaStratumHomeomorph (horizontalChartEquiv k n A p c)).toHomotopyEquiv
  let e3 := (sigmaReindexHomeomorph (Y := Y) (apexActiveMapEquiv A n)).toHomotopyEquiv
  let e4 := sigmaCenterEquiv fun α : ActivePointedHom' (totalObj A) (totalObj (wreathApex n)) ↦
    ContinuousMap.HomotopyEquiv.piCongrRight fun c' ↦
      insertVerticalHomotopyEquiv (verticalGraphOfOuter p η₀ α.1 c')
        (CubesHorizontalFactor k p c α.1 c')
  let e5 := (cubesTopFiberChart k n A p c).symm.toHomotopyEquiv
  e1.trans (e2.trans (e3.trans (e4.trans e5)))

private theorem wreathToCubesFiberHomotopyEquiv_toFun (k n : ℕ) (A : WObj.{u})
    (p : IntervalPartitionPoset.{u}) (η₀ : OuterRect (idx A.1) p) :
    (wreathToCubesFiberHomotopyEquiv k n A p η₀).toFun = gammaTopMap k n A p η₀ := by
  apply ContinuousMap.ext
  intro z
  rcases z with ⟨f, hf⟩
  apply Subtype.ext
  apply Subtype.ext
  refine homType_ext (by rfl) fun c' x d ↦ ?_
  cases d using Fin.cases with
  | zero =>
    change η₀.1.1 (totalOuterIndex A x.1) 0 =
      (f.1.2.1 (jOfApex c')).1 ⟨totalOuterIndex A x.1, splitTotal_fst f.1.1 c' x⟩ 0
    have hη : η₀.1.1 (totalOuterIndex A x.1) 0 =
        (wreathForgetInnerOrdinary k n A p f).1.1 (totalOuterIndex A x.1) 0 :=
      congrFun (congrFun (congrArg Subtype.val (congrArg Subtype.val hf.symm))
        (totalOuterIndex A x.1)) 0
    have hj : jOfApex c' = oApex := Subsingleton.elim _ _
    have haux : ∀ (j : idx (wreathApex.{u} n).1) (_ : j = oApex)
        (hx : f.1.1.1.toFun (some (totalOuterIndex A x.1)) = some j),
        (wreathForgetInnerOrdinary k n A p f).1.1 (totalOuterIndex A x.1) 0 =
          (f.1.2.1 j).1 ⟨totalOuterIndex A x.1, hx⟩ 0 := by
      rintro _ rfl hx
      exact congrFun (congrArg ((f.1.2.1 oApex).1) (Subtype.ext rfl)) 0
    exact hη.trans (haux (jOfApex c') hj (splitTotal_fst f.1.1 c' x))
  | succ d' =>
    let m : ActiveWreathMap A (wreathApex n) := ⟨f.1.1, f.2.1⟩
    let h := (wreathTopFiberChart k n A p η₀ ⟨f, hf⟩).2
    change (((groupedRectTransportApex p (outerRectComponent p η₀) m
      (Subsingleton.elim (jOfApex c') oApex) (bOfApex c')
      (h (bOfApex c'))).1 ⟨totalOuterIndex A x.1, splitTotal_fst m.1 c' x⟩).1
      ⟨⟨(finSigmaFinEquiv.symm x.1.down).2⟩, splitTotal_snd m.1 c' x⟩ d') =
      (f.1.2.2 (jOfApex c') ⟨totalOuterIndex A x.1, splitTotal_fst f.1.1 c' x⟩ (bOfApex c')).1
        ⟨⟨(finSigmaFinEquiv.symm x.1.down).2⟩, splitTotal_snd f.1.1 c' x⟩ d'
    have haux : ∀ (j : idx (wreathApex.{u} n).1) (ej : j = oApex)
        (a : fiber m.1.1 j) (s : InnerLabels m.1 j a (bOfApex c')),
        (((groupedRectTransportApex p (outerRectComponent p η₀) m ej (bOfApex c')
          (h (bOfApex c'))).1 a).1 s d') =
          (f.1.2.2 j a (bOfApex c')).1 s d' := by
      rintro _ rfl a s
      rfl
    exact haux (jOfApex c') (Subsingleton.elim (jOfApex c') oApex)
      ⟨totalOuterIndex A x.1, splitTotal_fst m.1 c' x⟩
      ⟨⟨(finSigmaFinEquiv.symm x.1.down).2⟩, splitTotal_snd m.1 c' x⟩

/-! ### 4. Unconditional vertex-fiber equivalence and local HA 5.1.2.18 assembly -/

private theorem const_app_zero_comp_overOfPresheaf_hom
    {C₁ C₂ : TopologicalCategory.{u, u}} {Φ : C₁ ⟶ C₂}
    {G₁ : TopPresheaf C₁} {G₂ : TopPresheaf C₂}
    (υ : TopPresheafMap Φ G₁ G₂)
    (w : (overOfPresheaf C₁ G₁).left _⦋0⦌) (A : C₁)
    (hw : ptConst w ≫ (overOfPresheaf C₁ G₁).hom = ptConst (topNerveVertex C₁ A)) :
    ptConst ((overOfPresheafMap υ).app (op ⦋0⦌) w) ≫ (overOfPresheaf C₂ G₂).hom =
      ptConst (topNerveVertex C₂ (Φ.obj A)) := by
  calc ptConst ((overOfPresheafMap υ).app (op ⦋0⦌) w) ≫ (overOfPresheaf C₂ G₂).hom
    _ = (ptConst w ≫ overOfPresheafMap υ) ≫ (overOfPresheaf C₂ G₂).hom :=
          congrArg (· ≫ (overOfPresheaf C₂ G₂).hom)
            (SSet.const_comp (X := (Δ[0] : SSet.{u})) w (overOfPresheafMap υ)).symm
    _ = ptConst w ≫ (overOfPresheafMap υ ≫ (overOfPresheaf C₂ G₂).hom) :=
          Category.assoc _ _ _
    _ = ptConst w ≫ ((overOfPresheaf C₁ G₁).hom ≫ topologicalNerveMap Φ) :=
          congrArg (ptConst w ≫ ·) (overOfPresheafMap_w υ)
    _ = (ptConst w ≫ (overOfPresheaf C₁ G₁).hom) ≫ topologicalNerveMap Φ :=
          (Category.assoc _ _ _).symm
    _ = ptConst (topNerveVertex C₁ A) ≫ topologicalNerveMap Φ :=
          congrArg (· ≫ topologicalNerveMap Φ) hw
    _ = ptConst ((topologicalNerveMap Φ).app (op ⦋0⦌) (topNerveVertex C₁ A)) :=
          SSet.const_comp (X := (Δ[0] : SSet.{u})) _ _
    _ = ptConst (topNerveVertex C₂ (Φ.obj A)) :=
          congrArg ptConst (topNerveMap_vertex Φ A)

private theorem const_map_comp_presheafFiberComparison
    {C₁ C₂ : TopologicalCategory.{u, u}} {Φ : C₁ ⟶ C₂}
    {G₁ : TopPresheaf C₁} {G₂ : TopPresheaf C₂}
    (υ : TopPresheafMap Φ G₁ G₂) (A : C₁)
    (w : (overOfPresheaf C₁ G₁).left _⦋0⦌)
    (hw : ptConst w ≫ (overOfPresheaf C₁ G₁).hom = ptConst (topNerveVertex C₁ A))
    (hw' : ptConst ((overOfPresheafMap υ).app (op ⦋0⦌) w) ≫ (overOfPresheaf C₂ G₂).hom =
      ptConst (topNerveVertex C₂ (Φ.obj A)))
    (σ : (cgSingular.obj (G₁.obj A)) _⦋0⦌)
    (hσ : ptConst σ ≫ presheafFiberComparison C₁ G₁ A =
      pullback.lift (ptConst w) (𝟙 (Δ[0] : SSet.{u})) (by rw [Category.id_comp]; exact hw)) :
    ptConst ((cgSingular.map (υ.app A)).app (op ⦋0⦌) σ) ≫
        presheafFiberComparison C₂ G₂ (Φ.obj A) =
      pullback.lift (ptConst ((overOfPresheafMap υ).app (op ⦋0⦌) w)) (𝟙 (Δ[0] : SSet.{u}))
        (by rw [Category.id_comp]; exact hw') := by
  let p₁ := (overOfPresheaf C₁ G₁).hom
  let v₁ := ptConst (topNerveVertex C₁ A)
  let p₂ := (overOfPresheaf C₂ G₂).hom
  let v₂ := ptConst (topNerveVertex C₂ (Φ.obj A))
  apply pullback.hom_ext
  · calc (ptConst ((cgSingular.map (υ.app A)).app (op ⦋0⦌) σ) ≫
            presheafFiberComparison C₂ G₂ (Φ.obj A)) ≫ pullback.fst p₂ v₂
      _ = ((ptConst σ ≫ cgSingular.map (υ.app A)) ≫
            presheafFiberComparison C₂ G₂ (Φ.obj A)) ≫ pullback.fst p₂ v₂ :=
            congrArg (fun k ↦ (k ≫ presheafFiberComparison C₂ G₂ (Φ.obj A)) ≫ pullback.fst p₂ v₂)
              (SSet.const_comp (X := (Δ[0] : SSet.{u})) σ (cgSingular.map (υ.app A))).symm
      _ = ptConst σ ≫ (cgSingular.map (υ.app A) ≫
            presheafFiberComparison C₂ G₂ (Φ.obj A) ≫ pullback.fst p₂ v₂) := by
            simp only [Category.assoc]
      _ = ptConst σ ≫ (presheafFiberComparison C₁ G₁ A ≫
            pullback.fst p₁ v₁ ≫ overOfPresheafMap υ) :=
            congrArg (ptConst σ ≫ ·) (presheafFiberComparison_naturality_fst υ A).symm
      _ = ((ptConst σ ≫ presheafFiberComparison C₁ G₁ A) ≫ pullback.fst p₁ v₁) ≫
            overOfPresheafMap υ := by
            simp only [Category.assoc]
      _ = (pullback.lift (ptConst w) (𝟙 (Δ[0] : SSet.{u}))
            (by rw [Category.id_comp]; exact hw) ≫ pullback.fst p₁ v₁) ≫ overOfPresheafMap υ :=
            congrArg (fun k ↦ (k ≫ pullback.fst p₁ v₁) ≫ overOfPresheafMap υ) hσ
      _ = ptConst w ≫ overOfPresheafMap υ :=
            congrArg (· ≫ overOfPresheafMap υ) (pullback.lift_fst _ _ _)
      _ = ptConst ((overOfPresheafMap υ).app (op ⦋0⦌) w) :=
            SSet.const_comp (X := (Δ[0] : SSet.{u})) w (overOfPresheafMap υ)
      _ = pullback.lift (ptConst ((overOfPresheafMap υ).app (op ⦋0⦌) w)) (𝟙 (Δ[0] : SSet.{u}))
            (by rw [Category.id_comp]; exact hw') ≫ pullback.fst p₂ v₂ :=
            (pullback.lift_fst _ _ _).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem singularToTotalFiberMap_naturality.{u'}
    {C₁ C₂ : TopologicalCategory.{u', u'}} {Φ : C₁ ⟶ C₂}
    {F₁ G₁ : TopPresheaf C₁} {F₂ G₂ : TopPresheaf C₂}
    (τ₁ : TopPresheafMap (𝟙 C₁) F₁ G₁) (τ₂ : TopPresheafMap (𝟙 C₂) F₂ G₂)
    (υ_F : TopPresheafMap Φ F₁ F₂) (υ_G : TopPresheafMap Φ G₁ G₂)
    (hsq_tot : overOfPresheafMap υ_F ≫ overOfPresheafMap τ₂ =
      overOfPresheafMap τ₁ ≫ overOfPresheafMap υ_G)
    (A : C₁)
    (w : (overOfPresheaf C₁ G₁).left _⦋0⦌)
    (hw : ptConst w ≫ (overOfPresheaf C₁ G₁).hom = ptConst (topNerveVertex C₁ A))
    (hw' : ptConst ((overOfPresheafMap υ_G).app (op ⦋0⦌) w) ≫ (overOfPresheaf C₂ G₂).hom =
      ptConst (topNerveVertex C₂ (Φ.obj A)))
    (σ : (cgSingular.obj (G₁.obj A)) _⦋0⦌)
    (hσ : ptConst σ ≫ presheafFiberComparison C₁ G₁ A =
      pullback.lift (ptConst w) (𝟙 (Δ[0] : SSet.{u'})) (by rw [Category.id_comp]; exact hw))
    (hσ' : ptConst ((cgSingular.map (υ_G.app A)).app (op ⦋0⦌) σ) ≫
        presheafFiberComparison C₂ G₂ (Φ.obj A) =
      pullback.lift (ptConst ((overOfPresheafMap υ_G).app (op ⦋0⦌) w)) (𝟙 (Δ[0] : SSet.{u'}))
        (by rw [Category.id_comp]; exact hw'))
    (m_sing : pullback (cgSingular.map (τ₁.app A)) (ptConst σ) ⟶
      pullback (cgSingular.map (τ₂.app (Φ.obj A)))
        (ptConst ((cgSingular.map (υ_G.app A)).app (op ⦋0⦌) σ)))
    (hm_fst : m_sing ≫
        pullback.fst (cgSingular.map (τ₂.app (Φ.obj A)))
          (ptConst ((cgSingular.map (υ_G.app A)).app (op ⦋0⦌) σ)) =
      pullback.fst (cgSingular.map (τ₁.app A)) (ptConst σ) ≫ cgSingular.map (υ_F.app A)) :
    singularToTotalFiberMap τ₁ A w hw σ hσ ≫
        fiberMapOfSquare (overOfPresheafMap υ_F) (overOfPresheafMap υ_G) hsq_tot w =
      m_sing ≫
        singularToTotalFiberMap τ₂ (Φ.obj A) ((overOfPresheafMap υ_G).app (op ⦋0⦌) w) hw'
          ((cgSingular.map (υ_G.app A)).app (op ⦋0⦌) σ) hσ' := by
  let w₂ := (overOfPresheafMap υ_G).app (op ⦋0⦌) w
  let σ₂ := (cgSingular.map (υ_G.app A)).app (op ⦋0⦌) σ
  let fst_sing₁ := pullback.fst (cgSingular.map (τ₁.app A)) (ptConst σ)
  let fst_sing₂ := pullback.fst (cgSingular.map (τ₂.app (Φ.obj A))) (ptConst σ₂)
  let fst_tot₁ := pullback.fst (overOfPresheafMap τ₁) (ptConst w)
  let fst_tot₂ := pullback.fst (overOfPresheafMap τ₂) (ptConst w₂)
  let fst_F₁ := pullback.fst (overOfPresheaf C₁ F₁).hom (ptConst (topNerveVertex C₁ A))
  let fst_F₂ := pullback.fst (overOfPresheaf C₂ F₂).hom (ptConst (topNerveVertex C₂ (Φ.obj A)))
  apply pullback.hom_ext
  · have h_fib : fiberMapOfSquare (overOfPresheafMap υ_F) (overOfPresheafMap υ_G) hsq_tot w ≫
        fst_tot₂ = fst_tot₁ ≫ overOfPresheafMap υ_F :=
      pullback.lift_fst _ _ _
    have h_st₁ : singularToTotalFiberMap τ₁ A w hw σ hσ ≫ fst_tot₁ =
        fst_sing₁ ≫ presheafFiberComparison C₁ F₁ A ≫ fst_F₁ :=
      pullback.lift_fst _ _ _
    have h_st₂ : singularToTotalFiberMap τ₂ (Φ.obj A) w₂ hw' σ₂ hσ' ≫ fst_tot₂ =
        fst_sing₂ ≫ presheafFiberComparison C₂ F₂ (Φ.obj A) ≫ fst_F₂ :=
      pullback.lift_fst _ _ _
    calc (singularToTotalFiberMap τ₁ A w hw σ hσ ≫
            fiberMapOfSquare (overOfPresheafMap υ_F) (overOfPresheafMap υ_G) hsq_tot w) ≫
            fst_tot₂
      _ = singularToTotalFiberMap τ₁ A w hw σ hσ ≫
            (fiberMapOfSquare (overOfPresheafMap υ_F) (overOfPresheafMap υ_G) hsq_tot w ≫
              fst_tot₂) :=
            Category.assoc _ _ _
      _ = singularToTotalFiberMap τ₁ A w hw σ hσ ≫ (fst_tot₁ ≫ overOfPresheafMap υ_F) :=
            congrArg (singularToTotalFiberMap τ₁ A w hw σ hσ ≫ ·) h_fib
      _ = (singularToTotalFiberMap τ₁ A w hw σ hσ ≫ fst_tot₁) ≫ overOfPresheafMap υ_F :=
            (Category.assoc _ _ _).symm
      _ = (fst_sing₁ ≫ presheafFiberComparison C₁ F₁ A ≫ fst_F₁) ≫ overOfPresheafMap υ_F :=
            congrArg (· ≫ overOfPresheafMap υ_F) h_st₁
      _ = fst_sing₁ ≫ ((presheafFiberComparison C₁ F₁ A ≫ fst_F₁) ≫ overOfPresheafMap υ_F) :=
            Category.assoc _ _ _
      _ = fst_sing₁ ≫ (presheafFiberComparison C₁ F₁ A ≫ fst_F₁ ≫ overOfPresheafMap υ_F) :=
            congrArg (fst_sing₁ ≫ ·) (Category.assoc _ _ _)
      _ = fst_sing₁ ≫ (cgSingular.map (υ_F.app A) ≫
            presheafFiberComparison C₂ F₂ (Φ.obj A) ≫ fst_F₂) :=
            congrArg (fst_sing₁ ≫ ·) (presheafFiberComparison_naturality_fst υ_F A)
      _ = (fst_sing₁ ≫ cgSingular.map (υ_F.app A)) ≫
            (presheafFiberComparison C₂ F₂ (Φ.obj A) ≫ fst_F₂) :=
            (Category.assoc _ _ _).symm
      _ = (m_sing ≫ fst_sing₂) ≫ (presheafFiberComparison C₂ F₂ (Φ.obj A) ≫ fst_F₂) :=
            congrArg (· ≫ (presheafFiberComparison C₂ F₂ (Φ.obj A) ≫ fst_F₂)) hm_fst.symm
      _ = m_sing ≫ (fst_sing₂ ≫ presheafFiberComparison C₂ F₂ (Φ.obj A) ≫ fst_F₂) :=
            Category.assoc _ _ _
      _ = m_sing ≫ (singularToTotalFiberMap τ₂ (Φ.obj A) w₂ hw' σ₂ hσ' ≫ fst_tot₂) :=
            congrArg (m_sing ≫ ·) h_st₂.symm
      _ = (m_sing ≫ singularToTotalFiberMap τ₂ (Φ.obj A) w₂ hw' σ₂ hσ') ≫ fst_tot₂ :=
            (Category.assoc _ _ _).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem singPullbackIsoTopFiber_naturality
    {S₁ S₂ S₁' S₂' : SSet.{u}}
    {X Y X' Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    (f₁ : S₁ ⟶ S₂) (f₂ : S₁' ⟶ S₂') (u_F : S₁ ⟶ S₁')
    (eX : S₁ ≅ TopCat.toSSet.obj (TopCat.of X))
    (eY : S₂ ≅ TopCat.toSSet.obj (TopCat.of Y))
    (eX' : S₁' ≅ TopCat.toSSet.obj (TopCat.of X'))
    (eY' : S₂' ≅ TopCat.toSSet.obj (TopCat.of Y'))
    (g₁ : C(X, Y)) (g₂ : C(X', Y')) (θ_top : C(X, X'))
    (hcomm₁ : f₁ ≫ eY.hom = eX.hom ≫ TopCat.toSSet.map (TopCat.ofHom g₁))
    (hcomm₂ : f₂ ≫ eY'.hom = eX'.hom ≫ TopCat.toSSet.map (TopCat.ofHom g₂))
    (hcomm_θ : u_F ≫ eX'.hom = eX.hom ≫ TopCat.toSSet.map (TopCat.ofHom θ_top))
    (σ₁ : S₂ _⦋0⦌) (y₁ : Y)
    (hσ₁ : ∀ u : SimplexCategory.toTop.{u}.obj ⦋0⦌, (eY.hom.app (op ⦋0⦌) σ₁).down.hom u = y₁)
    (σ₂ : S₂' _⦋0⦌) (y₂ : Y')
    (hσ₂ : ∀ u : SimplexCategory.toTop.{u}.obj ⦋0⦌, (eY'.hom.app (op ⦋0⦌) σ₂).down.hom u = y₂)
    (γ : C({ x : X // g₁ x = y₁ }, { x' : X' // g₂ x' = y₂ }))
    (hγ : ∀ z : { x : X // g₁ x = y₁ }, (γ z).1 = θ_top z.1)
    (m_sing : pullback f₁ (ptConst σ₁) ⟶ pullback f₂ (ptConst σ₂))
    (hm_fst : m_sing ≫ pullback.fst f₂ (ptConst σ₂) = pullback.fst f₁ (ptConst σ₁) ≫ u_F) :
    (singPullbackIsoTopFiber f₁ eX eY g₁ hcomm₁ σ₁ y₁ hσ₁).hom ≫
        TopCat.toSSet.map (TopCat.ofHom γ) =
      m_sing ≫ (singPullbackIsoTopFiber f₂ eX' eY' g₂ hcomm₂ σ₂ y₂ hσ₂).hom := by
  let incl₂ : TopCat.of { x' : X' // g₂ x' = y₂ } ⟶ TopCat.of X' :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let incl₁ : TopCat.of { x : X // g₁ x = y₁ } ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono (TopCat.toSSet.map incl₂) :=
    mono_toSSet_subtypeVal (Set.ofPred fun x' : X' ↦ g₂ x' = y₂)
  apply (cancel_mono (TopCat.toSSet.map incl₂)).1
  have hγ_incl : TopCat.ofHom γ ≫ incl₂ = incl₁ ≫ TopCat.ofHom θ_top := by
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro z; exact hγ z
  let iso₁ := (singPullbackIsoTopFiber f₁ eX eY g₁ hcomm₁ σ₁ y₁ hσ₁).hom
  let iso₂ := (singPullbackIsoTopFiber f₂ eX' eY' g₂ hcomm₂ σ₂ y₂ hσ₂).hom
  calc (iso₁ ≫ TopCat.toSSet.map (TopCat.ofHom γ)) ≫ TopCat.toSSet.map incl₂
    _ = iso₁ ≫ (TopCat.toSSet.map (TopCat.ofHom γ) ≫ TopCat.toSSet.map incl₂) :=
          Category.assoc _ _ _
    _ = iso₁ ≫ TopCat.toSSet.map (TopCat.ofHom γ ≫ incl₂) :=
          congrArg (iso₁ ≫ ·) (TopCat.toSSet.map_comp _ _).symm
    _ = iso₁ ≫ TopCat.toSSet.map (incl₁ ≫ TopCat.ofHom θ_top) :=
          congrArg (fun k ↦ iso₁ ≫ TopCat.toSSet.map k) hγ_incl
    _ = iso₁ ≫ (TopCat.toSSet.map incl₁ ≫ TopCat.toSSet.map (TopCat.ofHom θ_top)) :=
          congrArg (iso₁ ≫ ·) (TopCat.toSSet.map_comp _ _)
    _ = (iso₁ ≫ TopCat.toSSet.map incl₁) ≫ TopCat.toSSet.map (TopCat.ofHom θ_top) :=
          (Category.assoc _ _ _).symm
    _ = (pullback.fst f₁ (ptConst σ₁) ≫ eX.hom) ≫ TopCat.toSSet.map (TopCat.ofHom θ_top) :=
          congrArg (· ≫ _) (singPullbackIsoTopFiber_hom_incl f₁ eX eY g₁ hcomm₁ σ₁ y₁ hσ₁)
    _ = pullback.fst f₁ (ptConst σ₁) ≫ (eX.hom ≫ TopCat.toSSet.map (TopCat.ofHom θ_top)) :=
          Category.assoc _ _ _
    _ = pullback.fst f₁ (ptConst σ₁) ≫ (u_F ≫ eX'.hom) :=
          congrArg (pullback.fst _ _ ≫ ·) hcomm_θ.symm
    _ = (pullback.fst f₁ (ptConst σ₁) ≫ u_F) ≫ eX'.hom :=
          (Category.assoc _ _ _).symm
    _ = (m_sing ≫ pullback.fst f₂ (ptConst σ₂)) ≫ eX'.hom :=
          congrArg (· ≫ eX'.hom) hm_fst.symm
    _ = m_sing ≫ (pullback.fst f₂ (ptConst σ₂) ≫ eX'.hom) :=
          Category.assoc _ _ _
    _ = m_sing ≫ (iso₂ ≫ TopCat.toSSet.map incl₂) :=
          congrArg (m_sing ≫ ·)
            (singPullbackIsoTopFiber_hom_incl f₂ eX' eY' g₂ hcomm₂ σ₂ y₂ hσ₂).symm
    _ = (m_sing ≫ iso₂) ≫ TopCat.toSSet.map incl₂ :=
          (Category.assoc _ _ _).symm

private theorem we_of_iso_square {A B C D : SSet.{u}}
    (e₁ : A ≅ C) (e₂ : B ≅ D) (f : A ⟶ B) (g : C ⟶ D)
    (hcomm : e₁.hom ≫ g = f ≫ e₂.hom)
    (hg : simplicialGeometricWeakEquivalences g) :
    simplicialGeometricWeakEquivalences f := by
  have hL : simplicialGeometricWeakEquivalences (f ≫ e₂.hom) := by
    rw [← hcomm]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso e₁.hom) hg
  exact simplicialGeometricWeakEquivalences.of_postcomp _ e₂.hom
    (simplicialGeometricWeakEquivalences.of_isIso e₂.hom) hL

private theorem we_of_we_square {A B C D : SSet.{u}}
    (c₁ : A ⟶ C) (c₂ : B ⟶ D) (f : C ⟶ D) (g : A ⟶ B)
    (hcomm : c₁ ≫ f = g ≫ c₂)
    (hc₁ : simplicialGeometricWeakEquivalences c₁)
    (hc₂ : simplicialGeometricWeakEquivalences c₂)
    (hg : simplicialGeometricWeakEquivalences g) :
    simplicialGeometricWeakEquivalences f := by
  have hcomp : simplicialGeometricWeakEquivalences (c₁ ≫ f) := by
    rw [hcomm]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hg hc₂
  exact simplicialGeometricWeakEquivalences.of_precomp c₁ f hc₁ hcomp

private theorem fiberMapOfSquare_paste_left
    {E₀ E₁ E₂ B₀ B₁ B₂ : SSet.{u}}
    {χ₀ : E₀ ⟶ B₀} {χ₁ : E₁ ⟶ B₁} {χ₂ : E₂ ⟶ B₂}
    (p₀ : E₀ ⟶ E₁) (ι₀ : B₀ ⟶ B₁)
    (hpb : IsPullback p₀ χ₀ χ₁ ι₀)
    (f : E₁ ⟶ E₂) (f₀ : B₁ ⟶ B₂)
    (hsq : f ≫ χ₂ = χ₁ ≫ f₀)
    (hsq₀ : (p₀ ≫ f) ≫ χ₂ = χ₀ ≫ (ι₀ ≫ f₀))
    (x : B₀ _⦋0⦌)
    (hw : simplicialGeometricWeakEquivalences
      (fiberMapOfSquare f f₀ hsq (ι₀.app (op ⦋0⦌) x))) :
    simplicialGeometricWeakEquivalences
      (fiberMapOfSquare (p₀ ≫ f) (ι₀ ≫ f₀) hsq₀ x) := by
  let w : B₁ _⦋0⦌ := ι₀.app (op ⦋0⦌) x
  have hpaste : IsPullback
      (pullback.fst χ₀ (ptConst x) ≫ p₀)
      (pullback.snd χ₀ (ptConst x))
      χ₁ (ptConst w) := by
    have hp := (IsPullback.of_hasPullback χ₀ (ptConst x)).paste_horiz hpb
    rwa [SSet.const_comp] at hp
  let isoL : pullback χ₀ (ptConst x) ≅ pullback χ₁ (ptConst w) := hpaste.isoPullback
  have hfac : fiberMapOfSquare (p₀ ≫ f) (ι₀ ≫ f₀) hsq₀ x =
      isoL.hom ≫ fiberMapOfSquare f f₀ hsq w := by
    apply pullback.hom_ext
    · have h1 : fiberMapOfSquare (p₀ ≫ f) (ι₀ ≫ f₀) hsq₀ x ≫
          pullback.fst χ₂ (ptConst ((ι₀ ≫ f₀).app (op ⦋0⦌) x)) =
          pullback.fst χ₀ (ptConst x) ≫ (p₀ ≫ f) :=
        pullback.lift_fst _ _ _
      have h2 : fiberMapOfSquare f f₀ hsq w ≫
          pullback.fst χ₂ (ptConst (f₀.app (op ⦋0⦌) w)) =
          pullback.fst χ₁ (ptConst w) ≫ f :=
        pullback.lift_fst _ _ _
      exact h1.trans (by
        calc pullback.fst χ₀ (ptConst x) ≫ (p₀ ≫ f)
          _ = (pullback.fst χ₀ (ptConst x) ≫ p₀) ≫ f := (Category.assoc _ _ _).symm
          _ = (hpaste.isoPullback.hom ≫ pullback.fst χ₁ (ptConst w)) ≫ f :=
                congrArg (· ≫ f) hpaste.isoPullback_hom_fst.symm
          _ = hpaste.isoPullback.hom ≫ (pullback.fst χ₁ (ptConst w) ≫ f) :=
                Category.assoc _ _ _
          _ = hpaste.isoPullback.hom ≫
                (fiberMapOfSquare f f₀ hsq w ≫
                  pullback.fst χ₂ (ptConst ((ι₀ ≫ f₀).app (op ⦋0⦌) x))) :=
                congrArg (hpaste.isoPullback.hom ≫ ·) h2.symm
          _ = (isoL.hom ≫ fiberMapOfSquare f f₀ hsq w) ≫
                pullback.fst χ₂ (ptConst ((ι₀ ≫ f₀).app (op ⦋0⦌) x)) :=
                (Category.assoc _ _ _).symm)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hfac]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso isoL.hom) hw

private abbrev wreathPieceSetLocal (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    Set (WHomSpace k A (wreathApex n)).obj :=
  Set.ofPred fun f ↦
    (f.1.1.toFun ⁻¹' {none} = {none} ∧ (totalMap f).toFun ⁻¹' {none} = {none}) ∧
      wreathIntervalRestriction p f

private abbrev outerPieceSetLocal (k : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    Set (WHomSpace k A (wreathApex 0)).obj :=
  Set.ofPred fun f ↦ f.1.1.toFun ⁻¹' {none} = {none} ∧ wreathIntervalRestriction p f

private abbrev cubesPieceSetLocal (k n : ℕ) (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    Set (HomSpace (k + 1) (totalObj A) (totalObj (wreathApex n))).obj :=
  Set.ofPred fun f ↦ f.1.toFun ⁻¹' {none} = {none} ∧ cubesIntervalRestriction p f

private abbrev activeComponentSetLocal (A : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    Set (HigherToposTheory.TopologicalCategory.discreteSpace
      (totalObj A ⟶ intervalComponentApex p)).obj :=
  Set.ofPred fun l ↦ l.toFun ⁻¹' {none} = {none}

/-- Unconditional vertex-fiber equivalence `γ` of HA 5.1.2.18 on every vertex `w` of
`WreathOuterTotal k p`. -/
theorem simplicialGeometricWeakEquivalences_thetaForgetful_fiberMap
    (k n : ℕ) (p : IntervalPartitionPoset.{u})
    (w : (WreathOuterTotal k p) _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (fiberMapOfSquare
        (overOfPresheafMap (thetaIntervalPresheafMap k n p))
        (overOfPresheafMap (thetaOuterComponentMap k p))
        (thetaForgetfulSquare k n p) w) := by
  let C₁ := W₀.{u} k
  let F₁ := wreathIntervalPresheaf k n p
  let G₁ := wreathOuterPresheaf k p
  let τ₁ := wreathForgetInner k n p
  let C₂ := E₀.{u} (k + 1)
  let F₂ := cubesIntervalPresheaf (d := k) (totalObj (wreathApex n)) p
  let G₂ := cubesComponentPresheaf (k + 1) p
  let τ₂ := cubesForgetRectangles k (totalObj (wreathApex n)) p
  let Φ := xi₀.{u} k
  let υ_F := thetaIntervalPresheafMap k n p
  let υ_G := thetaOuterComponentMap k p
  let A : WObj.{u} := presheafTotalVertexBase C₁ G₁ w
  let η : OnlyOuterRectPiece k A p := presheafTotalVertexValue C₁ G₁ w
  let η₀ : OuterRect (idx A.1) p := wreathOuterValueChart k A p η
  let c : ComponentChoice A p := outerRectComponent p η₀
  let w' : (overOfPresheaf C₂ G₂).left _⦋0⦌ := (overOfPresheafMap υ_G).app (op ⦋0⦌) w
  have hw_base_const : ptConst w ≫ (overOfPresheaf C₁ G₁).hom =
      ptConst (topNerveVertex C₁ A) :=
    const_comp_overOfPresheaf_hom C₁ G₁ w
  have hw_base_yon : SSet.yonedaEquiv.symm w ≫ (overOfPresheaf C₁ G₁).hom =
      ptConst (topNerveVertex C₁ A) := by
    rw [yonedaEquiv_symm_eq_const]
    exact hw_base_const
  have hw'_base_const : ptConst w' ≫ (overOfPresheaf C₂ G₂).hom =
      ptConst (topNerveVertex C₂ (Φ.obj A)) :=
    const_app_zero_comp_overOfPresheaf_hom υ_G w A hw_base_const
  obtain ⟨σ_η, hσ_eval, hσ_comp_yon⟩ :=
    exists_singular_zero_lift_of_coneData C₁ G₁ A η (SSet.yonedaEquiv.symm w)
      hw_base_yon (coneData_vertex C₁ G₁ w)
  have hσ_comp : ptConst σ_η ≫ presheafFiberComparison C₁ G₁ A =
      pullback.lift (ptConst w) (𝟙 (Δ[0] : SSet.{u}))
        (by rw [Category.id_comp]; exact hw_base_const) := by
    rw [← yonedaEquiv_symm_eq_const σ_η, hσ_comp_yon]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, pullback.lift_fst, yonedaEquiv_symm_eq_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let σ_η' : (cgSingular.obj (G₂.obj (Φ.obj A))) _⦋0⦌ :=
    (cgSingular.map (υ_G.app A)).app (op ⦋0⦌) σ_η
  have hσ'_eval : ∀ u : SimplexCategory.toTop.{u}.obj ⦋0⦌,
      singEval σ_η' u =
        (⟨pointedMapOfComponentChoice A p c, pointedMapOfComponentChoice_active A p c⟩ :
          ActiveComponentLabeling A p) := by
    intro u
    exact (singEval_map (υ_G.app A) σ_η u).trans
      (congrArg (cgUnderlyingMap (υ_G.app A)) (hσ_eval u))
  have hσ'_comp : ptConst σ_η' ≫ presheafFiberComparison C₂ G₂ (Φ.obj A) =
      pullback.lift (ptConst w') (𝟙 (Δ[0] : SSet.{u}))
        (by rw [Category.id_comp]; exact hw'_base_const) :=
    const_map_comp_presheafFiberComparison υ_G A w hw_base_const hw'_base_const σ_η hσ_comp
  have hsq_sing : cgSingular.map (υ_F.app A) ≫ cgSingular.map (τ₂.app (Φ.obj A)) =
      cgSingular.map (τ₁.app A) ≫ cgSingular.map (υ_G.app A) := by
    refine ((cgSingular.map_comp (υ_F.app A) (τ₂.app (Φ.obj A))).symm.trans ?_).trans
      (cgSingular.map_comp (τ₁.app A) (υ_G.app A))
    congr 1
    apply cgHom_ext
    intro f
    apply Subtype.ext
    change cubesComponentPointedMap p (ordinaryThetaMap k n A p f) =
      pointedMapOfComponentChoice A p
        (outerComponentChoice p (cgUnderlyingMap ((wreathForgetInner k n p).app A) f))
    exact (ordinaryThetaMap_component k n A p f).trans
      (congrArg (fun r ↦ pointedMapOfComponentChoice A p (outerRectComponent p r))
        (wreathForgetInner_chart k n A p f).symm)
  let map_sing : pullback (cgSingular.map (τ₁.app A)) (ptConst σ_η) ⟶
      pullback (cgSingular.map (τ₂.app (Φ.obj A))) (ptConst σ_η') :=
    pullback.lift
      (pullback.fst (cgSingular.map (τ₁.app A)) (ptConst σ_η) ≫
        cgSingular.map (υ_F.app A))
      (pullback.snd (cgSingular.map (τ₁.app A)) (ptConst σ_η))
      (((Category.assoc _ _ _).trans
        (congrArg (pullback.fst (cgSingular.map (τ₁.app A)) (ptConst σ_η) ≫ ·) hsq_sing)).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ cgSingular.map (υ_G.app A)) pullback.condition)).trans
          ((Category.assoc _ _ _).trans
            (congrArg (pullback.snd (cgSingular.map (τ₁.app A)) (ptConst σ_η) ≫ ·)
              (SSet.const_comp σ_η (cgSingular.map (υ_G.app A)))))))
  let cmp₁ := singularToTotalFiberMap τ₁ A w hw_base_const σ_η hσ_comp
  let cmp₂ := singularToTotalFiberMap τ₂ (Φ.obj A) w' hw'_base_const σ_η' hσ'_comp
  have hcmp₁_we : simplicialGeometricWeakEquivalences cmp₁ :=
    simplicialGeometricWeakEquivalences_singularToTotalFiberMap τ₁
      (rightFibrations_wreathForgetInner k n p) A (fibration_wreathForgetInner_app k n A p)
      w hw_base_const σ_η hσ_comp
  have hcmp₂_we : simplicialGeometricWeakEquivalences cmp₂ :=
    simplicialGeometricWeakEquivalences_singularToTotalFiberMap τ₂
      (rightFibrations_cubesForgetRectangles k (totalObj (wreathApex n)) p) (Φ.obj A)
      (fibration_cubesForgetRectangles_app k (totalObj (wreathApex n)) p (Φ.obj A))
      w' hw'_base_const σ_η' hσ'_comp
  have hcomm_tot : cmp₁ ≫
      fiberMapOfSquare (overOfPresheafMap υ_F) (overOfPresheafMap υ_G)
        (thetaForgetfulSquare k n p) w =
      map_sing ≫ cmp₂ :=
    singularToTotalFiberMap_naturality τ₁ τ₂ υ_F υ_G (thetaForgetfulSquare k n p)
      A w hw_base_const hw'_base_const σ_η hσ_comp hσ'_comp map_sing (pullback.lift_fst _ _ _)
  -- Compare `map_sing` to `TopCat.toSSet.map (TopCat.ofHom (gammaTopMap k n A p η₀))`
  let e_W := cgSubspaceSingularIso (WHomSpace k A (wreathApex n)) (wreathPieceSetLocal k n A p)
  let e_W0 := cgSubspaceSingularIso (WHomSpace k A (wreathApex 0)) (outerPieceSetLocal k A p) ≪≫
    TopCat.toSSet.mapIso (TopCat.isoOfHomeo
      (X := TopCat.of (OnlyOuterRectPiece k A p))
      (Y := TopCat.of (OuterRect (idx A.1) p))
      (wreathOuterValueChart k A p))
  let e_C := cgSubspaceSingularIso
    (HomSpace (k + 1) (totalObj A) (totalObj (wreathApex n)))
    (cubesPieceSetLocal k n A p)
  let e_C0 := cgSubspaceSingularIso
    (HigherToposTheory.TopologicalCategory.discreteSpace (totalObj A ⟶ intervalComponentApex p))
    (activeComponentSetLocal A p)
  have hcomm_W : cgSingular.map (τ₁.app A) ≫ e_W0.hom =
      e_W.hom ≫ TopCat.toSSet.map (TopCat.ofHom (wreathForgetInnerOrdinary k n A p)) := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
    apply ULift.ext; apply TopCat.hom_ext; apply ContinuousMap.ext; intro t
    exact (congrArg (wreathOuterValueChart k A p) (singEval_map (τ₁.app A) σ t)).trans
      (wreathForgetInner_chart k n A p (singEval σ t))
  have hcomm_C : cgSingular.map (τ₂.app (Φ.obj A)) ≫ e_C0.hom =
      e_C.hom ≫ TopCat.toSSet.map (TopCat.ofHom (ordinaryCubesForgetfulMap k n A p)) := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
    apply ULift.ext; apply TopCat.hom_ext; apply ContinuousMap.ext; intro t
    exact singEval_map (τ₂.app (Φ.obj A)) σ t
  have hcomm_θ : cgSingular.map (υ_F.app A) ≫ e_C.hom =
      e_W.hom ≫ TopCat.toSSet.map (TopCat.ofHom (ordinaryThetaMap k n A p)) := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
    apply ULift.ext; apply TopCat.hom_ext; apply ContinuousMap.ext; intro t
    exact singEval_map (υ_F.app A) σ t
  have hσ_top : ∀ u : SimplexCategory.toTop.{u}.obj ⦋0⦌,
      (e_W0.hom.app (op ⦋0⦌) σ_η).down.hom u = η₀ := by
    intro u
    exact congrArg (wreathOuterValueChart k A p) (hσ_eval u)
  let y₀_C : ActiveComponentLabeling A p :=
    ⟨pointedMapOfComponentChoice A p c, pointedMapOfComponentChoice_active A p c⟩
  have hσ'_top : ∀ u : SimplexCategory.toTop.{u}.obj ⦋0⦌,
      (e_C0.hom.app (op ⦋0⦌) σ_η').down.hom u = y₀_C := by
    intro u
    exact (cgSubspaceSingularIso_apply _ _ (op ⦋0⦌) σ_η' u).trans (hσ'_eval u)
  let iso_W := singPullbackIsoTopFiber (cgSingular.map (τ₁.app A)) e_W e_W0
    (wreathForgetInnerOrdinary k n A p) hcomm_W σ_η η₀ hσ_top
  let iso_C := singPullbackIsoTopFiber (cgSingular.map (τ₂.app (Φ.obj A))) e_C e_C0
    (ordinaryCubesForgetfulMap k n A p) hcomm_C σ_η' y₀_C hσ'_top
  have hcomm_top : iso_W.hom ≫ TopCat.toSSet.map (TopCat.ofHom (gammaTopMap k n A p η₀)) =
      map_sing ≫ iso_C.hom :=
    singPullbackIsoTopFiber_naturality
      (cgSingular.map (τ₁.app A)) (cgSingular.map (τ₂.app (Φ.obj A))) (cgSingular.map (υ_F.app A))
      e_W e_W0 e_C e_C0
      (wreathForgetInnerOrdinary k n A p) (ordinaryCubesForgetfulMap k n A p)
      (ordinaryThetaMap k n A p)
      hcomm_W hcomm_C hcomm_θ
      σ_η η₀ hσ_top σ_η' y₀_C hσ'_top
      (gammaTopMap k n A p η₀) (fun _ ↦ rfl)
      map_sing (pullback.lift_fst _ _ _)
  have hγ_we : simplicialGeometricWeakEquivalences
      (TopCat.toSSet.map (TopCat.ofHom (gammaTopMap k n A p η₀))) :=
    wreathToCubesFiberHomotopyEquiv_toFun k n A p η₀ ▸
      simplicialGeometricWeakEquivalences_toSSet_of_homotopyEquiv
        (wreathToCubesFiberHomotopyEquiv k n A p η₀)
  have hmap_sing_we : simplicialGeometricWeakEquivalences map_sing :=
    we_of_iso_square iso_W iso_C map_sing
      (TopCat.toSSet.map (TopCat.ofHom (gammaTopMap k n A p η₀))) hcomm_top hγ_we
  exact we_of_we_square cmp₁ cmp₂
    (fiberMapOfSquare (overOfPresheafMap υ_F) (overOfPresheafMap υ_G)
      (thetaForgetfulSquare k n p) w)
    map_sing hcomm_tot hcmp₁_we hcmp₂_we hmap_sing_we

/-- Unconditional vertex-fiber equivalence for the restricted square on
`X = wreathComponentBijectiveSubcategory k p`. -/
theorem simplicialGeometricWeakEquivalences_thetaBijective_fiberMap
    (k n : ℕ) (p : IntervalPartitionPoset.{u})
    (x : (wreathComponentBijectiveSubcategory k p : SSet.{u}) _⦋0⦌) :
    let χ_W := overOfPresheafMap (wreathForgetInner k n p)
    let ι_X := (wreathComponentBijectiveSubcategory k p).ι
    let p_X := pullback.fst χ_W ι_X
    let χ_X := pullback.snd χ_W ι_X
    let f_θ := overOfPresheafMap (thetaIntervalPresheafMap k n p)
    let f_0 := overOfPresheafMap (thetaOuterComponentMap k p)
    let χ_C := overOfPresheafMap (cubesForgetRectangles k (totalObj (wreathApex n)) p)
    have hsq_X : (p_X ≫ f_θ) ≫ χ_C = χ_X ≫ (ι_X ≫ f_0) :=
      (Category.assoc p_X f_θ χ_C).trans
        ((congrArg (p_X ≫ ·) (thetaForgetfulSquare k n p)).trans
          ((Category.assoc p_X χ_W f_0).symm.trans
            ((congrArg (· ≫ f_0) pullback.condition).trans
              (Category.assoc χ_X ι_X f_0))))
    simplicialGeometricWeakEquivalences
      (fiberMapOfSquare (p_X ≫ f_θ) (ι_X ≫ f_0) hsq_X x) := by
  intro χ_W ι_X p_X χ_X f_θ f_0 χ_C hsq_X
  exact fiberMapOfSquare_paste_left p_X ι_X (IsPullback.of_hasPullback χ_W ι_X)
    f_θ f_0 (thetaForgetfulSquare k n p) hsq_X x
    (simplicialGeometricWeakEquivalences_thetaForgetful_fiberMap k n p
      (ι_X.app (op ⦋0⦌) x))

/-- Local HA 5.1.2.18 assembly: combining the reflection equivalence (Seal 102),
the base Kan/tuple equivalence `F₀` (Seal 104), and the unconditional fiber equivalence `γ`
yields that `overOfPresheafMap (thetaIntervalPresheafMap k n p)` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_thetaIntervalPresheafMap_of_reflection_and_base
    (k n : ℕ) (p : IntervalPartitionPoset.{u})
    (hrefl : simplicialGeometricWeakEquivalences
      (pullback.fst (overOfPresheafMap (wreathForgetInner k n p))
        (wreathComponentBijectiveSubcategory k p).ι))
    (hkanX : (wreathComponentBijectiveSubcategory k p : SSet.{u}).KanComplex)
    (hkanB : ((overOfPresheaf (E₀.{u} (k + 1)) (cubesComponentPresheaf (k + 1) p)).left).KanComplex)
    (hbase : simplicialGeometricWeakEquivalences
      ((wreathComponentBijectiveSubcategory k p).ι ≫
        overOfPresheafMap (thetaOuterComponentMap k p))) :
    simplicialGeometricWeakEquivalences
      (overOfPresheafMap (thetaIntervalPresheafMap k n p)) := by
  let χ_W := overOfPresheafMap (wreathForgetInner k n p)
  let ι_X := (wreathComponentBijectiveSubcategory k p).ι
  let p_X := pullback.fst χ_W ι_X
  let χ_X := pullback.snd χ_W ι_X
  let f_θ := overOfPresheafMap (thetaIntervalPresheafMap k n p)
  let f_0 := overOfPresheafMap (thetaOuterComponentMap k p)
  let χ_C := overOfPresheafMap (cubesForgetRectangles k (totalObj (wreathApex n)) p)
  have hχ_X : rightFibrations χ_X :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback χ_W ι_X)
      (rightFibrations_wreathForgetInner k n p)
  have hχ_C : rightFibrations χ_C :=
    rightFibrations_cubesForgetRectangles k (totalObj (wreathApex n)) p
  have hsq_X : (p_X ≫ f_θ) ≫ χ_C = χ_X ≫ (ι_X ≫ f_0) :=
    (Category.assoc p_X f_θ χ_C).trans
      ((congrArg (p_X ≫ ·) (thetaForgetfulSquare k n p)).trans
        ((Category.assoc p_X χ_W f_0).symm.trans
          ((congrArg (· ≫ f_0) pullback.condition).trans
            (Category.assoc χ_X ι_X f_0))))
  have hcomp_we : simplicialGeometricWeakEquivalences (p_X ≫ f_θ) :=
    @simplicialGeometricWeakEquivalences_of_rightFibration_over_kanEquiv
      _ _ _ _ hkanX hkanB _ _ hχ_X hχ_C (p_X ≫ f_θ) (ι_X ≫ f_0) hsq_X hbase
      (simplicialGeometricWeakEquivalences_thetaBijective_fiberMap k n p)
  exact simplicialGeometricWeakEquivalences.of_precomp p_X f_θ hrefl hcomp_we

end


end LocalIntervalFiberSection

section WreathCenterCoverSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Opposite SSet
open HASpec.WreathOvercategoryEquivSpec
open scoped Simplicial



noncomputable section

abbrev WreathOutConf {A J : Type u} (k : ℕ) (B : A → J → Type u) :=
  CubeCenter 0 A × (∀ a b, GraphConf k (fun (_ : B a b) _ ↦ -1) (fun _ _ ↦ 1) (· ≠ ·))

variable {A Z : WObj.{u}} (k : ℕ) (m : WMap A Z)

abbrev WreathElemConfig := ∀ b : idx Z.1, WreathOutConf k (InnerLabels m b)
private abbrev WreathOuterLabels := Σ b : idx Z.1, fiber m.1 b

abbrev WreathConfig (k : ℕ) (A Z : WObj.{u}) :=
  Σ m : ActiveWreathMap A Z, WreathElemConfig k m.1

private def wreathHeight (i : WreathOuterLabels m) (x : WreathElemConfig k m) : ℝ :=
  (x i.1).1.1 i.2 0

private def wreathAllowedAt (b : idx Z.1) (a a' : fiber m.1 b) : Set (WreathElemConfig k m) :=
  Set.ofPred fun x ↦ a = a' ∨
    ∀ c (i : InnerLabels m b a c) (i' : InnerLabels m b a' c),
      ((x b).2 a c).1 i ≠ ((x b).2 a' c).1 i'

private def wreathAllowed (i j : WreathOuterLabels m) : Set (WreathElemConfig k m) := by
  classical
  exact if h : i.1 = j.1 then wreathAllowedAt k m i.1 i.2 (h.symm ▸ j.2) else Set.univ

private theorem wreathAllowed_same (b : idx Z.1) (a a' : fiber m.1 b) :
    wreathAllowed k m ⟨b, a⟩ ⟨b, a'⟩ = wreathAllowedAt k m b a a' := by
  unfold wreathAllowed
  rw [dite_eq_left rfl]

private theorem wreathHeight_continuous (i : WreathOuterLabels m) : Continuous (wreathHeight k m i) :=
  (continuous_apply (0 : Fin 1)).comp ((continuous_apply i.2).comp
    (continuous_subtype_val.comp (continuous_fst.comp (continuous_apply i.1))))

private theorem wreathInner_continuous (b : idx Z.1) (a : fiber m.1 b) (c : idx (Z.2 b))
    (i : InnerLabels m b a c) :
    Continuous (fun x : WreathElemConfig k m ↦ ((x b).2 a c).1 i) :=
  (continuous_apply i).comp (continuous_subtype_val.comp ((continuous_apply c).comp
    ((continuous_apply a).comp (continuous_snd.comp (continuous_apply b)))))

private theorem wreathAllowedAt_isOpen (b : idx Z.1) (a a' : fiber m.1 b) :
    IsOpen (wreathAllowedAt k m b a a') := by
  classical
  by_cases h : a = a'
  · have he : wreathAllowedAt k m b a a' = Set.univ :=
      Set.ext fun _ ↦ iff_of_true (Or.inl h) (Set.mem_univ _)
    rw [he]
    exact isOpen_univ
  · have he : wreathAllowedAt k m b a a' =
        ⋂ c : idx (Z.2 b), ⋂ i : InnerLabels m b a c, ⋂ i' : InnerLabels m b a' c,
          Set.ofPred (fun x : WreathElemConfig k m ↦ ((x b).2 a c).1 i ≠ ((x b).2 a' c).1 i') := by
      ext x
      rw [Set.mem_iInter]
      exact ⟨fun hx c ↦ Set.mem_iInter.2 fun i ↦ Set.mem_iInter.2 fun j ↦ (hx.resolve_left h) c i j,
        fun hx ↦ Or.inr fun c i j ↦ Set.mem_iInter.1 (Set.mem_iInter.1 (hx c) i) j⟩
    rw [he]
    exact isOpen_iInter_of_finite fun c ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_iInter_of_finite fun j ↦ isOpen_ne_fun
        (wreathInner_continuous k m b a c i) (wreathInner_continuous k m b a' c j)

private theorem wreathAllowed_isOpen (i j : WreathOuterLabels m) : IsOpen (wreathAllowed k m i j) := by
  unfold wreathAllowed
  split
  · exact wreathAllowedAt_isOpen k m _ _ _
  · exact isOpen_univ

private theorem wreathHeight_bound (i : WreathOuterLabels m) (x : WreathElemConfig k m) :
    wreathHeight k m i x ∈ Set.Ioo (-1 : ℝ) 1 := (x i.1).1.2.1 i.2 0

private theorem wreathAllowed_of_height_eq (i j : WreathOuterLabels m) (x : WreathElemConfig k m)
    (h : wreathHeight k m i x = wreathHeight k m j x) : x ∈ wreathAllowed k m i j := by
  rcases i with ⟨b, a⟩
  rcases j with ⟨b', a'⟩
  classical
  by_cases hb : b = b'
  · subst b'
    rw [wreathAllowed_same]
    apply Or.inl
    by_contra hn
    apply (x b).1.2.2 a a' hn
    funext r
    have hr : (r : Fin 1) = 0 := Fin.eq_zero r
    subst r
    exact h
  · rw [wreathAllowed, dite_eq_right hb]
    exact Set.mem_univ _

private def wreathElemOpens (p : IntervalPartitionPoset.{u}) :
    TopologicalSpace.Opens (WreathElemConfig k m) :=
  IntervalPartition.centerPieceOpens (wreathHeight k m) (wreathAllowed k m)
    (wreathHeight_continuous k m) (wreathAllowed_isOpen k m) p

private theorem wreathElemOpens_mono : Monotone (wreathElemOpens k m) :=
  IntervalPartition.centerPieceOpens_mono (wreathHeight k m) (wreathAllowed k m)
    (wreathHeight_continuous k m) (wreathAllowed_isOpen k m)

def wreathCenterOpens (k : ℕ) (A Z : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    TopologicalSpace.Opens (WreathConfig k A Z) :=
  sigmaCover (fun m ↦ wreathElemOpens k m.1) p

theorem wreathCenterOpens_mono (k : ℕ) (A Z : WObj.{u}) :
    Monotone (wreathCenterOpens k A Z) := sigmaCover_mono _ (fun m ↦ wreathElemOpens_mono k m.1)

set_option maxHeartbeats 900000 in
theorem simplicialGeometricWeakEquivalences_wreathCenterAug (k : ℕ) (A Z : WObj.{u}) :
    simplicialGeometricWeakEquivalences
      (openCoverBorelToSmall (wreathCenterOpens k A Z) (wreathCenterOpens_mono k A Z) ≫
        (smallSimplices _).ι) := by
  refine sigmaCover_descent (fun m : ActiveWreathMap A Z ↦ wreathElemOpens k m.1)
    (fun m ↦ wreathElemOpens_mono k m.1) ?_ ?_
  · intro m x
    exact IntervalPartition.centerPiece_covers (wreathHeight k m.1) (wreathAllowed k m.1)
      (wreathHeight_bound k m.1) (wreathAllowed_of_height_eq k m.1) x
  · intro m n s hs
    let D := (SimplexCategory.toTop.{u}.obj ⦋n⦌ : TopCat.{u})
    let : PathConnectedSpace D :=
      Homeomorph.ulift.symm.pathConnectedSpace (X := Convexity.StdSimplex ℝ (Fin (n + 1)))
    let : CompactSpace D := inferInstanceAs (CompactSpace (ULift.{u} (Convexity.StdSimplex ℝ (Fin (n + 1)))))
    let : Nonempty D := inferInstanceAs (Nonempty (SimplexCategory.toTop.{u}.obj ⦋n⦌))
    exact IntervalPartition.centerPiece_cover_contractible (wreathHeight k m.1) (wreathAllowed k m.1)
      (D := D) (wreathHeight_continuous k m.1) (wreathHeight_bound k m.1) s.down.hom s.down.hom.continuous hs

/-- View the interval center tuples as the open restriction of the corresponding
unrestricted center space. -/
def wreathCenterTupleInclusion (p : IntervalPartitionPoset.{u}) :
    (∀ b : idx Z.1, WreathCenterTuplePiece k (InnerLabels m b) p) ≃ₜ ↥(wreathElemOpens k m p) where
  toFun f := ⟨fun b ↦ (((f b).1.1).1, (f b).1.2), by
    let h (i : WreathOuterLabels m) : ((f i.1).1.1.1).1 i.2 0 ∈ p.down.carrier.1 :=
      (f i.1).1.1.2 i.2
    refine ⟨h, ?_⟩
    rintro ⟨b, a⟩ ⟨b', a'⟩ hrel
    classical
    by_cases hb : b = b'
    · subst b'
      rw [wreathAllowed_same]
      by_cases hEq : a = a'
      · exact Or.inl hEq
      · exact Or.inr (fun c i j ↦ (f b).2 a a' c i j hEq hrel)
    · rw [wreathAllowed, dite_eq_right hb]
      exact Set.mem_univ _⟩
  invFun f b :=
    ⟨(⟨(f.1 b).1, fun a ↦ f.2.choose ⟨b, a⟩⟩, (f.1 b).2), by
      intro a a' c i j hne hrel
      have h := f.2.choose_spec ⟨b, a⟩ ⟨b, a'⟩ hrel
      rw [wreathAllowed_same] at h
      exact (h.resolve_left hne) c i j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro b
    have h := continuous_subtype_val.comp (continuous_apply (A := fun b : idx Z.1 ↦
      WreathCenterTuplePiece k (InnerLabels m b) p) b)
    exact (continuous_subtype_val.comp (continuous_fst.comp h)).prodMk (continuous_snd.comp h)
  continuous_invFun := by
    apply continuous_pi
    intro b
    apply Continuous.subtype_mk
    have h := (continuous_apply (A := fun b : idx Z.1 ↦ WreathOutConf k (InnerLabels m b)) b).comp
      (continuous_subtype_val (p := fun x ↦ x ∈ wreathElemOpens k m p))
    exact ((continuous_fst.comp h).subtype_mk _).prodMk (continuous_snd.comp h)

def wreathConfigPieceHomeomorph (k : ℕ) (A Z : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    WreathConfigPiece k A Z p ≃ₜ ↥(wreathCenterOpens k A Z p) := by
  let X (m : ActiveWreathMap A Z) := ↥(wreathElemOpens k m.1 p)
  let e : Sigma X ≃ₜ (Σ m : Subtype (fun _ : ActiveWreathMap A Z ↦ True), X m.1) :=
    { toFun := fun x ↦ ⟨⟨x.1, True.intro⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_sigma fun a ↦ by
        change Continuous (@Sigma.mk (Subtype (fun _ : ActiveWreathMap A Z ↦ True))
          (fun b ↦ X b.1) ⟨a, True.intro⟩)
        exact continuous_sigmaMk
      continuous_invFun := continuous_sigma fun _ ↦ continuous_sigmaMk }
  refine (sigmaStratumHomeomorph (fun m ↦ wreathCenterTupleInclusion k m.1 p)).trans
    (e.trans ((sigmaRestrictedHomeomorph (fun _ : ActiveWreathMap A Z ↦ True)
      (fun m x ↦ x ∈ wreathElemOpens k m.1 p)).symm.trans (Homeomorph.setCongr (show Set.ofPred (fun x : WreathConfig k A Z ↦
        True ∧ x.2 ∈ wreathElemOpens k x.1.1 p) =
        (wreathCenterOpens k A Z p : Set (WreathConfig k A Z)) from
      Set.ext fun _ ↦ ⟨And.right, fun h ↦ ⟨True.intro, h⟩⟩))))


end
end WreathCenterCoverSection

section WreathObjectDescentSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Opposite SSet
open ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
open HigherToposTheory.BisimplicialDiagonal



noncomputable section


variable (k : ℕ) (A Z : WObj.{u})

private abbrev WreathRectShape (m : WMap A Z) :=
  (∀ b : idx Z.1, Rect 1 (fiber m.1 b)) ×
  (∀ (b : idx Z.1) (a : fiber m.1 b) (c : idx (Z.2 b)), Rect k (InnerLabels m b a c))

private def wreathRectValueToStrata :
    WreathRectValue k A Z ≃ₜ (Σ m : ActiveWreathMap A Z, WreathRectShape k A Z m.1) :=
  (Homeomorph.setCongr (show
      Set.ofPred (fun f : WHomType k A Z ↦
        f.1.1.toFun ⁻¹' {none} = {none} ∧ (totalMap f).toFun ⁻¹' {none} = {none}) =
      Set.ofPred (fun f : WHomType k A Z ↦
        (f.1.1.toFun ⁻¹' {none} = {none} ∧ (totalMap f).toFun ⁻¹' {none} = {none}) ∧ True) from
      Set.ext fun _ ↦ ⟨fun h ↦ ⟨h, True.intro⟩, And.left⟩)).trans
    ((sigmaRestrictedHomeomorph (fun m : WMap A Z ↦
      m.1.toFun ⁻¹' {none} = {none} ∧ (totalMapOf m).toFun ⁻¹' {none} = {none}) (fun _ _ ↦ True)).trans
      (sigmaStratumHomeomorph fun _ ↦
        { toEquiv := Equiv.subtypeUnivEquiv (fun _ ↦ True.intro)
          continuous_toFun := continuous_subtype_val
          continuous_invFun := continuous_id.subtype_mk _ }))

private def wreathRectShapeToOutputs (m : WMap A Z) :
    WreathRectShape k A Z m ≃ₜ
      (∀ b : idx Z.1, Rect 1 (fiber m.1 b) ×
        (∀ (a : fiber m.1 b) (c : idx (Z.2 b)), Rect k (InnerLabels m b a c))) where
  toFun f b := (f.1 b, f.2 b)
  invFun f := (fun b ↦ (f b).1, fun b ↦ (f b).2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun b ↦
    ((continuous_apply b).comp continuous_fst).prodMk ((continuous_apply b).comp continuous_snd)
  continuous_invFun := (continuous_pi fun b ↦ continuous_fst.comp (continuous_apply b)).prodMk
    (continuous_pi fun b ↦ continuous_snd.comp (continuous_apply b))

private def wreathAmbientCenterEquiv : WreathRectValue k A Z ≃ₕ WreathConfig k A Z :=
  (wreathRectValueToStrata k A Z).toHomotopyEquiv.trans
    (sigmaCenterEquiv fun m ↦ (wreathRectShapeToOutputs k A Z m.1).toHomotopyEquiv.trans
      (HomotopyEquiv.piCongrRight fun b ↦
        (unpuncturedRectCenter_homotopyEquiv 1 (fiber m.1.1 b)).choose.prodCongr
          (HomotopyEquiv.piCongrRight fun a ↦ HomotopyEquiv.piCongrRight fun c ↦
            (unpuncturedRectCenter_homotopyEquiv k (InnerLabels m.1 b a c)).choose)))

private def wreathPieceCenterEquiv (p : IntervalPartitionPoset.{u}) :
    WreathRectPiece k A Z p ≃ₕ ↥(wreathCenterOpens k A Z p) :=
  (wreathRectPieceCenter_homotopyEquiv k A Z p).choose.trans
    (wreathConfigPieceHomeomorph k A Z p).toHomotopyEquiv

private theorem wreathAmbientCenterEquiv_shape (f : WreathRectValue k A Z) :
    (wreathAmbientCenterEquiv k A Z f).1.1 = f.1.1 := rfl

private theorem wreathAmbientCenterEquiv_outer (f : WreathRectValue k A Z) (b : idx Z.1)
    (a : fiber (wreathAmbientCenterEquiv k A Z f).1.1.1 b) (r : Fin 1) :
    ((wreathAmbientCenterEquiv k A Z f).2 b).1.1 a r = ((f.1.2.1 b).1 a r).2 :=
  (unpuncturedRectCenter_homotopyEquiv 1 _).choose_spec (f.1.2.1 b) a r

private theorem wreathAmbientCenterEquiv_inner (f : WreathRectValue k A Z) (b : idx Z.1)
    (a : fiber (wreathAmbientCenterEquiv k A Z f).1.1.1 b) (c : idx (Z.2 b))
    (i : InnerLabels (wreathAmbientCenterEquiv k A Z f).1.1 b a c) (r : Fin k) :
    (((wreathAmbientCenterEquiv k A Z f).2 b).2 a c).1 i r = ((f.1.2.2 b a c).1 i r).2 :=
  (unpuncturedRectCenter_homotopyEquiv k _).choose_spec (f.1.2.2 b a c) i r

private theorem wreathPieceCenterEquiv_shape (p : IntervalPartitionPoset.{u}) (f : WreathRectPiece k A Z p) :
    (wreathPieceCenterEquiv k A Z p f).1.1.1 = f.1.1 :=
  (wreathRectPieceCenter_homotopyEquiv k A Z p).choose_spec.choose f

private theorem wreathPieceCenterEquiv_outer (p : IntervalPartitionPoset.{u}) (f : WreathRectPiece k A Z p) (b : idx Z.1)
    (a : fiber (wreathPieceCenterEquiv k A Z p f).1.1.1.1 b) (r : Fin 1) :
    ((wreathPieceCenterEquiv k A Z p f).1.2 b).1.1 a r =
      ((f.1.2.1 b).1 (transportOuterWreathLabel (wreathPieceCenterEquiv_shape k A Z p f) a) r).2 :=
  (wreathRectPieceCenter_homotopyEquiv k A Z p).choose_spec.choose_spec.1 f b a r

private theorem wreathPieceCenterEquiv_inner (p : IntervalPartitionPoset.{u}) (f : WreathRectPiece k A Z p) (b : idx Z.1)
    (a : fiber (wreathPieceCenterEquiv k A Z p f).1.1.1.1 b) (c : idx (Z.2 b))
    (i : InnerLabels (wreathPieceCenterEquiv k A Z p f).1.1.1 b a c) (r : Fin k) :
    (((wreathPieceCenterEquiv k A Z p f).1.2 b).2 a c).1 i r =
      ((f.1.2.2 b (transportOuterWreathLabel (wreathPieceCenterEquiv_shape k A Z p f) a) c).1
        (transportInnerWreathLabel (wreathPieceCenterEquiv_shape k A Z p f) i) r).2 :=
  (wreathRectPieceCenter_homotopyEquiv k A Z p).choose_spec.choose_spec.2 f b a c i r

private theorem wreathConfig_ext {f g : WreathConfig k A Z}
    (e : f.1.1 = g.1.1)
    (h₀ : ∀ b (a : fiber f.1.1.1 b) r, (f.2 b).1.1 a r =
      (g.2 b).1.1 (transportOuterWreathLabel e a) r)
    (h₁ : ∀ b (a : fiber f.1.1.1 b) c (i : InnerLabels f.1.1 b a c) r, ((f.2 b).2 a c).1 i r =
      ((g.2 b).2 (transportOuterWreathLabel e a) c).1 (transportInnerWreathLabel e i) r) :
    f = g := by
  rcases f with ⟨⟨m, hm⟩, f⟩
  rcases g with ⟨⟨n, hn⟩, g⟩
  change m = n at e
  subst n
  congr 1
  funext b
  apply Prod.ext
  · apply Subtype.ext
    funext a r
    exact h₀ b a r
  · funext a c
    apply Subtype.ext
    funext i r
    exact h₁ b a c i r

def wreathRectPieceTopDiagram : IntervalPartitionPoset.{u} ⥤ TopCat.{u} where
  obj p := TopCat.of (WreathRectPiece k A Z p)
  map f := TopCat.ofHom
    ⟨fun x ↦ ⟨x.1, x.2.1, wreathIntervalRestriction_mono (leOfHom f) x.2.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def wreathRectTopAug :
    wreathRectPieceTopDiagram k A Z ⟶ (Functor.const IntervalPartitionPoset.{u}).obj (TopCat.of (WreathRectValue k A Z)) where
  app _ := TopCat.ofHom ⟨fun x ↦ ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  naturality _ _ _ := rfl

set_option maxHeartbeats 950000 in
private def wreathCenterTransformation :
    wreathRectPieceTopDiagram k A Z ⟶
      openPieceDiagram (wreathCenterOpens k A Z) (wreathCenterOpens_mono k A Z) where
  app p := TopCat.ofHom (wreathPieceCenterEquiv k A Z p).toFun
  naturality p q h := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    let f : WreathRectPiece k A Z p := x
    let g : WreathRectPiece k A Z q := ⟨f.1, f.2.1, wreathIntervalRestriction_mono (leOfHom h) f.2.2⟩
    change (wreathPieceCenterEquiv k A Z q g).1 = (wreathPieceCenterEquiv k A Z p f).1
    refine wreathConfig_ext k A Z ((wreathPieceCenterEquiv_shape k A Z q g).trans
      (wreathPieceCenterEquiv_shape k A Z p f).symm) ?_ ?_
    · intro b a r
      refine (wreathPieceCenterEquiv_outer k A Z q g b a r).trans ?_
      symm
      exact wreathPieceCenterEquiv_outer k A Z p f b _ r
    · intro b a c i r
      refine (wreathPieceCenterEquiv_inner k A Z q g b a c i r).trans ?_
      symm
      exact wreathPieceCenterEquiv_inner k A Z p f b _ c _ r

def wreathRectSingularAug :
    wreathRectPieceTopDiagram k A Z ⋙ TopCat.toSSet ⟶
      (Functor.const IntervalPartitionPoset.{u}).obj (TopCat.toSSet.obj (TopCat.of (WreathRectValue k A Z))) where
  app p := TopCat.toSSet.map ((wreathRectTopAug k A Z).app p)
  naturality p q f := by
    rw [Functor.comp_map, ← TopCat.toSSet.map_comp, Functor.const_obj_map]
    erw [Category.comp_id]
    rfl

set_option maxHeartbeats 950000 in
theorem simplicialGeometricWeakEquivalences_wreathRectAug :
    simplicialGeometricWeakEquivalences (diagonal.map (posetReplacementAug (wreathRectSingularAug k A Z))) := by
  let e := Functor.whiskerRight (wreathCenterTransformation k A Z) TopCat.toSSet
  let e₀ := TopCat.toSSet.map (TopCat.ofHom (wreathAmbientCenterEquiv k A Z).toFun)
  let a := wreathRectSingularAug k A Z
  let b := openPieceSingularAug (wreathCenterOpens k A Z) (wreathCenterOpens_mono k A Z)
  refine simplicialGeometricWeakEquivalences_posetDiagonalAug_of_comparison e e₀ a b ?_ ?_ ?_ ?_
  · intro p
    change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro f
    let g : WreathRectValue k A Z := (wreathRectTopAug k A Z).app p f
    change wreathAmbientCenterEquiv k A Z g = (wreathPieceCenterEquiv k A Z p f).1
    refine wreathConfig_ext k A Z ((wreathAmbientCenterEquiv_shape k A Z g).trans
      (wreathPieceCenterEquiv_shape k A Z p f).symm) ?_ ?_
    · intro b a r
      refine (wreathAmbientCenterEquiv_outer k A Z g b a r).trans ?_
      symm
      exact wreathPieceCenterEquiv_outer k A Z p f b _ r
    · intro b a c i r
      refine (wreathAmbientCenterEquiv_inner k A Z g b a c i r).trans ?_
      symm
      exact wreathPieceCenterEquiv_inner k A Z p f b _ c _ r
  · exact fun p ↦ simplicialGeometricWeakEquivalences_toSSet_of_homotopyEquiv (wreathPieceCenterEquiv k A Z p)
  · exact simplicialGeometricWeakEquivalences_toSSet_of_homotopyEquiv (wreathAmbientCenterEquiv k A Z)
  · dsimp only [b]
    rw [openPieceSingularAug_diagonal]
    exact simplicialGeometricWeakEquivalences_wreathCenterAug k A Z


end
end WreathObjectDescentSection

section WreathPresheafDescentSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Opposite SSet
open HigherAlgebra.SimplicialCategory
open HASpec.WreathOvercategoryEquivSpec
open HigherToposTheory.BisimplicialDiagonal



noncomputable section

private local instance : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

def wreathTopPresheafDiagram (k n : ℕ) :
    TopPresheafDiagram (P := IntervalPartitionPoset.{u}) (C := W₀.{u} k) where
  obj := wreathIntervalPresheaf k n
  map := wreathIntervalPresheaf_transition k n
  map_id _ _ := cgHom_ext fun _ ↦ rfl
  map_comp _ _ _ := cgHom_ext fun _ ↦ rfl

def wreathTopPresheafAug (k n : ℕ) :
    TopPresheafDiagramAug (wreathTopPresheafDiagram.{u} k n) (wreathPresheaf k n) where
  app := wreathIntervalPresheaf_inclusion k n
  naturality _ _ := cgHom_ext fun _ ↦ rfl

private abbrev wreathValuePred (k : ℕ) (A Z : WObj.{u}) :
    Set (WHomSpace k A Z).obj :=
  Set.ofPred fun f ↦ f.1.1.toFun ⁻¹' {none} = {none} ∧ (totalMap f).toFun ⁻¹' {none} = {none}

private abbrev wreathPiecePred (k : ℕ) (A Z : WObj.{u}) (p : IntervalPartitionPoset.{u}) :
    Set (WHomSpace k A Z).obj :=
  Set.ofPred fun f ↦ (f.1.1.toFun ⁻¹' {none} = {none} ∧ (totalMap f).toFun ⁻¹' {none} = {none}) ∧
    wreathIntervalRestriction p f

private def wreathPointToOrdinary (k n : ℕ) (A : WObj.{u}) :
    topPresheafPointDiagram (wreathTopPresheafDiagram k n) A ⟶
      wreathRectPieceTopDiagram k A (wreathApex n) ⋙ TopCat.toSSet where
  app p := (cgSubspaceSingularIso (WHomSpace k A (wreathApex n))
    (wreathPiecePred k A (wreathApex n) p)).hom
  naturality p q f := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro σ
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    change ((cgSubspaceSingularIso _ _).hom.app n ((cgSingular.map _).app n σ)).down.hom t =
      ⟨((cgSubspaceSingularIso _ _).hom.app n σ).down.hom t |>.1, _⟩
    erw [cgSubspaceSingularIso_apply, singEval_map, cgSubspaceSingularIso_apply]; rfl

theorem simplicialGeometricWeakEquivalences_wreathPresheafPointAug (k n : ℕ) (A : WObj.{u}) :
    simplicialGeometricWeakEquivalences (diagonal.map
      (posetReplacementAug (topPresheafPointAug (wreathTopPresheafDiagram k n)
        (wreathTopPresheafAug k n) A))) := by
  let e := wreathPointToOrdinary k n A
  let e₀ := (cgSubspaceSingularIso (WHomSpace k A (wreathApex n))
    (wreathValuePred k A (wreathApex n))).hom
  let a := topPresheafPointAug (wreathTopPresheafDiagram k n) (wreathTopPresheafAug k n) A
  refine simplicialGeometricWeakEquivalences_posetDiagonalAug_of_comparison
    e e₀ a (wreathRectSingularAug k A (wreathApex n)) ?_ ?_ ?_
      (simplicialGeometricWeakEquivalences_wreathRectAug k A (wreathApex n))
  · intro p
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro σ
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    change ((cgSubspaceSingularIso _ _).hom.app n ((cgSingular.map _).app n σ)).down.hom t =
      ⟨((cgSubspaceSingularIso _ _).hom.app n σ).down.hom t |>.1, _⟩
    erw [cgSubspaceSingularIso_apply, singEval_map, cgSubspaceSingularIso_apply]; rfl
  · intro p
    exact simplicialGeometricWeakEquivalences.of_isIso
      (cgSubspaceSingularIso (WHomSpace k A (wreathApex n)) (wreathPiecePred k A (wreathApex n) p)).hom
  · exact simplicialGeometricWeakEquivalences.of_isIso e₀


end
end WreathPresheafDescentSection

section CubesCenterCoverSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Opposite SSet
open HASpec.WreathOvercategoryEquivSpec
open scoped Simplicial



noncomputable section

variable {M N : FinitePointed.{u}} (k : ℕ) (α : M ⟶ N)

private abbrev OutputCenters := ∀ b : idx N, CubeCenter k (fiber α b)
private abbrev OutputLabels := Σ b : idx N, fiber α b

private def height (i : OutputLabels α) (x : OutputCenters k α) : ℝ := (x i.1).1 i.2 0

private def horizontal (i : OutputLabels α) (x : OutputCenters k α) : idx N × (Fin k → ℝ) :=
  (i.1, fun r ↦ (x i.1).1 i.2 r.succ)

private def allowed (i j : OutputLabels α) : Set (OutputCenters k α) :=
  Set.ofPred fun x ↦ i = j ∨ horizontal k α i x ≠ horizontal k α j x

private theorem height_continuous (i : OutputLabels α) : Continuous (height k α i) :=
  (continuous_apply (0 : Fin (k + 1))).comp
    ((continuous_apply i.2).comp (continuous_subtype_val.comp (continuous_apply i.1)))

private theorem horizontal_continuous (i : OutputLabels α) :
    Continuous (fun x ↦ (horizontal k α i x).2) :=
  continuous_pi fun r ↦ (continuous_apply r.succ).comp
    ((continuous_apply i.2).comp (continuous_subtype_val.comp (continuous_apply i.1)))

private theorem allowed_isOpen (i j : OutputLabels α) : IsOpen (allowed k α i j) := by
  classical
  by_cases h : i = j
  · have e : allowed k α i j = Set.univ :=
      Set.ext fun _ ↦ iff_of_true (Or.inl h) (Set.mem_univ _)
    rw [e]
    exact isOpen_univ
  by_cases h' : i.1 = j.1
  · have e : allowed k α i j = Set.ofPred (fun x ↦
        (horizontal k α i x).2 ≠ (horizontal k α j x).2) := by
      ext x
      constructor
      · intro hx he
        exact (hx.resolve_left h) (Prod.ext h' he)
      · exact fun hx ↦ Or.inr fun he ↦ hx (congrArg Prod.snd he)
    rw [e]
    exact isOpen_ne_fun (horizontal_continuous k α i) (horizontal_continuous k α j)
  · have e : allowed k α i j = Set.univ :=
      Set.ext fun _ ↦ iff_of_true (Or.inr fun he ↦ h' (congrArg Prod.fst he)) (Set.mem_univ _)
    rw [e]
    exact isOpen_univ

private theorem height_bound (i : OutputLabels α) (x : OutputCenters k α) :
    height k α i x ∈ Set.Ioo (-1 : ℝ) 1 := (x i.1).2.1 i.2 0

private theorem allowed_of_height_eq (i j : OutputLabels α) (x : OutputCenters k α)
    (h : height k α i x = height k α j x) : x ∈ allowed k α i j := by
  classical
  by_cases e : i = j
  · exact Or.inl e
  right
  intro he
  rcases i with ⟨b, i⟩
  rcases j with ⟨b', j⟩
  have e' : b = b' := congrArg Prod.fst he
  subst b'
  apply (x b).2.2 i j (fun hij ↦ e (congrArg (Sigma.mk b) hij))
  funext r
  cases r using Fin.cases with
  | zero => exact h
  | succ r => exact congrFun (congrArg Prod.snd he) r

private theorem centerPiece_by_output (p : IntervalPartitionPoset.{u}) (x : OutputCenters k α) :
    x ∈ IntervalPartition.centerPiece p (height k α) (allowed k α) ↔
      ∀ b, x b ∈ IntervalPartition.centerPiece p cubeCenterHeight cubeCenterAllowed := by
  constructor
  · rintro ⟨h, hrel⟩ b
    refine ⟨fun i ↦ h ⟨b, i⟩, ?_⟩
    intro i j hr
    rcases hrel ⟨b, i⟩ ⟨b, j⟩ hr with he | hn
    · exact Or.inl (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
    · exact Or.inr (fun hEq ↦ hn (Prod.ext rfl hEq))
  · intro hx
    let h (i : OutputLabels α) := (hx i.1).choose i.2
    refine ⟨h, ?_⟩
    rintro ⟨b, i⟩ ⟨b', j⟩ hr
    by_cases hne : b = b'
    · subst b'
      rcases (hx b).choose_spec i j hr with he | hn
      · exact Or.inl (congrArg (Sigma.mk b) he)
      · exact Or.inr (fun he ↦ hn (congrArg Prod.snd he))
    · exact Or.inr (fun he ↦ hne (congrArg Prod.fst he))

private def cubesOutputCenterOpens (p : IntervalPartitionPoset.{u}) :
    TopologicalSpace.Opens (OutputCenters k α) :=
  IntervalPartition.centerPieceOpens (height k α) (allowed k α)
    (height_continuous k α) (allowed_isOpen k α) p

private theorem cubesOutputCenterOpens_mono : Monotone (cubesOutputCenterOpens k α) :=
  IntervalPartition.centerPieceOpens_mono (height k α) (allowed k α)
    (height_continuous k α) (allowed_isOpen k α)

def cubesCenterOpens (M N : FinitePointed.{u}) (p : IntervalPartitionPoset.{u}) :
    TopologicalSpace.Opens (CubesConfig k M N) :=
  sigmaCover (fun a ↦ cubesOutputCenterOpens k a.1) p

theorem cubesCenterOpens_mono (M N : FinitePointed.{u}) : Monotone (cubesCenterOpens k M N) :=
  sigmaCover_mono _ fun a ↦ cubesOutputCenterOpens_mono k a.1

private def sigmaTrueHomeomorph' {A : Type u} {X : A → Type u} [∀ a, TopologicalSpace (X a)] :
    (Σ a : A, X a) ≃ₜ (Σ a : Subtype (fun _ : A ↦ True), X a.1) where
  toFun x := ⟨⟨x.1, True.intro⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun a ↦
    by
      change Continuous (@Sigma.mk (Subtype (fun _ : A ↦ True)) (fun a ↦ X a.1) ⟨a, True.intro⟩)
      exact continuous_sigmaMk
  continuous_invFun := continuous_sigma fun _ ↦ continuous_sigmaMk

def cubesConfigPieceHomeomorph (M N : FinitePointed.{u}) (p : IntervalPartitionPoset.{u}) :
    CubesConfigPiece k M N p ≃ₜ ↥(cubesCenterOpens k M N p) :=
  (sigmaStratumHomeomorph fun a ↦
    (piRestrictedHomeomorph (fun _ f ↦
      f ∈ IntervalPartition.centerPiece p cubeCenterHeight cubeCenterAllowed)).symm.trans
      (Homeomorph.setCongr (show
        Set.ofPred (fun x : OutputCenters k a.1 ↦
          ∀ b, x b ∈ IntervalPartition.centerPiece p cubeCenterHeight cubeCenterAllowed) =
        (cubesOutputCenterOpens k a.1 p : Set (OutputCenters k a.1)) from
        Set.ext fun x ↦ (centerPiece_by_output k a.1 p x).symm))).trans
    (sigmaTrueHomeomorph'.trans ((sigmaRestrictedHomeomorph
      (fun _ : {α : M ⟶ N // α.toFun ⁻¹' {none} = {none}} ↦ True)
      (fun a x ↦ x ∈ cubesOutputCenterOpens k a.1 p)).symm.trans
      (Homeomorph.setCongr (show Set.ofPred (fun x : CubesConfig k M N ↦
        True ∧ x.2 ∈ cubesOutputCenterOpens k x.1.1 p) =
        (cubesCenterOpens k M N p : Set (CubesConfig k M N)) from
        Set.ext fun _ ↦ ⟨And.right, fun h ↦ ⟨True.intro, h⟩⟩))))

set_option maxHeartbeats 900000 in
theorem simplicialGeometricWeakEquivalences_cubesCenterAug (M N : FinitePointed.{u}) :
    simplicialGeometricWeakEquivalences
      (openCoverBorelToSmall (cubesCenterOpens k M N) (cubesCenterOpens_mono k M N) ≫
        (smallSimplices _).ι) := by
  refine sigmaCover_descent
    (fun a : {α : M ⟶ N // α.toFun ⁻¹' {none} = {none}} ↦ cubesOutputCenterOpens k a.1)
    (fun a ↦ cubesOutputCenterOpens_mono k a.1) ?_ ?_
  · intro a x
    exact IntervalPartition.centerPiece_covers (height k a.1) (allowed k a.1)
      (height_bound k a.1) (allowed_of_height_eq k a.1) x
  · intro a n s hs
    let D := (SimplexCategory.toTop.{u}.obj ⦋n⦌ : TopCat.{u})
    let : PathConnectedSpace D :=
      Homeomorph.ulift.symm.pathConnectedSpace (X := Convexity.StdSimplex ℝ (Fin (n + 1)))
    let : CompactSpace D := inferInstanceAs (CompactSpace (ULift.{u} (Convexity.StdSimplex ℝ (Fin (n + 1)))))
    let : Nonempty D := inferInstanceAs (Nonempty (SimplexCategory.toTop.{u}.obj ⦋n⦌))
    exact IntervalPartition.centerPiece_cover_contractible (height k a.1) (allowed k a.1)
      (D := D) (height_continuous k a.1) (height_bound k a.1)
      s.down.hom s.down.hom.continuous hs


end
end CubesCenterCoverSection

section CubesObjectDescentSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Limits Opposite SSet
open ContinuousMap
open HASpec.WreathOvercategoryEquivSpec
open HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial



noncomputable section


variable (k : ℕ) (M N : FinitePointed.{u})

private def cubesRectValueToStrata :
    CubesRectValue k M N ≃ₜ
      (Σ a : {α : M ⟶ N // α.toFun ⁻¹' {none} = {none}}, ∀ b, Rect (k + 1) (fiber a.1 b)) :=
  (Homeomorph.setCongr (show
      Set.ofPred (fun f : HomType (k + 1) M N ↦ f.1.toFun ⁻¹' {none} = {none}) =
      Set.ofPred (fun f : HomType (k + 1) M N ↦ f.1.toFun ⁻¹' {none} = {none} ∧ True) from
      Set.ext fun _ ↦ ⟨fun h ↦ ⟨h, True.intro⟩, And.left⟩)).trans
    ((sigmaRestrictedHomeomorph (fun α : M ⟶ N ↦ α.toFun ⁻¹' {none} = {none}) (fun _ _ ↦ True)).trans
      (sigmaStratumHomeomorph fun _ ↦
        { toEquiv := Equiv.subtypeUnivEquiv (fun _ ↦ True.intro)
          continuous_toFun := continuous_subtype_val
          continuous_invFun := continuous_id.subtype_mk _ }))

private def cubesAmbientCenterEquiv : CubesRectValue k M N ≃ₕ CubesConfig k M N :=
  (cubesRectValueToStrata k M N).toHomotopyEquiv.trans
    (sigmaCenterEquiv fun a ↦ HomotopyEquiv.piCongrRight fun b ↦
      (unpuncturedRectCenter_homotopyEquiv (k + 1) (fiber a.1 b)).choose)

private def cubesPieceCenterEquiv (p : IntervalPartitionPoset.{u}) :
    CubesRectPiece k M N p ≃ₕ ↥(cubesCenterOpens k M N p) :=
  (cubesRectPieceCenter_homotopyEquiv k M N p).choose.trans
    (cubesConfigPieceHomeomorph k M N p).toHomotopyEquiv

private theorem cubesAmbientCenterEquiv_shape (f : CubesRectValue k M N) :
    (cubesAmbientCenterEquiv k M N f).1.1 = f.1.1 := rfl

private theorem cubesAmbientCenterEquiv_coord (f : CubesRectValue k M N) (b : idx N)
    (i : fiber (cubesAmbientCenterEquiv k M N f).1.1 b) (r : Fin (k + 1)) :
    ((cubesAmbientCenterEquiv k M N f).2 b).1 i r = ((f.1.2 b).1 i r).2 :=
  (unpuncturedRectCenter_homotopyEquiv (k + 1) _).choose_spec (f.1.2 b) i r

private theorem cubesPieceCenterEquiv_shape (p : IntervalPartitionPoset.{u}) (f : CubesRectPiece k M N p) :
    (cubesPieceCenterEquiv k M N p f).1.1.1 = f.1.1 :=
  (cubesRectPieceCenter_homotopyEquiv k M N p).choose_spec.choose f

private theorem cubesPieceCenterEquiv_coord (p : IntervalPartitionPoset.{u}) (f : CubesRectPiece k M N p) (b : idx N)
    (i : fiber (cubesPieceCenterEquiv k M N p f).1.1.1 b) (r : Fin (k + 1)) :
    (((cubesPieceCenterEquiv k M N p f).1.2 b).1 i r) =
      ((f.1.2 b).1 ⟨i.1, by rw [← cubesPieceCenterEquiv_shape k M N p f]; exact i.2⟩ r).2 :=
  (cubesRectPieceCenter_homotopyEquiv k M N p).choose_spec.choose_spec f b i r

private theorem cubesConfig_ext {f g : CubesConfig k M N}
    (e : f.1.1 = g.1.1)
    (h : ∀ b (i : fiber f.1.1 b) r, (f.2 b).1 i r = (g.2 b).1 ⟨i.1, by rw [← e]; exact i.2⟩ r) :
    f = g := by
  rcases f with ⟨⟨a, ha⟩, f⟩
  rcases g with ⟨⟨b, hb⟩, g⟩
  change a = b at e
  subst b
  congr 1
  funext c
  apply Subtype.ext
  funext i d
  exact h c i d

def cubesRectPieceTopDiagram : IntervalPartitionPoset.{u} ⥤ TopCat.{u} where
  obj p := TopCat.of (CubesRectPiece k M N p)
  map f := TopCat.ofHom
    ⟨fun x ↦ ⟨x.1, x.2.1, cubesIntervalRestriction_mono (leOfHom f) x.2.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def cubesRectTopAug :
    cubesRectPieceTopDiagram k M N ⟶ (Functor.const IntervalPartitionPoset.{u}).obj (TopCat.of (CubesRectValue k M N)) where
  app _ := TopCat.ofHom
    ⟨fun x ↦ ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  naturality _ _ _ := rfl

private def cubesCenterTransformation :
    cubesRectPieceTopDiagram k M N ⟶
      openPieceDiagram (cubesCenterOpens k M N) (cubesCenterOpens_mono k M N) where
  app p := TopCat.ofHom (cubesPieceCenterEquiv k M N p).toFun
  naturality p q h := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    let f : CubesRectPiece k M N p := x
    let g : CubesRectPiece k M N q := ((cubesRectPieceTopDiagram k M N).map h) x
    change (cubesPieceCenterEquiv k M N q g).1 = (cubesPieceCenterEquiv k M N p f).1
    refine cubesConfig_ext k M N ((cubesPieceCenterEquiv_shape k M N q g).trans
      (cubesPieceCenterEquiv_shape k M N p f).symm) ?_
    intro b i r
    rw [cubesPieceCenterEquiv_coord, cubesPieceCenterEquiv_coord]
    rfl

def cubesRectSingularAug :
    cubesRectPieceTopDiagram k M N ⋙ TopCat.toSSet ⟶
      (Functor.const IntervalPartitionPoset.{u}).obj (TopCat.toSSet.obj (TopCat.of (CubesRectValue k M N))) where
  app p := TopCat.toSSet.map ((cubesRectTopAug k M N).app p)
  naturality p q f := by
    rw [Functor.comp_map, ← TopCat.toSSet.map_comp, Functor.const_obj_map]
    erw [Category.comp_id]
    rfl

theorem simplicialGeometricWeakEquivalences_cubesRectAug :
    simplicialGeometricWeakEquivalences (diagonal.map (posetReplacementAug (cubesRectSingularAug k M N))) := by
  let e := Functor.whiskerRight (cubesCenterTransformation k M N) TopCat.toSSet
  let e₀ := TopCat.toSSet.map (TopCat.ofHom (cubesAmbientCenterEquiv k M N).toFun)
  let a := cubesRectSingularAug k M N
  let b := openPieceSingularAug (cubesCenterOpens k M N) (cubesCenterOpens_mono k M N)
  refine simplicialGeometricWeakEquivalences_posetDiagonalAug_of_comparison e e₀ a b ?_ ?_ ?_ ?_
  · intro p
    change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro f
    let g : CubesRectValue k M N := (cubesRectTopAug k M N).app p f
    change cubesAmbientCenterEquiv k M N g = (cubesPieceCenterEquiv k M N p f).1
    refine cubesConfig_ext k M N ((cubesAmbientCenterEquiv_shape k M N g).trans
      (cubesPieceCenterEquiv_shape k M N p f).symm) ?_
    intro b i r
    refine (cubesAmbientCenterEquiv_coord k M N g b i r).trans ?_
    symm
    exact cubesPieceCenterEquiv_coord k M N p f b _ r
  · exact fun p ↦ simplicialGeometricWeakEquivalences_toSSet_of_homotopyEquiv
      (cubesPieceCenterEquiv k M N p)
  · exact simplicialGeometricWeakEquivalences_toSSet_of_homotopyEquiv (cubesAmbientCenterEquiv k M N)
  · dsimp only [b]
    rw [openPieceSingularAug_diagonal]
    exact simplicialGeometricWeakEquivalences_cubesCenterAug k M N


end
end CubesObjectDescentSection

section CubesPresheafDescentSection

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Opposite SSet
open HigherAlgebra.SimplicialCategory
open HASpec.WreathOvercategoryEquivSpec
open HigherToposTheory.BisimplicialDiagonal



noncomputable section

private local instance : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

def cubesTopPresheafDiagram (k : ℕ) (Z : tE.{u} (k + 1)) :
    TopPresheafDiagram (P := IntervalPartitionPoset.{u}) (C := E₀.{u} (k + 1)) where
  obj := cubesIntervalPresheaf Z
  map := cubesIntervalPresheaf_transition Z
  map_id _ _ := cgHom_ext fun _ ↦ rfl
  map_comp _ _ _ := cgHom_ext fun _ ↦ rfl

def cubesTopPresheafAug (k : ℕ) (Z : tE.{u} (k + 1)) :
    TopPresheafDiagramAug (cubesTopPresheafDiagram k Z) (cubesPresheaf (k + 1) Z) where
  app := cubesIntervalPresheaf_inclusion Z
  naturality _ _ := cgHom_ext fun _ ↦ rfl

private abbrev cubesValuePred (k : ℕ) (M N : FinitePointed.{u}) :
    Set (HomSpace (k + 1) M N).obj :=
  Set.ofPred fun f ↦ f.1.toFun ⁻¹' {none} = {none}

private abbrev cubesPiecePred (k : ℕ) (M N : FinitePointed.{u}) (p : IntervalPartitionPoset.{u}) :
    Set (HomSpace (k + 1) M N).obj :=
  Set.ofPred fun f ↦ f.1.toFun ⁻¹' {none} = {none} ∧ cubesIntervalRestriction p f

private def cubesPointToOrdinary (k : ℕ) (M N : FinitePointed.{u}) :
    topPresheafPointDiagram (cubesTopPresheafDiagram k N) M ⟶
      cubesRectPieceTopDiagram k M N ⋙ TopCat.toSSet where
  app p := (cgSubspaceSingularIso (HomSpace (k + 1) M N) (cubesPiecePred k M N p)).hom
  naturality p q f := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro σ
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    change ((cgSubspaceSingularIso _ _).hom.app n ((cgSingular.map _).app n σ)).down.hom t =
      ⟨((cgSubspaceSingularIso _ _).hom.app n σ).down.hom t |>.1, _⟩
    erw [cgSubspaceSingularIso_apply, singEval_map, cgSubspaceSingularIso_apply]; rfl

theorem simplicialGeometricWeakEquivalences_cubesPresheafPointAug (k : ℕ) (M N : FinitePointed.{u}) :
    simplicialGeometricWeakEquivalences (diagonal.map
      (posetReplacementAug (topPresheafPointAug (cubesTopPresheafDiagram k N)
        (cubesTopPresheafAug k N) M))) := by
  let e := cubesPointToOrdinary k M N
  let e₀ := (cgSubspaceSingularIso (HomSpace (k + 1) M N) (cubesValuePred k M N)).hom
  let a := topPresheafPointAug (cubesTopPresheafDiagram k N) (cubesTopPresheafAug k N) M
  refine simplicialGeometricWeakEquivalences_posetDiagonalAug_of_comparison
    e e₀ a (cubesRectSingularAug k M N) ?_ ?_ ?_ (simplicialGeometricWeakEquivalences_cubesRectAug k M N)
  · intro p
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro σ
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    change ((cgSubspaceSingularIso _ _).hom.app n ((cgSingular.map _).app n σ)).down.hom t =
      ⟨((cgSubspaceSingularIso _ _).hom.app n σ).down.hom t |>.1, _⟩
    erw [cgSubspaceSingularIso_apply, singEval_map, cgSubspaceSingularIso_apply]; rfl
  · intro p
    exact simplicialGeometricWeakEquivalences.of_isIso
      (cgSubspaceSingularIso (HomSpace (k + 1) M N) (cubesPiecePred k M N p)).hom
  · exact simplicialGeometricWeakEquivalences.of_isIso e₀


end
end CubesPresheafDescentSection

section AcceptedSliceSection

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory (CompactlyGeneratedWeakHausdorff SmallSimplicialCategory
  TopologicalCategory cgHom coherentNerveVertexEquiv compactGeneration_refines
  discreteTopologicalNerveIso isWeakHausdorff_of_t2 nerveEdge
  simplicialGeometricWeakEquivalences simplicialOvercategory
  simplicialOvercategoryProjection simplicialOvercategoryStdHomEquiv singularEnrichment
  topologicalNerve topologicalNerveMap)
open HigherToposTheory.TopologicalCategory (discreteTopologicalCategory)
open LeanFormalizations.Quasicategories (simplicialJoinStdIso)
open scoped Simplicial



open HASpec.WreathOvercategoryEquivSpec

noncomputable section

structure AcceptedSliceData where
  source : SSet.{u}
  target : SSet.{u}
  ambientTarget : SSet.{u}
  intoAmbient : source ⟶ ambientTarget
  forgetRestriction : target ⟶ ambientTarget

def acceptedData (k n : ℕ) : AcceptedSliceData.{u} :=
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let coversActive (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ active f
  let coversIso (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ IsIso f
  let edgeOfOver {S : SSet.{u}} {z : S _⦋0⦌}
      (v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌) :
      (Δ[1] : SSet.{u}) ⟶ S :=
    (simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryStdHomEquiv (SSet.const z : (Δ[0] : SSet.{u}) ⟶ S) ⦋0⦌
        (SSet.yonedaEquiv.symm v)).val
  let θ : topologicalNerve (W.{u} k) ⟶ E.{u} (k + 1) := topologicalNerveMap (tTheta.{u} k)
  let pW1 : topologicalNerve (W.{u} k) ⟶ FinitePointed.nerve.{u} :=
    topologicalNerveMap (tProjW1.{u} k) ≫ proj.{u} 1
  let pWtot : topologicalNerve (W.{u} k) ⟶ FinitePointed.nerve.{u} := θ ≫ proj.{u} (k + 1)
  let X : WObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ FinitePointed.obj n⟩
  let SC : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} (singularEnrichment (W.{u} k))
  let xVert : (topologicalNerve (W.{u} k)) _⦋0⦌ :=
    (coherentNerveVertexEquiv SC).symm X
  let nVert : (E.{u} (k + 1)) _⦋0⦌ := θ.app (op ⦋0⦌) xVert
  let fnVert : FinitePointed.nerve.{u} _⦋0⦌ := (proj.{u} (k + 1)).app (op ⦋0⦌) nVert
  let OverW : SSet.{u} := simplicialOvercategory (SSet.const xVert : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (W.{u} k))
  let OverE : SSet.{u} := simplicialOvercategory (SSet.const nVert : (Δ[0] : SSet.{u}) ⟶ E.{u} (k + 1))
  let OverFin : SSet.{u} := simplicialOvercategory (SSet.const fnVert : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
  let overTheta : OverW ⟶ OverE :=
    Functor.whiskerLeft _ (CategoryTheory.yoneda.map (Under.homMk θ (SSet.const_comp xVert θ)))
  let overProj : OverE ⟶ OverFin :=
    Functor.whiskerLeft _ (CategoryTheory.yoneda.map (Under.homMk (proj.{u} (k + 1)) (SSet.const_comp nVert (proj.{u} (k + 1)))))
  let Tup : OverFin.Subcomplex :=
    { obj d := { σ |
        (∀ i : ⦋0⦌ ⟶ d.unop,
          coversActive (edgeOfOver (SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)))) ∧
        (∀ j : ⦋1⦌ ⟶ d.unop,
          coversIso (SSet.stdSimplex.map j ≫ SSet.yonedaEquiv.symm σ ≫
            simplicialOvercategoryProjection (SSet.const fnVert : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}))) }
      map {d₁ d₂} α σ hσ := by
        have hMap : ∀ (m : SimplexCategory) (β : m ⟶ d₂.unop),
            SSet.stdSimplex.map β ≫ SSet.yonedaEquiv.symm (OverFin.map α σ) =
              SSet.stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
          intro m β
          have hα : SSet.yonedaEquiv.symm (OverFin.map α σ) =
              SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ :=
            SSet.yonedaEquiv.injective (by
              rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl)
          rw [hα, ← Category.assoc, ← SSet.stdSimplex.map_comp]
        exact ⟨fun i ↦ by rw [hMap ⦋0⦌ i]; exact hσ.1 (i ≫ α.unop),
          fun j ↦ by rw [← Category.assoc, hMap ⦋1⦌ j, Category.assoc]; exact hσ.2 (j ≫ α.unop)⟩ }
  let OverW0 : OverW.Subcomplex :=
    { obj d := { σ |
        (∀ i : ⦋0⦌ ⟶ d.unop,
          let e := edgeOfOver (SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ))
          coversActive (e ≫ pW1) ∧ coversActive (e ≫ pWtot)) ∧
        (∀ j : ⦋1⦌ ⟶ d.unop,
          let β := SSet.stdSimplex.map j ≫ SSet.yonedaEquiv.symm σ ≫
            simplicialOvercategoryProjection (SSet.const xVert : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (W.{u} k))
          coversActive (β ≫ pW1) ∧ coversIso (β ≫ pWtot)) }
      map {d₁ d₂} α σ hσ := by
        have hMap : ∀ (m : SimplexCategory) (β : m ⟶ d₂.unop),
            SSet.stdSimplex.map β ≫ SSet.yonedaEquiv.symm (OverW.map α σ) =
              SSet.stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
          intro m β
          have hα : SSet.yonedaEquiv.symm (OverW.map α σ) =
              SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ :=
            SSet.yonedaEquiv.injective (by
              rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl)
          rw [hα, ← Category.assoc, ← SSet.stdSimplex.map_comp]
        exact ⟨fun i ↦ by dsimp only; rw [hMap ⦋0⦌ i]; exact hσ.1 (i ≫ α.unop),
          fun j ↦ by dsimp only; rw [← Category.assoc, hMap ⦋1⦌ j, Category.assoc]; exact hσ.2 (j ≫ α.unop)⟩ }
  ⟨OverW0, pullback overProj Tup.ι, OverE, OverW0.ι ≫ overTheta, pullback.fst overProj Tup.ι⟩

theorem acceptedData_exact :
    HASpec.littleCubesWreathOvercategoryEquivalence.{u} ↔
      ∀ k n : ℕ, let D := acceptedData.{u} k n
        ∃ φ : D.source ⟶ D.target,
          φ ≫ D.forgetRestriction = D.intoAmbient ∧ simplicialGeometricWeakEquivalences φ :=
  Iff.rfl

/-- Transport a comparison of the printed total spaces across the strict slice identifications. -/
theorem compareAcceptedSlice (D : AcceptedSliceData.{u}) {V W : SSet.{u}}
    (eV : V ≅ D.source) (eW : W ≅ D.target) (f : V ⟶ W)
    (h : f ≫ eW.hom ≫ D.forgetRestriction = eV.hom ≫ D.intoAmbient)
    (hf : simplicialGeometricWeakEquivalences f) :
    ∃ φ : D.source ⟶ D.target,
      φ ≫ D.forgetRestriction = D.intoAmbient ∧ simplicialGeometricWeakEquivalences φ := by
  let φ := eV.inv ≫ f ≫ eW.hom
  have hφ : φ ≫ D.forgetRestriction = D.intoAmbient := by
    dsimp only [φ]
    rw [Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc]
  exact ⟨φ, hφ, simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hf
      (simplicialGeometricWeakEquivalences.of_isIso _))⟩


end

end AcceptedSliceSection

section ActualAcceptedSlicesSection

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory HigherAlgebra.Topology HigherToposTheory
  Limits Opposite SSet
open HASpec.WreathOvercategoryEquivSpec
open scoped Simplicial



noncomputable section

private abbrev isActivePointed' {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  f.toFun ⁻¹' {none} = {none}

private abbrev PointedIso {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := IsIso f

private abbrev nerveTheta (k : ℕ) : topologicalNerve (W.{u} k) ⟶ E.{u} (k + 1) :=
  topologicalNerveMap (tTheta k)

abbrev wOuter (k : ℕ) : topologicalNerve (W.{u} k) ⟶ FinitePointed.nerve.{u} :=
  topologicalNerveMap (tProjW1 k) ≫ proj 1

abbrev wTotal (k : ℕ) : topologicalNerve (W.{u} k) ⟶ FinitePointed.nerve.{u} :=
  nerveTheta k ≫ proj (k + 1)

private abbrev xVert (k n : ℕ) : (topologicalNerve (W.{u} k)) _⦋0⦌ :=
  topNerveVertex (W k) ⟨FinitePointed.obj 1, fun _ ↦ FinitePointed.obj n⟩

private abbrev nVert (k n : ℕ) : (E.{u} (k + 1)) _⦋0⦌ := (nerveTheta k).app _ (xVert k n)

private abbrev fnVert (k n : ℕ) : FinitePointed.nerve.{u} _⦋0⦌ := (proj (k + 1)).app _ (nVert k n)

abbrev xPoint (k n : ℕ) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (W.{u} k) :=
  SSet.const (xVert k n)

abbrev nPoint (k n : ℕ) : (Δ[0] : SSet.{u}) ⟶ E.{u} (k + 1) :=
  SSet.const (nVert k n)

private abbrev fnPoint (k n : ℕ) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  SSet.const (fnVert k n)

abbrev wConeCond (k : ℕ) (e : (Δ[1] : SSet.{u}) ⟶ topologicalNerve (W.{u} k)) : Prop :=
  edgeWithLabel (@isActivePointed') (e ≫ wOuter k) ∧ edgeWithLabel (@isActivePointed') (e ≫ wTotal k)

abbrev wBaseCond (k : ℕ) (e : (Δ[1] : SSet.{u}) ⟶ topologicalNerve (W.{u} k)) : Prop :=
  edgeWithLabel (@isActivePointed') (e ≫ wOuter k) ∧ edgeWithLabel (@PointedIso) (e ≫ wTotal k)

abbrev overW0 (k n : ℕ) :=
  restrictedSlice (xPoint.{u} k n) (wConeCond k) (wBaseCond k)

abbrev overTheta (k n : ℕ) :=
  overcategoryMap (show xPoint.{u} k n ≫ nerveTheta k = nPoint.{u} k n from SSet.const_comp _ _)

abbrev overProj (k n : ℕ) :=
  overcategoryMap (show nPoint.{u} k n ≫ proj (k + 1) = fnPoint.{u} k n from SSet.const_comp _ _)

abbrev tup (k n : ℕ) :=
  restrictedSlice (fnPoint.{u} k n) (edgeWithLabel (@isActivePointed')) (edgeWithLabel (@PointedIso))

def actualSliceData (k n : ℕ) : AcceptedSliceData.{u} :=
  ⟨overW0.{u} k n, pullback (overProj.{u} k n) (tup.{u} k n).ι, simplicialOvercategory (nPoint.{u} k n),
    (overW0.{u} k n).ι ≫ overTheta.{u} k n, pullback.fst (overProj.{u} k n) (tup.{u} k n).ι⟩

theorem actualSliceData_eq (k n : ℕ) : actualSliceData.{u} k n = acceptedData.{u} k n := rfl

theorem exactTargetRestriction (k n : ℕ) :
    (tup.{u} k n).preimage (overProj.{u} k n) =
      restrictedSlice (nPoint.{u} k n)
        (fun e ↦ edgeWithLabel (@isActivePointed') (e ≫ proj (k + 1)))
        (fun e ↦ edgeWithLabel (@PointedIso) (e ≫ proj (k + 1))) :=
  restrictedSlice_preimage (nPoint.{u} k n) (SSet.const_comp _ _) _ _


end

end ActualAcceptedSlicesSection

section ActualSliceRangesSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Limits Opposite SSet
open HASpec.WreathOvercategoryEquivSpec
open HigherAlgebra.SimplicialCategory (simplexBasepoint singEval)
open scoped Simplicial



noncomputable section

private abbrev sliceOrdinal (d : ℕ) := thickenedSimplex.{u} (d + 1)
private abbrev sliceTip (d : ℕ) : sliceOrdinal.{u} d := ⟨⟨Fin.last (d + 1)⟩⟩

private abbrev isActivePointedRange {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  f.toFun ⁻¹' {none} = {none}

private abbrev wrapIso {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := IsIso f

private abbrev pointedNerveProjection {C : TopologicalCategory.{u, u}}
    (F : C ⟶ TopologicalCategory.discreteTopologicalCategory FinitePointed.{u}) :
    topologicalNerve C ⟶ FinitePointed.nerve.{u} :=
  topologicalNerveMap F ≫ (discreteTopologicalNerveIso FinitePointed.{u}).inv

abbrev normalizedSlice {C : TopologicalCategory.{u, u}} (Z : C) :=
  simplicialOvercategory (SSet.const (topNerveVertex C Z) :
    (Δ[0] : SSet.{u}) ⟶ topologicalNerve C)

abbrev coherentChart {C : TopologicalCategory.{u, u}} (Z : C) {d : ℕ}
    (s : (Δ[d] : SSet.{u}) ⟶ normalizedSlice Z) :
    sliceOrdinal.{u} d ⟶ Sing C :=
  SSet.yonedaEquiv (sliceCone _ s)

abbrev baseEdge {X : SSet.{u}} {z : (Δ[0] : SSet.{u}) ⟶ X}
    {d : ℕ} (s : (Δ[d] : SSet.{u}) ⟶ simplicialOvercategory z) (j : ⦋1⦌ ⟶ ⦋d⦌) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  SSet.stdSimplex.map j ≫ s ≫ simplicialOvercategoryProjection z

abbrev tipEdge {X : SSet.{u}} {z : (Δ[0] : SSet.{u}) ⟶ X}
    {d : ℕ} (s : (Δ[d] : SSet.{u}) ⟶ simplicialOvercategory z) (i : ⦋0⦌ ⟶ ⦋d⦌) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  sliceCone z (SSet.stdSimplex.map i ≫ s)

private theorem endpointObjects {d : ℕ} {θ : ⦋1⦌ ⟶ ⦋d + 1⦌} {a : sliceOrdinal.{u} d}
    {i : Fin 2} (h : θ.toOrderHom i = a.as.down) :
    thickenedSimplexObj (d + 1) (ULift.up (θ.toOrderHom i)) = a := by
  cases a
  exact congrArg SimplicialThickening.mk (ULift.down_injective h)

private theorem chart_on_baseEdge {d : ℕ} {X : SSet.{u}} {z : (Δ[0] : SSet.{u}) ⟶ X}
    (s : (Δ[d] : SSet.{u}) ⟶ simplicialOvercategory z) (j : ⦋1⦌ ⟶ ⦋d⦌) :
    SSet.stdSimplex.map (j ≫ AugmentedSimplexCategory.inl' ⦋d⦌ ⦋0⦌) ≫
      sliceCone z s = baseEdge s j :=
  sliceCone_edges z s j

private theorem chart_on_tipEdge {d : ℕ} {X : SSet.{u}} {z : (Δ[0] : SSet.{u}) ⟶ X}
    (s : (Δ[d] : SSet.{u}) ⟶ simplicialOvercategory z) (i : ⦋0⦌ ⟶ ⦋d⦌) :
    SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)) ≫
      sliceCone z s = tipEdge s i :=
  sliceCone_apexEdges z s i

private theorem baseConds_of_edge {C : TopologicalCategory.{u, u}} (Z : C) {d : ℕ}
    (s : (Δ[d] : SSet.{u}) ⟶ normalizedSlice Z)
    (F : C ⟶ TopologicalCategory.discreteTopologicalCategory FinitePointed.{u})
    (P : ∀ {A B : FinitePointed.{u}}, (A ⟶ B) → Prop)
    (h : ∀ j, edgeWithLabel (fun {_ _} ↦ P) (baseEdge s j ≫ pointedNerveProjection F))
    (a b : sliceOrdinal.{u} d) (ha : a ≠ sliceTip d) (hb : b ≠ sliceTip d) (hab : a.as ≤ b.as) :
    P (cgUnderlyingMap (F.map ((coherentChart Z s).obj a) ((coherentChart Z s).obj b))
      (singEval (endpointVertex (coherentChart Z s) a b hab) (simplexBasepoint ⦋0⦌))) := by
  obtain ⟨j, hj₀, hj₁⟩ := baseEdgeEndpoint ha hb hab
  let θ := j ≫ AugmentedSimplexCategory.inl' ⦋d⦌ ⦋0⦌
  apply (edgeRestriction_iff_endpoint F (fun {_ _} ↦ P) (coherentChart Z s) θ
    (endpointObjects hj₀) (endpointObjects hj₁) hab).1
  unfold coherentChart
  erw [Equiv.symm_apply_apply, chart_on_baseEdge]
  exact h j

private theorem tipConds_of_edge {C : TopologicalCategory.{u, u}} (Z : C) {d : ℕ}
    (s : (Δ[d] : SSet.{u}) ⟶ normalizedSlice Z)
    (F : C ⟶ TopologicalCategory.discreteTopologicalCategory FinitePointed.{u})
    (P : ∀ {A B : FinitePointed.{u}}, (A ⟶ B) → Prop)
    (h : ∀ i, edgeWithLabel (fun {_ _} ↦ P) (tipEdge s i ≫ pointedNerveProjection F))
    (a : sliceOrdinal.{u} d) (ha : a ≠ sliceTip d) (hab : a.as ≤ (sliceTip d).as) :
    P (cgUnderlyingMap (F.map ((coherentChart Z s).obj a) ((coherentChart Z s).obj (sliceTip d)))
      (singEval (endpointVertex (coherentChart Z s) a (sliceTip d) hab) (simplexBasepoint ⦋0⦌))) := by
  obtain ⟨i, hi₀, hi₁⟩ := apexEdgeEndpoint ha
  let θ := AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)
  apply (edgeRestriction_iff_endpoint F (fun {_ _} ↦ P) (coherentChart Z s) θ
    (endpointObjects hi₀) (endpointObjects hi₁) hab).1
  unfold coherentChart
  erw [Equiv.symm_apply_apply, chart_on_tipEdge]
  exact h i

private theorem transportIncomingRange {C : TopologicalCategory.{u, u}}
    {S : SSet.{u}} {A B B' : Sing C} (h : B = B') (f : S ⟶ (A ⟶[SSet.{u}] B))
    (P : ∀ Z : Sing C, Set ((show C from A) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from Z)).obj)
    (hf : Subcomplex.range f ≤ Subcomplex.range (cgSingular.map (cgSubspaceInclusion _ (P B)))) :
    Subcomplex.range (f ≫ eqToHom (congrArg (fun Z : Sing C ↦ A ⟶[SSet.{u}] Z) h)) ≤
      Subcomplex.range (cgSingular.map (cgSubspaceInclusion _ (P B'))) := by
  subst B'
  erw [eqToHom_refl, Category.comp_id]
  exact hf

abbrev wreathOuter (k : ℕ) := tProjW1.{u} k ≫ tForget 1
abbrev wreathTotal (k : ℕ) := tTheta.{u} k ≫ tForget (k + 1)

set_option maxHeartbeats 1000000 in
theorem wreathBaseRanges {k n d : ℕ}
    (s : (Δ[d] : SSet.{u}) ⟶ normalizedSlice (C := W.{u} k) (wreathApex n))
    (h : ∀ j, edgeWithLabel (@isActivePointedRange) (baseEdge s j ≫ pointedNerveProjection (wreathOuter k)) ∧
      edgeWithLabel (@wrapIso) (baseEdge s j ≫ pointedNerveProjection (wreathTotal k)))
    (a b : sliceOrdinal.{u} d) (ha : a ≠ sliceTip d) (hb : b ≠ sliceTip d) :
    Subcomplex.range ((coherentChart (C := W.{u} k) (wreathApex n) s).map a b) ≤
      Subcomplex.range (cgSingular.map (cgSubspaceInclusion _
        ((wreathArrows k).arrows ((coherentChart (C := W.{u} k) (wreathApex n) s).obj a)
          ((coherentChart (C := W.{u} k) (wreathApex n) s).obj b)))) := by
  let σ := coherentChart (C := W.{u} k) (wreathApex n) s
  refine range_wreathHom_of_endpoint σ a b (fun f ↦ isActivePointedRange f) (fun f ↦ IsIso f) ?_
  intro hab
  have ho := baseConds_of_edge (C := W.{u} k) (wreathApex n) s (wreathOuter k)
    (@isActivePointedRange) (fun j ↦ (h j).1) a b ha hb hab
  have ht := baseConds_of_edge (C := W.{u} k) (wreathApex n) s (wreathTotal k)
    (@wrapIso) (fun j ↦ (h j).2) a b ha hb hab
  exact ⟨ho, ht⟩

set_option maxHeartbeats 1000000 in
theorem wreathApexRanges {k n d : ℕ}
    (s : (Δ[d] : SSet.{u}) ⟶ normalizedSlice (C := W.{u} k) (wreathApex n))
    (h : ∀ i, edgeWithLabel (@isActivePointedRange) (tipEdge s i ≫ pointedNerveProjection (wreathOuter k)) ∧
      edgeWithLabel (@isActivePointedRange) (tipEdge s i ≫ pointedNerveProjection (wreathTotal k)))
    (hTip : (coherentChart (C := W.{u} k) (wreathApex n) s).obj (sliceTip d) = (show Sing (W k) from wreathApex n))
    (a : sliceOrdinal.{u} d) (ha : a ≠ sliceTip d) :
    Subcomplex.range ((coherentChart (C := W.{u} k) (wreathApex n) s).map a (sliceTip d) ≫ eqToHom
      (congrArg (fun b : Sing (W k) ↦ (coherentChart (C := W.{u} k) (wreathApex n) s).obj a ⟶[SSet.{u}] b) hTip)) ≤
      Subcomplex.range (cgSingular.map (cgSubspaceInclusion _
        (wreathValue k n ((coherentChart (C := W.{u} k) (wreathApex n) s).obj a)))) := by
  let σ := coherentChart (C := W.{u} k) (wreathApex n) s
  apply transportIncomingRange hTip (σ.map a (sliceTip d))
    (fun Z ↦ Set.ofPred (fun f : WHomType k (σ.obj a) Z ↦ isActivePointedRange f.1.1 ∧ isActivePointedRange (totalMap f)))
  refine range_wreathHom_of_endpoint σ a (sliceTip d) isActivePointedRange isActivePointedRange fun hab ↦ ?_
  exact ⟨tipConds_of_edge (C := W.{u} k) (wreathApex n) s (wreathOuter k) (@isActivePointedRange) (fun i ↦ (h i).1) a ha hab,
    tipConds_of_edge (C := W.{u} k) (wreathApex n) s (wreathTotal k) (@isActivePointedRange) (fun i ↦ (h i).2) a ha hab⟩

theorem cubesBaseRanges {k d : ℕ} (Z : tE.{u} k)
    (s : (Δ[d] : SSet.{u}) ⟶ normalizedSlice Z)
    (h : ∀ j, edgeWithLabel (@wrapIso) (baseEdge s j ≫ proj k))
    (a b : sliceOrdinal.{u} d) (ha : a ≠ sliceTip d) (hb : b ≠ sliceTip d) :
    Subcomplex.range ((coherentChart Z s).map a b) ≤
      Subcomplex.range (cgSingular.map (cgSubspaceInclusion _
        ((cubesArrows k).arrows ((coherentChart Z s).obj a) ((coherentChart Z s).obj b)))) :=
  range_cubesHom_of_endpoint (coherentChart Z s) a b (@wrapIso) fun hab ↦
    baseConds_of_edge Z s (tForget k) (@wrapIso) h a b ha hb hab

theorem cubesApexRanges {k d : ℕ} (Z : tE.{u} k)
    (s : (Δ[d] : SSet.{u}) ⟶ normalizedSlice Z)
    (h : ∀ i, edgeWithLabel (@isActivePointedRange) (tipEdge s i ≫ proj k))
    (hTip : (coherentChart Z s).obj (sliceTip d) = (show Sing (tE k) from Z))
    (a : sliceOrdinal.{u} d) (ha : a ≠ sliceTip d) :
    Subcomplex.range ((coherentChart Z s).map a (sliceTip d) ≫ eqToHom
      (congrArg (fun b : Sing (tE k) ↦ (coherentChart Z s).obj a ⟶[SSet.{u}] b) hTip)) ≤
      Subcomplex.range (cgSingular.map (cgSubspaceInclusion _ (cubesValue k Z ((coherentChart Z s).obj a)))) := by
  let σ := coherentChart Z s
  apply transportIncomingRange hTip (σ.map a (sliceTip d))
    (fun Z' ↦ Set.ofPred (fun f : HomType k (σ.obj a) Z' ↦ isActivePointedRange f.1))
  exact range_cubesHom_of_endpoint σ a (sliceTip d) (@isActivePointedRange) fun hab ↦
    tipConds_of_edge Z s (tForget k) (@isActivePointedRange) h a ha hab


end

end ActualSliceRangesSection

section SliceImageConditionsSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Limits Opposite SSet
open HigherToposTheory.TopologicalCategory (discreteTopologicalCategory)
open HigherAlgebra.SimplicialCategory (simplexBasepoint singEval singEval_map)
open scoped Simplicial



noncomputable section


variable {C : TopologicalCategory.{u, u}} (R : WideRestriction C)
  (Z : C) (V : ∀ A : C, Set (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj)
  (pre : ∀ (A B : C) (f : (A ⟶[CompactlyGeneratedWeakHausdorff.{u}] B).obj) (g : (B ⟶[CompactlyGeneratedWeakHausdorff.{u}] Z).obj),
    f ∈ R.arrows A B → g ∈ V B → cgUnderlyingMap (eComp CompactlyGeneratedWeakHausdorff.{u} A B Z) (f, g) ∈ V A)

private abbrev slicePresheaf := restrictedRepresentable R Z V pre
private abbrev sliceConeCat := ConeCat (category R) (slicePresheaf R Z V pre)
private abbrev sliceConeApex := coneNone (category R) (slicePresheaf R Z V pre)
private abbrev sliceConeSome := coneSome (category R) (slicePresheaf R Z V pre)
private abbrev slicePresheafTotal := (overOfPresheaf (category R) (slicePresheaf R Z V pre)).left
private abbrev sliceConeProj := pullback.fst
    (simplicialOvercategoryProjection (SSet.const (coneApex (category R) (slicePresheaf R Z V pre)) :
      (Δ[0] : SSet.{u}) ⟶ topologicalNerve (sliceConeCat R Z V pre)))
    (topologicalNerveMap (coneIncl (category R) (slicePresheaf R Z V pre)))

private abbrev pointedNerveProjection' (F : C ⟶ discreteTopologicalCategory FinitePointed.{u}) :
    topologicalNerve C ⟶ FinitePointed.nerve.{u} :=
  topologicalNerveMap F ≫ (discreteTopologicalNerveIso FinitePointed.{u}).inv

private abbrev sliceOrdinal' (n : ℕ) := thickenedSimplex.{u} (n + 1)
private abbrev sliceTip' (n : ℕ) : sliceOrdinal'.{u} n := ⟨⟨Fin.last (n + 1)⟩⟩

private theorem oldOutsideTip {n : ℕ} (i : Fin (n + 1)) :
    thickenedSimplexObj (n + 1) (ULift.up.{u} i.castSucc) ≠ sliceTip' n := by
  intro h
  have he := congrArg (fun b : sliceOrdinal'.{u} n ↦ b.as.down) h
  exact (Fin.castSucc_lt_last i).ne he

private theorem oldOnBaseOutsideTip {n : ℕ} (j : ⦋1⦌ ⟶ ⦋n⦌) (i : Fin 2) :
    thickenedSimplexObj (n + 1) (ULift.up
      ((j ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom i)) ≠ sliceTip' n := by
  have he : ((j ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom i) =
      (j.toOrderHom i).castSucc :=
    Fin.ext (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ (j.toOrderHom i)))
  rw [he]
  exact oldOutsideTip (j.toOrderHom i)

private theorem evaluation_label_apex
    (F : C ⟶ discreteTopologicalCategory FinitePointed.{u})
    (P : ∀ {M N : FinitePointed.{u}}, (M ⟶ N) → Prop)
    (hV : ∀ A : C, ∀ f ∈ V A, P (cgUnderlyingMap (F.map A Z) f))
    {a b : Sing (sliceConeCat R Z V pre)}
    (ha : ∃ A : category R, sliceConeSome R Z V pre A = a)
    (hb : b = (show Sing (sliceConeCat R Z V pre) from sliceConeApex R Z V pre))
    (x : (a ⟶[SSet.{u}] b) _⦋0⦌) :
    P (cgUnderlyingMap (F.map ((evaluation R Z V pre).obj a) ((evaluation R Z V pre).obj b))
      (cgUnderlyingMap ((evaluation R Z V pre).map a b) (singEval x (simplexBasepoint ⦋0⦌)))) := by
  subst b
  exact hV _ _ (evaluation_mem_apex R Z V pre ha x)

variable {n : ℕ} (p : (Δ[n] : SSet.{u}) ⟶ slicePresheafTotal R Z V pre)

private abbrev liftedTotalChart := chart (Z := sliceConeApex R Z V pre) (p ≫ sliceConeProj R Z V pre)
private abbrev projectedSliceSimplex := p ≫ totalToSlice R Z V pre
private abbrev evaluatedTargetPoint := (SSet.const (topNerveVertex C Z) : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C)

private theorem chart_eval_map :
    SSet.yonedaEquiv.symm (liftedTotalChart R Z V pre p ≫ cgSingularEnrichmentFunctor.map (evaluation R Z V pre)) =
      sliceCone (evaluatedTargetPoint Z) (projectedSliceSimplex R Z V pre p) :=
  (congrArg SSet.yonedaEquiv.symm (totalChart_eval R Z V pre p)).trans
    (Equiv.symm_apply_apply _ _)

theorem baseEdge_of_total
    (F : C ⟶ discreteTopologicalCategory FinitePointed.{u})
    (P : ∀ {M N : FinitePointed.{u}}, (M ⟶ N) → Prop)
    (hR : ∀ A B : C, ∀ f ∈ R.arrows A B, P (cgUnderlyingMap (F.map A B) f))
    (j : ⦋1⦌ ⟶ ⦋n⦌) :
    edgeWithLabel (fun {_ _} ↦ P)
      ((SSet.stdSimplex.map j ≫ projectedSliceSimplex R Z V pre p ≫ simplicialOvercategoryProjection (evaluatedTargetPoint Z)) ≫
        pointedNerveProjection' F) := by
  let θ := j ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌
  let σ := liftedTotalChart R Z V pre p ≫ cgSingularEnrichmentFunctor.map (evaluation R Z V pre)
  let a : sliceOrdinal'.{u} n := thickenedSimplexObj (n + 1) (ULift.up.{u} (θ.toOrderHom 0))
  let b : sliceOrdinal'.{u} n := thickenedSimplexObj (n + 1) (ULift.up.{u} (θ.toOrderHom 1))
  have hab : a.as ≤ b.as := θ.toOrderHom.monotone (by decide)
  erw [← sliceCone_edges (evaluatedTargetPoint Z), ← chart_eval_map R Z V pre p]
  apply (edgeRestriction_iff_endpoint F (fun {_ _} ↦ P) σ θ (a := a) (b := b) rfl rfl hab).2
  refine hR _ _ _ ?_
  change singEval ((cgSingular.map ((evaluation R Z V pre).map
    ((liftedTotalChart R Z V pre p).obj a) ((liftedTotalChart R Z V pre p).obj b))).app _
      (endpointVertex (liftedTotalChart R Z V pre p) a b hab)) (simplexBasepoint ⦋0⦌) ∈ _
  erw [singEval_map]
  exact evaluation_mem_base R Z V pre
    (totalChart_old R Z V pre p a (oldOnBaseOutsideTip j 0))
    (totalChart_old R Z V pre p b (oldOnBaseOutsideTip j 1)) _

theorem apexEdge_of_total
    (F : C ⟶ discreteTopologicalCategory FinitePointed.{u})
    (P : ∀ {M N : FinitePointed.{u}}, (M ⟶ N) → Prop)
    (hV : ∀ A : C, ∀ f ∈ V A, P (cgUnderlyingMap (F.map A Z) f))
    (i : ⦋0⦌ ⟶ ⦋n⦌) :
    edgeWithLabel (fun {_ _} ↦ P)
      (sliceCone (evaluatedTargetPoint Z) (SSet.stdSimplex.map i ≫ projectedSliceSimplex R Z V pre p) ≫ pointedNerveProjection' F) := by
  let θ := AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)
  let σ := liftedTotalChart R Z V pre p ≫ cgSingularEnrichmentFunctor.map (evaluation R Z V pre)
  let a : sliceOrdinal'.{u} n := thickenedSimplexObj (n + 1) (ULift.up.{u} (θ.toOrderHom 0))
  let b : sliceOrdinal'.{u} n := thickenedSimplexObj (n + 1) (ULift.up.{u} (θ.toOrderHom 1))
  have hab : a.as ≤ b.as := θ.toOrderHom.monotone (by decide)
  have ha : a ≠ sliceTip' n := by
    change thickenedSimplexObj (n + 1) (ULift.up.{u} (θ.toOrderHom 0)) ≠ sliceTip' n
    erw [joinPointMap_castSucc i 0]
    exact oldOutsideTip (i.toOrderHom 0)
  have hb : b = sliceTip' n := congrArg (fun f : Fin (n + 2) ↦ thickenedSimplexObj (n + 1) (ULift.up.{u} f))
    (joinPointMap_last i)
  erw [← sliceCone_apexEdges (evaluatedTargetPoint Z), ← chart_eval_map R Z V pre p]
  apply (edgeRestriction_iff_endpoint F (fun {_ _} ↦ P) σ θ (a := a) (b := b) rfl rfl hab).2
  change P (cgUnderlyingMap (F.map (σ.obj a) (σ.obj b))
    (singEval ((cgSingular.map ((evaluation R Z V pre).map
      ((liftedTotalChart R Z V pre p).obj a) ((liftedTotalChart R Z V pre p).obj b))).app _
      (endpointVertex (liftedTotalChart R Z V pre p) a b hab)) (simplexBasepoint ⦋0⦌)))
  erw [singEval_map]
  exact evaluation_label_apex R Z V pre F (fun {_ _} ↦ P) hV
    (totalChart_old R Z V pre p a ha)
    ((congrArg (liftedTotalChart R Z V pre p).obj hb).trans (totalChart_apex R Z V pre p)) _


end

end SliceImageConditionsSection

section ActualSliceIsoSection

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
  Limits Opposite SSet
open HASpec.WreathOvercategoryEquivSpec
open scoped Simplicial



noncomputable section

private abbrev isActivePointedIso {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  f.toFun ⁻¹' {none} = {none}

private abbrev isPointedIsoHom {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := IsIso f

private abbrev pointedNerveProjection'' {C : TopologicalCategory.{u, u}}
    (F : C ⟶ TopologicalCategory.discreteTopologicalCategory FinitePointed.{u}) :
    topologicalNerve C ⟶ FinitePointed.nerve.{u} :=
  topologicalNerveMap F ≫ (discreteTopologicalNerveIso FinitePointed.{u}).inv

private theorem wOuter_eq (k : ℕ) :
    wOuter.{u} k = pointedNerveProjection'' (wreathOuter k) := by
  change topologicalNerveFunctor.map (tProjW1 k) ≫
      topologicalNerveFunctor.map (tForget 1) ≫ _ =
    topologicalNerveFunctor.map (tProjW1 k ≫ tForget 1) ≫ _
  erw [topologicalNerveFunctor.map_comp, Category.assoc]

private theorem wTotal_eq (k : ℕ) :
    wTotal.{u} k = pointedNerveProjection'' (wreathTotal k) := by
  change topologicalNerveFunctor.map (tTheta k) ≫
      topologicalNerveFunctor.map (tForget (k + 1)) ≫ _ =
    topologicalNerveFunctor.map (tTheta k ≫ tForget (k + 1)) ≫ _
  erw [topologicalNerveFunctor.map_comp, Category.assoc]

abbrev Tmap (k n : ℕ) :=
  totalToSlice (wreathArrows.{u} k) (wreathApex n) (wreathValue k n)
    (fun _ _ f g hf hg ↦ wreathValue_precomp f g hf hg)

abbrev Umap (k : ℕ) (Z : tE.{u} k) :=
  totalToSlice (cubesArrows k) Z (cubesValue k Z)
    (fun _ _ f g hf hg ↦ cubesValue_precomp f g hf hg)

abbrev cubeSlice (k : ℕ) (Z : tE.{u} k) :=
  restrictedSlice (SSet.const (topNerveVertex (tE k) Z) :
      (Δ[0] : SSet.{u}) ⟶ topologicalNerve (tE k))
    (fun e ↦ edgeWithLabel (@isActivePointedIso) (e ≫ proj k))
    (fun e ↦ edgeWithLabel (@isPointedIsoHom) (e ≫ proj k))

set_option maxHeartbeats 1200000 in
theorem wreathTotal_range (k n : ℕ) : Subcomplex.range (Tmap.{u} k n) = overW0.{u} k n := by
  let R := wreathArrows.{u} k
  let Z := wreathApex.{u} n
  let V := wreathValue.{u} k n
  let pre := fun A B ↦ @wreathValue_precomp.{u} k n A B
  apply range_eq_of_std
  · intro d p
    apply (mem_restrictedSlice_iff_std (xPoint.{u} k n) _ _ _).2
    constructor
    · intro i
      change edgeWithLabel (@isActivePointedIso) (_ ≫ wOuter.{u} k) ∧ edgeWithLabel (@isActivePointedIso) (_ ≫ wTotal.{u} k)
      erw [wOuter_eq, wTotal_eq]
      exact ⟨apexEdge_of_total R Z V pre p (wreathOuter k) (@isActivePointedIso) (fun A f h ↦ h.1) i,
        apexEdge_of_total R Z V pre p (wreathTotal k) (@isActivePointedIso) (fun A f h ↦ h.2) i⟩
    · intro j
      change edgeWithLabel (@isActivePointedIso) (_ ≫ wOuter.{u} k) ∧ edgeWithLabel (@isPointedIsoHom) (_ ≫ wTotal.{u} k)
      erw [wOuter_eq, wTotal_eq]
      exact ⟨baseEdge_of_total R Z V pre p (wreathOuter k) (@isActivePointedIso) (fun A B f h ↦ h.1) j,
        baseEdge_of_total R Z V pre p (wreathTotal k) (@isPointedIsoHom) (fun A B f h ↦ h.2) j⟩
  · intro d p hp
    obtain ⟨ha, hb⟩ := (mem_restrictedSlice_iff_std (xPoint.{u} k n) _ _ p).1 hp
    have hA : ∀ i, edgeWithLabel (@isActivePointedIso) (tipEdge p i ≫ pointedNerveProjection'' (wreathOuter k)) ∧
        edgeWithLabel (@isActivePointedIso) (tipEdge p i ≫ pointedNerveProjection'' (wreathTotal k)) := by
      intro i
      erw [← wOuter_eq, ← wTotal_eq]
      exact ha i
    have hB : ∀ j, edgeWithLabel (@isActivePointedIso) (baseEdge p j ≫ pointedNerveProjection'' (wreathOuter k)) ∧
        edgeWithLabel (@isPointedIsoHom) (baseEdge p j ≫ pointedNerveProjection'' (wreathTotal k)) := by
      intro j
      erw [← wOuter_eq, ← wTotal_eq]
      exact hb j
    have hTip := chart_last (C := W.{u} k) Z d p
    have hBase := wreathBaseRanges (k := k) (n := n) p hB
    have hApex := wreathApexRanges (k := k) (n := n) p hA hTip
    exact exists_totalLift_of_ranges (C := W.{u} k) R Z V pre p hBase hApex

theorem cubesTotal_range (k : ℕ) (Z : tE.{u} k) :
    Subcomplex.range (Umap k Z) = cubeSlice k Z := by
  let R := cubesArrows.{u} k
  let V := cubesValue k Z
  let pre := fun A B ↦ @cubesValue_precomp.{u} k A B Z
  apply range_eq_of_std
  · intro d p
    apply (mem_restrictedSlice_iff_std _ _ _ _).2
    exact ⟨fun i ↦ apexEdge_of_total R Z V pre p (tForget k) (@isActivePointedIso) (fun A f h ↦ h) i,
      fun j ↦ baseEdge_of_total R Z V pre p (tForget k) (@isPointedIsoHom) (fun A B f h ↦ h) j⟩
  · intro d p hp
    obtain ⟨ha, hb⟩ := (mem_restrictedSlice_iff_std _ _ _ p).1 hp
    exact exists_totalLift_of_ranges R Z V pre p (cubesBaseRanges Z p hb)
      (cubesApexRanges Z p ha (chart_last Z d p))

def wreathSliceIso (k n : ℕ) :
    (overOfPresheaf (W₀.{u} k) (wreathPresheaf k n)).left ≅ (overW0.{u} k n : SSet.{u}) := by
  let := mono_totalToSlice (wreathArrows.{u} k) (wreathApex n) (wreathValue k n)
    (fun _ _ f g hf hg ↦ wreathValue_precomp f g hf hg)
  exact isoOfRange (Tmap.{u} k n) (overW0.{u} k n) (wreathTotal_range k n)

def cubesSliceIso (k : ℕ) (Z : tE.{u} k) :
    (overOfPresheaf (E₀.{u} k) (cubesPresheaf k Z)).left ≅ (cubeSlice k Z : SSet.{u}) := by
  let := mono_totalToSlice (cubesArrows k) Z (cubesValue k Z)
    (fun _ _ f g hf hg ↦ cubesValue_precomp f g hf hg)
  exact isoOfRange (Umap k Z) (cubeSlice k Z) (cubesTotal_range k Z)


end

end ActualSliceIsoSection

section TargetSliceIsoSection

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory HigherAlgebra.Topology HigherToposTheory
  Limits Opposite SSet
open HASpec.WreathOvercategoryEquivSpec
open scoped Simplicial



noncomputable section

private abbrev isActivePointedTarget {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  f.toFun ⁻¹' {none} = {none}

private abbrev isPointedIsoTarget {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := IsIso f

private abbrev eqApex {k n : ℕ} :
    (SSet.const (topNerveVertex (tE.{u} (k + 1)) (totalObj (wreathApex n))) :
        (Δ[0] : SSet.{u}) ⟶ E.{u} (k + 1)) = nPoint.{u} k n :=
  (congrArg SSet.const (topNerveMap_vertex (tTheta.{u} k) (wreathApex n))).symm

private abbrev tUPnt (k : ℕ) (Z : tE.{u} k) :
    (Δ[0] : SSet.{u}) ⟶ topologicalNerve (tE.{u} k) := SSet.const (topNerveVertex (tE k) Z)

private abbrev RSlice {k : ℕ} (z : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (tE.{u} k)) :=
  restrictedSlice z (fun e ↦ edgeWithLabel (@isActivePointedTarget) (e ≫ proj k))
    (fun e ↦ edgeWithLabel (@isPointedIsoTarget) (e ≫ proj k))

private theorem slicePointIso_hom_ι {k : ℕ} {a b : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (tE.{u} k)}
    (h : a = b) :
    eqToHom (congrArg (fun z ↦ (RSlice z : SSet.{u})) h) ≫ (RSlice b).ι =
      (RSlice a).ι ≫ eqToHom (congrArg simplicialOvercategory h) := by
  subst b
  change 𝟙 _ ≫ (RSlice a).ι = (RSlice a).ι ≫ 𝟙 _
  exact (Category.id_comp _).trans (Category.comp_id _).symm

private theorem subcomplexEqIso_hom_ι {X : SSet.{u}} {A B : X.Subcomplex} (h : A = B) :
    (Subcomplex.eqToIso h).hom ≫ B.ι = A.ι := by
  subst B
  change 𝟙 _ ≫ A.ι = A.ι
  exact Category.id_comp _

def targetSliceIso (k n : ℕ) :
    (overOfPresheaf (E₀.{u} (k + 1)) (cubesPresheaf (k + 1) (totalObj (wreathApex n)))).left ≅
      (actualSliceData.{u} k n).target :=
  cubesSliceIso (k + 1) (totalObj (wreathApex n)) ≪≫
    eqToIso (congrArg (fun z ↦ (RSlice z : SSet.{u})) eqApex) ≪≫
    Subcomplex.eqToIso (exactTargetRestriction k n).symm ≪≫ (tup.{u} k n).preimageIsoPullback (overProj k n)

theorem targetSliceIso_hom_fst (k n : ℕ) :
    (targetSliceIso.{u} k n).hom ≫ (actualSliceData.{u} k n).forgetRestriction =
      Umap (k + 1) (totalObj (wreathApex n)) ≫ eqToHom (congrArg simplicialOvercategory eqApex) := by
  let e₁ := cubesSliceIso (k + 1) (totalObj (wreathApex n))
  let e₂ := eqToIso (congrArg (fun z ↦ (RSlice z : SSet.{u})) (eqApex (k := k) (n := n)))
  let e₃ := Subcomplex.eqToIso (exactTargetRestriction.{u} k n).symm
  let e₄ := (tup.{u} k n).preimageIsoPullback (overProj.{u} k n)
  change (e₁.hom ≫ e₂.hom ≫ e₃.hom ≫ e₄.hom) ≫ pullback.fst (overProj.{u} k n) (tup.{u} k n).ι = _
  have h₄ : e₄.hom ≫ pullback.fst (overProj.{u} k n) (tup.{u} k n).ι =
      ((tup.{u} k n).preimage (overProj.{u} k n)).ι :=
    SSet.Subcomplex.preimageIsoPullback_hom_fst _ _
  have h₃ := subcomplexEqIso_hom_ι (exactTargetRestriction.{u} k n).symm
  have h₂ := slicePointIso_hom_ι (eqApex (k := k) (n := n))
  let hMono := mono_totalToSlice (cubesArrows.{u} (k + 1)) (totalObj (wreathApex n))
    (cubesValue (k + 1) (totalObj (wreathApex n))) (fun _ _ f g hf hg ↦ cubesValue_precomp f g hf hg)
  have h₁ : e₁.hom ≫ (cubeSlice (k + 1) (totalObj (wreathApex n))).ι =
      Umap (k + 1) (totalObj (wreathApex n)) :=
    @isoOfRange_hom_ι _ _ (Umap (k + 1) (totalObj (wreathApex n))) hMono
      (cubeSlice (k + 1) (totalObj (wreathApex n))) (cubesTotal_range (k + 1) _)
  erw [Category.assoc e₁.hom, Category.assoc e₂.hom, Category.assoc e₃.hom]
  exact (congrArg (e₁.hom ≫ e₂.hom ≫ e₃.hom ≫ ·) h₄).trans
    ((congrArg (e₁.hom ≫ e₂.hom ≫ ·) h₃).trans
      ((congrArg (e₁.hom ≫ ·) h₂).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁))))

private theorem sliceMap_eqToHom_target
    {X Y : SSet.{u}} {a : (Δ[0] : SSet.{u}) ⟶ X} {b b' : (Δ[0] : SSet.{u}) ⟶ Y}
    {f : X ⟶ Y} (h : a ≫ f = b) (e : b = b') :
    overcategoryMap h ≫ eqToHom (congrArg simplicialOvercategory e) = overcategoryMap (h.trans e) := by
  subst b'
  rw [eqToHom_refl, Category.comp_id]

set_option maxHeartbeats 1200000 in
theorem thetaPresheafMap_exactProjection (k n : ℕ) :
    overOfPresheafMap (thetaPresheafMap.{u} k n) ≫ (targetSliceIso.{u} k n).hom ≫
        (actualSliceData.{u} k n).forgetRestriction =
      (wreathSliceIso.{u} k n).hom ≫ (actualSliceData.{u} k n).intoAmbient := by
  let Z : tE.{u} (k + 1) := totalObj (wreathApex n)
  let F := overOfPresheafMap (thetaPresheafMap.{u} k n)
  let p : xPoint.{u} k n ≫ topologicalNerveMap (tTheta.{u} k) = tUPnt (k + 1) Z :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (topNerveMap_vertex (tTheta.{u} k) (wreathApex n)))
  let S := overcategoryMap p
  let e := eqToHom (congrArg simplicialOvercategory (eqApex (k := k) (n := n)))
  have hN : F ≫ Umap (k + 1) Z = Tmap.{u} k n ≫ S :=
    totalToSlice_natural (wreathArrows.{u} k) (wreathApex n) (wreathValue k n)
      (fun _ _ f g hf hg ↦ wreathValue_precomp f g hf hg) (cubesArrows (k + 1)) (tTheta k)
      (fun _ _ f hf ↦ theta_wreathArrow f hf) (cubesValue (k + 1) Z)
      (fun _ _ f g hf hg ↦ cubesValue_precomp f g hf hg) (fun _ f hf ↦ theta_wreathValue f hf)
  have hS : S ≫ e = overTheta.{u} k n := sliceMap_eqToHom_target p eqApex
  let hMono : Mono (Tmap.{u} k n) :=
    mono_totalToSlice (wreathArrows.{u} k) (wreathApex n) (wreathValue k n)
      (fun _ _ f g hf hg ↦ wreathValue_precomp f g hf hg)
  have hT : (wreathSliceIso.{u} k n).hom ≫ (overW0.{u} k n).ι = Tmap.{u} k n :=
    @isoOfRange_hom_ι _ _ (Tmap.{u} k n) hMono (overW0.{u} k n) (wreathTotal_range k n)
  have h₁ := congrArg (F ≫ ·) (targetSliceIso_hom_fst.{u} k n)
  have h₂ := (Category.assoc F (Umap (k + 1) Z) e).symm
  have h₃ := congrArg (· ≫ e) hN
  have h₄ := Category.assoc (Tmap.{u} k n) S e
  have h₅ := congrArg (Tmap.{u} k n ≫ ·) hS
  have h₆ := congrArg (· ≫ overTheta.{u} k n) hT.symm
  have h₇ := Category.assoc (wreathSliceIso.{u} k n).hom (overW0.{u} k n).ι (overTheta.{u} k n)
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))))

theorem accepted_of_presheafComparison
    (h : ∀ k n : ℕ, simplicialGeometricWeakEquivalences
      (overOfPresheafMap (thetaPresheafMap.{u} k n))) :
    HASpec.littleCubesWreathOvercategoryEquivalence.{u} := by
  apply acceptedData_exact.2
  intro k n
  rw [← actualSliceData_eq]
  exact compareAcceptedSlice (actualSliceData.{u} k n) (wreathSliceIso k n) (targetSliceIso k n)
    _ (thetaPresheafMap_exactProjection k n) (h k n)


end

end TargetSliceIsoSection

/-! ### Poset naturality and final assembly -/

section FinalAssembly

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory Limits
  MorphismProperty Opposite SSet
open HASpec.WreathOvercategoryEquivSpec

theorem thetaTotalPoset_naturality (k n : ℕ) {p q : IntervalPartitionPoset.{u}} (h : p ≤ q) :
    overOfPresheafMap (wreathIntervalPresheaf_transition k n h) ≫
        overOfPresheafMap (thetaIntervalPresheafMap k n q) =
      overOfPresheafMap (thetaIntervalPresheafMap k n p) ≫
        overOfPresheafMap
          (cubesIntervalPresheaf_transition (totalObj (wreathApex n)) h) := by
  rw [← overOfPresheafMap_comp, ← overOfPresheafMap_comp]
  refine overOfPresheafMap_congr _ _
    ((Category.id_comp (xi₀.{u} k)).trans (Category.comp_id (xi₀.{u} k)).symm)
    fun A ↦ ?_
  let A₀ : WObj.{u} := A
  apply cgHom_ext
  intro x
  apply Subtype.ext
  have ho : ((cubesIntervalPresheaf (d := k) (totalObj (wreathApex n)) q).obj
      ((xi₀.{u} k ≫ 𝟙 (E₀.{u} (k + 1))).obj A₀)) =
    ((cubesIntervalPresheaf (d := k) (totalObj (wreathApex n)) q).obj
      ((𝟙 (W₀.{u} k) ≫ xi₀.{u} k).obj A₀)) := rfl
  rw [show eqToHom _ = eqToHom ho from rfl, show eqToHom ho = 𝟙 _ from rfl]
  rfl

theorem thetaTotalPosetAug_comm (k n : ℕ) (p : IntervalPartitionPoset.{u}) :
    overOfPresheafMap (wreathIntervalPresheaf_inclusion k n p) ≫
        overOfPresheafMap (thetaPresheafMap.{u} k n) =
      overOfPresheafMap (thetaIntervalPresheafMap k n p) ≫
        overOfPresheafMap
          (cubesIntervalPresheaf_inclusion (totalObj (wreathApex n)) p) := by
  rw [← overOfPresheafMap_comp, ← overOfPresheafMap_comp]
  refine overOfPresheafMap_congr _ _
    ((Category.id_comp (xi₀.{u} k)).trans (Category.comp_id (xi₀.{u} k)).symm)
    fun A ↦ ?_
  let A₀ : WObj.{u} := A
  apply cgHom_ext
  intro x
  apply Subtype.ext
  have ho : ((cubesPresheaf (k + 1) (totalObj (wreathApex n))).obj
      ((xi₀.{u} k ≫ 𝟙 (E₀.{u} (k + 1))).obj A₀)) =
    ((cubesPresheaf (k + 1) (totalObj (wreathApex n))).obj
      ((𝟙 (W₀.{u} k) ≫ xi₀.{u} k).obj A₀)) := rfl
  rw [show eqToHom _ = eqToHom ho from rfl, show eqToHom ho = 𝟙 _ from rfl]
  rfl

end FinalAssembly

end

end WreathRestriction

open WreathRestriction
open HigherAlgebra.Topology
open HASpec.WreathOvercategoryEquivSpec

/-- Higher Algebra, Proposition 5.1.2.13 (pp. 775–781): for nonnegative integers `k, n`, the
induced map from `(W_k^⊗)_{/(⟨n⟩)}_0` to the fiber product
`(E_{k+1}^⊗)_{/⟨n⟩} ×_{N(Fin_*)} Tup_n` is a weak homotopy equivalence of simplicial sets. -/
public theorem HABook.littleCubesWreathOvercategoryEquivalence :
    HASpec.littleCubesWreathOvercategoryEquivalence.{u} :=
  accepted_of_presheafComparison fun k n ↦
    HigherAlgebra.Topology.simplicialGeometricWeakEquivalences_overOfPresheafMap_of_posetDiagram
      (wreathTopPresheafDiagram.{u} k n)
      (wreathTopPresheafAug k n)
      (cubesTopPresheafDiagram.{u} k (totalObj (wreathApex n)))
      (cubesTopPresheafAug k (totalObj (wreathApex n)))
      (thetaIntervalPresheafMap k n)
      (thetaPresheafMap.{u} k n)
      (fun h ↦ thetaTotalPoset_naturality k n h)
      (thetaTotalPosetAug_comm k n)
      (simplicialGeometricWeakEquivalences_wreathPresheafPointAug k n)
      (fun B ↦ simplicialGeometricWeakEquivalences_cubesPresheafPointAug k B (totalObj (wreathApex n)))
      (fun p ↦ simplicialGeometricWeakEquivalences_thetaIntervalPresheafMap_of_reflection_and_base
        k n p
        (simplicialGeometricWeakEquivalences_wreathBijectivePullback_fst k n p)
        (kanComplex_wreathComponentBijectiveSubcategory k p)
        (kanComplex_cubesComponentTotal k p)
        (simplicialGeometricWeakEquivalences_thetaOuterBijective k p))
