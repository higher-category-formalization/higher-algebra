module

public import HASpec.Ch02.S03.S03.I017
import HABook.Ch02.S03.S03.I007
import HABook.Ch02.S03.S03.I010
import HABook.Ch02.S03.S03.I014
import HigherAlgebra.Fibrations.RightFibrationCriteria
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.ModelCategory.FibrantComparisons
import HigherAlgebra.Operad.Approximation
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Operad.InertFactorizations
import HigherAlgebra.Operad.KanFibers
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Operad.TupleFibers
import HigherAlgebra.Operad.TupleReplacement
import HigherAlgebra.Quasicategories.EdgeDeterminedSubcomplexes
import HigherAlgebra.Quasicategory.KanFiberRestriction
import HigherAlgebra.Quasicategory.OvercategoryPullback
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Approximations and active right fibrations

Adapted from the standalone proofs on higher-algebra PRs #883 and #886,
using the slice and lift-space criteria from #892.
-/

universe u

namespace HABook

section
open CategoryTheory Opposite SSet HigherAlgebra HigherToposTheory
open HigherAlgebra.Quasicategories
open HASpec.Ch04S04S02I008Helpers (active activeMap activeSubcomplex)
open scoped Simplicial

namespace ActiveSubcategory

variable {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})

private def overActive (e : (Δ[1] : SSet.{u}) ⟶ O) : Prop :=
  ∃ (M N : FinitePointed.{u}) (g : M ⟶ N), e ≫ p = nerveEdge g ∧ g.toFun ⁻¹' {none} = {none}

private theorem activity (a : O _⦋1⦌) :
    (∃ (M N : FinitePointed.{u}) (g : M ⟶ N), p.app (op ⦋1⦌) a =
      ComposableArrows.mk₁ g ∧ active g) ↔ overActive p (SSet.yonedaEquiv.symm a) := by
  unfold overActive
  rw [SSet.yonedaEquiv_symm_comp]
  refine exists_congr fun M ↦ exists_congr fun N ↦ exists_congr fun g ↦ ?_
  refine and_congr ?_ ?_
  · exact (SSet.yonedaEquiv.symm.injective.eq_iff).symm
  · rw [FinitePointed.active_iff_exists]
    exact Classical.skolem

private theorem determined : IsEdgeDeterminedSubcomplex (activeSubcomplex p) := by
  refine isEdgeDeterminedSubcomplex_iff.mpr fun n σ h θ ↦ ?_
  have ht := h θ (𝟙 _)
  rwa [op_id, CategoryTheory.Functor.map_id, types_id_apply] at ht

private theorem ofPreimage {C : SSet.{u}} {A : C.Subcomplex} {B : O.Subcomplex}
    (f : C ⟶ O) (g : (A : SSet.{u}) ⟶ (B : SSet.{u}))
    (w : g ≫ B.ι = A.ι ≫ f) (h : A = B.preimage f) :
    IsPullback g A.ι B.ι f := by
  subst A
  have e : g = B.fromPreimage f := (cancel_mono B.ι).mp (w.trans (B.fromPreimage_ι f).symm)
  rw [e]
  exact B.isPullback_fromPreimage f

/-- Restricting to active arrows is a strict base change. -/
private theorem activeSquare {C : SSet.{u}} (f : C ⟶ O) :
    IsPullback (activeMap (pY := p) f rfl) (activeSubcomplex (f ≫ p)).ι
      (activeSubcomplex p).ι f := by
  apply ofPreimage f _ rfl
  ext n σ
  change (∀ θ : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (g : M ⟶ N),
    p.app (op ⦋1⦌) (f.app _ (C.map θ.op σ)) = ComposableArrows.mk₁ g ∧ active g) ↔
    ∀ θ : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (g : M ⟶ N),
      p.app (op ⦋1⦌) (O.map θ.op (f.app _ σ)) = ComposableArrows.mk₁ g ∧ active g
  exact forall_congr' fun θ ↦ by rw [NatTrans.naturality_apply]

private theorem activeFibration {C : SSet.{u}} (f : C ⟶ O) (hf : categoricalFibrations f) :
    categoricalFibrations (activeMap (pY := p) f rfl) :=
  categoricalFibrations.of_isPullback (activeSquare p f).flip hf

section
open HomotopicalAlgebra
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
attribute [local instance] joyalModelCategory

private theorem right_iff {X Y S : SSet.{u}} (t : X ⟶ Y) (g : Y ⟶ S)
    [Fibration t] [WeakEquivalence t] :
    IsRightFibration (t ≫ g) ↔ IsRightFibration g := by
  have ht : trivialKanFibrations t := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms, ← joyalModelCategory_classes.1,
      MorphismProperty.rlp_eq_of_wfs (cofibrations SSet.{u}) (trivialFibrations SSet.{u})]
    exact mem_trivialFibrations t
  constructor
  · intro h n i hi
    obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations ht
    have := h n i hi
    refine ⟨fun {a b} sq ↦ ?_⟩
    have sq' : CommSq (a ≫ s) (horn (n+1) i).ι (t ≫ g) b :=
      ⟨by rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, sq.w]⟩
    exact ⟨⟨sq'.lift ≫ t, by rw [← Category.assoc, sq'.fac_left, Category.assoc, hs,
      Category.comp_id], by rw [Category.assoc, sq'.fac_right]⟩⟩
  · intro h n i hi
    have := h n i hi
    have := isRightFibration_of_trivialKanFibrations ht n i hi
    infer_instance

/-- Compare a categorical fibration with a right fibration via two
initial categorical equivalences. -/
private theorem right_of_factorization {W X Y S : SSet.{u}} [S.Quasicategory]
    (g : X ⟶ S) (hg : categoricalFibrations g)
    (j : W ⟶ X) (hj : categoricalEquivalences j)
    (i : W ⟶ Y) (r : Y ⟶ S) (w : i ≫ r = j ≫ g)
    (hi : IsCategoricalEquivalence i) (hr : IsRightFibration r) :
    IsRightFibration g := by
  have : Fibration g := by rwa [fibration_iff, joyalModelCategory_classes.2.2]
  have : Fibration r := by
    rw [fibration_iff, joyalModelCategory_classes.2.2]
    exact categoricalFibrations_of_quasicategoryIsofibrations
      (quasicategoryIsofibrations_of_isRightFibration hr)
  have : WeakEquivalence j := by
    rwa [weakEquivalence_iff, joyalModelCategory_classes.2.1]
  have : WeakEquivalence i := by
    rw [weakEquivalence_iff, joyalModelCategory_classes.2.1]
    exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hi
  exact (HigherAlgebra.ModelCategory.iff_of_fibration_factorizations
    (fun {_} q ↦ IsRightFibration q)
    (by intro A B t q _ _ _; exact right_iff t q)
    w).mp hr

end

variable [O.Quasicategory] (ho : Operad.HasInertLifts p)

include ho

private theorem edge (a : O _⦋1⦌) :
    a ∈ (activeSubcomplex p).obj (op ⦋1⦌) ↔ overActive p (SSet.yonedaEquiv.symm a) := by
  constructor
  · intro h
    apply (activity p a).mp
    have hh := h (𝟙 _)
    rwa [op_id, CategoryTheory.Functor.map_id, types_id_apply] at hh
  · intro ha θ
    apply (activity p _).mpr
    rw [← SSet.yonedaEquiv_symm_naturality_left]
    rcases stdSimplex_one_edge_eq_id_or_const (stdSimplex.{u}.map θ) with hv | ⟨i, hv⟩
    · rwa [hv, Category.id_comp]
    · rw [hv, SSet.const_comp]
      exact ho.isFactorizationSystem.right_of_isEquivalenceEdge
        (UniversalToposSheafMorphisms.isEquivalenceEdge_const _)

private theorem inclusion :
    (activeSubcomplex p : SSet.{u}).Quasicategory ∧ categoricalFibrations (activeSubcomplex p).ι := by
  refine quasicategory_and_categoricalFibrations_ι_of_edges (determined p) ?_ ?_
  · intro τ h₂ h₀
    rw [edge p ho, ← stdSimplex.δ_comp_yonedaEquiv_symm] at h₂ h₀ ⊢
    exact ho.isFactorizationSystem.right_comp (SSet.yonedaEquiv.symm τ) h₂ h₀
  · intro x y e he _
    exact (edge p ho _).mpr (ho.isFactorizationSystem.right_of_isEquivalenceEdge
      ((EdgeClass.isEquivalenceEdge_edge_iff e).mpr he))

omit ho [O.Quasicategory] in
/-- Restriction preserves a categorical equivalence when both arity
maps are categorical fibrations. Use the same active base in both squares. -/
private theorem activeEquivalence {C : SSet.{u}} (f : C ⟶ O)
    (hp : categoricalFibrations p) (hfp : categoricalFibrations (f ≫ p))
    (hf : categoricalEquivalences f) :
    categoricalEquivalences (activeMap (pY := p) f rfl) := by
  let b := 𝟙 FinitePointed.nerve.{u}
  have : (activeSubcomplex b : SSet.{u}).Quasicategory :=
    (inclusion b Operad.isInfinityOperad_id.1).1
  refine categoricalEquivalences_of_pullbackMap (activeSquare b (f ≫ p)) (activeSquare b p)
    (categoricalFibrations_le_quasicategoryIsofibrations _ hfp)
    (categoricalFibrations_le_quasicategoryIsofibrations _ hp)
    (r := 𝟙 _) (p := 𝟙 _) (q := f) (by simp) (by simp)
    (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) hf ?_ ?_
  · rfl
  · rfl

/-- Test condition .17(c) on any replacement by a categorical fibration.
Only the original and target arity maps need inert lifts. -/
private theorem replacement {C X : SSet.{u}} [C.Quasicategory] (i : C ⟶ X) (g : X ⟶ O)
    (hi : categoricalEquivalences i) (hg : categoricalFibrations g)
    (hc : Operad.HasInertLifts (i ≫ g ≫ p)) :
    (∃ (D : SSet.{u}) (j : (activeSubcomplex (i ≫ g ≫ p) : SSet.{u}) ⟶ D)
      (r : D ⟶ (activeSubcomplex p : SSet.{u})),
      j ≫ r = activeMap (pX := i ≫ g ≫ p) (pY := p) (i ≫ g) (Category.assoc i g p) ∧
        SimplicialMap.IsCategoricalEquivalence j ∧ IsRightFibration r) ↔
      IsRightFibration (activeMap (pY := p) g rfl) := by
  have := (inclusion p ho).1
  have hm := activeEquivalence (g ≫ p) i
    (categoricalFibrations.comp_mem _ _ hg ho.categoricalFibrations)
    hc.categoricalFibrations hi
  have eq : activeMap (pX := i ≫ g ≫ p) (pY := p) (i ≫ g) (Category.assoc i g p) =
      activeMap (pY := g ≫ p) i rfl ≫ activeMap (pY := p) g rfl := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext rfl
  constructor
  · rintro ⟨D, j, r, w, hj, hr⟩
    exact right_of_factorization _ (activeFibration p g hg) _ hm j r (w.trans eq) hj hr
  · exact fun h ↦ ⟨_, _, _, eq.symm,
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).mpr hm, h⟩

end ActiveSubcategory

end

section
open CategoryTheory Limits Opposite SSet HigherToposTheory HigherAlgebra
open HigherAlgebra.Quasicategory HomotopicalAlgebra
open HASpec.Ch02S03S03 HASpec.Ch04S05S01
open HASpec.Ch04S04S02I008Helpers (activeSubcomplex activeMap)
open scoped Simplicial

namespace ActiveWeak

variable {C X O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (g : X ⟶ O)

section
attribute [local instance] joyalModelCategory

private theorem trivialOfKan {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (f : A ⟶ B)
    (hf : categoricalFibrations f) (hw : simplicialGeometricWeakEquivalences f) :
    trivialKanFibrations f := by
  have : Fibration f := by rwa [fibration_iff, joyalModelCategory_classes.2.2]
  have : WeakEquivalence f := by
    rw [weakEquivalence_iff, joyalModelCategory_classes.2.1]
    exact (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_kanComplex_and_isIso f).mpr
      ⟨inferInstance, (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).mp hw⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← joyalModelCategory_classes.1,
    MorphismProperty.rlp_eq_of_wfs (cofibrations SSet.{u}) (trivialFibrations SSet.{u})]
  exact mem_trivialFibrations f

end

private theorem arityKan [C.Quasicategory] (i : C ⟶ X)
    (hc : isInfinityOperad C (i ≫ g ≫ p)) (kc : unaryKan (i ≫ g ≫ p))
    (hi : categoricalEquivalences i) (hg : categoricalFibrations (g ≫ p))
    (b : FinitePointed.nerve.{u} _⦋0⦌) :
    (pullback (g ≫ p) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _)).KanComplex := by
  obtain ⟨n, rfl⟩ := ComposableArrows.mk₀_surjective b
  have hop : Operad.IsInfinityOperad (i ≫ g ≫ p) := hc
  let t : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := SSet.const (ComposableArrows.mk₀ n)
  have he := categoricalEquivalences_baseChangeMap (f := i) (q := g ≫ p) rfl
    hop.categoricalFibrations hg hi t
  have : (pullback (i ≫ g ≫ p) t).KanComplex := hop.kanComplex_nerveFiber kc n
  have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
  have : InnerFibration (pullback.snd (g ≫ p) t) :=
    ((quasicategoryIsofibrations_iff _).mp (categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations.pullback_snd _ t hg))).1
  have := quasicategory_of_innerFibration (pullback.snd (g ≫ p) t)
  exact (kanComplex_iff_of_categoricalEquivalences he).mp inferInstance

private theorem restrictedKan {S : SSet.{u}} {q : X ⟶ S} {x : (Δ[0] : SSet.{u}) ⟶ X}
    {y : (Δ[0] : SSet.{u}) ⟶ S} (w : x ≫ q = y) (hq : categoricalFibrations q)
    (hk : ∀ b : S _⦋0⦌, (pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ S)).KanComplex)
    {K : SSet.{u}} [K.KanComplex] (t : K ⟶ simplicialOvercategory y) :
    (pullback (overcategoryMap w) t).KanComplex := by
  subst y
  rw [overcategoryMap_eq_postcomp]
  exact kanComplex_overcategoryPullback_of_kanFibers hq hk x t

private theorem trivialActiveFiber [O.Quasicategory]
    (ho : isInfinityOperad O p) (ko : unaryKan p)
    (hg : categoricalFibrations g)
    (hk : ∀ b : FinitePointed.nerve.{u} _⦋0⦌,
      (pullback (g ≫ p) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _)).KanComplex)
    (hw : Operad.Tuples.IsTupleEquivalence p g) (x : X _⦋0⦌)
    (α : (sliceAt ((g ≫ p).app (op ⦋0⦌) x)) _⦋0⦌) (ha : isActiveVertex α) :
    trivialKanFibrations (comparison p g x (SSet.const α : (Δ[0] : SSet.{u}) ⟶ _)) := by
  let t := (SSet.const α : (Δ[0] : SSet.{u}) ⟶ _)
  let y := g.app (op ⦋0⦌) x
  have hop : Operad.IsInfinityOperad p := ho
  have hq := categoricalFibrations.comp_mem _ _ hg hop.categoricalFibrations
  -- Apply the fiber test of 2.3.3.16 to the replacement over the entire arrow α.
  have hα := (Operad.Tuples.comparison_iff_active p g x hop.categoricalFibrations hq).mp
    (hw x) α ha
  have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
  have : (pullback (onSlice p y) t).KanComplex :=
    restrictedKan (SSet.const_comp (X := (Δ[0] : SSet.{u})) y p) hop.categoricalFibrations
      (by
        intro b
        obtain ⟨n, rfl⟩ := ComposableArrows.mk₀_surjective b
        exact hop.kanComplex_nerveFiber ko n) t
  have : (pullback (onSlice g x ≫ onSlice p y) t).KanComplex :=
    restrictedKan (SSet.const_comp (X := (Δ[0] : SSet.{u})) x (g ≫ p))
      (categoricalFibrations.comp_mem _ _ hg hop.categoricalFibrations) hk t
  exact trivialOfKan (comparison p g x t)
    (categoricalFibrations_restrictOvercategoryMap
      (SSet.const_comp x g) (SSet.const_comp y p) hg t) hα

/-- A trivial comparison over a family gives a trivial strict fiber
at any vertex lying over that family. -/
private theorem restrictPoint {A B S K : SSet.{u}} (f : A ⟶ B) (q : B ⟶ S) (t : K ⟶ S)
    (h : trivialKanFibrations (baseChangeMap (r := f) (q := q) rfl t))
    (v : (Δ[0] : SSet.{u}) ⟶ B) (u : (Δ[0] : SSet.{u}) ⟶ K) (hu : u ≫ t = v ≫ q) :
    trivialKanFibrations (pullback.snd f v) := by
  let w : f ≫ q = f ≫ q := rfl
  let m := baseChangeMap w t
  let y : Δ[0] ⟶ pullback q t := pullback.lift v u hu.symm
  have sq := (IsPullback.of_hasPullback m y).paste_horiz (isPullback_baseChangeMap w t)
  rw [show y ≫ pullback.fst q t = v from pullback.lift_fst _ _ _] at sq
  exact (HigherAlgebra.Fibrations.trivialKanFibrations_iff_pullback_snd sq).mp (trivialKanFibrations.pullback_snd _ _ h)

private theorem activeEdge (e : (Δ[1] : SSet.{u}) ⟶ (activeSubcomplex p : SSet.{u})) :
    ∃ (M N : FinitePointed.{u}) (β : M ⟶ N),
      e ≫ (activeSubcomplex p).ι ≫ p = nerveEdge β ∧ β.toFun ⁻¹' {none} = {none} := by
  let a := SSet.yonedaEquiv e
  have ha := a.property (𝟙 ⦋1⦌)
  rw [op_id, CategoryTheory.Functor.map_id, types_id_apply] at ha
  obtain ⟨M, N, β, hb, hβ⟩ := ha
  refine ⟨M, N, β, ?_, (FinitePointed.active_iff_exists _ _ _).mpr (Classical.skolem.mp hβ)⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, nerveEdge]
  exact hb.trans (Equiv.apply_symm_apply _ _).symm

/-- The point of the arity slice records the entire active arrow. -/
private theorem activePoint (y : (activeSubcomplex p : SSet.{u}) _⦋0⦌)
    (a : (Δ[0] : SSet.{u}) ⟶ sliceAt y) :
    ∃ α : (sliceAt (p.app (op ⦋0⦌) y.val)) _⦋0⦌, isActiveVertex α ∧
      (SSet.const α : (Δ[0] : SSet.{u}) ⟶ _) =
        (a ≫ onSlice (activeSubcomplex p).ι y) ≫ onSlice p y.val := by
  let b := p.app (op ⦋0⦌) y.val
  let z := (a ≫ onSlice (activeSubcomplex p).ι y) ≫ onSlice p y.val
  let v := SSet.yonedaEquiv z
  have hv : isActiveVertex (b := b) v := by
    unfold isActiveVertex
    rw [simplicialOvercategoryVertexEquiv_apply_val]
    let d := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ _)
    let φ := (simplicialOvercategoryHomEquiv d Δ[0] a).val
    let e := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ φ
    have w : d ≫ (activeSubcomplex p).ι ≫ p = SSet.const b := SSet.const_comp _ _
    have hz : z = a ≫ overcategoryMap w := rfl
    have he := HigherAlgebra.Quasicategory.overcategoryMap_extension w a
    have eq : SSet.yonedaEquiv.symm v = z := Equiv.symm_apply_apply _ _
    rw [eq, hz, he, ← Category.assoc]
    exact activeEdge p e
  refine ⟨v, hv, ?_⟩
  exact (SSet.yonedaEquiv_symm_zero v).symm.trans (Equiv.symm_apply_apply _ _)

private theorem liftSpacesOfSlices {A B : SSet.{u}} (f : A ⟶ B)
    (h : ∀ x : A _⦋0⦌, HigherAlgebra.Fibrations.HasContractibleKanFibers (onSlice f x)) :
    HigherAlgebra.Fibrations.HasContractibleLiftSpaces f := by
  have he {x : (Δ[0] : SSet.{u}) ⟶ A} {y : (Δ[0] : SSet.{u}) ⟶ B} (w : x ≫ f = y)
      (ht : HigherAlgebra.Fibrations.HasContractibleKanFibers (overcategoryMap w)) :
      HigherAlgebra.Fibrations.HasContractibleKanFibers (simplicialOvercategoryPostcomp x f) := by
    subst y
    rwa [overcategoryMap_eq_postcomp] at ht
  intro x
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  rw [SSet.yonedaEquiv_symm_zero]
  exact he (SSet.const_comp v f) (h v)

private theorem rightOfTrivial (hg : categoricalFibrations g)
    (ht : ∀ (x : X _⦋0⦌) (α : (sliceAt ((g ≫ p).app (op ⦋0⦌) x)) _⦋0⦌),
      isActiveVertex α → trivialKanFibrations (comparison p g x (SSet.const α : Δ[0] ⟶ _))) :
    IsRightFibration (activeMap (pY := p) g rfl) := by
  let F := activeMap (pY := p) g rfl
  let j := (activeSubcomplex (g ≫ p)).ι
  let k := (activeSubcomplex p).ι
  have : InnerFibration F := ((quasicategoryIsofibrations_iff _).mp
    (categoricalFibrations_le_quasicategoryIsofibrations _ (ActiveSubcategory.activeFibration p g hg))).1
  apply (HigherAlgebra.Fibrations.isRightFibration_iff_hasContractibleLiftSpaces F).mpr
  apply liftSpacesOfSlices
  intro x a
  let y := F.app (op ⦋0⦌) x
  have sq := HigherAlgebra.Quasicategory.isPullback_overcategoryMap (ActiveSubcategory.activeSquare p g).flip
    (SSet.const_comp (X := (Δ[0] : SSet.{u})) x j) (SSet.const_comp x F)
    (SSet.const_comp x.val g) (SSet.const_comp y k)
  have ss := (IsPullback.of_hasPullback (onSlice F x) a).paste_horiz sq
  apply (HigherAlgebra.Fibrations.trivialKanFibrations_iff_pullback_snd ss).mpr
  obtain ⟨α, ha, hα⟩ := activePoint p y a
  exact restrictPoint (onSlice g x.val) (onSlice p y.val) _ (ht x.val α ha)
    (a ≫ onSlice k y) (𝟙 _) ((Category.id_comp _).trans hα)

private theorem compatible [X.Quasicategory] (h : isInfinityOperad X (g ≫ p))
    (hg : isOperadMap (g ≫ p) p g) : hasInertLifts p g := by
  intro x M N β hx hβ
  obtain ⟨y, e, he, hco⟩ := h.1 M N β hβ x hx
  have hover : SSet.yonedaEquiv.symm e.edge ≫ g ≫ p = nerveEdge β := by
    rw [SSet.yonedaEquiv_symm_comp, he]
    rfl
  refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, hover, hco, hg.2 _ ⟨⟨M, N, β, hover, hβ⟩, hco⟩⟩
  rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

variable [O.Quasicategory] [C.Quasicategory]

/-- Test on any fixed categorical-fibration replacement of an operad map. -/
private theorem onReplacement (i : C ⟶ X) (ho : isInfinityOperad O p) (ko : unaryKan p)
    (hc : isInfinityOperad C (i ≫ g ≫ p)) (kc : unaryKan (i ≫ g ≫ p))
    (hf : isOperadMap (i ≫ g ≫ p) p (i ≫ g))
    (hi : categoricalEquivalences i) (hg : categoricalFibrations g)
    (hw : isWeakApproximation p (i ≫ g)) :
    IsRightFibration (activeMap (pY := p) g rfl) := by
  have hto : Operad.IsInfinityOperad p := ho
  have htc : Operad.IsInfinityOperad (i ≫ g ≫ p) := hc
  have hx := categoricalFibrations.comp_mem _ _ hg hto.categoricalFibrations
  have htu := (HABook.weakApproximationIffTupleEquivalences O p ho ko C (i ≫ g)
    (compatible p _ hc hf)).mp hw
  have eq := Operad.Tuples.iff_of_equivalence p i g hto.categoricalFibrations hi
    htc.categoricalFibrations hx
  exact rightOfTrivial p g hg (trivialActiveFiber p g ho ko hg
    (arityKan p g i hc kc hi hx) (eq.2.mp htu))

end ActiveWeak

end

section
open CategoryTheory Limits Opposite SSet HigherToposTheory HigherAlgebra
open HigherAlgebra.FactorizationSystems
open scoped Simplicial CategoryTheory.Prod

namespace ActiveTriangles

variable {O : SSet.{u}}

/-- An arrow represented by a point of the slice. -/
private noncomputable def incoming {x : (Δ[0] : SSet.{u}) ⟶ O}
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory x) : Δ[1] ⟶ O :=
  (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryHomEquiv x Δ[0] v).val

/-- Restricting to the source of the fixed edge gives the first side
of the triangle. Restricting to the target gives its long side. -/
private theorem side {f : (Δ[1] : SSet.{u}) ⟶ O}
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory f) (i : Fin 2) (j : Fin 3)
    (hj : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ j) :
    stdSimplex.δ j ≫ (simplicialJoinStdIso 0 1).inv ≫ (simplicialOvercategoryHomEquiv f Δ[0] v).val =
      incoming (v ≫ simplicialOvercategoryRestrict (p := f) (stdSimplex.δ i) rfl) := by
  have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [hj, CategoryTheory.Functor.map_id] at h
  rw [incoming, simplicialOvercategoryHomEquiv_restrict]
  refine (Iso.eq_inv_comp _).mpr ?_
  have h' := congrArg (· ≫ (simplicialJoinStdIso 0 1).inv ≫
    (simplicialOvercategoryHomEquiv f Δ[0] v).val) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at h'
  exact h'.symm

/-- Active means that no ordinary element maps to the basepoint. -/
private def Active (p : O ⟶ FinitePointed.nerve.{u}) (a : (Δ[1] : SSet.{u}) ⟶ O) : Prop :=
  ∃ (M N : FinitePointed.{u}) (β : M ⟶ N), a ≫ p = nerveEdge β ∧ β.toFun ⁻¹' {none} = {none}

variable [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}) (ho : Operad.HasInertLifts p)

include ho

private theorem long {f : (Δ[1] : SSet.{u}) ⟶ O} (hf : Active p f)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory f)
    (h : Active p (incoming (v ≫ simplicialOvercategoryRestrict (p := f)
      (stdSimplex.δ (1 : Fin 2)) rfl))) :
    Active p (incoming (v ≫ simplicialOvercategoryRestrict (p := f)
      (stdSimplex.δ (0 : Fin 2)) rfl)) := by
  let σ := (simplicialJoinStdIso 0 1).inv ≫ (simplicialOvercategoryHomEquiv f Δ[0] v).val
  have h₀ : stdSimplex.δ 0 ≫ σ = f := by
    have he : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
        simplicialJoinInr Δ[0] Δ[1] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg SSet.stdSimplex.map (by decide)
    unfold σ
    rw [← Category.assoc, he]
    exact (simplicialOvercategoryHomEquiv f Δ[0] v).property
  rw [← side v 1 2 (by decide)] at h
  rw [← side v 0 1 (by decide)]
  exact ho.isFactorizationSystem.right_comp σ h (by rw [h₀]; exact hf)

private theorem moveInSlice (x : (Δ[0] : SSet.{u}) ⟶ O)
    (a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory x) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory x,
      stdSimplex.δ 1 ≫ l = a ∧ Operad.IsInertEdge p (l ≫ simplicialOvercategoryProjection x) ∧
      Active p (incoming (stdSimplex.δ 0 ≫ l)) := by
  obtain ⟨z, hz, _⟩ := exists_finalFactorization x a ho.isFactorizationSystem
  have h₁ : Operad.IsInertEdge p (firstLeg x a z.val) :=
    (mem_fullSubcategory_obj_zero _ _).mp z.property
  let u := SSet.yonedaEquiv.symm z.val
  let d := (simplicialUndercategoryHomEquiv a Δ[0] u).val
  let l := (simplicialJoinStdIso 0 0).inv ≫ d
  refine ⟨l, ?_, ?_, ?_⟩
  · unfold l
    rw [← Category.assoc, stdSimplex_δ_one_joinStdIso_inv]
    exact (simplicialUndercategoryHomEquiv a Δ[0] u).property
  · rw [firstLeg, simplicialUndercategoryVertexEquiv_apply_val, ← Category.assoc] at h₁
    exact h₁
  · have he : stdSimplex.δ 0 ≫ l = u ≫ simplicialUndercategoryProjection a := by
      unfold l
      rw [← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv,
        simplicialUndercategoryProjection_homEquiv]
    rw [he, incoming]
    rw [secondLeg, simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp] at hz
    exact hz

private theorem move {f : (Δ[1] : SSet.{u}) ⟶ O} (hf : Active p f)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory f) :
    ∃ t : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory f, stdSimplex.δ 1 ≫ t = v ∧
      (∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[1],
        Operad.IsInertEdge p (a ≫ t ≫ simplicialOvercategoryProjection f)) ∧
      ∀ i : Fin 2, Active p (incoming ((stdSimplex.δ 0 ≫ t) ≫
        simplicialOvercategoryRestrict (p := f) (stdSimplex.δ i) rfl)) := by
  let j := stdSimplex.δ.{u} (1 : Fin 2)
  let r := simplicialOvercategoryRestrict (p := f) j rfl
  have hr : trivialKanFibrations r :=
    HigherToposTheory.Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      j ((isLeftAnodyne_iff_leftAnodyneExtensions _).mp isLeftAnodyne_stdSimplex_δ_one) rfl
  obtain ⟨l, hl, hi, ha⟩ := moveInSlice p ho (j ≫ f) (v ≫ r)
  have : HasLiftingProperty j r := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
    exact hr j (by infer_instance)
  have sq : CommSq v j r l := ⟨hl.symm⟩
  let t := sq.lift
  have ht : t ≫ r = l := sq.fac_right
  have hfirst : Active p (incoming ((stdSimplex.δ 0 ≫ t) ≫ r)) := by
    rw [Category.assoc, ht]
    exact ha
  refine ⟨t, sq.fac_left, ?_, ?_⟩
  · intro a
    have hπ : r ≫ simplicialOvercategoryProjection (j ≫ f) =
        simplicialOvercategoryProjection f := simplicialOvercategoryRestrict_projection _ _
    rcases stdSimplex_one_edge_eq_id_or_const a with h | ⟨k, h⟩
    · rw [h, Category.id_comp, ← hπ, ← Category.assoc, ht]
      exact hi
    · rw [h, SSet.const_comp]
      exact ho.isFactorizationSystem.left_of_isEquivalenceEdge
        (UniversalToposSheafMorphisms.isEquivalenceEdge_const _)
  · intro i
    fin_cases i
    · exact long p ho hf _ hfirst
    · exact hfirst

end ActiveTriangles

end

section
open CategoryTheory Limits Opposite SSet HigherToposTheory HigherAlgebra
open HigherAlgebra.Quasicategory ActiveTriangles
open HASpec.Ch04S04S02I008Helpers (activeSubcomplex activeMap)
open scoped Simplicial

namespace ActiveFiber

variable {X O : SSet.{u}}

private theorem sliceTrivial {f : X ⟶ O} (hf : IsRightFibration f)
    {x : (Δ[0] : SSet.{u}) ⟶ X} {y : (Δ[0] : SSet.{u}) ⟶ O} (w : x ≫ f = y) :
    trivialKanFibrations (overcategoryMap w) := by
  subst y
  rw [overcategoryMap_eq_postcomp]
  exact hf.trivialKanFibrations_simplicialOvercategoryPostcomp_point x

variable [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u})
  (ho : Operad.HasInertLifts p) (g : X ⟶ O)
  (hr : IsRightFibration (activeMap (pY := p) g rfl))

include ho

private theorem asActive (a : (Δ[1] : SSet.{u}) ⟶ O) (ha : Active p a) :
    ∃ u : (Δ[1] : SSet.{u}) ⟶ (activeSubcomplex p : SSet.{u}),
      u ≫ (activeSubcomplex p).ι = a := by
  have hb : SSet.yonedaEquiv a ∈ (activeSubcomplex p).obj (op ⦋1⦌) := by
    intro θ
    rw [SSet.yonedaEquiv_naturality]
    have h : ∃ (M N : FinitePointed.{u}) (β : M ⟶ N),
        (SSet.stdSimplex.map θ ≫ a) ≫ p = nerveEdge β ∧ β.toFun ⁻¹' {none} = {none} := by
      rcases stdSimplex_one_edge_eq_id_or_const (stdSimplex.{u}.map θ) with ht | ⟨i, ht⟩
      · rw [ht, Category.id_comp]
        exact ha
      · rw [ht, SSet.const_comp]
        exact ho.isFactorizationSystem.right_of_isEquivalenceEdge
          (UniversalToposSheafMorphisms.isEquivalenceEdge_const _)
    obtain ⟨M, N, β, he, hv⟩ := h
    refine ⟨M, N, β, ?_, Classical.skolem.mpr ((FinitePointed.active_iff_exists M N β).mp hv)⟩
    rw [← SSet.yonedaEquiv_comp, he, nerveEdge]
    exact Equiv.apply_symm_apply _ _
  let v : (activeSubcomplex p : SSet.{u}) _⦋1⦌ := ⟨SSet.yonedaEquiv a, hb⟩
  refine ⟨SSet.yonedaEquiv.symm v, ?_⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact Equiv.symm_apply_apply _ _

include hr

/-- A right fibration on active arrows gives contractible spaces of
lifts of incoming active arrows in the unrestricted slice. -/
private theorem ofActive {x : (Δ[0] : SSet.{u}) ⟶ X} {y : (Δ[0] : SSet.{u}) ⟶ O} (w : x ≫ g = y)
    (a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory y) (ha : Active p (incoming a)) :
    trivialKanFibrations (pullback.snd (overcategoryMap w) a) := by
  obtain ⟨u, hu⟩ := asActive p ho _ ha
  let k := (activeSubcomplex p).ι
  let z := stdSimplex.δ (0 : Fin 2) ≫ u
  have hz : z ≫ k = y := by
    unfold z k
    rw [Category.assoc, hu, incoming, ← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv]
    exact (simplicialOvercategoryHomEquiv y Δ[0] a).property
  have sq := ActiveSubcategory.activeSquare p g
  have hw := hz.trans w.symm
  have hs := HigherAlgebra.Quasicategory.isPullback_overcategoryMap sq.flip (sq.lift_snd _ _ hw)
    (sq.lift_fst _ _ hw) w hz
  let d := (simplicialJoinStdIso 0 0).hom ≫ u
  have hd : simplicialJoinInr Δ[0] Δ[0] ≫ d = z := by
    unfold d
    rw [← stdSimplex_δ_zero_joinStdIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
  let a' := (simplicialOvercategoryHomEquiv z Δ[0]).symm ⟨d, hd⟩
  have ht : a' ≫ overcategoryMap hz = a := by
    apply (simplicialOvercategoryHomEquiv y Δ[0]).injective
    apply Subtype.ext
    rw [HigherAlgebra.Quasicategory.overcategoryMap_extension hz]
    have he : (simplicialOvercategoryHomEquiv z Δ[0] a').val = d :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [he]
    unfold d k
    rw [Category.assoc, hu, incoming, Iso.hom_inv_id_assoc]
  have hp := (IsPullback.of_hasPullback (overcategoryMap (sq.lift_fst _ _ hw)) a').paste_horiz hs
  rw [ht] at hp
  exact (HigherAlgebra.Fibrations.trivialKanFibrations_iff_pullback_snd hp).mp
    (trivialKanFibrations.pullback_snd _ _ (sliceTrivial hr (sq.lift_fst _ _ hw)))

/-- Identify the target of the relative comparison for one endpoint. -/
private noncomputable abbrev family (e : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :
    relativeSimplicialOvercategory (stdSimplex.δ i) e g ⟶ simplicialOvercategory (e ≫ g) :=
  pullback.snd _ _

omit ho hr [O.Quasicategory] in
private theorem change_eq {K : SSet.{u}} {x : K ⟶ X} {y : K ⟶ O} (w : x ≫ g = y) :
    simplicialOvercategoryChange (r := y) x (𝟙 _) g (by rw [Category.id_comp, w]) =
      overcategoryMap w := by
  subst y
  exact (overcategoryMap_eq_postcomp _ _).symm

private noncomputable abbrev leg (e : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :=
  simplicialOvercategoryChange (r := stdSimplex.δ i ≫ e ≫ g) (stdSimplex.δ i ≫ e)
    (𝟙 (Δ[0] : SSet.{u})) g (by rw [Category.id_comp, Category.assoc])

private theorem sideFiber (e : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (e ≫ g))
    (hv : Active p (incoming (v ≫ simplicialOvercategoryRestrict (p := e ≫ g)
      (stdSimplex.δ i) rfl))) :
    trivialKanFibrations (pullback.snd (family g e i) v) := by
  let t := simplicialOvercategoryRestrict (p := e ≫ g) (stdSimplex.δ i) rfl
  let m := leg g e i
  have sq := (IsPullback.of_hasPullback (pullback.snd m t) v).paste_horiz
    (IsPullback.of_hasPullback m t)
  apply (HigherAlgebra.Fibrations.trivialKanFibrations_iff_pullback_snd sq).mpr
  unfold m leg
  rw [change_eq g (Category.assoc (stdSimplex.δ i) e g)]
  exact ofActive p ho g hr _ (v ≫ t) hv

/-- The comparison for restriction to the first endpoint is trivial.
This computes the full space of triangle lifts from that of the first side. -/
private theorem triangleFiber (hg : categoricalFibrations g)
    (e : (Δ[1] : SSet.{u}) ⟶ X)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (e ≫ g))
    (hv : Active p (incoming (v ≫ simplicialOvercategoryRestrict (p := e ≫ g)
      (stdSimplex.δ (1 : Fin 2)) rfl))) :
    trivialKanFibrations (pullback.snd (simplicialOvercategoryPostcomp e g) v) := by
  have : InnerFibration g := ((quasicategoryIsofibrations_iff _).mp
    (categoricalFibrations_le_quasicategoryIsofibrations _ hg)).1
  let k := stdSimplex.δ.{u} (1 : Fin 2)
  have ha := trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne
    k isLeftAnodyne_stdSimplex_δ_one e g
  have w := simplicialOvercategoryRelativeComparison_snd k e g
  rw [← baseChangeMap_snd w v]
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations.of_isPullback (isPullback_baseChangeMap w v) ha)
    (sideFiber p ho g hr e 1 v hv)

omit ho hr [O.Quasicategory] in
private theorem coTransfer {A B C D : SSet.{u}} {a : A ⟶ B} {b : A ⟶ C} {m : B ⟶ D} {t : C ⟶ D}
    (sq : IsPullback a b m t) (h : IsCocartesianFibration (pullback.snd m t)) :
    IsCocartesianFibration b :=
  isCocartesianFibration_of_isPullback
    (IsPullback.of_horiz_isIso (fst := sq.isoPullback.hom) (g := 𝟙 C)
      ⟨sq.isoPullback_hom_snd.trans (Category.comp_id _).symm⟩) h

omit ho hr in
private theorem coSide [X.Quasicategory] (hg : SimplicialMap.IsCategoricalFibration g)
    (hl : Operad.HasCompatibleInertLifts p g) (e : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2)
    (t : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (e ≫ g))
    (ht : ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[1],
      Operad.IsInertEdge p (a ≫ t ≫ simplicialOvercategoryProjection (e ≫ g))) :
    IsCocartesianFibration (pullback.snd (family g e i) t) := by
  let j := simplicialOvercategoryRestrict (p := e ≫ g) (stdSimplex.δ i) rfl
  have sq := (IsPullback.of_hasPullback (pullback.snd (leg g e i) j) t).paste_horiz
    (IsPullback.of_hasPullback (leg g e i) j)
  apply coTransfer sq
  unfold leg
  rw [change_eq g (Category.assoc (stdSimplex.δ i) e g)]
  apply hl.sliceRestriction p g hg
  intro a
  rw [Category.assoc, simplicialOvercategoryRestrict_projection]
  exact ht a

end ActiveFiber

end

section
open CategoryTheory Limits Opposite SSet HigherToposTheory HigherAlgebra
open HigherAlgebra.Quasicategory ActiveTriangles ActiveFiber
open HASpec.Ch04S04S02I008Helpers (activeSubcomplex activeMap)
open scoped Simplicial

namespace AmbientCartesian

private theorem cartesian {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (g : X ⟶ O)
    (ho : Operad.HasInertLifts p) (hg : categoricalFibrations g)
    (hl : Operad.HasCompatibleInertLifts p g)
    (hr : IsRightFibration (activeMap (pY := p) g rfl))
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : Active p (e ≫ g)) :
    IsCartesianEdge g e := by
  have hf : SimplicialMap.IsCategoricalFibration g :=
    (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).mpr hg
  have : InnerFibration g := hf.innerFibration
  let k := stdSimplex.δ.{u} (0 : Fin 2)
  have h := isRightFibration_simplicialOvercategoryRelativeComparison k e g
  refine HigherAlgebra.Fibrations.trivialKanFibrations_of_finalFibers (simplicialOvercategoryRelativeComparison_snd k e g) h ?_
  intro v
  obtain ⟨t, ht, hi, ha⟩ := move p ho he v
  refine ⟨t, ht, ?_, coSide p g hf hl e 0 t hi,
    triangleFiber p ho g hr hg e _ (ha 1), sideFiber p ho g hr e 0 _ (ha 0)⟩
  rw [← overcategoryMap_eq_postcomp]
  exact hl.sliceRestriction p g hf e _ rfl t hi

end AmbientCartesian

end

section
open CategoryTheory Limits Opposite SSet HigherAlgebra HigherToposTheory
open HASpec.Ch02S03S03 HASpec.Ch04S05S01
open HASpec.Ch04S04S02I008Helpers (activeSubcomplex activeMap)
open scoped Simplicial
namespace ActiveLifting

variable {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
  (p : O ⟶ FinitePointed.nerve.{u}) (g : X ⟶ O)

omit [X.Quasicategory] in
private theorem lift (ho : isInfinityOperad O p)
    (hr : IsRightFibration (activeMap (pY := p) g rfl))
    (x : X _⦋0⦌) (a : (Δ[1] : SSet.{u}) ⟶ O)
    (ha : stdSimplex.δ 0 ≫ a = SSet.const (g.app (op ⦋0⦌) x))
    (hb : ∃ (M N : FinitePointed.{u}) (β : M ⟶ N),
      a ≫ p = nerveEdge β ∧ β.toFun ⁻¹' {none} = {none}) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ (activeSubcomplex (g ≫ p) : SSet.{u}),
      stdSimplex.δ 0 ≫ e ≫ (activeSubcomplex (g ≫ p)).ι = SSet.const x ∧
      (e ≫ (activeSubcomplex (g ≫ p)).ι) ≫ g = a := by
  obtain ⟨u, hu⟩ := ActiveFiber.asActive p ho.1 a hb
  have sq := ActiveSubcategory.activeSquare p g
  have w : (stdSimplex.δ 0 ≫ u) ≫ (activeSubcomplex p).ι = SSet.const x ≫ g := by
    rw [Category.assoc, hu, ha, SSet.const_comp]
  obtain ⟨e, he, hf, _⟩ := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).mp hr).1.2
    u (sq.lift _ _ w) (sq.lift_fst _ _ _)
  refine ⟨e, ?_, ?_⟩
  · rw [← Category.assoc, he, sq.lift_snd]
  · rw [Category.assoc, ← sq.w, ← Category.assoc, hf, hu]

private theorem strongOnReplacement
    (ho : isInfinityOperad O p) (hg : categoricalFibrations g)
    (hl : hasInertLifts p g) (hr : IsRightFibration (activeMap (pY := p) g rfl)) :
    approximationConditions p g := by
  constructor
  · intro c N hc i
    obtain ⟨e, he, hb, hco, hi⟩ := hl c N _ (finStarRho N i) hc (FinitePointed.isInert_ρ N i)
    refine ⟨e, he, hb, ?_, hi⟩
    apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst]
    exact hco
  · intro x a ha hb
    obtain ⟨e, he, he'⟩ := lift p g ho hr x a ha hb
    refine ⟨_, he, he', AmbientCartesian.cartesian p g ho.1 hg hl hr _ ?_⟩
    unfold ActiveTriangles.Active
    simpa only [Category.assoc] using ActiveWeak.activeEdge (g ≫ p) e

end ActiveLifting

end

section
open CategoryTheory SSet HigherAlgebra HigherToposTheory HomotopicalAlgebra
open HASpec.Ch02S03S03 HASpec.Ch04S05S01
open HASpec.Ch04S04S02I008Helpers (activeMap activeSubcomplex)

attribute [local instance] joyalModelCategory

/-- Higher Algebra, Corollary 2.3.3.17 (September 2017, pp. 264–265).
Use one categorical-fibration replacement for all three conditions. -/
public theorem approximationIffActiveRightFibration :
    HASpec.approximationIffActiveRightFibration.{u} := by
  intro C O hC hO q p hc ho kc ko f hf
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨X, i, g, rfl, hi, hg⟩ :
      ∃ (X : SSet.{u}) (i : C ⟶ X) (g : X ⟶ O),
        i ≫ g = f ∧ categoricalEquivalences i ∧ categoricalFibrations g := by
    let d := MorphismProperty.factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) f
    refine ⟨_, d.i, d.p, d.fac, ?_, ?_⟩
    · rw [← joyalModelCategory_classes.2.1]
      exact d.hi.2
    · rw [← joyalModelCategory_classes.2.2]
      exact d.hp
  have : InnerFibration g := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _ hg)).1
  have : X.Quasicategory := quasicategory_of_innerFibration g
  have tests := HABook.approximationFactorizationIndependence O p ho C (i ≫ g) X i g rfl
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hi)
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 hg)
  have right := ActiveSubcategory.replacement p ho.1 i g hi hg hc.1
  have hmap : isOperadMap (i ≫ g ≫ p) p (i ≫ g) := ⟨Category.assoc _ _ _, hf⟩
  have ab := HABook.approximationImpliesWeakApproximation O p ho C (i ≫ g)
  have bc := ActiveWeak.onReplacement p g i ho ko hc kc hmap hi hg
  have ca (hr : IsRightFibration (activeMap (pY := p) g rfl)) : isApproximation p (i ≫ g) := by
    have hop : Operad.IsInfinityOperad p := ho
    have hcp : Operad.IsInfinityOperad (i ≫ g ≫ p) := hc
    have hl := (Operad.Tuples.iff_of_equivalence p i g hop.categoricalFibrations hi
      hcp.categoricalFibrations (categoricalFibrations.comp_mem _ _ hg hop.categoricalFibrations)).1.mp
        (ActiveWeak.compatible p (i ≫ g) hc hmap)
    exact tests.1.mpr (ActiveLifting.strongOnReplacement p g ho hg hl hr)
  exact ⟨⟨ab, fun hw ↦ ca (bc hw)⟩, ⟨fun hw ↦ right.mpr (bc hw),
    fun hr ↦ ab (ca (right.mp hr))⟩⟩

end

end HABook
