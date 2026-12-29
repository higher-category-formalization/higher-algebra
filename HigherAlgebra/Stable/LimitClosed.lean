module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.HomotopyPullback
import HigherAlgebra.Stable.Product
import HigherToposTheory.Chapter5.FixedShapeTowerColimits
import HigherToposTheory.Chapter5.PresheafLocalizationLimits
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts

/-!
# The subcategory of stable quasicategories

Stable quasicategories and exact functors satisfy the closure conditions that are recorded in
`LimitClosedCatSubcategory`. These conditions concern products, pullbacks along categorical
fibrations, limits of towers of categorical fibrations, and arrow categories. They are the input for
statements on sections of fibrations.

Since the exact functors between stable quasicategories are those that preserve finite colimits, the
conditions on functors come from the known subcategory of quasicategories with finite colimits. It
remains to see that the limits are stable. In the limit of a tower, pullback squares and pushout
squares are detected by the projections, and so are initial objects.

The subcategory in `HigherAlgebra.Stable.StableSubcategory` has the same objects and morphisms, but
it is given in the form that the criterion for small limits uses.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.SubcategoryLimitClosureComplete
open LeanFormalizations.Quasicategories (IsZero IsInitial IsFinal)
open HigherAlgebra.Pointed
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

private theorem finite_initial : (⊥_ SSet.{u}).Finite := by
  let E : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}
  have : IsEmpty (⊥_ SSet.{u}).N :=
    ⟨fun x => ((initial.to E).app (op ⦋x.dim⦌) x.simplex).elim⟩
  exact ⟨inferInstance⟩

/-- The limit of a tower of stable quasicategories is stable if the transition functors are
categorical fibrations and exact. -/
theorem isStable_limit_of_tower (F : ℕᵒᵖ ⥤ SSet.{u})
    (hq : ∀ n : ℕ, (F.obj (op n)).Quasicategory) (hF : ∀ n : ℕ, IsStable (F.obj (op n)))
    (hfib : ∀ n : ℕ, SSet.categoricalFibrations (F.map (homOfLE (Nat.le_succ n)).op))
    (hmor : ∀ n : ℕ, IsExact (F.map (homOfLE (Nat.le_succ n)).op)) : IsStable (limit F) := by
  have hc (K : SSet.{u}) [K.Finite] := colimitDiagrams_limit_categoricalFibrationTower (K := K) F
    hq hfib (fun n => (hF n).admitsFiniteColimits K)
    (fun n => (preservesFiniteColimits_iff_isExact (hF _) (hF _)).2 (hmor n) K)
  have hl (K : SSet.{u}) [K.Finite] := limitDiagrams_limit_categoricalFibrationTower (K := K) F hq
    hfib (fun n p => by
      obtain ⟨c, hc⟩ := (hF n).exists_isInfinityLimit p
      exact ⟨_, (simplicialOvercategoryVertexEquiv _ c).property,
        (isInfinityLimit_iff_isLimitDiagram _ _).1 hc⟩)
    (fun n => (preservesFiniteLimits_iff_isExact (hF _) (hF _)).2 (hmor n) K)
  have := finite_initial.{u}
  have : (limit F).Quasicategory := (hc (⊥_ SSet.{u})).1
  refine isStable_iff_admitsPullbacks_and_admitsPushouts.2
    ⟨?_, (hl (Λ[2, 2] : SSet.{u})).2.1, (hc (Λ[2, 0] : SSet.{u})).2.1, fun σ => ?_⟩
  · obtain ⟨c, -, h⟩ := (hl (⊥_ SSet.{u})).2.1 (initial.to _)
    refine ⟨_, ?_, isFinal_apex_of_empty_limit c h⟩
    rw [isInitial_iff_isColimitDiagram_empty, (hc (⊥_ SSet.{u})).2.2]
    intro n
    rw [Category.assoc, SSet.const_comp, ← isInitial_iff_isColimitDiagram_empty,
      ← SSet.yonedaEquiv_comp, Category.assoc]
    exact (isZero_of_isFinal (hF n).1.choose_spec
      (isFinal_apex_of_empty_limit _ (((hl (⊥_ SSet.{u})).2.2 c).1 h n))).1
  · have h₁ : IsPushoutSquare σ ↔ ∀ n, IsPushoutSquare (σ ≫ limit.π F (op n)) :=
      (hc (Λ[2, 0] : SSet.{u})).2.2 (horn20RightConeIsoSquare.hom ≫ σ)
    have h₂ : IsPullbackSquare σ ↔ ∀ n, IsPullbackSquare (σ ≫ limit.π F (op n)) :=
      (hl (Λ[2, 2] : SSet.{u})).2.2 (horn22LeftConeIsoSquare.hom ≫ σ)
    rw [h₁, h₂]
    exact forall_congr' fun n => (hF n).isPushoutSquare_iff_isPullbackSquare _

private abbrev rightExact : LimitClosedCatSubcategory.{u, u} :=
  colimitLimitClosedCatSubcategory fun K => K.Finite

private theorem rightExact_obj {X : SSet.{u}} (h : X.Quasicategory ∧ IsStable X) :
    rightExact.Obj X :=
  ⟨h.1, fun _ hK d => have := h.1; have := hK; h.2.admitsFiniteColimits _ d⟩

private theorem rightExact_mor_iff {X Y : SSet.{u}} (hX : X.Quasicategory ∧ IsStable X)
    (hY : Y.Quasicategory ∧ IsStable Y) (F : X ⟶ Y) : rightExact.Mor F ↔ IsExact F := by
  have := hX.1
  have := hY.1
  rw [← preservesFiniteColimits_iff_isExact hX.2 hY.2]
  exact ⟨fun h K hK c => h.2.2 hK c, fun h => ⟨hX.1, hY.1, fun K hK c => have := hK; h K c⟩⟩

private theorem isStable_of_iso {X Y : SSet.{u}} (e : X ≅ Y) (hX : X.Quasicategory)
    (hY : Y.Quasicategory) (h : IsStable X) : IsStable Y :=
  (isStable_iff_of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso e.hom)).1 h

/-- The subcategory of stable quasicategories and exact functors. It is closed under products,
pullbacks along categorical fibrations, limits of towers of categorical fibrations, and passage to
arrow categories. -/
@[expose] def stableCatSubcategory : LimitClosedCatSubcategory.{u, u} where
  Obj X := X.Quasicategory ∧ IsStable X
  Mor F := (colimitLimitClosedCatSubcategory.{u, u} fun K => K.Finite).Mor F
  quasicategory_of_obj h := h.1
  mor_id h := by exact rightExact.mor_id (rightExact_obj h)
  mor_comp h h' := by exact rightExact.mor_comp h h'
  obj_of_categoricalEquivalence f hX hY hf := by
    have := hX.1
    exact ⟨hY, (isStable_iff_of_categoricalEquivalences hf).1 hX.2⟩
  mor_of_categoricalEquivalence f hX hY hf := by
    exact rightExact.mor_of_categoricalEquivalence f (rightExact_obj hX) (rightExact_obj hY) hf
  mor_congr h h' := by exact rightExact.mor_congr h h'
  product {I} _ D c hc hD := by
    obtain ⟨h, h₁, h₂⟩ := rightExact.product hc fun i => rightExact_obj (hD i)
    have := fun i => (hD i).1
    exact ⟨⟨h.1, isStable_of_iso ((limit.isLimit _).conePointUniqueUpToIso hc)
      (quasicategory_pi_of_factors this) h.1 (.pi fun i => (hD i).2)⟩, h₁,
      fun hZ => h₂ (rightExact_obj hZ)⟩
  pullback hpb hg hA hB hQ hf hg' := by
    obtain ⟨h, h₁, h₂, h₃⟩ := rightExact.pullback hpb hg (rightExact_obj hA) (rightExact_obj hB)
      (rightExact_obj hQ) hf hg'
    have := h.1
    have := hA.1
    have := hB.1
    have := hQ.1
    refine ⟨⟨h.1, isStable_of_isJoyalHomotopyPullback (sq := ⟨hpb.flip.w⟩)
      ((isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback _).1 (.of_isPullback hpb.flip hg))
      hB.2 hA.2 hQ.2 ((rightExact_mor_iff hB hQ _).1 hg') ((rightExact_mor_iff hA hQ _).1 hf)⟩,
      h₁, h₂, fun hZ => h₃ (rightExact_obj hZ)⟩
  tower {F _} hc hF hfib hmor := by
    obtain ⟨h, h₁, h₂⟩ := rightExact.tower hc (fun n => rightExact_obj (hF n)) hfib hmor
    exact ⟨⟨h.1, isStable_of_iso ((limit.isLimit _).conePointUniqueUpToIso hc)
      (rightExact.tower (limit.isLimit F) (fun n => rightExact_obj (hF n)) hfib hmor).1.1 h.1
      (isStable_limit_of_tower F (fun n => (hF n).1) (fun n => (hF n).2) hfib
        fun n => (rightExact_mor_iff (hF _) (hF _) _).1 (hmor n))⟩, h₁,
      fun hZ => h₂ (rightExact_obj hZ)⟩
  obj_arrow hX := by
    have := hX.1
    exact ⟨functorSimplicialSet_quasicategory _ _, hX.2.functorCategory _⟩
  mor_arrow_iff hX hY := by
    exact rightExact.mor_arrow_iff (rightExact_obj hX) (rightExact_obj hY)

/-- The objects of `stableCatSubcategory` are the stable quasicategories. -/
theorem stableCatSubcategory_obj_iff {X : SSet.{u}} :
    stableCatSubcategory.Obj X ↔ X.Quasicategory ∧ IsStable X :=
  Iff.rfl

/-- The morphisms of `stableCatSubcategory` between stable quasicategories are the exact
functors. -/
theorem stableCatSubcategory_mor_iff {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsStable X) (hY : IsStable Y) {F : X ⟶ Y} : stableCatSubcategory.Mor F ↔ IsExact F :=
  rightExact_mor_iff ⟨inferInstance, hX⟩ ⟨inferInstance, hY⟩ F

end HigherAlgebra.Stable
