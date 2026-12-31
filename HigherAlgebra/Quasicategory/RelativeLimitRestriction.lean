module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherAlgebra.Quasicategory.RelativeLimit
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherAlgebra.Quasicategory.FunctorRelativeLimits
-- Use the joined lifting criterion and the pullback description of postcomposition.
import all HigherAlgebra.MarkedSimplicialSet.MarkedCones
import all HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

/-!
# Relative limits in full subcategories over a base

A joined boundary already contains all the vertices of its filler. This
lets us restrict a relative limit to a full subcategory, even when the
allowed vertices in the source and target are specified independently.
We apply this to the full subcategories of maps over a fixed base in
Higher Algebra, Proposition 3.2.2.1.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory (fullSubcategory simplicialLeftCone simplicialJoinInr simplicialJoinInl
  simplicialJoinInr_naturality simplicialJoinInl_naturality simplicialJoin_range_le_fullSubcategory
  JoinLiftingProblem evalAtVertex)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y T K : SSet.{u}}

/-- A relative limit whose vertices lie in a full subcategory is still a
relative limit there. The map on bases only needs to be a monomorphism. -/
public theorem isRelativeLimitDiagram_of_fullSubcategory
    {P : ObjectProperty X.HomotopyCategory} {p : X ⟶ Y} {j : T ⟶ Y} [Mono j]
    {q : (fullSubcategory X P : SSet.{u}) ⟶ T} (w : q ≫ j = (fullSubcategory X P).ι ≫ p)
    {c : simplicialLeftCone K ⟶ (fullSubcategory X P : SSet.{u})}
    (h : IsRelativeLimitDiagram p (c ≫ (fullSubcategory X P).ι)) :
    IsRelativeLimitDiagram q c := by
  let F := fullSubcategory X P
  let k := simplicialJoinInr (Δ[0] : SSet.{u}) K
  have hh := (HigherAlgebra.MarkedOver.trivialKanFibrations_relativeComparison_iff_hasLift k
    (c ≫ F.ι) p).mp ((isRelativeLimitDiagram_iff _ _).mp h)
  refine (isRelativeLimitDiagram_iff _ _).mpr
    ((HigherAlgebra.MarkedOver.trivialKanFibrations_relativeComparison_iff_hasLift k c q).mpr ?_)
  intro n A ha
  let B : JoinLiftingProblem (boundary n).ι k p :=
    { left := A.left ≫ F.ι
      right := A.right ≫ F.ι
      base := A.base ≫ j
      w := by rw [← Category.assoc, A.w, Category.assoc]
      w_left := by rw [← Category.assoc, A.w_left, Category.assoc, w, Category.assoc]
      w_right := by rw [← Category.assoc, A.w_right, Category.assoc, w, Category.assoc] }
  obtain ⟨l, hl, hr, hb⟩ := hh n B ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.ι) ha))
  have fact {U : SSet.{u}} (f : U ⟶ (F : SSet.{u})) : Subcomplex.range (f ≫ F.ι) ≤ F := by
    rintro d _ ⟨v, rfl⟩
    exact (f.app d v).2
  have range : Subcomplex.range l ≤ F := by
    apply simplicialJoin_range_le_fullSubcategory P l
    · have eq := congrArg (simplicialJoinInl _ K ≫ ·) hr
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp] at eq
      rw [eq]
      exact fact (_ ≫ A.right)
    · have eq := congrArg
        (simplicialJoinInr _ (HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) K) ≫ ·) hl
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp] at eq
      rw [eq]
      exact fact (_ ≫ A.left)
  let l' := Subcomplex.lift l range
  have e : l' ≫ F.ι = l := Subcomplex.lift_ι _ _
  refine ⟨l', ?_, ?_, ?_⟩
  · rw [← cancel_mono F.ι, Category.assoc, e]
    exact hl
  · rw [← cancel_mono F.ι, Category.assoc, e]
    exact hr
  · rw [← cancel_mono j, Category.assoc, w, ← Category.assoc]
    exact (congrArg (· ≫ p) e).trans hb

/-- Postcomposition on full subcategories of maps over a base detects a
relative limit cone whenever every evaluation in the total category does. -/
public theorem isRelativeLimitDiagram_mapsOver_of_pointwise
    {E S : SSet.{u}} {b : E ⟶ S} {p : X ⟶ Y} [InnerFibration p] {r : Y ⟶ S}
    {P : (E ⟶ X) → Prop} {Q : (E ⟶ Y) → Prop}
    {q : (mapsOverSubcomplex b (p ≫ r) P : SSet.{u}) ⟶ (mapsOverSubcomplex b r Q : SSet.{u})}
    (w : q ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (ihom E).map p)
    (c : simplicialLeftCone K ⟶ (mapsOverSubcomplex b (p ≫ r) P : SSet.{u}))
    (h : ∀ x : E _⦋0⦌, IsRelativeLimitDiagram p
      (c ≫ mapsOverInclusion _ _ _ ≫ evalAtVertex x X)) :
    IsRelativeLimitDiagram q c := by
  obtain ⟨m, sq⟩ := exists_isPullback_overMappingSpace b p r
  have eq : q ≫ (mapsOverSubcomplex b r Q).ι = (mapsOverSubcomplex b (p ≫ r) P).ι ≫ m := by
    have := mono_fst b r
    rw [← cancel_mono (pullback.fst ((ihom E).map r) (functionSpaceDiagramPoint b)),
      Category.assoc, Category.assoc, ← sq.w, ← Category.assoc]
    exact w
  apply isRelativeLimitDiagram_of_fullSubcategory eq
  refine isRelativeLimitDiagram_of_isPullback sq ?_
  apply isRelativeLimitDiagram_ihom_of_pointwise p
  intro x
  erw [Category.assoc, Category.assoc]
  have hx := h x
  unfold mapsOverInclusion at hx
  rw [Category.assoc] at hx
  exact hx

end HigherAlgebra.Quasicategory
