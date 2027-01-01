module

public import HigherAlgebra.Operad.Approximation
public import HigherAlgebra.Operad.ApproximationMonoidRestriction
import HigherAlgebra.AdjointableDiagrams.CylinderInvertingFunctors
import HigherAlgebra.AdjointableDiagrams.CylinderRightKan
import HigherAlgebra.Operad.ApproximationCylinder
import HigherAlgebra.Operad.ApproximationMonoidEquivalence
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.UnaryCommaLimits
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlusSheaf

/-!
# Monoid objects and weak approximations

Let `p : O ⟶ N(Fin∗)` be an ∞-operad, let `g : Y ⟶ O` be a categorical fibration that satisfies the
conditions of a weak approximation and induces an equivalence on unary fibers, and let `C` be an
∞-category with finite products. Restriction along `g` is an equivalence from the monoid objects of
`O` in `C` to the monoid objects of `Y` in `C`. The same holds for the composite of `g` with a
categorical equivalence `X ⟶ Y`. This is
[HA 2.4.2.11](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=295).

Consider the functors on the Cartesian cylinder of `g` that are right Kan extensions of monoid
objects of `Y`. They are also the functors that invert the Cartesian edges and restrict to monoid
objects of `O`. Restriction to `Y` and restriction to `O` are trivial Kan fibrations on these
functors. Composition with the projection of the cylinder to `O` is a section of the second one, and
followed by restriction to `Y` it is restriction along `g`.
-/

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open HigherToposTheory.CartesianIntervalCorrespondence
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherAlgebra.AdjointableDiagrams.CartesianCylinder
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y O C : SSet.{u}} [Y.Quasicategory] [O.Quasicategory] [C.Quasicategory]
  {p : O ⟶ FinitePointed.nerve.{u}} {g : Y ⟶ O} (hp : IsInfinityOperad p)
  (hg : IsCategoricalFibration g) (h₁ : HasProjectionLifts p g)
  (h₂ : HasContractibleInertFactorizations p g)
  (he : categoricalEquivalences (nerveFiberMap g (p := p) rfl (FinitePointed.obj 1)))

include hp hg h₁ h₂ he

/-- The two descriptions of a class of functors on the cylinder agree: those that invert the
Cartesian edges and restrict to monoid objects of `O`, and the right Kan extensions of monoid
objects of `Y`. -/
private theorem inverting_and_isOperadMonoid_iff (F : cylinder g ⟶ C) :
    ((∀ e, IsCartesianEdge (projection g) e → IsEquivalenceEdge (e ≫ F)) ∧
        IsOperadMonoid p ((correspondence g).sourceInclusion ≫ F)) ↔
      (IsPointwiseRightKan (targetProperty g) F ∧
        IsApproximationMonoid (𝟙 Y) (g ≫ p) ((correspondence g).targetInclusion ≫ F)) := by
  have hg' := (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations g).1 hg
  constructor
  · rintro ⟨hi, hs⟩
    let M := (correspondence g).sourceInclusion ≫ F
    let j := (correspondence g).targetInclusion
    have hm : IsApproximationMonoid (𝟙 Y) (g ≫ p) (j ≫ F) := by
      have h := isApproximationMonoid_of_isOperadMonoid (𝟙 Y) hg h₁ hs
      rw [Category.id_comp] at h
      refine (isApproximationMonoid_iff_of_isoClass ?_).1 h
      have hj : j ≫ toBase g ≫ M = g ≫ M := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ M) (targetInclusion_sourceCoordinate g))
      rw [← hj]
      exact (pre_functionSpaceIsoClass j (toBase g ≫ M)).symm.trans
        ((congrArg (fun z ↦ (hoFunctor ⋙ isomorphismClasses).map ((pre j).app C) z)
          (functionSpaceIsoClass_eq_toBase_comp hi).symm).trans (pre_functionSpaceIsoClass j F))
    exact ⟨(isPointwiseRightKan_iff_isOperadMonoid hg' he h₁ h₂ hm hp.1 hi).mpr hs, hm⟩
  · rintro ⟨hk, hm⟩
    have hi (e) (h : IsCartesianEdge (projection g) e) : IsEquivalenceEdge (e ≫ F) :=
      isEquivalenceEdge_comp_of_isPointwiseRightKan hg' he h₁ h₂ hm hk h
    exact ⟨hi, (isPointwiseRightKan_iff_isOperadMonoid hg' he h₁ h₂ hm hp.1 hi).mp hk⟩

/-- Restriction along a categorical fibration. -/
private theorem categoricalEquivalences_restriction_id (hC : AdmitsFiniteProducts C) :
    categoricalEquivalences (approximationMonoidRestriction (𝟙 Y) hg h₁ C) := by
  let M := correspondence g
  let P : (cylinder g ⟶ C) → Prop := fun F ↦
    (∀ e, IsCartesianEdge (projection g) e → IsEquivalenceEdge (e ≫ F)) ∧
      IsOperadMonoid p (M.sourceInclusion ≫ F)
  let Q : (cylinder g ⟶ C) → Prop := fun F ↦ IsPointwiseRightKan (targetProperty g) F ∧
    IsApproximationMonoid (𝟙 Y) (g ≫ p) (M.targetInclusion ≫ F)
  have hPQ : P = Q := funext fun F ↦ propext (inverting_and_isOperadMonoid_iff hp hg h₁ h₂ he F)
  let Z := functorSubcategory (cylinder g) C P
  let A := operadMonoidSubcomplex p C
  let B := approximationMonoidSubcomplex (𝟙 Y) (g ≫ p) C
  have hsource : M.sourceInclusion ≫ toBase g = 𝟙 O := sourceInclusion_sourceCoordinate g
  have htarget : M.targetInclusion ≫ toBase g = g := targetInclusion_sourceCoordinate g
  -- restriction to the source
  let r : (Z : SSet.{u}) ⟶ (A : SSet.{u}) :=
    restrictFunctors M.sourceInclusion (P := P) (Q := IsOperadMonoid p) fun _ hF ↦ hF.2
  have hr : trivialKanFibrations r := trivialKanFibrations_restrictSource g (IsOperadMonoid p)
  have hrι : r ≫ A.ι = Z.ι ≫ (pre M.sourceInclusion).app C := restrictFunctors_ι _ _
  -- restriction to the target
  obtain ⟨t, ht, htι⟩ : ∃ t : (Z : SSet.{u}) ⟶ (B : SSet.{u}), trivialKanFibrations t ∧
      t ≫ B.ι = Z.ι ≫ (pre M.targetInclusion).app C := by
    unfold Z
    rw [hPQ]
    exact ⟨_, trivialKanFibrations_restrictRightKan g (IsApproximationMonoid (𝟙 Y) (g ≫ p))
      fun _ hN ↦ hN.exists_isLimitDiagram_comma
        ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations g).1 hg) he h₁ h₂ hp.1 hC,
      restrictFunctors_ι _ _⟩
  -- composition with the projection of the cylinder
  let s : (A : SSet.{u}) ⟶ (Z : SSet.{u}) :=
    restrictFunctors (toBase g) (P := IsOperadMonoid p) (Q := P) fun N hN ↦ by
      refine ⟨fun e h ↦ ?_, ?_⟩
      · rw [← Category.assoc]
        exact isEquivalenceEdge_comp (isEquivalenceEdge_comp_toBase h) N
      · change IsOperadMonoid p (M.sourceInclusion ≫ toBase g ≫ N)
        rw [← Category.assoc, hsource, Category.id_comp]
        exact hN
  have hsι : s ≫ Z.ι = A.ι ≫ (pre (toBase g)).app C := restrictFunctors_ι _ _
  have hsk {W : SSet.{u}} {k : W ⟶ cylinder g} {l : W ⟶ O} (hk : k ≫ toBase g = l) :
      s ≫ Z.ι ≫ (pre k).app C = A.ι ≫ (pre l).app C := by
    rw [← Category.assoc, hsι, Category.assoc, ← NatTrans.comp_app, ← pre_map, hk]
  have hsr : s ≫ r = 𝟙 _ := by
    rw [← cancel_mono A.ι, Category.assoc, hrι]
    refine (hsk hsource).trans ?_
    rw [pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  have hst : approximationMonoidRestriction (𝟙 Y) hg h₁ C = s ≫ t := by
    rw [← cancel_mono B.ι]
    refine (approximationMonoidRestriction_ι (𝟙 Y) hg h₁ C).trans ?_
    rw [Category.assoc, htι, Category.id_comp]
    exact (hsk htarget).symm
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr ht
  rw [hst]
  refine categoricalEquivalences.comp_mem _ _ ?_ (categoricalEquivalence_of_rlp_monomorphisms ht)
  refine categoricalEquivalences.of_postcomp s r
    (categoricalEquivalence_of_rlp_monomorphisms hr) ?_
  rw [hsr]
  exact categoricalEquivalences.of_isIso _

/-- Let `p : O ⟶ N(Fin∗)` be an ∞-operad and let `X ⟶ Y ⟶ O` be a categorical equivalence `i`
followed by a categorical fibration `g`. Let `g` satisfy the conditions of a weak approximation and
induce an equivalence on unary fibers. If `C` admits finite products, restriction is an equivalence
from the monoid objects of `O` in `C` to the monoid objects of `X` in `C`. -/
public theorem categoricalEquivalences_approximationMonoidRestriction [X.Quasicategory]
    {i : X ⟶ Y} (hi : categoricalEquivalences i) (hC : AdmitsFiniteProducts C) :
    categoricalEquivalences (approximationMonoidRestriction i hg h₁ C) := by
  obtain ⟨r, hr, her⟩ := approximationMonoidEquivalence C hi (categoricalFibrations.comp_mem _ _
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations g).1 hg)
    hp.categoricalFibrations)
  have h : approximationMonoidRestriction i hg h₁ C =
      approximationMonoidRestriction (𝟙 Y) hg h₁ C ≫ r := by
    rw [← cancel_mono (approximationMonoidSubcomplex i (g ≫ p) C).ι, Category.assoc, hr,
      ← Category.assoc]
    refine (approximationMonoidRestriction_ι i hg h₁ C).trans
      (Eq.trans ?_ (congrArg (· ≫ (pre i).app C)
        (approximationMonoidRestriction_ι (𝟙 Y) hg h₁ C)).symm)
    rw [Category.id_comp, Category.assoc, ← NatTrans.comp_app, ← pre_map]
  rw [h]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_restriction_id hp hg h₁ h₂ he hC) her

end HigherAlgebra.Operad
