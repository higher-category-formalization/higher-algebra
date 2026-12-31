module

public import HigherAlgebra.Operad.ApproximationMonoids
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Fibrations.LocallyCocartesianEdges
import HigherAlgebra.Quasicategory.OvercategoryBaseChange
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

/-!
# Independence of the replacement used to test monoid objects

In [HA 2.4.2.8–11](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=295),
the projection legs of a cone are in the original source. To compare the
tests on those same legs, factor the arity map through a trivial cofibration.
Lifting gives equivalences from this common replacement to both of the given
ones. Local coCartesianity is invariant under these equivalences.

The argument uses only the composite to the pointed nerve. In particular,
the two presentations can use different operads. For an operad source,
comparison with the identity replacement gives the operadic test by
`isApproximationMonoid_id_iff`.
-/

open CategoryTheory Limits SSet HigherToposTheory
open HigherToposTheory.CartesianIntervalCorrespondence (isCocartesianEdge_iff_of_equivalence_over)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- A categorical equivalence between categorical fibrations over the same
base preserves and reflects locally coCartesian edges. -/
public theorem isLocallyCocartesianEdge_iff_of_equivalence_over {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} {F : X ⟶ Y} (w : F ≫ q = p)
    (hp : categoricalFibrations p) (hq : categoricalFibrations q)
    (hF : categoricalEquivalences F) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocallyCocartesianEdge p e ↔ IsLocallyCocartesianEdge q (e ≫ F) := by
  -- After base change along the image of e, its canonical lift lies over the identity.
  have h := isCocartesianEdge_iff_of_equivalence_over (baseChangeMap w (e ≫ p))
    (pullback.snd q (e ≫ p)) (categoricalFibrations.pullback_snd _ _ hq)
    (by rw [baseChangeMap_snd]; exact categoricalFibrations.pullback_snd _ _ hp)
    (categoricalEquivalences_baseChangeMap w hp hq hF _) (locallyCartesianEdgeLift p e)
  rw [baseChangeMap_snd] at h
  let d := locallyCartesianEdgeLift p e ≫ baseChangeMap w (e ≫ p)
  have hd : d ≫ pullback.snd q (e ≫ p) = 𝟙 _ := by
    simp [d, locallyCartesianEdgeLift]
  have h' := isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback q (e ≫ p)) d
  have hf : d ≫ pullback.fst q (e ≫ p) = e ≫ F := by
    simp [d, locallyCartesianEdgeLift]
  rw [hf] at h'
  exact h.trans (Iff.trans ⟨fun hc ↦ hc.isLocallyCocartesianEdge,
    isCocartesianEdge_of_isLocallyCocartesianEdge_of_comp_eq_id _ d hd⟩ h')

end HigherAlgebra.Quasicategory

namespace HigherAlgebra.Operad

open HigherAlgebra.Quasicategory HomotopicalAlgebra

variable {X Y Z C : SSet.{u}} {i : X ⟶ Y} {j : X ⟶ Z}
  {p : Y ⟶ FinitePointed.nerve.{u}} {q : Z ⟶ FinitePointed.nerve.{u}}

/-- When the first map of one replacement is a trivial cofibration, a lift
compares the images of each original projection leg. -/
private theorem compare_of_anodyne (w : i ≫ p = j ≫ q)
    (hi : categoricalAnodyneExtensions i) (hj : categoricalEquivalences j)
    (hp : categoricalFibrations p) (hq : categoricalFibrations q) (M : X ⟶ C) :
    IsApproximationMonoid i p M ↔ IsApproximationMonoid j q M := by
  have sq : CommSq j i q p := ⟨w.symm⟩
  obtain ⟨l⟩ := ((hq i hi).sq_hasLift sq).exists_lift
  have hl : categoricalEquivalences l.l :=
    categoricalEquivalences.of_precomp i l.l hi.2 (by rw [l.fac_left]; exact hj)
  have leg (e : (Δ[1] : SSet.{u}) ⟶ X) :
      IsLocallyCocartesianEdge p (e ≫ i) ↔ IsLocallyCocartesianEdge q (e ≫ j) := by
    have h := isLocallyCocartesianEdge_iff_of_equivalence_over l.fac_right hp hq hl (e ≫ i)
    rwa [Category.assoc, l.fac_left] at h
  simp only [IsApproximationMonoid, w, leg]

attribute [local instance] joyalModelCategory

/-- The product test depends only on the arity map. Neither given first
map has to be a monomorphism. -/
public theorem isApproximationMonoid_iff_of_factorizations (w : i ≫ p = j ≫ q)
    (hi : categoricalEquivalences i) (hj : categoricalEquivalences j)
    (hp : categoricalFibrations p) (hq : categoricalFibrations q) (M : X ⟶ C) :
    IsApproximationMonoid i p M ↔ IsApproximationMonoid j q M := by
  let d := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) (i ≫ p)
  have hk : categoricalAnodyneExtensions d.i := by
    rw [categoricalAnodyneExtensions, ← joyalModelCategory_classes.1,
      ← joyalModelCategory_classes.2.1]
    exact d.hi
  have hv : categoricalFibrations d.p := by
    rw [← joyalModelCategory_classes.2.2]
    exact d.hp
  exact (compare_of_anodyne d.fac hk hi hv hp M).symm.trans
    (compare_of_anodyne (d.fac.trans w) hk hj hv hq M)

/-- The two replacements define equal full simplicial subsets of the
same functor category, including all higher simplices. -/
public theorem approximationMonoidSubcomplex_eq_of_factorizations (w : i ≫ p = j ≫ q)
    (hi : categoricalEquivalences i) (hj : categoricalEquivalences j)
    (hp : categoricalFibrations p) (hq : categoricalFibrations q) (C : SSet.{u}) :
    approximationMonoidSubcomplex i p C = approximationMonoidSubcomplex j q C := by
  apply congrArg (fullSubcategory _)
  exact funext fun _ ↦ propext (isApproximationMonoid_iff_of_factorizations w hi hj hp hq _)

end HigherAlgebra.Operad
