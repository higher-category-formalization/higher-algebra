module

public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter2.RelativeOvercategories
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.ModelCategory.SliceBaseChange
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase

/-!
# Restriction of maps between overcategories

Given a diagram `i : K ⟶ C` and a functor `f : C ⟶ D`, a chosen equality
`i ≫ f = j` defines a map of overcategories with target the slice at `j`.
We compare the map defined by the Yoneda embedding with HTT postcomposition.
This lets us work directly with diagrams such as a constant simplex at the
image of a vertex, without changing the target of the slice map.

For a functor over a base, restrict the map on slices along an arbitrary
simplicial map to the base slice. A categorical fibration stays a categorical
fibration. For a categorical equivalence, we assume that both structure maps
to the base are categorical fibrations. The latter assertion uses the right
Quillen functor between slices of the Joyal model category.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra SSet HigherToposTheory

universe u

namespace HigherAlgebra.Quasicategory

variable {K C D S T : SSet.{u}}

/-- Pulling back a map over a common base preserves categorical fibrations. -/
theorem categoricalFibrations_baseChangeMap {p : C ⟶ S} {q : D ⟶ S} {f : C ⟶ D}
    (w : f ≫ q = p) (hf : categoricalFibrations f) (t : T ⟶ S) :
    categoricalFibrations (baseChangeMap w t) :=
  categoricalFibrations.of_isPullback (isPullback_baseChangeMap w t) hf

section Joyal

attribute [local instance] joyalModelCategory ModelCategory.over

private theorem fibrantInSlice {p : C ⟶ S} (hp : categoricalFibrations p) :
    IsFibrant (Over.mk p) := by
  have h : Fibration p := by
    rw [fibration_iff, joyalModelCategory_classes.2.2]
    exact hp
  exact (isFibrant_iff_of_isTerminal (Over.homMk p (Category.comp_id _) :
    Over.mk p ⟶ Over.mk (𝟙 S)) Over.mkIdTerminal).2 ((fibrations_over_iff _ _).2 h)

/-- Base change preserves categorical equivalences between categorical fibrations.
Neither the old nor the new base needs to be a quasicategory. -/
theorem categoricalEquivalences_baseChangeMap {p : C ⟶ S} {q : D ⟶ S} {f : C ⟶ D}
    (w : f ≫ q = p) (hp : categoricalFibrations p) (hq : categoricalFibrations q)
    (hf : categoricalEquivalences f) (t : T ⟶ S) :
    categoricalEquivalences (baseChangeMap w t) := by
  let g : Over.mk p ⟶ Over.mk q := Over.homMk f w
  have := fibrantInSlice hp
  have := fibrantInSlice hq
  have : WeakEquivalence g := by
    rw [weakEquivalences_over_iff, weakEquivalence_iff, joyalModelCategory_classes.2.1]
    exact hf
  have ht := (isQuillenAdjunction_mapPullbackAdj t).map_fibrant_weakEquivalence g
  rw [weakEquivalences_over_iff, weakEquivalence_iff, joyalModelCategory_classes.2.1] at ht
  exact ht

end Joyal

variable {i : K ⟶ C} {j : K ⟶ D} {k : K ⟶ S} {f : C ⟶ D} {q : D ⟶ S}

/-- Map of overcategories with a specified target diagram. On each simplex
this postcomposes the extension of the diagram with `f`. -/
@[expose] noncomputable def overcategoryMap (w : i ≫ f = j) :
    simplicialOvercategory i ⟶ simplicialOvercategory j :=
  Functor.whiskerLeft _ (CategoryTheory.yoneda.map (Under.homMk f w))

/-- Composition is strict even with independently specified target diagrams. -/
theorem overcategoryMap_comp (w : i ≫ f = j) (v : j ≫ q = k) :
    overcategoryMap w ≫ overcategoryMap v =
      overcategoryMap (show i ≫ f ≫ q = k by rw [← Category.assoc, w, v]) :=
  rfl

/-- Identify the Yoneda map with postcomposition defined via the join adjunction. -/
theorem overcategoryMap_eq_postcomp (i : K ⟶ C) (f : C ⟶ D) :
    overcategoryMap (i := i) (f := f) rfl = simplicialOvercategoryPostcomp i f := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply (simplicialOvercategorySimplexEquiv (i ≫ f) n.unop).injective
  apply Subtype.ext
  have hx := simplicialOvercategoryHomEquiv_postcomp i f (SSet.yonedaEquiv.symm x)
  rw [simplicialOvercategoryHomEquiv_stdSimplex, simplicialOvercategoryHomEquiv_stdSimplex,
    SSet.yonedaEquiv_symm_comp] at hx
  simp only [simplicialOvercategoryStdHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at hx
  exact hx.symm

/-- Factor postcomposition into a right fibration and a pullback of `f`. -/
theorem categoricalFibrations_simplicialOvercategoryPostcomp (i : K ⟶ C)
    (hf : categoricalFibrations f) : categoricalFibrations (simplicialOvercategoryPostcomp i f) := by
  have : InnerFibration f := ((quasicategoryIsofibrations_iff f).1
    (categoricalFibrations_le_quasicategoryIsofibrations f hf)).1
  rw [← simplicialOvercategoryRelativeProjection_snd]
  have hr := isRightFibration_simplicialOvercategoryRelativeProjection i f
  exact categoricalFibrations.comp_mem _ _
    hr.isCartesianFibration.categoricalFibrations_of_arbitrary_base
    (categoricalFibrations.pullback_snd _ _ hf)

/-- A categorical fibration induces one on overcategories at any diagram. -/
theorem categoricalFibrations_overcategoryMap (w : i ≫ f = j) (hf : categoricalFibrations f) :
    categoricalFibrations (overcategoryMap w) := by
  subst j
  rw [overcategoryMap_eq_postcomp]
  exact categoricalFibrations_simplicialOvercategoryPostcomp i hf

/-- An equivalence of quasicategories induces one on overcategories at any diagram. -/
theorem categoricalEquivalences_overcategoryMap [C.Quasicategory] [D.Quasicategory]
    (w : i ≫ f = j) (hf : categoricalEquivalences f) :
    categoricalEquivalences (overcategoryMap w) := by
  subst j
  rw [overcategoryMap_eq_postcomp]
  exact categoricalEquivalences_simplicialOvercategoryPostcomp i f hf

/-- Restrict the comparison along any map to the slice of the base. -/
theorem categoricalFibrations_restrictOvercategoryMap (w : i ≫ f = j) (v : j ≫ q = k)
    (hf : categoricalFibrations f) (t : T ⟶ simplicialOvercategory k) :
    categoricalFibrations (baseChangeMap (overcategoryMap_comp w v) t) :=
  categoricalFibrations_baseChangeMap _ (categoricalFibrations_overcategoryMap w hf) t

/-- Replacing the source by an equivalent quasicategory over the base preserves
the restricted slice when both maps to the base are categorical fibrations. -/
theorem categoricalEquivalences_restrictOvercategoryMap [C.Quasicategory] [D.Quasicategory]
    (w : i ≫ f = j) (v : j ≫ q = k) (hf : categoricalEquivalences f)
    (hp : categoricalFibrations (f ≫ q)) (hq : categoricalFibrations q)
    (t : T ⟶ simplicialOvercategory k) :
    categoricalEquivalences (baseChangeMap (overcategoryMap_comp w v) t) :=
  categoricalEquivalences_baseChangeMap _
    (categoricalFibrations_overcategoryMap _ hp) (categoricalFibrations_overcategoryMap v hq)
    (categoricalEquivalences_overcategoryMap w hf) t

end HigherAlgebra.Quasicategory
