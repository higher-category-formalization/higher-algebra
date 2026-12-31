module

public import HigherAlgebra.FinitePointed.ChosenSubset
public import HigherToposTheory.Chapter3.RelativeSliceExponentials
public import LeanFormalizations.Quasicategories.CocartesianInverseEdges
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Diagrams on chosen subsets of finite pointed sets

Higher Algebra, Construction 2.4.1.4 and Proposition 2.4.1.5(1), p. 284.
The unrestricted diagram object represents diagrams on the pullback of the chosen-subset nerve.
A product condition in the construction then singles out a full simplicial subset.
Here the diagrams and their restrictions exist for an arbitrary simplicial set. We need a
quasicategory only for the coCartesian fibration assertion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonoidalClosed
open HigherToposTheory HigherToposTheory.CocartesianSliceExponentials
open LeanFormalizations.Quasicategories (simplicialSliceMonoidalClosed)
open scoped Simplicial

universe u

noncomputable section

namespace HigherAlgebra.Operad.SubsetDiagrams

open FinitePointed.ChosenSubset

attribute [local instance] Over.cartesianMonoidalCategory simplicialSliceMonoidalClosed

variable {K L C D E : SSet.{u}}

/-- The ambient diagram object over the nerve of finite pointed sets. -/
abbrev classifier (C : SSet.{u}) : Over FinitePointed.nerve.{u} :=
  exponential (nerveMap projection) C

/-- Change the values of a diagram by postcomposition. -/
def map (q : C ⟶ D) : classifier C ⟶ classifier D :=
  postcomposeOver (nerveMap projection) q

@[simp]
theorem map_id (C : SSet.{u}) : map (𝟙 C) = 𝟙 (classifier C) :=
  ((Over.star FinitePointed.nerve.{u}) ⋙ ihom (Over.mk (nerveMap projection))).map_id C

@[simp]
theorem map_comp (q : C ⟶ D) (r : D ⟶ E) : map (q ≫ r) = map q ≫ map r :=
  ((Over.star FinitePointed.nerve.{u}) ⋙ ihom (Over.mk (nerveMap projection))).map_comp q r

/-- The universal property in the order of the factors in Construction 2.4.1.4.
The pullback uses the given base map and the nerve of the forgetful functor. -/
def diagramEquiv (C : SSet.{u}) (k : K ⟶ FinitePointed.nerve.{u}) :
    (Over.mk k ⟶ classifier C) ≃ (pullback k (nerveMap projection) ⟶ C) :=
  (transposeEquiv (nerveMap projection) k C).trans
    ((pullbackSymmetry k (nerveMap projection)).homCongr (Iso.refl C)).symm

variable {k : K ⟶ FinitePointed.nerve.{u}} {l : L ⟶ FinitePointed.nerve.{u}}

private theorem diagramEquiv_apply (F : Over.mk k ⟶ classifier C) :
    diagramEquiv C k F = (pullbackSymmetry k (nerveMap projection)).hom ≫
      transposeEquiv (nerveMap projection) k C F := by
  simp only [diagramEquiv, Equiv.trans_apply, Iso.homCongr_symm, Iso.homCongr_apply,
    Iso.symm_inv, Iso.symm_hom, Iso.refl_inv, Category.comp_id]

/-- Restriction uses the pullback map of the given triangle over the base. -/
theorem diagramEquiv_naturality (i : Over.mk k ⟶ Over.mk l) (F : Over.mk l ⟶ classifier C) :
    diagramEquiv C k (i ≫ F) =
      pullback.map k (nerveMap projection) l (nerveMap projection)
        i.left (𝟙 _) (𝟙 _) (by simpa using (Over.w i).symm) (by simp) ≫
        diagramEquiv C l F := by
  let p := nerveMap projection.{u}
  have h : (pullbackSymmetry k p).hom ≫ ((Over.mk p) ◁ i).left =
      pullback.map k p l p i.left (𝟙 _) (𝟙 _) (by simpa using (Over.w i).symm) (by simp) ≫
        (pullbackSymmetry l p).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Over.whiskerLeft_left_fst]
      simp
    · rw [Category.assoc, Over.whiskerLeft_left_snd]
      simp
  simp only [diagramEquiv_apply]
  unfold p at h
  rw [transposeEquiv_precompose, ← Category.assoc, h, Category.assoc]

/-- The diagram equivalence is natural in the target. -/
theorem diagramEquiv_postcomp (F : Over.mk k ⟶ classifier C) (q : C ⟶ D) :
    diagramEquiv D k (F ≫ map q) = diagramEquiv C k F ≫ q := by
  simp only [diagramEquiv_apply]
  unfold map
  rw [transposeEquiv_postcompose, Category.assoc]

/-- Evaluate the universal diagram along the section of Remark 2.4.1.3. -/
def allInputsEvaluation (C : SSet.{u}) : (classifier C).left ⟶ C :=
  pullback.lift (𝟙 _) ((classifier C).hom ≫ nerveMap allInputs)
      (by simp [nerveMap_allInputs_projection]) ≫
    diagramEquiv C (classifier C).hom (𝟙 (classifier C))

/-- Evaluation after classification restricts the given diagram to all ordinary inputs. -/
theorem allInputsEvaluation_comp (F : Over.mk k ⟶ classifier C) :
    F.left ≫ allInputsEvaluation C =
      pullback.lift (𝟙 K) (k ≫ nerveMap allInputs)
        (by simp [nerveMap_allInputs_projection]) ≫ diagramEquiv C k F := by
  have h := diagramEquiv_naturality (l := (classifier C).hom) F (𝟙 (classifier C))
  have he : F ≫ (𝟙 (classifier C)) = F := Category.comp_id F
  rw [he] at h
  unfold allInputsEvaluation
  rw [h, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- Higher Algebra, Proposition 2.4.1.5(1). The unrestricted diagram projection is coCartesian. -/
theorem isCocartesianFibration (C : SSet.{u}) [C.Quasicategory] :
    IsCocartesianFibration (classifier C).hom := by
  have h : IsCocartesianFibration (terminal.from C) :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _ terminalIsTerminal)
  have hp : IsCocartesianFibration (prod.fst : FinitePointed.nerve.{u} ⨯ C ⟶ _) :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasBinaryProduct' _ C).flip h
  have hs : IsCocartesianFibration ((Over.star FinitePointed.nerve.{u}).obj C).hom := by
    have ht : ((Over.star FinitePointed.nerve.{u}).obj C).hom =
        (prod.fst : FinitePointed.nerve.{u} ⨯ C ⟶ _) :=
      Over.star_obj_hom FinitePointed.nerve C
    rw [ht]
    exact hp
  exact RelativeSliceExponentials.isCocartesianFibration_exponential
    FinitePointed.ChosenSubset.isCartesianFibration hs

end HigherAlgebra.Operad.SubsetDiagrams
