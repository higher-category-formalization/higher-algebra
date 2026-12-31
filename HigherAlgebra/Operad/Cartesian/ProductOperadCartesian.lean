module

public import HigherAlgebra.Operad.Cartesian.CartesianMonoidal
public import HigherAlgebra.Operad.Cartesian.ProductObjects
import HigherAlgebra.Operad.Cartesian.Algebras
import HigherAlgebra.Operad.Cartesian.CartesianMonoidalCriterion
import HigherAlgebra.Operad.Cartesian.ProductOperad
import HigherAlgebra.Quasicategory.FunctorSubcategories
import HigherToposTheory.Chapter4.FullSubcategoryFactorization

/-!
# The objects with product values form a Cartesian symmetric monoidal ∞-category

Let `q : E ⟶ N(Fin∗)` with `ev` classify diagrams on chosen subsets in a quasicategory `D` with
finite products. We show that the symmetric monoidal ∞-category of the objects with product values
is Cartesian. For this, we evaluate a diagram at the subset of all elements. This is a weak
Cartesian structure, because it corresponds to the identity functor, and it is an equivalence from
the fiber over `⟨1⟩` to `D`.
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed.ChosenSubset HigherAlgebra.Quasicategory Limits
  MonoidalClosed Opposite SSet
open HigherToposTheory (AdmitsFiniteProducts fullSubcategory)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {D E : SSet.{u}} [D.Quasicategory] {q : E ⟶ FinitePointed.nerve.{u}}
  {ev : pullback q (nerveMap projection.{u}) ⟶ D}

/-- The value at the subset of all elements is an equivalence from the objects with product values
over `⟨1⟩` to `D`. -/
theorem IsSubsetDiagramObject.categoricalEquivalences_nerveFiberι_comp
    (h : IsSubsetDiagramObject q ev) (hD : AdmitsFiniteProducts D) :
    categoricalEquivalences (nerveFiberι ((fullSubcategory E (productObjects ev)).ι ≫ q) (.obj 1) ≫
      (fullSubcategory E (productObjects ev)).ι ≫ allInputsSection q ≫ ev) := by
  have h' := h.categoricalEquivalences_valueAt_univ hD
  have : allInputsSection _ ≫ subsetPairsMap (fullSubcategory E (productObjects ev)).ι rfl ≫ ev =
      (fullSubcategory E (productObjects ev)).ι ≫ allInputsSection q ≫ ev :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ev) (allInputsSection_comp_subsetPairsMap rfl)).trans (Category.assoc _ _ _))
  rwa [valueAt_univ, this] at h'

/-- **The objects with product values form a Cartesian symmetric monoidal ∞-category.** -/
theorem IsSubsetDiagramObject.isCartesianMonoidal_productObjects
    (h : IsSubsetDiagramObject q ev) (hD : AdmitsFiniteProducts D) :
    IsCartesianMonoidal ((fullSubcategory E (productObjects ev)).ι ≫ q) := by
  have := h.quasicategory
  have := HigherToposTheory.fullSubcategory_quasicategory (productObjects ev)
  have hp := h.isCocartesianFibration_productObjects
  have hop := h.isInfinityOperad_productObjects hD
  let p := (fullSubcategory E (productObjects ev)).ι ≫ q
  refine IsWeakCartesianStructure.isCartesianMonoidal ?_ hp hop
    (h.categoricalEquivalences_nerveFiberι_comp hD)
  obtain ⟨θ, hθ, -⟩ : ∃ θ : _ ⟶ (functorSubcategory _ D (IsWeakCartesianStructure p) : SSet.{u}),
      θ ≫ (functorSubcategory _ _ _).ι = mapsOverInclusion p p _ ≫
        (ihom _).map ((fullSubcategory E (productObjects ev)).ι ≫ allInputsSection q ≫ ev) ∧
          HigherToposTheory.trivialKanFibrations θ :=
    h.exists_trivialKanFibrations_symmetricMonoidal (fun _ ↦ Iff.rfl) hop hp
  obtain ⟨t, ht, -⟩ := exists_mapsOverInclusion_app_eq (a := p) (p := p)
    (Q := fun f ↦ IsOperadMap p p f ∧ ∀ e, HigherToposTheory.IsCocartesianEdge p e →
      HigherToposTheory.IsCocartesianEdge p (e ≫ f)) (𝟙 _) (Category.id_comp p)
    ⟨⟨Category.id_comp p, fun e he ↦ by rwa [Category.comp_id]⟩,
      fun e he ↦ by rwa [Category.comp_id]⟩
  have := property_of_hom θ t
  rw [hθ] at this
  have h₁ := congrArg (fun x ↦ (functionSpaceVertexEquiv _ D).symm (((ihom _).map
    ((fullSubcategory E (productObjects ev)).ι ≫ allInputsSection q ≫ ev)).app (op ⦋0⦌) x)) ht
  refine cast (congrArg (IsWeakCartesianStructure p) (h₁.trans ?_)) this
  dsimp only
  rw [functionSpaceVertexEquiv_post, Equiv.symm_apply_apply, Category.id_comp]

end HigherAlgebra.Operad
