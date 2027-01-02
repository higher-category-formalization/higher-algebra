module

public import HigherAlgebra.Quasicategory.FunctorRestriction
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherAlgebra.Quasicategory.FunctorSubcategories
import HigherToposTheory.Chapter6.FunctorFamilies

/-!
# Equivalences of functor categories from homotopy classes of functors

Let `F : C ⟶ D` be a map of simplicial sets, and let `E` be an ∞-category. We show that restriction
along `F` is an equivalence between full subcategories of `Fun(D, E)` and `Fun(C, E)` if it induces
bijections between the homotopy classes of functors to all cotensors `Fun(K, E)`. The proof is the
Yoneda argument: the inclusions of the full subcategories correspond to functors `D ⟶ Fun(K, E)` and
`C ⟶ Fun(K, E)`, where `K` is the full subcategory itself, and from these we get an inverse.

We also show that the homotopy right inverses of an equivalence form one homotopy class
(`exists_forall_areHomotopic_comp_id_iff`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.FiniteLimitColimit HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- The homotopy right inverses of an equivalence form one homotopy class. -/
theorem exists_forall_areHomotopic_comp_id_iff {A Z : SSet.{u}} [A.Quasicategory] [Z.Quasicategory]
    {f : A ⟶ Z} (hf : categoricalEquivalences f) :
    ∃ r, ∀ e, AreHomotopic (e ≫ f) (𝟙 Z) ↔ AreHomotopic e r := by
  obtain ⟨r, hr, hr'⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at hr hr'
  refine ⟨r, fun e ↦ ⟨fun h ↦ ?_, fun h ↦ (h.comp_right f).trans hr'⟩⟩
  have h₁ := hr.symm.comp_left e
  have h₂ := h.comp_right r
  simp only [Category.assoc, Category.comp_id, Category.id_comp] at h₁ h₂
  exact h₁.trans h₂

/-- Let `P` and `Q` be properties of functors `D ⟶ E` and `C ⟶ E`. Suppose that, for every
simplicial set `K`, restriction along `F : C ⟶ D` is a bijection between the homotopy classes of
functors to `Fun(K, E)` that have the property `P`, respectively `Q`, at each vertex of `K`. Then
`F` restricts equivalently to the functors with these properties. -/
theorem RestrictsEquivalently.of_homotopyClasses {C D E : SSet.{u}}
    [E.Quasicategory] (F : C ⟶ D) {P : (D ⟶ E) → Prop} {Q : (C ⟶ E) → Prop}
    (h : ∀ G, P G → Q (F ≫ G))
    (hS : ∀ (K : SSet.{u}) (G : C ⟶ (ihom K).obj E), (∀ k, Q (G ≫ evalAtVertex k E)) →
      ∃ H, (∀ k, P (H ≫ evalAtVertex k E)) ∧ AreHomotopic (F ≫ H) G)
    (hI : ∀ (K : SSet.{u}) (H H' : D ⟶ (ihom K).obj E), (∀ k, P (H ≫ evalAtVertex k E)) →
      (∀ k, P (H' ≫ evalAtVertex k E)) → AreHomotopic (F ≫ H) (F ≫ H') → AreHomotopic H H') :
    RestrictsEquivalently F P Q := by
  have : (functorSubcategory D E P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (functorSubcategory C E Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let r := restrictFunctors F h
  let ιX := (functorSubcategory D E P).ι
  let ιY := (functorSubcategory C E Q).ι
  have hr : r ≫ ιY = ιX ≫ (pre F).app E := restrictFunctors_ι F h
  obtain ⟨H, hH, hHF⟩ := hS _ (swapFamily ιY) fun y ↦ by
    rw [swapFamily_evaluation]
    exact property_of_hom (𝟙 _) y
  let s := liftFunctors (R := P) (swapFamily H) fun y ↦ by
    rw [← swapFamily_evaluation, swapFamily_swapFamily]
    exact hH y
  have hs : s ≫ ιX = swapFamily H := liftFunctors_ι _ _
  have h₁ : AreHomotopic (s ≫ r) (𝟙 _) := by
    refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
    change AreHomotopic ((s ≫ r) ≫ ιY) (𝟙 _ ≫ ιY)
    rw [Category.assoc, hr, ← Category.assoc, hs, swapFamily_pre, Category.id_comp,
      ← swapFamily_swapFamily ιY]
    exact areHomotopic_swapFamily hHF
  have h₂ : AreHomotopic (r ≫ s) (𝟙 _) := by
    refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
    change AreHomotopic ((r ≫ s) ≫ ιX) (𝟙 _ ≫ ιX)
    rw [Category.assoc, hs, comp_swapFamily, Category.id_comp, ← swapFamily_swapFamily ιX]
    refine areHomotopic_swapFamily (hI _ _ _ (fun x ↦ ?_) (fun x ↦ ?_) ?_)
    · rw [Category.assoc, pre_evaluation]
      exact hH _
    · rw [swapFamily_evaluation]
      exact property_of_hom (𝟙 _) x
    · rw [comp_swapFamily, ← hr, ← swapFamily_pre, ← Category.assoc]
      exact hHF.comp_right _
  exact ⟨h, (categoricalEquivalences_iff_exists_inverse r).2 ⟨s,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩⟩

end HigherAlgebra.Quasicategory
