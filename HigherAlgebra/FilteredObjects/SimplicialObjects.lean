module

public import HigherAlgebra.FilteredObjects.ConstantFunctors
public import HigherAlgebra.FilteredObjects.SkeletalRow
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.RightFibrationLocalizations

/-!
# Simplicial objects and filtered objects of a stable quasicategory

Let `C` be a stable quasicategory. The simplicial objects of `C` and the functors from `ℕ` to `C`,
that is, the filtered objects, form equivalent quasicategories. The equivalence is a composite of
three maps:

* restriction from simplicial objects to functors on the pairs `(n, [m])` with `0 ≤ m ≤ n`
  (`simplicialToConstant`),
* an inverse of the restriction from skeletal functors (`restrictNonempty`), and
* restriction from skeletal functors to the pairs `(n, [-1])` (`restrictRow`).

All three are categorical equivalences. A map with this description is called a Dold-Kan functor
(`IsDoldKanFunctor`). We show that Dold-Kan functors exist, are categorical equivalences, and form
one homotopy class. The value at a simplicial object `X` is the restriction to the pairs `(n, [-1])`
of any left Kan extension of the functor `(n, [m]) ↦ X m`.
-/

public section

open CategoryTheory MonoidalClosed Opposite HigherToposTheory SSet
open HigherAlgebra.Nerve HigherAlgebra.Quasicategory HigherAlgebra.Stable
open HigherToposTheory.FiniteLimitColimit (restrictFunctors_ι)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

section Homotopic

variable {K A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]

private theorem areHomotopic_of_comp {p : A ⟶ B} (hp : categoricalEquivalences p) {f g : K ⟶ A}
    (h : AreHomotopic (f ≫ p) (g ≫ p)) : AreHomotopic f g := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  apply ((categoricalEquivalences_iff_postcomposition p).1 hp K).injective
  rw [post_functionSpaceIsoClass, post_functionSpaceIsoClass, h]

omit [A.Quasicategory] in
private theorem exists_iso_of_lift {M J : SSet.{u}} [M.Quasicategory] [J.Quasicategory]
    {G : A ⟶ J} {G' : M ⟶ J} {G'' : M ⟶ B} {Φ : A ⟶ B} {E : A ⟶ M}
    (hG' : categoricalEquivalences G')
    (h₁ : AreHomotopic (E ≫ G') G) (h₂ : AreHomotopic (E ≫ G'') Φ) {x : A _⦋0⦌} {y : M _⦋0⦌}
    (h : G'.app (op ⦋0⦌) y = G.app (op ⦋0⦌) x) :
    Nonempty (mk (G''.app (op ⦋0⦌) y) ≅ mk (Φ.app (op ⦋0⦌) x)) := by
  have : (mapHomotopyCategory G').IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      hG').isEquivalence_mapHomotopyCategory
  obtain ⟨i⟩ := h₁.iso_app_zero x
  obtain ⟨i'⟩ := h₂.iso_app_zero x
  rw [← h] at i
  let i'' : mk (E.app _ x) ≅ mk y := (mapHomotopyCategory G').preimageIso i
  exact ⟨((mapHomotopyCategory G'').mapIso i'').symm ≪≫ i'⟩

end Homotopic

variable (C : SSet.{u}) [C.Quasicategory]

/-- Restriction of skeletal functors to the pairs `(n, [-1])`. -/
noncomputable abbrev restrictRow :
    (skeletalFunctors skeletalPairs C : SSet.{u}) ⟶ (ihom (smallNerve.{u} ℕ)).obj C :=
  (skeletalFunctors skeletalPairs C).ι ≫ (pre (smallNerveMap.{u} row)).app C

variable {C}

/-- A map from the simplicial objects to the filtered objects is a Dold-Kan functor if it is
homotopic to the composite of `simplicialToConstant`, an inverse of `restrictNonempty`, and
`restrictRow`. -/
@[expose] def IsDoldKanFunctor
    (Φ : (ihom (smallNerve.{u} SimplexCategoryᵒᵖ)).obj C ⟶ (ihom (smallNerve.{u} ℕ)).obj C) :
    Prop :=
  ∃ E : (ihom (smallNerve.{u} SimplexCategoryᵒᵖ)).obj C ⟶
      (skeletalFunctors skeletalPairs C : SSet.{u}),
    AreHomotopic (E ≫ restrictNonempty C) (simplicialToConstant C) ∧
      AreHomotopic (E ≫ restrictRow C) Φ

/-- Restriction from skeletal functors to the pairs `(n, [m])` with `0 ≤ m` is a categorical
equivalence. -/
theorem categoricalEquivalences_restrictNonempty (hC : IsStable C) :
    categoricalEquivalences (restrictNonempty C) := by
  have h := trivialKanFibrations_restrictNonempty hC.admitsFiniteColimits
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact categoricalEquivalence_of_rlp_monomorphisms h

/-- Restriction from skeletal functors to the pairs `(n, [-1])` is a categorical equivalence. -/
theorem categoricalEquivalences_restrictRow (hC : IsStable C) :
    categoricalEquivalences (restrictRow C) := by
  have h := trivialKanFibrations_restrict_row hC
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact categoricalEquivalence_of_rlp_monomorphisms h

/-- A stable quasicategory has a Dold-Kan functor. -/
theorem exists_isDoldKanFunctor (hC : IsStable C) :
    ∃ Φ : (ihom (smallNerve.{u} SimplexCategoryᵒᵖ)).obj C ⟶ (ihom (smallNerve.{u} ℕ)).obj C,
      IsDoldKanFunctor Φ := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_restrictNonempty hC.admitsFiniteColimits)
  exact ⟨_, simplicialToConstant C ≫ s, by
    rw [Category.assoc, hs, Category.comp_id]
    exact .refl _, .refl _⟩

namespace IsDoldKanFunctor

variable {Φ Φ' : (ihom (smallNerve.{u} SimplexCategoryᵒᵖ)).obj C ⟶ (ihom (smallNerve.{u} ℕ)).obj C}

private theorem quasicategory (Q : ObjectProperty AugmentedPairs) :
    (skeletalFunctors Q C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _

/-- A Dold-Kan functor of a stable quasicategory is a categorical equivalence. -/
theorem categoricalEquivalences (hΦ : IsDoldKanFunctor Φ) (hC : IsStable C) :
    SSet.categoricalEquivalences Φ := by
  have := quasicategory (C := C) skeletalPairs
  have : (constantFunctors C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨E, h₁, h₂⟩ := hΦ
  refine categoricalEquivalences_of_areHomotopic h₂ (SSet.categoricalEquivalences.comp_mem _ _ ?_
    (categoricalEquivalences_restrictRow hC))
  exact SSet.categoricalEquivalences.of_postcomp E _ (categoricalEquivalences_restrictNonempty hC)
    (categoricalEquivalences_of_areHomotopic h₁.symm categoricalEquivalences_simplicialToConstant)

/-- The Dold-Kan functors of a stable quasicategory form one homotopy class. -/
theorem iff_areHomotopic (hΦ : IsDoldKanFunctor Φ) (hC : IsStable C) :
    IsDoldKanFunctor Φ' ↔ AreHomotopic Φ Φ' := by
  have := quasicategory (C := C) skeletalPairs
  have : (constantFunctors C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨E, h₁, h₂⟩ := hΦ
  refine ⟨fun ⟨E', h₃, h₄⟩ ↦ ?_, fun h ↦ ⟨E, h₁, h₂.trans h⟩⟩
  have h := areHomotopic_of_comp (categoricalEquivalences_restrictNonempty hC) (h₁.trans h₃.symm)
  exact h₂.symm.trans ((h.comp_right _).trans h₄)

private theorem restrictNonempty_app (y : (skeletalFunctors skeletalPairs C : SSet.{u}) _⦋0⦌) :
    (constantFunctors C).ι.app (op ⦋0⦌) ((restrictNonempty C).app (op ⦋0⦌) y) =
      ((pre (smallNerveMap.{u} nonemptyInclusion)).app C).app (op ⦋0⦌)
        ((skeletalFunctors skeletalPairs C).ι.app (op ⦋0⦌) y) := by
  rw [← NatTrans.comp_app_apply, restrictFunctors_ι, NatTrans.comp_app_apply]

private theorem simplicialToConstant_app
    (x : ((ihom (smallNerve.{u} SimplexCategoryᵒᵖ)).obj C) _⦋0⦌) :
    (constantFunctors C).ι.app (op ⦋0⦌) ((simplicialToConstant C).app (op ⦋0⦌) x) =
      ((pre (smallNerveMap.{u} toSimplex)).app C).app (op ⦋0⦌) x := by
  rw [← NatTrans.comp_app_apply, simplicialToConstant_ι]

/-- Let `F` be a functor on the pairs `(n, [m])` with `-1 ≤ m ≤ n` which is a left Kan extension of
the functor `(n, [m]) ↦ X m` on the pairs with `0 ≤ m`. A Dold-Kan functor sends the simplicial
object `X` to the filtered object `n ↦ F(n, [-1])`, up to equivalence. -/
theorem areHomotopic_row_comp (hΦ : IsDoldKanFunctor Φ) (hC : IsStable C)
    (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C)
    (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C)
    (hF : smallNerveMap nonemptyInclusion ≫ F = smallNerveMap toSimplex ≫ X)
    (hF' : IsPointwiseLeftKan
      (smallProperty fun a : skeletalPairs.FullSubcategory ↦ 0 ≤ a.obj.degree) F) :
    AreHomotopic (smallNerveMap row ≫ F) ((functionSpaceVertexEquiv _ C).symm
      (Φ.app _ (functionSpaceVertexEquiv _ C X))) := by
  have := quasicategory (C := C) skeletalPairs
  have : (constantFunctors C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨E, h₁, h₂⟩ := hΦ
  have hs : IsSkeletal F := (isSkeletal_iff F).2 ⟨hF', hF ▸ isConstant_toSimplex X⟩
  obtain ⟨y, hy⟩ : ∃ y, (skeletalFunctors skeletalPairs C).ι.app (op ⦋0⦌) y =
      functionSpaceVertexEquiv _ C F :=
    ⟨⟨functionSpaceVertexEquiv _ C F, (mem_fullSubcategory_obj_zero _ _).2 (by
      change IsSkeletal ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C F))
      rwa [Equiv.symm_apply_apply])⟩, rfl⟩
  have h : (restrictNonempty C).app (op ⦋0⦌) y =
      (simplicialToConstant C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C X) := by
    refine (CategoryTheory.mono_iff_injective ((constantFunctors C).ι.app (op ⦋0⦌))).1
      inferInstance ?_
    rw [restrictNonempty_app, simplicialToConstant_app, hy, functionSpaceVertexEquiv_pre,
      functionSpaceVertexEquiv_pre, hF]
  obtain ⟨i⟩ := exists_iso_of_lift (categoricalEquivalences_restrictNonempty hC) h₁ h₂ h
  have e : (restrictRow C).app (op ⦋0⦌) y =
      functionSpaceVertexEquiv _ C (smallNerveMap row ≫ F) := by
    rw [NatTrans.comp_app_apply, hy, functionSpaceVertexEquiv_pre]
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  refine Quotient.sound ⟨?_⟩
  rw [Equiv.apply_symm_apply, ← e]
  exact i

end IsDoldKanFunctor

end HigherAlgebra.FilteredObjects
