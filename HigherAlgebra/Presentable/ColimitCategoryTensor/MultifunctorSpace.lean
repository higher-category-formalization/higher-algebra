module

public import HigherAlgebra.Limits.SeparateColimits
public import HigherToposTheory.Chapter6.FiniteLimitCompletionRestriction

import HigherAlgebra.Quasicategory.FunctorRestriction
import HigherAlgebra.SimplicialSet.ProductSimplices
-- The private isomorphism `functorsCarryingToColimitsProdIso` for a product of two factors is used.
import all HigherToposTheory.Chapter5.FreeCocompletionTransitivity

/-!
# Functors that preserve colimits in each variable

Let `X` be a small family of simplicial sets and let `𝒦` be a class of shapes. We define the full
subcategory `multifunctorsPreservingColimits 𝒦 X Y` of `Fun(∏ X, Y)` whose objects are the functors
that preserve `𝒦`-indexed colimits separately in each variable. These are the functors that carry a
collection of cones, namely the `𝒦`-indexed colimit cones in the single coordinates
(`coordinateColimitCones`), to colimit cones. So the results on free cocompletions with relations
apply. In particular, if `Y` has `𝒦`-indexed colimits, then so does
`multifunctorsPreservingColimits 𝒦 X Y`, and functors of two groups of variables can be curried
(`exists_curryingIso`).
-/

public section

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherAlgebra.Limits
open HigherAlgebra.Quasicategory (isIso_restrictFunctors)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable.ColimitCategoryTensor

noncomputable section

/-! ### Functors that preserve colimits separately -/

variable {𝒦 : ObjectProperty SSet.{u}} {I : Type u} {X : I → SSet.{u}} {Y : SSet.{u}}

/-- A map to the product is `factorInclusion x i` if its components are the identity and the
constant maps given by `x`. -/
theorem eq_factorInclusion {i : I} {x : ∀ j, X j _⦋0⦌} {g : X i ⟶ ∏ᶜ X}
    (h : g ≫ Pi.π X i = 𝟙 _) (h' : ∀ j, i ≠ j → g ≫ Pi.π X j = SSet.const (x j)) :
    g = factorInclusion x i := by
  refine Limits.Pi.hom_ext _ _ fun j ↦ ?_
  by_cases hj : i = j
  · subst hj
    exact h.trans (factorInclusion_π_self x i).symm
  · exact (h' j hj).trans (factorInclusion_π_of_ne x hj).symm

/-- A functor out of `∏ᶜ X` preserves `𝒦`-indexed colimits separately in each coordinate. -/
@[expose] def PreservesColimitsSeparatelyFamily (𝒦 : ObjectProperty SSet.{u})
    (f : (∏ᶜ X) ⟶ Y) : Prop :=
  ∀ (i : I) (x : ∀ i, X i _⦋0⦌), PreservesColimitsIndexedBy 𝒦 (factorInclusion x i ≫ f)

/-- The full subcategory of `Fun(∏ᶜ X, Y)` on the functors that preserve `𝒦`-indexed colimits
separately in each coordinate. -/
abbrev multifunctorsPreservingColimits (𝒦 : ObjectProperty SSet.{u}) (X : I → SSet.{u})
    (Y : SSet.{u}) : ((ihom (∏ᶜ X)).obj Y).Subcomplex :=
  functorSubcategory _ Y (PreservesColimitsSeparatelyFamily 𝒦)

/-- The vertices of `multifunctorsPreservingColimits 𝒦 X Y`. -/
theorem functionSpaceVertexEquiv_mem_multifunctorsPreservingColimits (f : (∏ᶜ X) ⟶ Y) :
    functionSpaceVertexEquiv (∏ᶜ X) Y f ∈
        (multifunctorsPreservingColimits 𝒦 X Y).obj (op ⦋0⦌) ↔
      PreservesColimitsSeparatelyFamily 𝒦 f :=
  (mem_fullSubcategory_obj_zero _ _).trans
    (iff_of_eq (congrArg (PreservesColimitsSeparatelyFamily 𝒦) (Equiv.symm_apply_apply _ f)))

/-- `multifunctorsPreservingColimits 𝒦 X Y` is an ∞-category if `Y` is one. -/
theorem quasicategory_multifunctorsPreservingColimits (𝒦 : ObjectProperty SSet.{u})
    (X : I → SSet.{u}) (Y : SSet.{u}) [Y.Quasicategory] :
    (multifunctorsPreservingColimits 𝒦 X Y : SSet.{u}).Quasicategory :=
  have := quasicategory_ihom (∏ᶜ X) Y
  fullSubcategory_quasicategory _

/-- The `𝒦`-indexed cones in the product `∏ᶜ X` that are a colimit cone in one coordinate and
constant in all others. In contrast to `separateColimitDiagrams`, the class `𝒦` need not be
small. -/
@[expose] def coordinateColimitCones (𝒦 : ObjectProperty SSet.{u}) (X : I → SSet.{u}) :
    DiagramCollection (∏ᶜ X) :=
  ⋃ S : {S // 𝒦 S}, separateColimitDiagrams (fun _ : PUnit.{u + 1} ↦ S.1) (𝟙 _)

/-- The shapes of the cones in `coordinateColimitCones 𝒦 X` belong to `𝒦`. -/
theorem property_of_mem_coordinateColimitCones {d : Σ S : SSet.{u}, simplicialRightCone S ⟶ ∏ᶜ X}
    (hd : d ∈ coordinateColimitCones 𝒦 X) : 𝒦 d.1 := by
  obtain ⟨S, hd⟩ := Set.mem_iUnion.1 hd
  obtain ⟨_, h⟩ := exists_eq_of_mem_separateColimitDiagrams hd
  exact h ▸ S.2

/-- For a small family of shapes the collection `coordinateColimitCones` is small. -/
instance small_coordinateColimitCones {ι : Type u} (K : ι → SSet.{u}) :
    Small.{u} (coordinateColimitCones (fun S ↦ ∃ i, S = K i) X) :=
  have : Small.{u} {S // ∃ i, S = K i} :=
    small_of_surjective (f := fun i : ι ↦ ⟨K i, i, rfl⟩) fun ⟨_, i, h⟩ ↦ ⟨i, Subtype.ext h.symm⟩
  small_iUnion _

/-- A functor carries the cones of `coordinateColimitCones 𝒦 X` to colimit cones if and only if it
preserves `𝒦`-indexed colimits separately in each coordinate. -/
theorem carriesToColimits_coordinateColimitCones_iff {f : (∏ᶜ X) ⟶ Y} :
    CarriesToColimits (coordinateColimitCones 𝒦 X) f ↔ PreservesColimitsSeparatelyFamily 𝒦 f := by
  have h (S : {S // 𝒦 S}) := carriesToColimits_separateColimitDiagrams_iff
    (K := fun _ : PUnit.{u + 1} ↦ S.1) (e := 𝟙 (∏ᶜ X)) (F := f)
  simp only [Category.id_comp] at h
  constructor
  · intro hf i x S hS
    exact (h ⟨S, hS⟩).1 (fun _ p hp ↦ hf p (Set.mem_iUnion.2 ⟨_, hp⟩)) i x ⟨.unit, rfl⟩
  · intro hf S p hp
    obtain ⟨S, hp⟩ := Set.mem_iUnion.1 hp
    exact (h S).2 (fun i x _ ⟨_, h⟩ ↦ h ▸ hf i x S.2) p hp

/-- The separately colimit-preserving functors are the functors that carry the cones of
`coordinateColimitCones 𝒦 X` to colimit cones. -/
theorem functorsCarryingToColimits_coordinateColimitCones (𝒦 : ObjectProperty SSet.{u})
    (X : I → SSet.{u}) (Y : SSet.{u}) :
    functorsCarryingToColimits (coordinateColimitCones 𝒦 X) Y =
      multifunctorsPreservingColimits 𝒦 X Y :=
  congrArg (functorSubcategory _ Y) (funext fun _ ↦
    propext carriesToColimits_coordinateColimitCones_iff)

/-- If `Y` has `𝒦`-indexed colimits, then so does `multifunctorsPreservingColimits 𝒦 X Y`. -/
theorem admitsColimitsIndexedBy_multifunctorsPreservingColimits [Y.Quasicategory]
    (hY : AdmitsColimitsIndexedBy 𝒦 Y) :
    AdmitsColimitsIndexedBy 𝒦 (multifunctorsPreservingColimits 𝒦 X Y : SSet.{u}) :=
  functorsCarryingToColimits_coordinateColimitCones 𝒦 X Y ▸
    admitsColimitsIndexedBy_functorsCarryingToColimits _ hY

/-! ### Currying -/

variable {I₁ I₂ : Type u} {X₁ : I₁ → SSet.{u}} {X₂ : I₂ → SSet.{u}}

/-- The disjoint union of two families of simplicial sets. -/
abbrev sumFamily (X₁ : I₁ → SSet.{u}) (X₂ : I₂ → SSet.{u}) : I₁ ⊕ I₂ → SSet.{u} :=
  fun s ↦ Sum.casesOn s X₁ X₂

/-- The product of a disjoint union of two families is the product of the two products. -/
@[expose] def piSumIso (X₁ : I₁ → SSet.{u}) (X₂ : I₂ → SSet.{u}) :
    (∏ᶜ sumFamily X₁ X₂) ≅ (∏ᶜ X₁) ⊗ (∏ᶜ X₂) where
  hom := lift (Limits.Pi.lift fun i ↦ Limits.Pi.π (sumFamily X₁ X₂) (.inl i))
    (Limits.Pi.lift fun i ↦ Limits.Pi.π (sumFamily X₁ X₂) (.inr i))
  inv := Limits.Pi.lift fun s ↦ Sum.casesOn s
    (fun i ↦ fst (∏ᶜ X₁) (∏ᶜ X₂) ≫ Limits.Pi.π X₁ i)
    (fun i ↦ snd (∏ᶜ X₁) (∏ᶜ X₂) ≫ Limits.Pi.π X₂ i)
  hom_inv_id := Limits.Pi.hom_ext _ _ (Sum.rec (fun _ ↦ by simp) fun _ ↦ by simp)
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> apply Limits.Pi.hom_ext <;> intro <;> simp

private theorem factorInclusion_inl (x : ∀ s, sumFamily X₁ X₂ s _⦋0⦌) (c : (∏ᶜ X₂) _⦋0⦌)
    (hc : ∀ i, (Limits.Pi.π X₂ i).app _ c = x (.inr i)) (i : I₁) :
    factorInclusion (fun i ↦ x (.inl i)) i ≫ lift (𝟙 _) (SSet.const c) ≫ (piSumIso X₁ X₂).inv =
      factorInclusion x (.inl i) := by
  refine eq_factorInclusion (X := sumFamily X₁ X₂) (by simp [piSumIso]) ?_
  rintro (j | j) hj
  · simpa [piSumIso] using factorInclusion_π_of_ne _ fun h ↦ hj (congrArg _ h)
  · simp [piSumIso, SSet.const_comp, SSet.comp_const, hc]

private theorem factorInclusion_inr (x : ∀ s, sumFamily X₁ X₂ s _⦋0⦌) (c : (∏ᶜ X₁) _⦋0⦌)
    (hc : ∀ i, (Limits.Pi.π X₁ i).app _ c = x (.inl i)) (i : I₂) :
    factorInclusion (fun i ↦ x (.inr i)) i ≫ lift (SSet.const c) (𝟙 _) ≫ (piSumIso X₁ X₂).inv =
      factorInclusion x (.inr i) := by
  refine eq_factorInclusion (X := sumFamily X₁ X₂) (by simp [piSumIso]) ?_
  rintro (j | j) hj
  · simp [piSumIso, SSet.const_comp, SSet.comp_const, hc]
  · simpa [piSumIso] using factorInclusion_π_of_ne _ fun h ↦ hj (congrArg _ h)

/-- A functor of two variables carries the cones that belong to a collection in one variable, and
are constant in the other variable, to colimit cones if and only if its restrictions to both
variables carry the collections to colimit cones. -/
private theorem carriesToColimits_prod_iff {A B : SSet.{u}} {R : DiagramCollection A}
    {R' : DiagramCollection B} {f : A ⊗ B ⟶ Y} :
    CarriesToColimits (diagramCollectionProd R R') f ↔
      (∀ b, CarriesToColimits R (lift (𝟙 _) (SSet.const b) ≫ f)) ∧
        ∀ a, CarriesToColimits R' (lift (SSet.const a) (𝟙 _) ≫ f) := by
  have h {K : SSet.{u}} (p : simplicialRightCone K ⟶ A) (b : B _⦋0⦌) :
      p ≫ lift (𝟙 _) (SSet.const b) ≫ f = lift p (SSet.const b) ≫ f := by
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
  have h' {K : SSet.{u}} (p : simplicialRightCone K ⟶ B) (a : A _⦋0⦌) :
      p ≫ lift (SSet.const a) (𝟙 _) ≫ f = lift (SSet.const a) p ≫ f := by
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
  refine ⟨fun H ↦ ⟨fun b K p hp ↦ ?_, fun a K p hp ↦ ?_⟩, ?_⟩
  · exact (congrArg IsColimitDiagram (h p b)).mpr (H _ (.inl ⟨p, b, hp, rfl⟩))
  · exact (congrArg IsColimitDiagram (h' p a)).mpr (H _ (.inr ⟨a, p, hp, rfl⟩))
  · rintro ⟨H, H'⟩ K q (⟨p, b, hp, hq⟩ | ⟨a, p, hp, hq⟩)
    · exact (congrArg IsColimitDiagram ((congrArg (· ≫ f) hq).trans (h p b).symm)).mpr (H b p hp)
    · exact (congrArg IsColimitDiagram ((congrArg (· ≫ f) hq).trans (h' p a).symm)).mpr (H' a p hp)

private theorem carriesToColimits_piSumIso_iff (f : (∏ᶜ X₁) ⊗ (∏ᶜ X₂) ⟶ Y) :
    CarriesToColimits (diagramCollectionProd (coordinateColimitCones 𝒦 X₁)
        (coordinateColimitCones 𝒦 X₂)) f ↔
      PreservesColimitsSeparatelyFamily 𝒦 ((piSumIso X₁ X₂).hom ≫ f) := by
  simp only [carriesToColimits_prod_iff, carriesToColimits_coordinateColimitCones_iff]
  constructor
  · rintro ⟨h, h'⟩ (i | i) x
    · rw [← factorInclusion_inl x (piMk fun i ↦ x (.inr i)) (π_app_piMk _)]
      simpa using h _ i _
    · rw [← factorInclusion_inr x (piMk fun i ↦ x (.inl i)) (π_app_piMk _)]
      simpa using h' _ i _
  · refine fun h ↦ ⟨fun c i x ↦ ?_, fun c i x ↦ ?_⟩
    · have h := h (.inl i) (Sum.rec x fun i ↦ (Limits.Pi.π X₂ i).app _ c)
      rw [← factorInclusion_inl _ c fun _ ↦ rfl] at h
      simpa using h
    · have h := h (.inr i) (Sum.rec (fun i ↦ (Limits.Pi.π X₁ i).app _ c) x)
      rw [← factorInclusion_inr _ c fun _ ↦ rfl] at h
      simpa using h

/-- Currying for functors that preserve colimits in each variable: if `Z` has `𝒦`-indexed colimits,
then the functors on `∏ᶜ X₁` with values in the functors `∏ᶜ X₂ ⟶ Z` are the functors on the
product of the joint family. -/
theorem exists_curryingIso (X₁ : I₁ → SSet.{u}) (X₂ : I₂ → SSet.{u}) {Z : SSet.{u}}
    [Z.Quasicategory] (hZ : AdmitsColimitsIndexedBy 𝒦 Z) :
    ∃ e : (multifunctorsPreservingColimits 𝒦 X₁
        (multifunctorsPreservingColimits 𝒦 X₂ Z : SSet.{u}) : SSet.{u}) ≅
      (multifunctorsPreservingColimits 𝒦 (sumFamily X₁ X₂) Z : SSet.{u}),
      e.hom ≫ (multifunctorsPreservingColimits 𝒦 (sumFamily X₁ X₂) Z).ι =
        (multifunctorsPreservingColimits 𝒦 X₁
            (multifunctorsPreservingColimits 𝒦 X₂ Z : SSet.{u})).ι ≫
          (ihom (∏ᶜ X₁)).map (multifunctorsPreservingColimits 𝒦 X₂ Z).ι ≫
          (selfEnrichmentTensorIso (∏ᶜ X₂) (∏ᶜ X₁)).inv.app Z ≫
          (pre ((piSumIso X₁ X₂).hom ≫ (β_ _ _).hom)).app Z := by
  rw [← functorsCarryingToColimits_coordinateColimitCones 𝒦 X₂ Z,
    ← functorsCarryingToColimits_coordinateColimitCones 𝒦 X₁]
  have h (f : (∏ᶜ X₁) ⊗ (∏ᶜ X₂) ⟶ Z) := carriesToColimits_piSumIso_iff (𝒦 := 𝒦) f
  have := isIso_restrictFunctors _ h
  let e := asIso (restrictFunctors (piSumIso X₁ X₂).hom fun f ↦ (h f).1)
  obtain ⟨e, he⟩ : ∃ e : (functorsCarryingToColimits (diagramCollectionProd
      (coordinateColimitCones 𝒦 X₁) (coordinateColimitCones 𝒦 X₂)) Z : SSet.{u}) ≅
        (multifunctorsPreservingColimits 𝒦 (sumFamily X₁ X₂) Z : SSet.{u}),
      e.hom ≫ (multifunctorsPreservingColimits 𝒦 (sumFamily X₁ X₂) Z).ι =
        (functorsCarryingToColimits _ Z).ι ≫ (pre (piSumIso X₁ X₂).hom).app Z :=
    ⟨e, restrictFunctors_ι _ fun f ↦ (h f).1⟩
  refine ⟨(functorsCarryingToColimitsProdIso (R_A := coordinateColimitCones 𝒦 X₁)
    (fun _ ↦ property_of_mem_coordinateColimitCones) (coordinateColimitCones 𝒦 X₂) hZ).symm ≪≫
      e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he, Iso.symm_hom, reassoc_of%
    functorsCarryingToColimitsProdIso_inv_ι (𝒦 := 𝒦) _ (coordinateColimitCones 𝒦 X₂) hZ]
  rw [pre_map, NatTrans.comp_app]
  simp only [ihomProdCurryIso, Iso.trans_inv, Category.assoc]
  rfl

end

end HigherAlgebra.Presentable.ColimitCategoryTensor
