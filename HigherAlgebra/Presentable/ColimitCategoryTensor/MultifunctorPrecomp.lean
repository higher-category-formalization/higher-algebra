module

public import HigherAlgebra.Presentable.ColimitCategoryTensor.MultifunctorSpace
public import HigherAlgebra.Quasicategory.FunctorRestriction
public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint

import HigherAlgebra.Limits.FreeCocompletionUniverse
import HigherAlgebra.SimplicialSet.ProductSimplices
import HigherToposTheory.Chapter5.FreeCocompletionTransitivity
import HigherToposTheory.Chapter5.ProductColimits

/-!
# Universal multimorphisms

Let `𝒦` be a class of shapes. A functor `φ : ∏ᶜ W ⟶ B` is a universal multimorphism if `B` is
obtained from `∏ᶜ W` by freely adjoining `𝒦`-indexed colimits, subject to the relation that the
colimit cones in the single coordinates stay colimit cones (`IsUniversalMultimorphism`). If `𝒦` is
small, then every small family `W` has such a functor (`exists_universalMultimorphism`).

Composition with a finite family of universal multimorphisms is an equivalence between the
∞-categories of functors that preserve colimits in each variable
(`restrictsEquivalently_sigmaProdMap`). This is the transitivity of free cocompletions of finite
products, up to the isomorphism that regroups the factors.
-/

public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open HigherAlgebra.Quasicategory (RestrictsEquivalently exists_eq_restrictFunctors
  isIso_restrictFunctors)
open HigherToposTheory.CocompletionInclusionAdjoint (ColimitQuasicategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable.ColimitCategoryTensor

noncomputable section

/-! ### Universal multimorphisms -/

/-- The functor `φ : ∏ᶜ W ⟶ B` is a universal multimorphism if it freely adjoins `𝒦`-indexed
colimits to `∏ᶜ W`, with the `𝒦`-indexed colimit cones in the single coordinates as relations. -/
@[expose] def IsUniversalMultimorphism (𝒦 : ObjectProperty SSet.{u}) {I₀ : Type u}
    (W : I₀ → SSet.{u}) (B : SSet.{u}) (φ : (∏ᶜ W) ⟶ B) : Prop :=
  IsFreeCocompletion 𝒦 (coordinateColimitCones 𝒦 W) φ

/-- A universal multimorphism preserves `𝒦`-indexed colimits separately in each variable. -/
theorem IsUniversalMultimorphism.preserves {𝒦 : ObjectProperty SSet.{u}} {I₀ : Type u}
    {W : I₀ → SSet.{u}} {B : SSet.{u}} {φ : (∏ᶜ W) ⟶ B}
    (h : IsUniversalMultimorphism 𝒦 W B φ) :
    PreservesColimitsSeparatelyFamily 𝒦 φ :=
  carriesToColimits_coordinateColimitCones_iff.1 (IsFreeCocompletion.carriesToColimits h)

/-- Every small family of small ∞-categories is the source of a universal multimorphism. -/
theorem exists_universalMultimorphism {ι : Type u} (K : ι → SSet.{u}) {I₀ : Type u}
    (W : I₀ → SmallQuasicategory.{u}) :
    ∃ (B : ColimitQuasicategory.{u} (fun S ↦ ∃ i : ι, S = K i))
      (φ : (∏ᶜ fun i : I₀ ↦ (W i).1) ⟶ B.1.1),
      IsUniversalMultimorphism (fun S ↦ ∃ i : ι, S = K i) (fun i : I₀ ↦ (W i).1) B.1.1 φ := by
  have : (∏ᶜ fun i ↦ (W i).1).Quasicategory := quasicategory_pi_of_factors fun i ↦ (W i).2
  have : ObjectProperty.EssentiallySmall.{u} (fun S ↦ ∃ i, S = K i) :=
    .of_le (Q := .ofObj K) fun _ ⟨i, h⟩ ↦ h ▸ ObjectProperty.ofObj_apply K i
  obtain ⟨P, j, hj⟩ := Limits.exists_isFreeCocompletion_sameUniverse (𝒦 := fun S ↦ ∃ i, S = K i)
    (coordinateColimitCones (fun S ↦ ∃ i, S = K i) fun i ↦ (W i).1)
    fun _ ↦ property_of_mem_coordinateColimitCones
  exact ⟨⟨⟨P, hj.quasicategory⟩, hj.admits⟩, j, hj⟩

/-! ### Composition with a finite family of universal multimorphisms -/

/-- Product map `∏_{(j, a)} W j a ⟶ ∏_j B j` induced by a family `φ j : ∏_a W j a ⟶ B j`. -/
@[expose] def sigmaProdMap {J : Type u} {F : J → Type u} (W : ∀ j, F j → SSet.{u})
    (B : J → SSet.{u}) (φ : ∀ j, (∏ᶜ W j) ⟶ B j) : (∏ᶜ fun p : Σ j, F j ↦ W p.1 p.2) ⟶ ∏ᶜ B :=
  (Limits.piPiIso F W).inv ≫ Limits.Pi.map φ

variable {𝒦 : ObjectProperty SSet.{u}}

/-- The components of `sigmaProdMap`. -/
@[reassoc (attr := simp)]
theorem sigmaProdMap_comp_π {J : Type u} {F : J → Type u} (W : ∀ j, F j → SSet.{u})
    (B : J → SSet.{u}) (φ : ∀ j, (∏ᶜ W j) ⟶ B j) (j : J) :
    sigmaProdMap W B φ ≫ Limits.Pi.π B j =
      Limits.Pi.lift (fun a ↦ Limits.Pi.π (fun p : Σ j, F j ↦ W p.1 p.2) ⟨j, a⟩) ≫ φ j := by
  simp [sigmaProdMap]

private theorem factorInclusion_piPiIso {J : Type u} {F : J → Type u} (W : ∀ j, F j → SSet.{u})
    {j : J} {y : ∀ a, W j a _⦋0⦌} {x : ∀ j, (∏ᶜ W j) _⦋0⦌} {z : ∀ p : Σ j, F j, W p.1 p.2 _⦋0⦌}
    (hy : ∀ a, y a = z ⟨j, a⟩)
    (hx : ∀ j', j ≠ j' → ∀ a, (Limits.Pi.π (W j') a).app _ (x j') = z ⟨j', a⟩) (a : F j) :
    factorInclusion y a ≫ factorInclusion (X := fun j ↦ ∏ᶜ W j) x j =
      factorInclusion (X := fun p : Σ j, F j ↦ W p.1 p.2) z ⟨j, a⟩ ≫ (Limits.piPiIso F W).inv := by
  rw [Iso.eq_comp_inv, Category.assoc]
  refine eq_factorInclusion (X := fun p : Σ j, F j ↦ W p.1 p.2) (i := ⟨j, a⟩) ?_ fun p h ↦ ?_
  · simp
  obtain ⟨j', b⟩ := p
  by_cases hj : j = j'
  · subst hj
    simpa [← hy] using factorInclusion_π_of_ne y fun h' ↦ h (congrArg _ h')
  · simp [reassoc_of% factorInclusion_π_of_ne (X := fun j ↦ ∏ᶜ W j) x hj, SSet.const_comp,
      SSet.comp_const, hx j' hj]

private theorem preservesColimitsSeparatelyFamily_piPiIso_iff {J : Type u} {F : J → Type u}
    {W : ∀ j, F j → SSet.{u}} {Z : SSet.{u}} (f : (∏ᶜ fun j ↦ ∏ᶜ W j) ⟶ Z) :
    PreservesColimitsSeparatelyFamily 𝒦 ((Limits.piPiIso F W).inv ≫ f) ↔
      ∀ (j) (x : ∀ j, (∏ᶜ W j) _⦋0⦌),
        PreservesColimitsSeparatelyFamily 𝒦 (factorInclusion (X := fun j ↦ ∏ᶜ W j) x j ≫ f) := by
  constructor
  · intro h j x a y
    classical
    have h' := factorInclusion_piPiIso W (j := j) (y := y) (x := x)
      (z := fun p ↦ (Limits.Pi.π (W p.1) p.2).app _ (Function.update x j (piMk y) p.1))
      (fun a ↦ by rw [Function.update_self, π_app_piMk])
      (fun j' h a ↦ by rw [Function.update_of_ne h.symm]) a
    rw [reassoc_of% h']
    exact h ⟨j, a⟩ _
  · rintro h ⟨j, a⟩ z
    rw [← reassoc_of% factorInclusion_piPiIso W (x := fun j ↦ piMk fun a ↦ z ⟨j, a⟩)
      (fun _ ↦ rfl) (fun _ _ _ ↦ π_app_piMk _ _) a]
    exact h j _ a _

private theorem carriesToColimits_finProductDiagramCollection_iff {n : ℕ} {J : Type u}
    (e : Fin n ≃ J) {C : J → SSet.{u}} (R : ∀ j, DiagramCollection (C j)) {Z : SSet.{u}}
    (f : (∏ᶜ C) ⟶ Z) :
    CarriesToColimits (finProductDiagramCollection (fun i ↦ C (e i)) fun i ↦ R (e i))
        ((Limits.Pi.reindex e C).hom ≫ f) ↔
      ∀ (j) (x : ∀ j, C j _⦋0⦌), CarriesToColimits (R j) (factorInclusion x j ≫ f) := by
  have h {S : SSet.{u}} (i) (p : S ⟶ C (e i)) (x : ∀ j, C j _⦋0⦌) :
      (Limits.Pi.lift fun j ↦ if h : j = i then p ≫ eqToHom (congrArg (C ∘ e) h.symm) else
        SSet.const (x (e j))) ≫ (Limits.Pi.reindex e C).hom ≫ f =
      p ≫ factorInclusion x (e i) ≫ f := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    refine Limits.Pi.hom_ext _ _ fun j ↦ ?_
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Category.assoc, Category.assoc, Limits.Pi.reindex_hom_π]
    refine (Limits.Pi.lift_comp_π _ j).trans ?_
    by_cases hj : i = j
    · subst hj
      simp
    · rw [factorInclusion_π_of_ne x (e.injective.ne hj), SSet.comp_const]
      exact dite_eq_right (Ne.symm hj)
  constructor
  · intro H j x K p hp
    obtain ⟨i, rfl⟩ := e.surjective j
    exact (congrArg IsColimitDiagram ((Category.assoc _ _ _).trans (h i p x))).mp
      (H _ ⟨i, p, _, hp, rfl⟩)
  · rintro H K q ⟨i, p, x, hp, hq⟩
    obtain ⟨x, rfl⟩ := (e.piCongrLeft fun j ↦ C j _⦋0⦌).symm.surjective x
    exact (congrArg IsColimitDiagram ((congrArg (· ≫ _) hq).trans (h i p x))).mpr (H (e i) x p hp)

private theorem restrictsEquivalently_of_isIso {A B E : SSet.{u}} (i : A ⟶ B) [IsIso i]
    {P : (B ⟶ E) → Prop} {Q : (A ⟶ E) → Prop} (h : ∀ F, P F ↔ Q (i ≫ F)) :
    RestrictsEquivalently i P Q :=
  ⟨fun F ↦ (h F).1, have := isIso_restrictFunctors i h; categoricalEquivalences.of_isIso _⟩

/-- For a finite family of universal multimorphisms `φ j : ∏ᶜ W j ⟶ B j`, composition with their
product is an equivalence between the ∞-categories of functors to `Z` that preserve colimits
separately in each variable. -/
theorem restrictsEquivalently_sigmaProdMap {J : Type u} [Finite J] {F : J → Type u}
    {W : ∀ j, F j → SSet.{u}} {B : J → SSet.{u}} {φ : ∀ j, (∏ᶜ W j) ⟶ B j}
    (hφ : ∀ j, IsUniversalMultimorphism 𝒦 (W j) (B j) (φ j)) {Z : SSet.{u}} [Z.Quasicategory]
    (hZ : AdmitsColimitsIndexedBy 𝒦 Z) :
    RestrictsEquivalently (E := Z) (sigmaProdMap W B φ) (PreservesColimitsSeparatelyFamily 𝒦)
      (PreservesColimitsSeparatelyFamily 𝒦) := by
  let e := (Finite.equivFin J).symm
  obtain ⟨r, hr, hrw⟩ := categoricalEquivalences_finProduct_restriction (𝒦 := 𝒦) le_rfl
    (fun _ _ ↦ property_of_mem_coordinateColimitCones) (fun i ↦ hφ (e i)) hZ
  obtain ⟨h, rfl⟩ := exists_eq_restrictFunctors hr
  have h₀ : sigmaProdMap W B φ = (Limits.piPiIso F W).inv ≫
      (Limits.Pi.reindex e fun j ↦ ∏ᶜ W j).inv ≫
      Limits.Pi.map (fun i ↦ φ (e i)) ≫ (Limits.Pi.reindex e B).hom := by
    rw [sigmaProdMap]
    congr 1
    rw [Iso.eq_inv_comp]
    refine Limits.Pi.hom_ext _ _ fun j ↦ ?_
    obtain ⟨i, rfl⟩ := e.surjective j
    simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.reindex_hom_π]
    rw [Limits.Pi.reindex_hom_π_assoc]
    exact (Limits.Pi.map_π (fun i ↦ φ (e i)) i).symm
  have h₁ : RestrictsEquivalently (E := Z) (Limits.Pi.reindex e B).hom
      (PreservesColimitsSeparatelyFamily 𝒦) (CarriesToColimits (finProductDiagramCollection
        (fun i ↦ B (e i)) fun i ↦ colimitDiagramsIndexedBy 𝒦 (B (e i)))) :=
    restrictsEquivalently_of_isIso _ fun g ↦ .trans
      ⟨fun h j x K q hq ↦ h j x hq.1 q hq.2, fun h j x K hK q hq ↦ h j x q ⟨hK, hq⟩⟩
      (carriesToColimits_finProductDiagramCollection_iff e
        (fun j ↦ colimitDiagramsIndexedBy 𝒦 (B j)) g).symm
  have h₂ : RestrictsEquivalently (E := Z) ((Limits.piPiIso F W).inv ≫
      (Limits.Pi.reindex e fun j ↦ ∏ᶜ W j).inv) (CarriesToColimits (finProductDiagramCollection
        (fun i ↦ ∏ᶜ W (e i)) fun i ↦ coordinateColimitCones 𝒦 (W (e i))))
      (PreservesColimitsSeparatelyFamily 𝒦) :=
    restrictsEquivalently_of_isIso _ fun g ↦ by
      have h := carriesToColimits_finProductDiagramCollection_iff e
        (fun j ↦ coordinateColimitCones 𝒦 (W j)) ((Limits.Pi.reindex e _).inv ≫ g)
      rw [Iso.hom_inv_id_assoc] at h
      rw [Category.assoc, preservesColimitsSeparatelyFamily_piPiIso_iff]
      simpa only [carriesToColimits_coordinateColimitCones_iff] using h
  rw [h₀, ← Category.assoc]
  exact .comp (.comp h₁ ⟨h, hrw⟩) h₂

end

end HigherAlgebra.Presentable.ColimitCategoryTensor
