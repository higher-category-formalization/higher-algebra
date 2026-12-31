module

public import HigherAlgebra.Nerve.SmallHomotopyDiagrams
public import HigherAlgebra.SemiSimplicial.AlternatingFaceMapComplex
public import HigherAlgebra.SemiSimplicial.ColimitCones
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
import HigherAlgebra.SemiSimplicial.NormalizedKanExtension

/-!
# Augmentations which are cokernels

Let `N` be an augmented semisimplicial object of an abelian category. We say that `N` is a cokernel
augmentation if its value at the cone point is the cokernel of the last differential of the
unnormalized complex. A transformation of cokernel augmentations which is an isomorphism on the
terms is an isomorphism at the cone point (`IsCokernelAugmentation.isIso_app_star`). We also show
that this property and the exactness of the unnormalized complex are invariant under isomorphisms,
and we rewrite the property for the image of an augmented semisimplicial object of a quasicategory
(`isCokernelAugmentation_iff`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory HigherAlgebra.Nerve
open HigherAlgebra.Limits
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.SemiSimplicial

variable {A : Type*} [Category* A] [Abelian A]

/-- The value of `N` at the cone point is the cokernel of the last differential of the unnormalized
complex. -/
@[expose] def IsCokernelAugmentation (N : (WithInitial SemiSimplexCategory)ᵒᵖ ⥤ A) : Prop :=
  ∃ h₀ : SemiSimplicial.differential (WithInitial.incl.op ⋙ N) 0 ≫
      N.map (toStar (op ⦋0⦌ₛ)) = 0,
    IsIso (cokernel.desc (SemiSimplicial.differential (WithInitial.incl.op ⋙ N) 0)
      (N.map (toStar (op ⦋0⦌ₛ))) h₀)

variable {N₀ N₁ : (WithInitial SemiSimplexCategory)ᵒᵖ ⥤ A} (α : N₀ ⟶ N₁)

private theorem desc_comp (h₀ : SemiSimplicial.differential (WithInitial.incl.op ⋙ N₀) 0 ≫
      N₀.map (toStar (op ⦋0⦌ₛ)) = 0)
    (h₁ : SemiSimplicial.differential (WithInitial.incl.op ⋙ N₁) 0 ≫
      N₁.map (toStar (op ⦋0⦌ₛ)) = 0) :
    cokernel.desc _ _ h₀ ≫ α.app (op WithInitial.star) =
      cokernel.map _ _ (α.app (WithInitial.incl.op.obj (op ⦋1⦌ₛ)))
        (α.app (WithInitial.incl.op.obj (op ⦋0⦌ₛ)))
        (app_comp_differential (Functor.whiskerLeft WithInitial.incl.op α) 0).symm ≫
        cokernel.desc _ _ h₁ := by
  refine coequalizer.hom_ext ?_
  have := α.naturality (toStar (op ⦋0⦌ₛ))
  refine (cokernel.π_desc_assoc _ _ _ _).trans (this.trans ?_)
  refine Eq.symm ((cokernel.π_desc_assoc _ _ _ _).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (cokernel.π_desc _ _ _))

/-- A transformation that is an isomorphism on the terms is an isomorphism at the cone point. -/
theorem IsCokernelAugmentation.isIso_app_star (h₀ : IsCokernelAugmentation N₀)
    (h₁ : IsCokernelAugmentation N₁)
    (hα : ∀ n : ℕ, IsIso (α.app (WithInitial.incl.op.obj (op ⦋n⦌ₛ)))) :
    IsIso (α.app (op WithInitial.star)) := by
  obtain ⟨h₀, i₀⟩ := h₀
  obtain ⟨h₁, i₁⟩ := h₁
  have := hα 0
  have := hα 1
  have h := desc_comp α h₀ h₁
  have : IsIso (cokernel.desc _ _ h₀ ≫ α.app (op WithInitial.star)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (cokernel.desc _ _ h₀) _

/-- Cokernel augmentations are invariant under isomorphisms. -/
theorem IsCokernelAugmentation.of_isIso (h₀ : IsCokernelAugmentation N₀)
    (hα : ∀ a, IsIso (α.app a)) : IsCokernelAugmentation N₁ := by
  obtain ⟨h₀, i₀⟩ := h₀
  have := hα
  have h₁ : SemiSimplicial.differential (WithInitial.incl.op ⋙ N₁) 0 ≫
      N₁.map (toStar (op ⦋0⦌ₛ)) = 0 := by
    rw [← cancel_epi (α.app (WithInitial.incl.op.obj (op ⦋1⦌ₛ))), comp_zero]
    have e₁ := app_comp_differential (Functor.whiskerLeft WithInitial.incl.op α) 0
    have e₂ := α.naturality (toStar (op ⦋0⦌ₛ))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans zero_comp)
  refine ⟨h₁, ?_⟩
  have h := desc_comp α h₀ h₁
  have : IsIso (cokernel.map _ _ (α.app (WithInitial.incl.op.obj (op ⦋1⦌ₛ)))
        (α.app (WithInitial.incl.op.obj (op ⦋0⦌ₛ)))
        (app_comp_differential (Functor.whiskerLeft WithInitial.incl.op α) 0).symm ≫
        cokernel.desc _ _ h₁) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_left (cokernel.map _ _ (α.app (WithInitial.incl.op.obj (op ⦋1⦌ₛ)))
        (α.app (WithInitial.incl.op.obj (op ⦋0⦌ₛ)))
        (app_comp_differential (Functor.whiskerLeft WithInitial.incl.op α) 0).symm) _

/-- Exactness of the unnormalized complex is invariant under isomorphisms. -/
theorem exactAt_alternatingFaceMapComplex_of_iso {M N : SemiSimplexCategoryᵒᵖ ⥤ A} (α : M ≅ N)
    {n : ℕ}
    (h : (SemiSimplicial.alternatingFaceMapComplex M).ExactAt n) :
    (SemiSimplicial.alternatingFaceMapComplex N).ExactAt n := by
  refine h.of_iso (HomologicalComplex.Hom.isoOfComponents (fun n ↦ α.app (op ⦋n⦌ₛ)) ?_)
  rintro _ n rfl
  rw [SemiSimplicial.alternatingFaceMapComplex_d, SemiSimplicial.alternatingFaceMapComplex_d]
  exact app_comp_differential α.hom n

/-- The unnormalized complex is exact at a zero term. -/
theorem exactAt_alternatingFaceMapComplex_of_isZero {M : SemiSimplexCategoryᵒᵖ ⥤ A} {n : ℕ}
    (h : IsZero (M.obj (op ⦋n⦌ₛ))) :
    (SemiSimplicial.alternatingFaceMapComplex M).ExactAt n :=
  ShortComplex.exact_of_isZero_X₂ _ h

variable {C : SSet.{u}} [C.Quasicategory]

private theorem isCokernelAugmentation_iff_aux {H A : Type*} [Category* H] [Category* A] [Abelian A]
    (Ψ : H ⥤ A) {F G : SemiSimplexCategoryᵒᵖ ⥤ H} (hF : F = G) {c : H}
    (a : F.obj (op ⦋0⦌ₛ) ⟶ c) (b : G.obj (op ⦋0⦌ₛ) ⟶ c)
    (hab : eqToHom (congrArg (fun F ↦ F.obj (op ⦋0⦌ₛ)) hF) ≫ b = a) :
    (∃ h₀ : SemiSimplicial.differential (G ⋙ Ψ) 0 ≫ Ψ.map b = 0,
        IsIso (cokernel.desc (SemiSimplicial.differential (G ⋙ Ψ) 0) (Ψ.map b) h₀)) ↔
      ∃ h₀ : SemiSimplicial.differential (F ⋙ Ψ) 0 ≫ Ψ.map a = 0,
        IsIso (cokernel.desc (SemiSimplicial.differential (F ⋙ Ψ) 0) (Ψ.map a) h₀) := by
  subst hF
  obtain rfl := (Category.id_comp b).symm.trans hab
  rfl

/-- The image of an augmentation `W` of `X` is a cokernel augmentation if and only if the image of
the map `a : X 0 ⟶ z` to the cone point is the cokernel of the last differential of the image of
`X`. -/
theorem isCokernelAugmentation_iff {A : Type*} [Category* A] [Abelian A]
    (Ψ : C.HomotopyCategory ⥤ A)
    {W : smallNerve.{u} (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ C}
    {X : smallNerve.{u} SemiSimplexCategoryᵒᵖ ⟶ C} (hX : smallNerveMap WithInitial.incl.op ≫ W = X)
    {z : C _⦋0⦌} {a : (homotopyDiagram X).obj (op ⦋0⦌ₛ) ⟶ mk z}
    (ha : IsValue W (toStar (op ⦋0⦌ₛ)) a) :
    IsCokernelAugmentation (homotopyDiagram W ⋙ Ψ) ↔
      ∃ h₀ : SemiSimplicial.differential (homotopyDiagram X ⋙ Ψ) 0 ≫ Ψ.map a = 0,
        IsIso (cokernel.desc (SemiSimplicial.differential (homotopyDiagram X ⋙ Ψ) 0) (Ψ.map a) h₀)
          := by
  subst hX
  obtain rfl := ha.ends_eq.2
  exact isCokernelAugmentation_iff_aux Ψ (homotopyDiagram_smallNerveMap _ W) a
    ((homotopyDiagram W).map (toStar (op ⦋0⦌ₛ)))
    ((ha.comp_eqToHom (isValue_homotopyDiagram W (toStar (op ⦋0⦌ₛ))) _ rfl).symm.trans
      (Category.comp_id _))

/-- Cokernel augmentations are compatible with a functor `E` between quasicategories. -/
theorem IsCokernelAugmentation.of_comp {D : SSet.{u}} {A : Type*} [Category* A] [Abelian A]
    [D.Quasicategory] (E : C ⟶ D)
    {Ψ : D.HomotopyCategory ⥤ A} {Ψ' : C.HomotopyCategory ⥤ A} (i : mapHomotopyCategory E ⋙ Ψ ≅ Ψ')
    {W : smallNerve.{u} (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ C}
    (h : IsCokernelAugmentation (homotopyDiagram (W ≫ E) ⋙ Ψ)) : IsCokernelAugmentation
    (homotopyDiagram W ⋙ Ψ') :=
  IsCokernelAugmentation.of_isIso (N₀ := homotopyDiagram (W ≫ E) ⋙ Ψ)
    (Functor.whiskerLeft (homotopyDiagram W) i.hom) h fun a ↦
    inferInstanceAs (IsIso (i.hom.app ((homotopyDiagram W).obj a)))

end HigherAlgebra.SemiSimplicial
