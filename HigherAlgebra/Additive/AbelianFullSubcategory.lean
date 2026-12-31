module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Abelian full subcategories of preadditive categories

Let `S` be a class of objects of a preadditive category that is closed under finite products. We
give conditions on the maps between objects of `S` under which the full subcategory on `S` is
abelian. The category itself does not need kernels or cokernels. The conditions are that each such
map has a kernel and a cokernel among the objects of `S`, that each monomorphism is a kernel and
that each epimorphism is a cokernel.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HigherAlgebra.Additive

variable {D : Type u} [Category.{v} D] [Preadditive D] {S : ObjectProperty D}

/-- A full subcategory of a preadditive category is abelian if it is closed under finite products,
has kernels and cokernels, and if its monomorphisms are kernels and its epimorphisms are
cokernels. -/
theorem nonempty_abelian_fullSubcategory [HasFiniteProducts D] [S.IsClosedUnderFiniteProducts]
    (hker : ∀ ⦃X Y : D⦄, S X → S Y → ∀ f : X ⟶ Y, ∃ (K : D) (i : K ⟶ X), S K ∧ i ≫ f = 0 ∧
      ∀ W, S W → ∀ φ : W ⟶ X, φ ≫ f = 0 → ∃! χ : W ⟶ K, χ ≫ i = φ)
    (hcoker : ∀ ⦃X Y : D⦄, S X → S Y → ∀ f : X ⟶ Y, ∃ (Z : D) (p : Y ⟶ Z), S Z ∧ f ≫ p = 0 ∧
      ∀ W, S W → ∀ φ : Y ⟶ W, f ≫ φ = 0 → ∃! χ : Z ⟶ W, p ≫ χ = φ)
    (hmono : ∀ ⦃X Y : D⦄, S X → S Y → ∀ f : X ⟶ Y,
      (∀ W, S W → ∀ φ : W ⟶ X, φ ≫ f = 0 → φ = 0) → ∃ (Z : D) (g : Y ⟶ Z), S Z ∧ f ≫ g = 0 ∧
        ∀ W, S W → ∀ φ : W ⟶ Y, φ ≫ g = 0 → ∃ χ : W ⟶ X, χ ≫ f = φ)
    (hepi : ∀ ⦃X Y : D⦄, S X → S Y → ∀ f : X ⟶ Y,
      (∀ W, S W → ∀ φ : Y ⟶ W, f ≫ φ = 0 → φ = 0) → ∃ (Z : D) (g : Z ⟶ X), S Z ∧ g ≫ f = 0 ∧
        ∀ W, S W → ∀ φ : X ⟶ W, g ≫ φ = 0 → ∃ χ : Y ⟶ W, f ≫ χ = φ) :
    Nonempty (Abelian S.FullSubcategory) := by
  have h₀ {X Y : S.FullSubcategory} {f : X ⟶ Y} (h : f.hom = 0) : f = 0 :=
    ObjectProperty.hom_ext _ h
  have h₁ {X Y Z : S.FullSubcategory} {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0) :
      f.hom ≫ g.hom = 0 := congrArg (·.hom) h
  have hk : HasKernels S.FullSubcategory := ⟨fun {X Y} f => by
    obtain ⟨K, i, hK, hi, h⟩ := hker X.2 Y.2 f.hom
    let i' : (⟨K, hK⟩ : S.FullSubcategory) ⟶ X := ObjectProperty.homMk i
    choose l hl hl' using fun (W : S.FullSubcategory) (φ : W ⟶ X) (hφ : φ ≫ f = 0) =>
      h W.obj W.2 φ.hom (h₁ hφ)
    exact ⟨_, KernelFork.IsLimit.ofι i' (h₀ hi) (fun φ hφ => ObjectProperty.homMk (l _ φ hφ))
      (fun φ hφ => ObjectProperty.hom_ext _ (hl _ φ hφ))
      fun φ hφ m hm => ObjectProperty.hom_ext _ (hl' _ φ hφ _ (congrArg (·.hom) hm))⟩⟩
  have hc : HasCokernels S.FullSubcategory := ⟨fun {X Y} f => by
    obtain ⟨Z, p, hZ, hp, h⟩ := hcoker X.2 Y.2 f.hom
    let p' : Y ⟶ (⟨Z, hZ⟩ : S.FullSubcategory) := ObjectProperty.homMk p
    choose l hl hl' using fun (W : S.FullSubcategory) (φ : Y ⟶ W) (hφ : f ≫ φ = 0) =>
      h W.obj W.2 φ.hom (h₁ hφ)
    exact ⟨_, CokernelCofork.IsColimit.ofπ p' (h₀ hp) (fun φ hφ => ObjectProperty.homMk (l _ φ hφ))
      (fun φ hφ => ObjectProperty.hom_ext _ (hl _ φ hφ))
      fun φ hφ m hm => ObjectProperty.hom_ext _ (hl' _ φ hφ _ (congrArg (·.hom) hm))⟩⟩
  have hm {X Y : S.FullSubcategory} (f : X ⟶ Y) [Mono f] : Nonempty (NormalMono f) := by
    obtain ⟨Z, g, hZ, hg, h⟩ := hmono X.2 Y.2 f.hom fun W hW φ hφ => by
      let φ' : (⟨W, hW⟩ : S.FullSubcategory) ⟶ X := ObjectProperty.homMk φ
      have hφ' : φ' ≫ f = 0 := h₀ hφ
      exact congrArg (·.hom) ((cancel_mono f).1 (hφ'.trans zero_comp.symm))
    let g' : Y ⟶ (⟨Z, hZ⟩ : S.FullSubcategory) := ObjectProperty.homMk g
    choose l hl using fun (W : S.FullSubcategory) (φ : W ⟶ Y) (hφ : φ ≫ g' = 0) =>
      h W.obj W.2 φ.hom (h₁ hφ)
    have w : f ≫ g' = 0 := h₀ hg
    exact ⟨⟨_, g', w, KernelFork.IsLimit.ofι f w
      (fun φ hφ => ObjectProperty.homMk (l _ φ hφ))
      (fun φ hφ => ObjectProperty.hom_ext _ (hl _ φ hφ)) fun φ hφ m hm =>
        (cancel_mono f).1 (hm.trans (ObjectProperty.hom_ext _ (hl _ φ hφ).symm))⟩⟩
  have he {X Y : S.FullSubcategory} (f : X ⟶ Y) [Epi f] : Nonempty (NormalEpi f) := by
    obtain ⟨Z, g, hZ, hg, h⟩ := hepi X.2 Y.2 f.hom fun W hW φ hφ => by
      let φ' : Y ⟶ (⟨W, hW⟩ : S.FullSubcategory) := ObjectProperty.homMk φ
      have hφ' : f ≫ φ' = 0 := h₀ hφ
      exact congrArg (·.hom) ((cancel_epi f).1 (hφ'.trans comp_zero.symm))
    let g' : (⟨Z, hZ⟩ : S.FullSubcategory) ⟶ X := ObjectProperty.homMk g
    choose l hl using fun (W : S.FullSubcategory) (φ : X ⟶ W) (hφ : g' ≫ φ = 0) =>
      h W.obj W.2 φ.hom (h₁ hφ)
    have w : g' ≫ f = 0 := h₀ hg
    exact ⟨⟨_, g', w, CokernelCofork.IsColimit.ofπ f w
      (fun φ hφ => ObjectProperty.homMk (l _ φ hφ))
      (fun φ hφ => ObjectProperty.hom_ext _ (hl _ φ hφ)) fun φ hφ m hm =>
        (cancel_epi f).1 (hm.trans (ObjectProperty.hom_ext _ (hl _ φ hφ).symm))⟩⟩
  exact ⟨{ normalMonoOfMono := fun f _ => hm f, normalEpiOfEpi := fun f _ => he f }⟩

end HigherAlgebra.Additive
