module

public import HigherAlgebra.Quasicategories.RepresentedMorphisms
public import HigherAlgebra.Stable.ShiftFunctors
import HigherAlgebra.Pointed.TriangleRectangles
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter6.PresheafToposCotensors
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The unit of suspension and loops

In a stable quasicategory a map between suspension squares is determined by its value at the vertex
11 as well as by its value at the vertex 00. So there is exactly one map from the suspension square
of `X` to the loop square of the suspension of `X` which is the identity at the common vertex 11. At
the vertex 00 it is an isomorphism from `X` to the loops of the suspension of `X`. These
isomorphisms are natural.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Limits (HasSquareMap hasSquareMap_iff_exists_represents)
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (mapHomotopyCategory HomotopyCategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]
  {σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- A functorial choice of loop squares is functorial in the homotopy category. -/
theorem IsLoopSection.hasSquareMap (hτ : IsLoopSection τ) {x y : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    HasSquareMap (τ.app _ x) (τ.app _ y) ((mapHomotopyCategory (loopFunctor τ)).map φ) φ := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  exact ⟨e.map τ, e.map (loopFunctor τ), e, rfl,
    ConcreteCategory.congr_hom (NatTrans.congr_app hτ.comp_evalAtVertex_one_one (op ⦋1⦌)) e.edge,
    (SSet.mapHomotopyCategory_map_homMk _ _).symm, rfl⟩

variable {X X' S S' : C _⦋0⦌} {q q' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}

/-- There is a map from `σ` to `τ` with the values `φ` at 00 and `𝟙` at 11 exactly when there is a
homotopy from `σ` to `τ` which is constant at 11 and represents `φ` at 00. -/
theorem hasSquareMap_id_iff_exists_homotopy {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {φ : HomotopyCategory.mk X ⟶ HomotopyCategory.mk X'} :
    HasSquareMap (SSet.functionSpaceVertexEquiv _ C σ) (SSet.functionSpaceVertexEquiv _ C τ) φ
      (𝟙 (HomotopyCategory.mk S)) ↔
    ∃ N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ N = σ ∧ SSet.ι₁ ≫ N = τ ∧
      lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N = SSet.const S ∧
        Represents (lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N) φ := by
  constructor
  · intro h
    obtain ⟨-, a, -, -, -, ha, -⟩ := id h
    obtain ⟨e, h₀, h₁⟩ := h.exists_edge a ha (.id S) (HomotopyCategory.homMk_id _)
    have w (k) := PresheafToposCotensors.curry_app_vertex
      (uncurry (SSet.yonedaEquiv.symm e.edge)) k
    simp only [curry_uncurry] at w
    refine ⟨uncurry (SSet.yonedaEquiv.symm e.edge),
      (SSet.functionSpaceVertexEquiv _ C).injective ((w _).symm.trans (edge_app_zero e)),
      (SSet.functionSpaceVertexEquiv _ C).injective ((w _).symm.trans (edge_app_one e)), ?_,
      a, ?_, ha⟩
    · rw [← comp_evalAtVertex, SSet.yonedaEquiv_symm_comp, ← yonedaEquiv_symm_id_edge, ← h₁]
      rfl
    · rw [← comp_evalAtVertex, SSet.yonedaEquiv_symm_comp, ← h₀]
      rfl
  · rintro ⟨N, h₀, h₁, h, hφ⟩
    exact hasSquareMap_iff_exists_represents.2 ⟨N, h₀, h₁, hφ, h ▸ represents_const S⟩

/-- If the suspension functor is fully faithful on the homotopy category, a map between suspension
squares is determined by its value at the vertex 11, and every value occurs. -/
theorem IsSuspensionSection.existsUnique_hasSquareMap (hσ : IsSuspensionSection σ)
    [(mapHomotopyCategory (suspension σ)).Full] [(mapHomotopyCategory (suspension σ)).Faithful]
    (hq : IsSuspensionSquare X S q) (hq' : IsSuspensionSquare X' S' q')
    (ψ : HomotopyCategory.mk S ⟶ HomotopyCategory.mk S') :
    ∃! φ : HomotopyCategory.mk X ⟶ HomotopyCategory.mk X', HasSquareMap q q' φ ψ := by
  have h₀ := hσ.isSuspensionSquare X
  have h₁ := hσ.isSuspensionSquare X'
  obtain ⟨ρ, hρ, -⟩ := h₀.existsUnique hq.toIsZeroSquare (𝟙 (HomotopyCategory.mk X))
  obtain ⟨ρ', hρ', -⟩ := hq'.existsUnique h₁.toIsZeroSquare (𝟙 (HomotopyCategory.mk X'))
  have := isIso_of_hasSquareMap h₀ hq hρ
  have := isIso_of_hasSquareMap hq' h₁ hρ'
  have key {φ : HomotopyCategory.mk X ⟶ HomotopyCategory.mk X'}
      {θ : HomotopyCategory.mk S ⟶ HomotopyCategory.mk S'} (h : HasSquareMap q q' φ θ) :
      ρ ≫ θ ≫ ρ' = (mapHomotopyCategory (suspension σ)).map φ := by
    have h' := hρ.comp (h.comp hρ')
    rw [Category.comp_id, Category.id_comp] at h'
    exact (h₀.existsUnique h₁.toIsZeroSquare φ).unique h' (hσ.hasSquareMap φ)
  obtain ⟨φ, hφ⟩ := (mapHomotopyCategory (suspension σ)).map_surjective
    (X := HomotopyCategory.mk X) (Y := HomotopyCategory.mk X') (ρ ≫ ψ ≫ ρ')
  refine ⟨φ, ?_, fun φ' h' => (mapHomotopyCategory (suspension σ)).map_injective
    ((key h').symm.trans hφ.symm)⟩
  obtain ⟨θ, hθ, -⟩ := hq.existsUnique hq'.toIsZeroSquare φ
  have : θ = ψ := (cancel_mono ρ').1 ((cancel_epi ρ).1 ((key hθ).trans hφ))
  exact this ▸ hθ

end HigherAlgebra.Pointed

namespace HigherAlgebra.Stable.IsStable

variable {C : SSet.{u}} [C.Quasicategory]
  {σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- The suspension functor of a stable quasicategory is an equivalence on the homotopy category. -/
theorem isEquivalence_mapHomotopyCategory_suspension (hC : IsStable C)
    (hσ : IsSuspensionSection σ) : (mapHomotopyCategory (suspension σ)).IsEquivalence := by
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  simpa only [shiftFunctor, functorZPow_one] using
    hC.isEquivalence_mapHomotopyCategory_shiftFunctor hσ hτ 1

/-- In a stable quasicategory there is a natural isomorphism from the identity to suspension
followed by loops. Its value at `Y` is the only morphism `e` for which a map from the suspension
square of `Y` to the loop square of the suspension of `Y` has the values `e` at 00 and `𝟙` at 11. -/
theorem exists_suspensionUnit (hC : IsStable C) (hσ : IsSuspensionSection σ)
    (hτ : IsLoopSection τ) :
    ∃ η : 𝟭 C.HomotopyCategory ≅
        mapHomotopyCategory (suspension σ) ⋙ mapHomotopyCategory (loopFunctor τ),
      ∀ (Y : C _⦋0⦌) (e : HomotopyCategory.mk Y ⟶
          HomotopyCategory.mk ((loopFunctor τ).app _ ((suspension σ).app _ Y))),
        HasSquareMap (σ.app _ Y) (τ.app _ ((suspension σ).app _ Y)) e
          (𝟙 (HomotopyCategory.mk ((suspension σ).app _ Y))) ↔
            e = η.hom.app (HomotopyCategory.mk Y) := by
  have := hC.isEquivalence_mapHomotopyCategory_suspension hσ
  let S (Y : C _⦋0⦌) : C _⦋0⦌ := (suspension σ).app _ Y
  let L (Y : C _⦋0⦌) : C _⦋0⦌ := (loopFunctor τ).app _ Y
  have h₁ (Y) : IsSuspensionSquare Y (S Y) (σ.app _ Y) := hσ.isSuspensionSquare Y
  have h₂ (Y) : IsSuspensionSquare (L Y) Y (τ.app _ Y) :=
    hC.isSuspensionSquare_iff_isLoopSquare.2 (hτ.isLoopSquare Y)
  choose e he using fun Y => (hσ.existsUnique_hasSquareMap (h₁ Y) (h₂ (S Y)) (𝟙 _)).exists
  choose e' he' using fun Y => (hσ.existsUnique_hasSquareMap (h₂ (S Y)) (h₁ Y) (𝟙 _)).exists
  have i₁ (Y) : e Y ≫ e' Y = 𝟙 _ :=
    (hσ.existsUnique_hasSquareMap (h₁ Y) (h₁ Y) (𝟙 _)).unique
      (by simpa using (he Y).comp (he' Y)) (.id (h₁ Y).zero_zero (h₁ Y).one_one)
  have i₂ (Y) : e' Y ≫ e Y = 𝟙 _ :=
    (hσ.existsUnique_hasSquareMap (h₂ (S Y)) (h₂ (S Y)) (𝟙 _)).unique
      (by simpa using (he' Y).comp (he Y)) (.id (h₂ (S Y)).zero_zero (h₂ (S Y)).one_one)
  refine ⟨NatIso.ofComponents (fun Y => ⟨e (HomotopyCategory.objEquiv Y),
    e' (HomotopyCategory.objEquiv Y), i₁ _, i₂ _⟩) fun {A B} f => ?_, fun Y f =>
      ⟨fun h => (hσ.existsUnique_hasSquareMap (h₁ Y) (h₂ (S Y)) (𝟙 _)).unique h (he Y), ?_⟩⟩
  · let a := HomotopyCategory.objEquiv A
    let b := HomotopyCategory.objEquiv B
    let f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b := f
    let θ : HomotopyCategory.mk (S a) ⟶ HomotopyCategory.mk (S b) :=
      (mapHomotopyCategory (suspension σ)).map f
    have r₁ := HasSquareMap.comp (ψ := θ) (hσ.hasSquareMap f) (he b)
    have r₂ := (he a).comp (hτ.hasSquareMap θ)
    rw [Category.comp_id] at r₁
    rw [Category.id_comp] at r₂
    exact (hσ.existsUnique_hasSquareMap (h₁ a) (h₂ (S b)) _).unique r₁ r₂
  · rintro rfl
    exact he Y

end HigherAlgebra.Stable.IsStable
