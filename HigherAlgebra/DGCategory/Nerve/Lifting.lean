module

public import HigherAlgebra.DGCategory.Nerve.Functor
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.Algebra.Homology.QuasiIso

import HigherAlgebra.DGCategory.Nerve.Faces
import HigherAlgebra.DGCategory.Nerve.LowSimplices
import HigherAlgebra.Homology.CyclesAndBoundaries
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Lifting simplices of the differential graded nerve

Let `F` be a differential graded functor that is surjective on homogeneous elements. We show that
the map of nerves of `F` is an inner fibration. If `F` is also surjective on objects and a
quasi-isomorphism on all complexes of morphisms, then the map of nerves has the right lifting
property with respect to the boundary inclusions of simplices, and so with respect to all
monomorphisms.
-/

public section

open CategoryTheory Finset
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCat

open DGCategory DGNerve

variable {k : Type u} [CommRing k] {D E : DGCat.{w, v} k} (F : D ⟶ E)

/-- The coherent family of a simplex of the nerve. -/
private noncomputable def family {n : ℕ} (σ : (Δ[n] : SSet.{max w v}) ⟶ (nerveFunctor k).obj D) :
    D.str.CoherentFamily n :=
  SSet.yonedaEquiv σ

private theorem family_injective {n : ℕ} :
    Function.Injective (family (D := D) (n := n)) :=
  SSet.yonedaEquiv.injective

private theorem family_surjective {n : ℕ} :
    Function.Surjective (family (D := D) (n := n)) :=
  SSet.yonedaEquiv.surjective

private theorem family_δ_comp {n : ℕ} (σ : (Δ[n + 1] : SSet.{max w v}) ⟶ (nerveFunctor k).obj D)
    (j : Fin (n + 2)) : (family (SSet.stdSimplex.δ j ≫ σ)).1 =
      D.str.pullback (SimplexCategory.δ j).toOrderHom (family σ).1 :=
  congrArg Subtype.val (SSet.stdSimplex.yonedaEquiv_δ_comp σ j)

private theorem family_comp_map {n : ℕ} (σ : (Δ[n] : SSet.{max w v}) ⟶ (nerveFunctor k).obj D) :
    (family (σ ≫ (nerveFunctor k).map F)).1 = DGFunctor.mapFamily F (family σ).1 :=
  rfl

variable {F}

/-- If `F` is surjective on homogeneous elements, then the map of nerves of `F` has the right
lifting property with respect to the inner horn inclusions. -/
theorem hasLiftingProperty_horn_nerveFunctor_map
    (hF : ∀ X Y n, Function.Surjective ((DGFunctor.map F X Y).f n)) {n : ℕ} {i : Fin (n + 3)}
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2)) :
    HasLiftingProperty (Λ[n + 2, i] : (Δ[n + 2] : SSet.{max w v}).Subcomplex).ι
      ((nerveFunctor k).map F) where
  sq_hasLift {σ₀ τ} sq := by
    have : ((nerveFunctor k).obj D).Quasicategory := D.str.quasicategory_nerve
    obtain ⟨σ, rfl⟩ := SSet.Quasicategory.hornFilling h₀ h₁ σ₀
    obtain ⟨x, hx, h, h'⟩ := DGFunctor.exists_lift_of_faces (F := F) h₀ h₁ (family σ).2 hF
      (family τ).2 fun j hj => by
        have := congrArg (fun f => SSet.horn.ι i j hj ≫ f) sq.w
        simp only [Category.assoc, SSet.horn.ι_ι_assoc] at this
        rw [← family_δ_comp, ← family_δ_comp, ← this]
        rfl
    obtain ⟨σ', hσ'⟩ := family_surjective ⟨x, hx⟩
    refine ⟨⟨⟨σ', SSet.horn.hom_ext' fun j hj => ?_, family_injective (Subtype.ext ?_)⟩⟩⟩
    · rw [SSet.horn.ι_ι_assoc, SSet.horn.ι_ι_assoc]
      refine family_injective (Subtype.ext ?_)
      rw [family_δ_comp, family_δ_comp, hσ']
      exact h' j hj
    · rw [family_comp_map, hσ']
      exact h

private theorem hasLiftingProperty_boundary_zero (hF₀ : Function.Surjective (DGFunctor.obj F)) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{max w v}).Subcomplex).ι
      ((nerveFunctor k).map F) where
  sq_hasLift {σ₀ τ} sq := by
    obtain ⟨X, hX⟩ := hF₀ ((family τ).1.1 0)
    obtain ⟨σ, hσ⟩ := family_surjective (D := D) (n := 0)
      ⟨⟨fun _ => X, fun I _ _ _ s => (not_hasEnds_fin_one s).elim⟩,
        fun I _ _ _ s => (not_hasEnds_fin_one s).elim⟩
    refine ⟨⟨⟨σ, SSet.boundary.hom_ext₀, family_injective (Subtype.ext ?_)⟩⟩⟩
    rw [family_comp_map, hσ]
    refine family_ext (funext fun j => ?_) fun I a b m s => (not_hasEnds_fin_one s).elim
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    exact hX

private theorem hasLiftingProperty_boundary_one
    (hF : ∀ X Y n, Function.Surjective ((DGFunctor.map F X Y).f n))
    (hF' : ∀ X Y, QuasiIso (DGFunctor.map F X Y)) :
    HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{max w v}).Subcomplex).ι
      ((nerveFunctor k).map F) where
  sq_hasLift {σ₀ τ} sq := by
    let v (j : Fin 2) : D.carrier := (family (SSet.boundary.ι j ≫ σ₀)).1.1 0
    have hv (j : Fin 2) : DGFunctor.obj F (v j) =
        (family τ).1.1 ((SimplexCategory.δ j).toOrderHom 0) := by
      have h := congrArg (fun f => (family (SSet.boundary.ι j ≫ f)).1.1 0) sq.w
      rw [SSet.boundary.ι_ι_assoc, family_δ_comp, ← Category.assoc, family_comp_map] at h
      exact h
    obtain ⟨x, hx, hx', h₀, h₁⟩ : ∃ x : D.str.Family 1, D.str.IsCoherent x ∧
        DGFunctor.mapFamily F x = (family τ).1 ∧ x.1 0 = v 1 ∧ x.1 1 = v 0 :=
      DGFunctor.exists_lift_one hF hF' (family τ).2 (hv 1) (hv 0)
    obtain ⟨σ, hσ⟩ := family_surjective ⟨x, hx⟩
    refine ⟨⟨⟨σ, SSet.boundary.hom_ext fun j => family_injective (Subtype.ext ?_),
      family_injective (Subtype.ext ?_)⟩⟩⟩
    · rw [SSet.boundary.ι_ι_assoc, family_δ_comp, hσ]
      refine family_ext (funext fun a => ?_) fun I a b m s => (not_hasEnds_fin_one s).elim
      obtain rfl := Subsingleton.elim (α := Fin 1) a 0
      fin_cases j
      · exact h₁
      · exact h₀
    · rw [family_comp_map, hσ, hx']

/-- If `F` is surjective on objects and on homogeneous elements and a quasi-isomorphism on all
complexes of morphisms, then the map of nerves of `F` has the right lifting property with respect to
all monomorphisms. -/
theorem rlp_monomorphisms_nerveFunctor_map (hF₀ : Function.Surjective (DGFunctor.obj F))
    (hF : ∀ X Y n, Function.Surjective ((DGFunctor.map F X Y).f n))
    (hF' : ∀ X Y, QuasiIso (DGFunctor.map F X Y)) :
    (MorphismProperty.monomorphisms SSet.{max w v}).rlp ((nerveFunctor k).map F) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  obtain _ | _ | n := n
  · exact hasLiftingProperty_boundary_zero hF₀
  · exact hasLiftingProperty_boundary_one hF hF'
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  -- lift the simplex along the horn at `1`, and then correct the face opposite to `1`
  have h₀ : (0 : Fin (n + 3)) < 1 := by simp
  have h₁ : (1 : Fin (n + 3)) < Fin.last (n + 2) := by simp [Fin.lt_def]
  have := hasLiftingProperty_horn_nerveFunctor_map hF h₀ h₁
  let ι : (Λ[n + 2, 1] : SSet.{max w v}) ⟶ ∂Δ[n + 2] :=
    SSet.Subcomplex.homOfLE ((SSet.horn_eq_iSup _ _).le.trans
      (iSup_le fun j => SSet.face_singleton_compl_le_boundary j.1))
  have sq' : CommSq (ι ≫ σ₀) (Λ[n + 2, 1] : (Δ[n + 2] : SSet.{max w v}).Subcomplex).ι
      ((nerveFunctor k).map F) τ := ⟨by rw [Category.assoc, sq.w]; rfl⟩
  let σ := sq'.lift
  have hσ (j : Fin (n + 3)) (hj : j ≠ 1) :
      SSet.stdSimplex.δ j ≫ σ = SSet.boundary.ι j ≫ σ₀ := by
    rw [← SSet.horn.ι_ι 1 j hj, Category.assoc, sq'.fac_left]
    rfl
  have hσ₁ (j : Fin (n + 2)) : SSet.stdSimplex.δ j ≫ SSet.boundary.ι 1 ≫ σ₀ =
      SSet.stdSimplex.δ j ≫ SSet.stdSimplex.δ 1 ≫ σ := by
    obtain ⟨θ, hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective'
      (SimplexCategory.δ j ≫ SimplexCategory.δ (1 : Fin (n + 3))) ((1 : Fin (n + 3)).succAbove j)
      fun a ha => Fin.succAbove_ne j a (Fin.succAbove_right_injective ha)
    have hθ' : SSet.stdSimplex.{max w v}.δ j ≫ SSet.stdSimplex.δ (1 : Fin (n + 3)) =
        SSet.stdSimplex.map θ ≫ SSet.stdSimplex.δ ((1 : Fin (n + 3)).succAbove j) :=
      (Functor.map_comp _ _ _).symm.trans
        ((congrArg SSet.stdSimplex.{max w v}.map hθ).trans (Functor.map_comp _ _ _))
    have h : SSet.stdSimplex.{max w v}.δ j ≫ SSet.boundary.ι (1 : Fin (n + 3)) =
        SSet.stdSimplex.map θ ≫ SSet.boundary.ι ((1 : Fin (n + 3)).succAbove j) := by
      rw [← cancel_mono (∂Δ[n + 2] : (Δ[n + 2] : SSet.{max w v}).Subcomplex).ι]
      exact hθ'
    rw [reassoc_of% hθ', reassoc_of% h, hσ _ (Fin.succAbove_ne 1 j)]
  obtain ⟨x, hx, h, h', h''⟩ := DGFunctor.exists_lift_of_face (F := F) h₀ h₁ (family σ).2 hF hF'
    (family (SSet.boundary.ι 1 ≫ σ₀)).2 (by
      rw [← family_comp_map, ← family_δ_comp, ← family_comp_map, Category.assoc, Category.assoc,
        sq.w, sq'.fac_right]
      rfl) fun j => by rw [← family_δ_comp, ← family_δ_comp, ← family_δ_comp, hσ₁]
  obtain ⟨σ', hσ'⟩ := family_surjective ⟨x, hx⟩
  refine ⟨⟨⟨σ', SSet.boundary.hom_ext fun j => family_injective (Subtype.ext ?_),
    family_injective (Subtype.ext ?_)⟩⟩⟩
  · rw [SSet.boundary.ι_ι_assoc, family_δ_comp, hσ']
    by_cases hj : j = 1
    · subst hj
      exact h''
    · rw [← hσ j hj, family_δ_comp]
      exact h' j hj
  · rw [family_comp_map, hσ', ← sq'.fac_right]
    exact h

end HigherAlgebra.DGCat
