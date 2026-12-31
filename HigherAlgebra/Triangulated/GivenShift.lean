module

public import HigherAlgebra.Triangulated.Axioms

/-!
# Triangulated categories with a given shift

The axioms of a triangulated category for a translation functor `T` give a triangulated category in
Mathlib's sense for some shift by the integers, see
`HigherAlgebra.Triangulated.triangulationAxioms_iff`. Here the shift is given in advance, together
with an isomorphism `e` from the shift by one to `T`. No compatibility is needed, because the
triangles only use the shift by one. We show that the diagrams which satisfy the axioms, transported
along `e`, are the distinguished triangles of a triangulated category with the given shift.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe v u

namespace HigherAlgebra.Triangulated

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasFiniteProducts D]
  {T : D ⥤ D} [T.IsEquivalence] {S : ∀ ⦃X Y Z : D⦄, (X ⟶ Y) → (Y ⟶ Z) → (Z ⟶ T.obj X) → Prop}

/-- Let the axioms of a triangulated category hold for an equivalence `T` and the diagrams in `S`.
For every shift by the integers with an isomorphism `e` from the shift by one to `T`, there is a
triangulated category whose distinguished triangles are the diagrams in `S`, transported along
`e`. -/
theorem TriangulationAxioms.exists_isTriangulated (H : TriangulationAxioms T S) [HasShift D ℤ]
    (e : shiftFunctor D (1 : ℤ) ≅ T) :
    ∃ (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (P : Pretriangulated D), IsTriangulated D ∧
      ∀ (X Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X),
        S f g h ↔ Triangle.mk f g (h ≫ e.inv.app X) ∈ P.distinguishedTriangles := by
  have hadd (n : ℤ) : (shiftFunctor D n).Additive :=
    Functor.additive_of_preserves_binary_products _
  have : T.Additive := Functor.additive_of_preserves_binary_products T
  have hrot {X Y Z : D} (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧) (f : X ⟶ Y) :
      S g (h ≫ e.hom.app X) (-T.map f) ↔ S g h ((-(f⟦(1 : ℤ)⟧')) ≫ e.hom.app Y) := by
    constructor
    · exact H.of_iso _ _ _ _ _ _ _ _ _ _ _ _ (Iso.refl _) (Iso.refl _) (e.symm.app _)
        (by simp) (by simp) (by simp)
    · exact H.of_iso _ _ _ _ _ _ _ _ _ _ _ _ (Iso.refl _) (Iso.refl _) (e.app _)
        (by simp) (by simp) (by simp)
  let P : Pretriangulated D :=
    { distinguishedTriangles := {t | S t.mor₁ t.mor₂ (t.mor₃ ≫ e.hom.app t.obj₁)}
      isomorphic_distinguished := fun t₁ h₁ t₂ i ↦ by
        refine H.of_iso _ _ _ _ _ _ _ _ _ _ _ _ (Triangle.π₁.mapIso i.symm)
          (Triangle.π₂.mapIso i.symm) (Triangle.π₃.mapIso i.symm) i.inv.comm₁ i.inv.comm₂ ?_ h₁
        change (t₁.mor₃ ≫ e.hom.app t₁.obj₁) ≫ T.map i.inv.hom₁ =
          i.inv.hom₃ ≫ t₂.mor₃ ≫ e.hom.app t₂.obj₁
        rw [Category.assoc, ← e.hom.naturality i.inv.hom₁, reassoc_of% i.inv.comm₃]
      contractible_distinguished := fun X ↦ by
        simpa [contractibleTriangle] using H.contractible X
      distinguished_cocone_triangle := fun {X Y} f ↦ by
        obtain ⟨Z, g, h, h'⟩ := H.exists_triangle X Y f
        exact ⟨Z, g, h ≫ e.inv.app X, by simpa using h'⟩
      rotate_distinguished_triangle := fun t ↦
        (H.rotate_iff _ _ _ _ _ _).trans (hrot t.mor₂ t.mor₃ t.mor₁)
      complete_distinguished_triangle_morphism := fun t₁ t₂ h₁ h₂ a b h ↦ by
        obtain ⟨c, hc, hc'⟩ := H.exists_map _ _ _ _ _ _ _ _ _ _ _ _ a b h₁ h₂ h
        refine ⟨c, hc, ?_⟩
        rw [← cancel_mono (e.hom.app _)]
        simpa using hc' }
  refine ⟨hadd, P, ⟨?_⟩, fun X Y Z f g h ↦ ?_⟩
  · intro X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃ comm v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃
    subst comm
    obtain ⟨φ, ψ, θ, h, c₁, c₂, c₃, c₄, c₅⟩ :=
      H.octahedron _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁₂ h₂₃ h₁₃
    refine ⟨⟨φ, ψ, c₁, ?_, c₃, ?_, ?_⟩⟩
    · rw [← cancel_mono (e.hom.app _)]; simpa using c₂
    · rw [← cancel_mono (e.hom.app _)]; simpa using c₄.symm
    · change S φ ψ ((w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧') ≫ e.hom.app _)
      convert h using 1
      rw [c₅]; simp
  · change _ ↔ S f g ((h ≫ e.inv.app X) ≫ e.hom.app X)
    simp

end HigherAlgebra.Triangulated
