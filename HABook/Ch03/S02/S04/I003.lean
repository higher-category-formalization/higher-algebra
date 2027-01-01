module

public import HASpec.Ch03.S02.S04.I003
import HigherAlgebra.Operad.AlgebraOperadFibration

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Operad MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Proposition 3.2.4.3 (p. 370). The ∞-operad of algebras is a fibration of
∞-operads over `O`, its inert edges are tested at the objects of `O'` over `⟨1⟩`, and it is a
coCartesian fibration of ∞-operads if `C` is, with coCartesian edges tested at the same objects. -/
theorem algebraOperadFibration : HASpec.algebraOperadFibration.{u} := by
  unfold HASpec.algebraOperadFibration
  intro inert ρ isInfinityOperad inertEdge isOperadMap isOperadFibration smashFunctor smashNerve
    isOperadBifunctor O O' O'' C _ _ _ _ p q r s hp hq hr hs f t hf ht isAdmissible A π e he
    evalEdge
  -- The image of the identity under the bijection is the universal family.
  let E : A ⊗ O' ⟶ C := (e A π ⟨𝟙 A, Category.id_comp π⟩).1
  have key {K : SSet.{u}} (h : K ⟶ A) (k : K ⟶ O) (w : h ≫ π = k) :
      (e K k ⟨h, w⟩).1 = h ▷ O' ≫ E := by
    subst w
    have := he h π ⟨𝟙 A, Category.id_comp π⟩
    simpa only [Category.comp_id] using this
  have hE : IsUniversalAlgebraFamily q s f t π E := by
    obtain ⟨h₁, h₂⟩ := (e A π ⟨𝟙 A, Category.id_comp π⟩).2
    refine ⟨h₁, h₂, fun {K} k F hF hF' ↦ ?_⟩
    obtain ⟨⟨h, w⟩, hh⟩ := (e K k).surjective ⟨F, hF, hF'⟩
    refine ⟨h, ⟨w, (key h k w).symm.trans (congrArg Subtype.val hh)⟩, fun h' ⟨w', hh'⟩ ↦ ?_⟩
    have : (⟨h', w'⟩ : {h : K ⟶ A // h ≫ π = k}) = ⟨h, w⟩ := (e K k).injective
      (Subtype.ext ((key h' k w').trans (hh'.trans (congrArg Subtype.val hh).symm)))
    exact congrArg Subtype.val this
  have hev (α : (Δ[1] : SSet.{u}) ⟶ A) (x : O' _⦋0⦌) :
      evalEdge α x = lift α (SSet.const x) ≫ E := by
    change lift (𝟙 _) (SSet.const x) ≫ (e Δ[1] (α ≫ π) ⟨α, rfl⟩).1 = _
    rw [key, lift_whiskerRight_assoc, Category.id_comp]
  simp only [hev]
  exact ⟨hE.exists_isOperadFibration hp hr hs hf ht, hE.isInertEdge_iff hp hq hr hs hf ht,
    fun ht' ↦ ⟨hE.isCocartesianFibration hp hr hs hf ht ht',
      hE.isCocartesianEdge_iff hp hq hr hs hf ht ht'⟩⟩

end HABook
