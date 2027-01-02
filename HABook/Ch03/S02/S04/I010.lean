module

public import HASpec.Ch03.S02.S04.I010
import HABook.Ch03.S02.S04.I001
import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.AlgebraOperad
import HigherAlgebra.Operad.CommutativeAlgebraOperads.UniversalFamilies
import HigherAlgebra.Operad.CoproductDiagramEdges
import HigherAlgebra.Operad.Examples

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Operad.CoproductDiagrams
  HigherAlgebra.Quasicategory Limits MonoidalCategory
open HigherAlgebra.Operad.CommutativeAlgebraCoproducts (isOperadBifunctor_baseMap_smash)

universe u

namespace HABook

/-- Higher Algebra, Proposition 3.2.4.10 (p. 372). The ∞-operad of commutative algebras in an
∞-operad is coCartesian. -/
theorem commutativeAlgebrasOperadCoCartesian : HASpec.commutativeAlgebrasOperadCoCartesian.{u} := by
  unfold HASpec.commutativeAlgebrasOperadCoCartesian
  intro inert ρ isInfinityOperad inertEdge isOperadMap smashFunctor smashNerve Γ γForget πΓ
    isCoCartModel C _ p hp isAdmissible isCAlgOperad
  have hp : IsInfinityOperad p := hp
  refine ⟨(algebraOperadConstruction _ _ _ C (𝟙 _) (𝟙 _) (𝟙 _) p isInfinityOperad_id
    isInfinityOperad_id isInfinityOperad_id hp smashNerve p isOperadBifunctor_baseMap_smash
    hp.isOperadFibration).1, fun A π ⟨e, he⟩ ↦ ?_⟩
  -- The image of the identity under the bijection is the universal family.
  let E : A ⊗ FinitePointed.nerve.{u} ⟶ C := (e A π ⟨𝟙 A, Category.id_comp π⟩).1
  have key {K : SSet.{u}} (h : K ⟶ A) (k : K ⟶ FinitePointed.nerve.{u}) (w : h ≫ π = k) :
      (e K k ⟨h, w⟩).1 = h ▷ FinitePointed.nerve.{u} ≫ E := by
    subst w
    have := he h π ⟨𝟙 A, Category.id_comp π⟩
    simpa only [Category.comp_id] using this
  have hE : IsUniversalAlgebraFamily (𝟙 _) p smashNerve p π E := by
    obtain ⟨h₁, h₂⟩ := (e A π ⟨𝟙 A, Category.id_comp π⟩).2
    refine ⟨h₁, h₂, fun {K} k F hF hF' ↦ ?_⟩
    obtain ⟨⟨h, w⟩, hh⟩ := (e K k).surjective ⟨F, hF, hF'⟩
    refine ⟨h, ⟨w, (key h k w).symm.trans (congrArg Subtype.val hh)⟩, fun h' ⟨w', hh'⟩ ↦ ?_⟩
    have : (⟨h', w'⟩ : {h : K ⟶ A // h ≫ π = k}) = ⟨h, w⟩ := (e K k).injective
      (Subtype.ext ((key h' k w').trans (hh'.trans (congrArg Subtype.val hh).symm)))
    exact congrArg Subtype.val this
  obtain ⟨_, hπ, -⟩ := hE.exists_isOperadFibration isInfinityOperad_id isInfinityOperad_id hp
    isOperadBifunctor_baseMap_smash hp.isOperadFibration
  rw [Category.comp_id] at hπ
  obtain ⟨T, hT⟩ := hE.exists_isSmashAction hp
  obtain ⟨F, hF, hF'⟩ := hT.exists_isCategoricalEquivalence_family hπ
  let D := nerveFiber π (.obj 1)
  let model (K : SSet.{u}) (k : K ⟶ FinitePointed.nerve.{u}) :
      {h : K ⟶ (family D).left // h ≫ (family D).hom = k} ≃ (pullback k πΓ ⟶ D) :=
    { toFun h := classify k D (Over.homMk h.1 h.2)
      invFun G := ⟨((classify k D).symm G).left, Over.w ((classify k D).symm G)⟩
      left_inv h := Subtype.ext (congrArg CommaMorphism.left ((classify k D).symm_apply_apply _))
      right_inv G := (congrArg (classify k D) (Over.OverMorphism.ext rfl)).trans
        ((classify k D).apply_symm_apply G) }
  exact ⟨inferInstance, hπ, D, (family D).left, inferInstance, inferInstance, (family D).hom, F,
    ⟨model, fun g k h ↦ classify_precomp (Over.homMk g) (Over.homMk h.1 h.2)⟩, hF, hF'⟩

end HABook
