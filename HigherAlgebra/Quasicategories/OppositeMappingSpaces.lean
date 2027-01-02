module

public import HigherToposTheory.Chapter4.CategoricalIntervals
import HigherToposTheory.Chapter1.GeometricKanLifting
-- The private theorem `geometric_rightMappingSpaceMap_of_op` says that a map is a weak equivalence
-- on a mapping space if its opposite is.
import all HigherToposTheory.Chapter6.GroupoidResolutionAugmentation

/-!
# Maps of mapping spaces and opposites

Let `f : X ⟶ Y` be an inner fibration of ∞-categories. We prove that `f` gives a trivial Kan
fibration on a mapping space of `X` if its opposite does, and that this property does not change
under isomorphisms of `f`.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {X Y X' Y' : SSet.{u}}

private theorem rightMappingSpaceMapOfEq_comp {Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {x y : X _⦋0⦌}
    {x' y' : Y _⦋0⦌} {x'' y'' : Z _⦋0⦌} (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y')
    (hx' : g.app (op ⦋0⦌) x' = x'') (hy' : g.app (op ⦋0⦌) y' = y'') {l : X ⟶ Z} (hl : f ≫ g = l)
    (h₁ : l.app (op ⦋0⦌) x = x'') (h₂ : l.app (op ⦋0⦌) y = y'') :
    rightMappingSpaceMapOfEq f hx hy ≫ rightMappingSpaceMapOfEq g hx' hy' =
      rightMappingSpaceMapOfEq l h₁ h₂ := by
  subst hl
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [rightMappingSpaceMapOfEq_homEquiv, ← Category.id_comp (rightMappingSpaceMapOfEq f hx hy),
    rightMappingSpaceMapOfEq_homEquiv, ← Category.id_comp (rightMappingSpaceMapOfEq (f ≫ g) _ _),
    rightMappingSpaceMapOfEq_homEquiv, Category.assoc]

private theorem isIso_rightMappingSpaceMapOfEq (f : X ⟶ Y) [IsIso f] {x y : X _⦋0⦌}
    {x' y' : Y _⦋0⦌} (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    IsIso (rightMappingSpaceMapOfEq f hx hy) := by
  have h (A : SSet.{u}) (a b : A _⦋0⦌) :
      rightMappingSpaceMapOfEq (𝟙 A) (x := a) (y := b) rfl rfl = 𝟙 _ := by
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (rightMappingSpaceMapOfEq _ _ _), rightMappingSpaceMapOfEq_homEquiv,
      Category.comp_id]
    rfl
  have h₁ (z : X _⦋0⦌) : (inv f).app (op ⦋0⦌) (f.app (op ⦋0⦌) z) = z :=
    ConcreteCategory.congr_hom (congr_app (IsIso.hom_inv_id f) _) z
  subst hx hy
  exact ⟨rightMappingSpaceMapOfEq (inv f) (h₁ x) (h₁ y),
    (rightMappingSpaceMapOfEq_comp _ _ _ _ _ _ (IsIso.hom_inv_id f) rfl rfl).trans (h _ _ _),
    (rightMappingSpaceMapOfEq_comp _ _ _ _ _ _ (IsIso.inv_hom_id f) rfl rfl).trans (h _ _ _)⟩

/-- Isomorphic maps of simplicial sets give trivial Kan fibrations on the same mapping spaces. -/
theorem trivialKanFibrations_rightMappingSpaceMapOfEq_iff {f : X ⟶ Y} {f' : X' ⟶ Y'} (e : X ⟶ X')
    (e' : Y ⟶ Y') [IsIso e] [IsIso e'] (w : f ≫ e' = e ≫ f') {x y : X _⦋0⦌} {a b : Y _⦋0⦌}
    (ha : f.app (op ⦋0⦌) x = a) (hb : f.app (op ⦋0⦌) y = b) {x' y' : X' _⦋0⦌} {a' b' : Y' _⦋0⦌}
    (ha' : f'.app (op ⦋0⦌) x' = a') (hb' : f'.app (op ⦋0⦌) y' = b')
    (hx : e.app (op ⦋0⦌) x = x') (hy : e.app (op ⦋0⦌) y = y') :
    trivialKanFibrations (rightMappingSpaceMapOfEq f ha hb) ↔
      trivialKanFibrations (rightMappingSpaceMapOfEq f' ha' hb') := by
  have hw (z : X _⦋0⦌) : e'.app (op ⦋0⦌) (f.app (op ⦋0⦌) z) =
      f'.app (op ⦋0⦌) (e.app (op ⦋0⦌) z) := ConcreteCategory.congr_hom (congr_app w _) z
  have h₁ : e'.app (op ⦋0⦌) a = a' := by rw [← ha, hw, hx, ha']
  have h₂ : e'.app (op ⦋0⦌) b = b' := by rw [← hb, hw, hy, hb']
  have := isIso_rightMappingSpaceMapOfEq e hx hy
  have := isIso_rightMappingSpaceMapOfEq e' h₁ h₂
  have h₃ : (f ≫ e').app (op ⦋0⦌) x = a' := (congrArg _ ha).trans h₁
  have h₄ : (f ≫ e').app (op ⦋0⦌) y = b' := (congrArg _ hb).trans h₂
  rw [← trivialKanFibrations.cancel_right_of_respectsIso _ (rightMappingSpaceMapOfEq e' h₁ h₂),
    ← trivialKanFibrations.cancel_left_of_respectsIso (rightMappingSpaceMapOfEq e hx hy),
    rightMappingSpaceMapOfEq_comp _ _ _ _ _ _ rfl h₃ h₄,
    rightMappingSpaceMapOfEq_comp _ _ _ _ _ _ w.symm h₃ h₄]

/-- An inner fibration of ∞-categories is a trivial Kan fibration on a mapping space if the
opposite map is. -/
theorem trivialKanFibrations_rightMappingSpaceMap_of_op [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [InnerFibration f] (x y : X _⦋0⦌)
    (h : trivialKanFibrations (rightMappingSpaceMap (opFunctor.map f) (opObjEquiv.symm y)
      (opObjEquiv.symm x))) : trivialKanFibrations (rightMappingSpaceMap f x y) := by
  have := fibration_rightMappingSpaceMap f x y
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2
    (GroupoidResolution.geometric_rightMappingSpaceMap_of_op f x y
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations h))

end

end HigherAlgebra.Quasicategory
