module

public import HigherAlgebra.Pointed.ZeroEdges
public import HigherAlgebra.Quasicategories.MatrixSimplices
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherAlgebra.Additive.FiniteIdentityMatrix
import HigherAlgebra.Limits.FiniteColimitsOfRealizations
import HigherAlgebra.Stable.Biproducts
import HigherAlgebra.Stable.FiniteLimits

/-!
# Direct sums in a stable quasicategory

A stable quasicategory has finite products and finite coproducts. There is a morphism from the
coproduct of a finite family to its product whose matrix of components is the identity matrix. It
is unique up to homotopy, and it is an equivalence.

The proof takes place in the homotopy category, which has binary biproducts. Products and coproducts
of the quasicategory are products and coproducts of the homotopy category.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {A : Type u}

/-- A stable quasicategory has products of finite families. -/
theorem IsStable.exists_product (hC : IsStable C) [Finite A] (x : A → C _⦋0⦌) :
    ∃ p : simplicialLeftCone (nerve (Discrete A)) ⟶ C,
      simplicialLeftConeDiagram.app _ ≫ p = discreteDiagram x ∧ IsLimitDiagram p := by
  obtain ⟨c, hc⟩ := hC.exists_isInfinityLimit (discreteDiagram x)
  exact ⟨_, (simplicialOvercategoryVertexEquiv _ c).2,
    (isInfinityLimit_iff_isLimitDiagram _ _).1 hc⟩

/-- A stable quasicategory has coproducts of finite families. -/
theorem IsStable.exists_coproduct (hC : IsStable C) [Finite A] (x : A → C _⦋0⦌) :
    ∃ q : simplicialRightCone (nerve (Discrete A)) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ q = discreteDiagram x ∧ IsColimitDiagram q :=
  hC.admitsFiniteColimits _ (discreteDiagram x)

/-- The legs of a product cone of the family `x` form a product in the homotopy category. -/
private theorem exists_fan {x : A → C _⦋0⦌} {p : simplicialLeftCone (nerve (Discrete A)) ⟶ C}
    (h : simplicialLeftConeDiagram.app _ ≫ p = discreteDiagram x) (hp : IsLimitDiagram p) :
    ∃ l : ∀ a, Edge (limitConeApex p) (x a),
      (∀ a, (l a).edge = (limitConeLeg p (discreteVertex a)).edge) ∧
        Nonempty (IsLimit (Fan.mk (mk (limitConeApex p)) fun a => homMk (l a))) := by
  have e (a) : (simplicialJoinInr _ _ ≫ p).app (op ⦋0⦌) (discreteVertex a) = x a :=
    (congrArg (fun f => f.app (op ⦋0⦌) (discreteVertex a)) h).trans (discreteDiagram_app_zero x a)
  obtain rfl := funext e
  exact ⟨_, fun _ => rfl, IsProductDiagram.nonempty_isLimit_fan hp⟩

/-- The legs of a coproduct cone of the family `x` form a coproduct in the homotopy category. -/
private theorem exists_cofan {x : A → C _⦋0⦌} {q : simplicialRightCone (nerve (Discrete A)) ⟶ C}
    (h : simplicialRightConeDiagram.app _ ≫ q = discreteDiagram x) (hq : IsColimitDiagram q) :
    ∃ l : ∀ a, Edge (x a) (colimitConeApex q),
      (∀ a, (l a).edge = (colimitConeLeg q (discreteVertex a)).edge) ∧
        Nonempty (IsColimit (Cofan.mk (mk (colimitConeApex q)) fun a => homMk (l a))) := by
  have e (a) : (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a) = x a :=
    (congrArg (fun f => f.app (op ⦋0⦌) (discreteVertex a)) h).trans (discreteDiagram_app_zero x a)
  obtain rfl := funext e
  exact ⟨_, fun _ => rfl, IsCoproductDiagram.nonempty_isColimit_cofan hq⟩

/-- Let `q` be a coproduct and `p` a product of a finite family `x` in a stable quasicategory. Let
`M` be an identity matrix, with identities on the diagonal and zero edges elsewhere. The coproduct
has a morphism to the product with the components `M`. It is unique up to homotopy, and it is an
equivalence. -/
theorem IsStable.exists_identityMatrix (hC : IsStable C) [Finite A] {x : A → C _⦋0⦌}
    {q : simplicialRightCone (nerve (Discrete A)) ⟶ C}
    {p : simplicialLeftCone (nerve (Discrete A)) ⟶ C}
    (hq : simplicialRightConeDiagram.app _ ≫ q = discreteDiagram x) (hq' : IsColimitDiagram q)
    (hp : simplicialLeftConeDiagram.app _ ≫ p = discreteDiagram x) (hp' : IsLimitDiagram p)
    {M : ∀ j k, Edge (x j) (x k)} (h₁ : ∀ j, M j j = Edge.id (x j))
    (h₀ : ∀ j k, j ≠ k → IsZeroEdge (M j k)) :
    ∃ (i : ∀ j, Edge (x j) (colimitConeApex q)) (r : ∀ k, Edge (limitConeApex p) (x k)),
      (∀ j, (i j).edge = (colimitConeLeg q (discreteVertex j)).edge) ∧
      (∀ k, (r k).edge = (limitConeLeg p (discreteVertex k)).edge) ∧
      (∃ m, HasComponents i r M m) ∧
      (∀ m m', HasComponents i r M m → HasComponents i r M m' → homMk m = homMk m') ∧
      ∀ m, HasComponents i r M m → IsIso (homMk m) := by
  obtain ⟨i, hi, ⟨c⟩⟩ := exists_cofan hq hq'
  obtain ⟨r, hr, ⟨l⟩⟩ := exists_fan hp hp'
  refine ⟨i, r, hi, hr, ?_, fun m m' h h' => ?_, fun m h => ?_⟩
  · let f : mk (colimitConeApex q) ⟶ mk (limitConeApex p) :=
      Cofan.IsColimit.desc c fun j => Fan.IsLimit.lift l fun k => homMk (M j k)
    obtain ⟨m, hm⟩ := exists_edge_of_homotopyCategory_hom f
    refine ⟨m, hasComponents_iff.2 fun j k => ?_⟩
    exact (congrArg (homMk (i j) ≫ · ≫ homMk (r k)) hm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ homMk (r k)) (Cofan.IsColimit.fac c _ j)).trans (Fan.IsLimit.fac l _ k)))
  · refine Cofan.IsColimit.hom_ext c _ _ fun j => Fan.IsLimit.hom_ext l _ _ fun k => ?_
    exact (Category.assoc _ _ _).trans ((hasComponents_iff.1 h j k).trans
      ((hasComponents_iff.1 h' j k).symm.trans (Category.assoc _ _ _).symm))
  · obtain ⟨z, hz⟩ := hC.1
    let := (isZero_homotopyCategory_mk hz).hasZeroMorphisms
    have := hC.hasBinaryBiproducts
    refine Additive.isIso_of_identityMatrix c l (homMk m) (fun j => ?_) fun j k hj => ?_
    · refine (hasComponents_iff.1 h j j).trans ?_
      rw [h₁]
      exact SSet.HomotopyCategory.homMk_id _
    · exact (hasComponents_iff.1 h j k).trans
        ((isZeroEdge_iff_homMk_eq_zero hC.1 _).1 (h₀ j k hj))

end HigherAlgebra.Stable
