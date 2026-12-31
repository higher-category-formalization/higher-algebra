module

public import HigherAlgebra.Operad.MultimorphismSpace
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.WeakContractibility
import HigherAlgebra.FinitePointed.Zero
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.RightExactInitialVertices

/-!
# Detecting initiality in an ∞-operad

The Segal comparison reduces contractibility of mapping spaces over fixed
base arrows to the case of a single output. For an empty input there is
only one base arrow to each arity, so this tests initiality in the total
quasicategory. See Higher Algebra, proof of Proposition 2.3.1.4.
-/

open CategoryTheory Limits Opposite SSet
open HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (IsInitial IsWeaklyContractible
  isInitial_iff_rlp_monomorphisms_rightMappingSpace isIso_toKanHomotopyCategory_map_iff_of_kan
  isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map
  isWeaklyContractible_iff_rlp_monomorphisms kanComplex_pi rightMappingSpace
  rightMappingSpace_kanComplex rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

private theorem isWeaklyContractible_pi {J : Type u} (A : J → SSet.{u})
    (hK : ∀ i, (A i).KanComplex) (h : ∀ i, IsWeaklyContractible (A i)) :
    IsWeaklyContractible (∏ᶜ A) := by
  have := kanComplex_pi A hK
  apply (isWeaklyContractible_iff_rlp_monomorphisms _).mpr
  intro K L j hj
  refine ⟨fun {a b} _ => ?_⟩
  have sq (i) : CommSq (a ≫ Pi.π A i) j (terminal.from (A i)) (terminal.from L) :=
    ⟨terminal.hom_ext _ _⟩
  have hl (i) : (sq i).HasLift :=
    ((isWeaklyContractible_iff_rlp_monomorphisms _).mp (h i) j hj).sq_hasLift (sq i)
  exact CommSq.HasLift.mk' ⟨Pi.lift fun i => (sq i).lift,
    Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_comp_π, CommSq.fac_left],
    terminal.hom_ext _ _⟩

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

/-- Fix a source vertex. Weak contractibility of the spaces over all arrows
out of its arity can be tested on color targets alone. This tests every
pointed map to ⟨1⟩, including those that discard some of the inputs. -/
public theorem HasSegalMappingSpaces.isWeaklyContractible_mappingSpaceOver_iff_colors
    (h₂ : HasSegalMappingSpaces p) (h₁ : HasInertLifts p)
    {M : FinitePointed.{u}} {x : X _⦋0⦌} (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
    (∀ (N : FinitePointed.{u}) (f : M ⟶ N) (y : X _⦋0⦌),
      p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N →
        IsWeaklyContractible (mappingSpaceOver p x y f : SSet.{u})) ↔
    (∀ (f : M ⟶ FinitePointed.obj 1) (y : X _⦋0⦌),
      p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        IsWeaklyContractible (mappingSpaceOver p x y f : SSet.{u})) := by
  refine ⟨fun h => h _, ?_⟩
  intro h N f y hy
  obtain ⟨z, e, hz, he⟩ := h₁.exists_isDirectSum hy
  obtain ⟨φ, _, hφ⟩ := h₂ M N f x y hx hy z e he.2
  let A := fun i => (mappingSpaceOver p x (z i) (f ≫ FinitePointed.ρ N i) : SSet.{u})
  have hK (i) : (A i).KanComplex := by dsimp only [A]; infer_instance
  have := kanComplex_pi A hK
  exact (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map φ
    ((isIso_toKanHomotopyCategory_map_iff_of_kan φ).mpr hφ)).mpr
      (isWeaklyContractible_pi A hK fun i => h _ _ (hz i))

/-- An empty sum is initial exactly when its nullary operation spaces
are weakly contractible for all colors. No existence axiom for sums is needed. -/
public theorem isInitial_iff_isWeaklyContractible_nullary
    (h₁ : HasInertLifts p) (h₂ : HasSegalMappingSpaces p)
    {s : X _⦋0⦌} (hs : p.app (op ⦋0⦌) s = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    IsInitial X s ↔ ∀ y : X _⦋0⦌,
      p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        IsWeaklyContractible (mappingSpaceOver p s y
          (FinitePointed.allToOne (FinitePointed.obj 0)) : SSet.{u}) := by
  let t := FinitePointed.zero_isZero_obj.{u}.isInitial
  have full {N : FinitePointed.{u}} (f : FinitePointed.obj 0 ⟶ N) {y : X _⦋0⦌}
      (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
      IsWeaklyContractible (mappingSpaceOver p s y f : SSet.{u}) ↔
        IsWeaklyContractible (rightMappingSpace s y) := by
    have htop : mappingSpaceOver p s y f = ⊤ := by
      apply top_unique
      intro n a _ i
      obtain ⟨g, hg⟩ := exists_edgeOver (rightMappingSpaceVertexEquiv s y
        ((rightMappingSpace s y).map i.op a)) hs hy
      rwa [t.hom_ext g f] at hg
    rw [htop]
    exact isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map
      (Subcomplex.topIso _).hom (by infer_instance)
  have hK (y : X _⦋0⦌) := rightMappingSpace_kanComplex s y
  rw [isInitial_iff_rlp_monomorphisms_rightMappingSpace]
  constructor
  · intro h y hy
    exact (full _ hy).mpr ((isWeaklyContractible_iff_rlp_monomorphisms _).mpr (h y))
  · intro h y
    let N := nerveEquiv (p.app (op ⦋0⦌) y)
    have hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N := ComposableArrows.ext₀ rfl
    apply (isWeaklyContractible_iff_rlp_monomorphisms _).mp
    apply (full (t.to N) hy).mp
    refine (h₂.isWeaklyContractible_mappingSpaceOver_iff_colors h₁ hs).mpr ?_ N _ y hy
    intro f
    rw [t.hom_ext f (FinitePointed.allToOne _)]
    exact h

end HigherAlgebra.Operad
