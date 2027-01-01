module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Operad.UnitalEssentialImage
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter1.WeakContractibility
import HigherAlgebra.FinitePointed.UnaryFiber
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategory.ContractibleKanComplexes
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Reduced ∞-operads

An ∞-operad is reduced if it is unital and its fiber over `⟨1⟩`, the quasicategory of colors, is a
contractible Kan complex.

* `isReduced_iff_isPointed`: in the definition one can replace unitality by the condition that the
  total quasicategory has a zero object.
* `isReduced_iff_of_categoricalEquivalences`: a categorical equivalence over `N(Fin∗)` preserves and
  reflects reduced ∞-operads.
* `isReduced_id`: the commutative ∞-operad `N(Fin∗)` is reduced.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (IsWeaklyContractible)
open LeanFormalizations.Quasicategories (IsPointed
  categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- A categorical equivalence between quasicategories preserves and reflects the existence of a zero
object. -/
theorem Pointed.isPointed_iff_of_categoricalEquivalences {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} (hF : categoricalEquivalences F) :
    IsPointed C ↔ IsPointed D := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨_, (isZero_app_iff_of_categoricalEquivalences hF x).2 hx⟩,
    fun ⟨y, hy⟩ ↦ ?_⟩
  have := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).1 hF).1
  let x := (mapHomotopyCategory F).objPreimage (HomotopyCategory.mk y)
  exact ⟨HomotopyCategory.objEquiv x, (isZero_app_iff_of_categoricalEquivalences hF _).1
    (isZero_of_nonempty_iso hy ⟨((mapHomotopyCategory F).objObjPreimageIso _).symm⟩)⟩

namespace Operad

variable {X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}

/-- An ∞-operad is reduced if it is unital and its fiber over `⟨1⟩` is a contractible Kan
complex. -/
@[expose] def IsReduced (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
  IsUnital p ∧ (nerveFiber p (FinitePointed.obj 1)).KanComplex ∧
    IsWeaklyContractible (nerveFiber p (FinitePointed.obj 1))

variable [X.Quasicategory] [Y.Quasicategory]

/-- An ∞-operad is reduced if and only if its total quasicategory is pointed and its fiber over
`⟨1⟩` is a contractible Kan complex. -/
theorem isReduced_iff_isPointed (hp : IsInfinityOperad p) : IsReduced p ↔ IsPointed X ∧
    (nerveFiber p (FinitePointed.obj 1)).KanComplex ∧
      IsWeaklyContractible (nerveFiber p (FinitePointed.obj 1)) :=
  and_congr_left' (isPointed_iff_isUnital hp).symm

/-- **Invariance of reduced ∞-operads.** Let `F` be a map between ∞-operads over `N(Fin∗)` that is a
categorical equivalence. Then the source is reduced if and only if the target is reduced. -/
theorem isReduced_iff_of_categoricalEquivalences (hp : IsInfinityOperad p)
    (hq : IsInfinityOperad q) {F : X ⟶ Y} (h : F ≫ q = p) (hF : categoricalEquivalences F) :
    IsReduced p ↔ IsReduced q := by
  have h₁ := FinitePointed.categoricalEquivalences_nerveFiberMap_one h hF
  have h₂ : categoricalEquivalences
        (stdSimplex.isTerminalObj₀.from (nerveFiber p (FinitePointed.obj 1))) ↔
      categoricalEquivalences
        (stdSimplex.isTerminalObj₀.from (nerveFiber q (FinitePointed.obj 1))) := by
    rw [← stdSimplex.isTerminalObj₀.comp_from (nerveFiberMap F h (FinitePointed.obj 1))]
    exact ⟨categoricalEquivalences.of_precomp _ _ h₁, categoricalEquivalences.comp_mem _ _ h₁⟩
  rw [isReduced_iff_isPointed hp, isReduced_iff_isPointed hq,
    kanComplex_and_isWeaklyContractible_iff_categoricalEquivalences,
    kanComplex_and_isWeaklyContractible_iff_categoricalEquivalences, h₂,
    Pointed.isPointed_iff_of_categoricalEquivalences hF]

/-- The identity of `N(Fin∗)` is a reduced ∞-operad. -/
theorem isReduced_id : IsReduced (𝟙 FinitePointed.nerve.{u}) := by
  rw [isReduced_iff_isPointed isInfinityOperad_id,
    kanComplex_and_isWeaklyContractible_iff_categoricalEquivalences]
  refine ⟨⟨_, FinitePointed.zero_isZero⟩, ?_⟩
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (pullback.snd _ _)]
  exact categoricalEquivalences.of_isIso _

end Operad

end HigherAlgebra
