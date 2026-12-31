module

public import HigherAlgebra.FinitePointed.Defs
public import HigherAlgebra.Quasicategory.NerveFiberMap
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.Fiber
import HigherAlgebra.Quasicategory.CategoricalFibrationNerve
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.Data.Fintype.Option

/-!
# Equivalences on the unary fiber

In the skeletal category of finite pointed sets, every isomorphism out of `⟨1⟩` is the identity.
Consequently the inclusion of this point into the nerve is an isofibration. Pulling back along
it preserves categorical equivalences between quasicategories over the nerve, even when the
arity maps are arbitrary.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.FinitePointed

private theorem eq_of_iso_one {N : FinitePointed.{u}} (e : obj 1 ≅ N) : N = obj 1 := by
  let d : Option (ULift.{u} (Fin 1)) ≃ Option (ULift.{u} (Fin N.arity)) :=
    ⟨e.hom.toFun, e.inv.toFun,
      fun x ↦ congrArg (fun k : obj 1 ⟶ obj 1 ↦ k.toFun x) e.hom_inv_id,
      fun y ↦ congrArg (fun k : N ⟶ N ↦ k.toFun y) e.inv_hom_id⟩
  have h : N.arity = 1 := by simpa using (Fintype.card_congr d).symm
  exact congrArg obj h

/-- The point of the nerve selecting the unary arity is an isofibration. -/
theorem quasicategoryIsofibrations_one :
    quasicategoryIsofibrations (SSet.const (ComposableArrows.mk₀ (obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ nerve.{u}) := by
  let b : (Δ[0] : SSet.{u}) ⟶ nerve.{u} := SSet.const (ComposableArrows.mk₀ (obj 1))
  have : InnerFibration b := (HigherToposTheory.innerFibration_nerve_iff_quasicategory b).2
    inferInstance
  refine categoricalFibrations_le_quasicategoryIsofibrations b
    (categoricalFibrations_of_exists_isCocartesianLift ?_)
  intro M N f hf x hx
  have hM : M = obj 1 := congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) hx.symm
  subst M
  obtain rfl := eq_of_iso_one (asIso f)
  have h : f = 𝟙 _ := (eq_toOne (active_iso _ _ (asIso f))).trans
    (eq_toOne (preimage_none_of_eq_id rfl)).symm
  subst f
  exact ⟨x, Edge.id x, EdgeOver.id hx, isCocartesianEdge_of_isIso_homMk b (Edge.id x)⟩

variable {E E' : SSet.{u}} [E.Quasicategory] [E'.Quasicategory] {i : E ⟶ E'}

/-- An equivalence over the pointed nerve induces an equivalence of strict unary fibers. -/
theorem categoricalEquivalences_nerveFiberMap_one {p : E ⟶ nerve.{u}} {q : E' ⟶ nerve.{u}}
    (w : i ≫ q = p) (hi : categoricalEquivalences i) :
    categoricalEquivalences (nerveFiberMap i w (obj 1)) :=
  HigherToposTheory.categoricalEquivalences_of_pullbackMap
    (r := i) (p := 𝟙 nerve.{u}) (q := 𝟙 (Δ[0] : SSet.{u}))
    (IsPullback.of_hasPullback p _) (IsPullback.of_hasPullback q _)
    quasicategoryIsofibrations_one quasicategoryIsofibrations_one
    (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])
    hi (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _)
    (pullback.lift_fst _ _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Replacing the domain of a functor by an equivalent quasicategory preserves and reflects
the condition that the induced functor on unary fibers is an equivalence. -/
theorem categoricalEquivalences_nerveFiberMap_one_comp_iff {O : SSet.{u}} (p : O ⟶ nerve.{u})
    {f : E ⟶ O} {g : E' ⟶ O} (w : i ≫ g = f) (hi : categoricalEquivalences i) :
    categoricalEquivalences (nerveFiberMap f (p := p) rfl (obj 1)) ↔
      categoricalEquivalences (nerveFiberMap g (p := p) rfl (obj 1)) := by
  subst f
  have h := categoricalEquivalences_nerveFiberMap_one (Category.assoc i g p).symm hi
  have eq : nerveFiberMap (i ≫ g) (p := p) rfl (obj 1) =
      nerveFiberMap i (Category.assoc i g p).symm (obj 1) ≫
        nerveFiberMap g (p := p) rfl (obj 1) := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [nerveFiberMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  rw [eq]
  exact ⟨categoricalEquivalences.of_precomp _ _ h, categoricalEquivalences.comp_mem _ _ h⟩

end HigherAlgebra.FinitePointed
