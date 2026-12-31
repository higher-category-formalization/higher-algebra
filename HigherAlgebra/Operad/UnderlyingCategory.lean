module

public import HigherAlgebra.MarkedSimplicialSet.ConstantObject
public import HigherAlgebra.Operad.OperadCategory
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter3.CatInfinity
import HigherAlgebra.Operad.AlgebraCore

/-!
# The underlying ∞-category of an ∞-operad

The underlying ∞-category `P.underlying` of an ∞-operad `P` is the fiber of `P` over `⟨1⟩`. An
invertible edge of a fiber of `P` is an inert edge of `P`. So the fiber over `⟨1⟩` of the marked
simplicial set of `P` is the ∞-category `P.underlying` in which the invertible edges are marked
(`SmallInfinityOperad.mem_marked_fiberObj_iff`).
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (SmallQuasicategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- An invertible edge of a fiber is an inert edge of the total space. -/
private theorem isInertEdge_comp_nerveFiberι {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {N : FinitePointed.{u}}
    {t : (Δ[1] : SSet.{u}) ⟶ nerveFiber p N}
    (ht : Nonempty (Edge.mk' (SSet.yonedaEquiv t)).InvStruct) :
    IsInertEdge p (t ≫ nerveFiberι p N) := by
  have h := isInertEdge_of_invStruct p (ht.map fun J ↦ J.map (nerveFiberι p N))
  refine (congrArg (IsInertEdge p) ?_).mp h
  exact ((Equiv.eq_symm_apply _).2 (SSet.yonedaEquiv_comp _ _)).symm

namespace SmallInfinityOperad

/-- The object `⟨1⟩` of the nerve of the category of finite pointed sets. -/
abbrev vertexOne : FinitePointed.nerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (FinitePointed.obj 1)

/-- The underlying ∞-category of an ∞-operad, which is the fiber over `⟨1⟩`. -/
noncomputable abbrev underlying (P : SmallInfinityOperad.{u}) : SmallQuasicategory.{u} :=
  ⟨(fiberObj vertexOne P.preoperad).obj,
    inferInstanceAs (nerveFiber P.1.2 (FinitePointed.obj 1)).Quasicategory⟩

/-- An edge of the underlying ∞-category is marked in the marked simplicial set of `P` if and only
if it is invertible. -/
theorem mem_marked_fiberObj_iff (P : SmallInfinityOperad.{u})
    (t : (Δ[1] : SSet.{u}) ⟶ (fiberObj vertexOne P.preoperad).obj) :
    t ∈ (fiberObj vertexOne P.preoperad).marked ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv t)).InvStruct := by
  refine Iff.trans (Set.ext_iff.1 (marked_naturalPreoperad P.1.2) _)
    ⟨fun h ↦ ?_, fun h ↦ isInertEdge_comp_nerveFiberι h⟩
  refine nonempty_invStruct_of_nerveFiber_edge (p := P.1.2) (Edge.mk' (SSet.yonedaEquiv t)) ?_
  refine (congrArg (HigherToposTheory.IsCocartesianEdge P.1.2) ?_).mp h.2
  exact ((Equiv.symm_apply_eq _).2 (SSet.yonedaEquiv_comp _ _).symm).symm

end SmallInfinityOperad

end HigherAlgebra.Operad
