module

public import HigherAlgebra.FinitePointed.AdjoinLast
public import HigherAlgebra.Monoidal.FinalUnit
public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.HomotopyCategoryOver
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter2.CartesianEdges
public import LeanFormalizations.Quasicategories.FinalObjects
import HigherAlgebra.Operad.HomotopySymmetricMonoidal
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategory.CartesianEdgeMappingSpaces
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpaceProductComposition
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Symmetric monoidal ∞-categories with a final unit

Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category whose unit is a final object of the fiber
over `⟨1⟩` (`HasFinalUnit`). Then mapping spaces to a unit are contractible, also for sources over
other objects (`HasFinalUnit.isMappingSpaceProduct`). So each object over `N` is the target of a
Cartesian edge that forgets one more component, and this component is a unit
(`HasFinalUnit.exists_isCartesianEdge_adjoinLastToId`).
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge IsCocartesianFibration)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}

variable (p) in
/-- The unit of the symmetric monoidal ∞-category `p` is final: every object of the fiber over `⟨1⟩`
that is the target of a coCartesian edge over `⟨0⟩ ⟶ ⟨1⟩` is a final object of this fiber. -/
@[expose] def HasFinalUnit : Prop :=
  ∀ z : (nerveFiber p (.obj 1)) _⦋0⦌,
    IsUnitObject (homotopyCategoryToBase p)
      (HomotopyCategory.mk ((nerveFiberι p _).app (op ⦋0⦌) z)) → IsFinal _ z

variable [X.Quasicategory]

/-- Mapping spaces to a unit are contractible if the unit is final. -/
theorem HasFinalUnit.isMappingSpaceProduct (h : HasFinalUnit p) (hp : IsCocartesianFibration p)
    {z : X _⦋0⦌} (hz : IsUnitObject (homotopyCategoryToBase p) (HomotopyCategory.mk z))
    {M : FinitePointed.{u}} (f : M ⟶ .obj 1) {w : X _⦋0⦌}
    (hw : p.app (op ⦋0⦌) w = ComposableArrows.mk₀ M) :
    IsMappingSpaceProduct p (fun _ : PEmpty.{u + 1} ↦ 𝟙 (FinitePointed.obj.{u} 1)) f w z
      (fun _ ↦ z) fun _ ↦ Edge.id z := by
  obtain ⟨s, k, hk⟩ := id hz
  obtain ⟨z, rfl⟩ := exists_nerveFiber_vertex (p := p)
    (homotopyCategoryToBase_obj_eq_iff.1 (IsHomLift.codomain_eq (homotopyCategoryToBase p)
      (toOne (.obj 0)) k))
  exact isMappingSpaceProduct_of_isFinal_fiber hp (h z hz) _ f hw _

/-- Units are final in the homotopy category if they are final. -/
theorem HasFinalUnit.isFinalOverOne (h : HasFinalUnit p) (hp : IsCocartesianFibration p)
    (z : X.HomotopyCategory) (hz : IsUnitObject (homotopyCategoryToBase p) z) :
    IsFinalOverOne (homotopyCategoryToBase p) z := by
  intro s M f hs
  induction z using HomotopyCategory.rec with | mk z => ?_
  induction s using HomotopyCategory.rec with | mk w => ?_
  have hw := homotopyCategoryToBase_obj_eq_iff.1 hs
  have H := h.isMappingSpaceProduct hp hz f hw
  obtain ⟨g, hg, -⟩ := H.exists_edge (fun j ↦ j.elim) fun j ↦ j.elim
  refine ⟨homMk g, isHomLift_homMk_iff.2 hg, fun a ha ↦ ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a', homMk a' = a :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom a
  exact H.homMk_eq (isHomLift_homMk_iff.1 ha) hg fun j ↦ j.elim

/-- Suppose that the unit is final. Every object `y` over `N` is the target of a Cartesian edge over
the map `adjoinLastToId.app N`. This edge is also coCartesian, and the last component of its source
is a unit. -/
theorem HasFinalUnit.exists_isCartesianEdge_adjoinLastToId (h : HasFinalUnit p)
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) {N : FinitePointed.{u}} {y : X _⦋0⦌}
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    ∃ (x u : X _⦋0⦌) (e : Edge x y) (d : Edge x u), IsCocartesianLift p e (adjoinLastToId.app N) ∧
      IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge) ∧
      IsCocartesianLift p d (ρ (adjoinLast.obj N) ⟨Fin.last _⟩) ∧
      IsUnitObject (homotopyCategoryToBase p) (HomotopyCategory.mk u) := by
  -- The components of `y` and a unit.
  choose z c hc using fun i ↦ hop.1 N _ (ρ N i) (isInert_ρ N i) y hy
  obtain ⟨o, -, ho, -⟩ := hop.2.2 (.obj 0) (fun i ↦ i.down.elim0) fun i ↦ i.down.elim0
  obtain ⟨u, k, hk⟩ := exists_cocartesian_edge hp (nerve.edgeMk (toOne (.obj.{u} 0))) ho
  have hk' : IsCocartesianLift p k (toOne (.obj 0)) := hk
  have hu : IsUnitObject (homotopyCategoryToBase p) (HomotopyCategory.mk u) :=
    ⟨_, homMk k, hk'.isStronglyCocartesian_homMk⟩
  -- The object `x` with these components.
  let z' : Fin (N.arity + 1) → X _⦋0⦌ := Fin.lastCases u fun i ↦ z ⟨i⟩
  have hz₁ : z' (Fin.last _) = u := Fin.lastCases_last ..
  have hz₂ (i : Fin N.arity) : z' i.castSucc = z ⟨i⟩ := Fin.lastCases_castSucc ..
  obtain ⟨x, d, hx, hd⟩ := hop.2.2 (adjoinLast.obj N) (fun i ↦ z' i.down) (by
    rintro ⟨i⟩
    induction i using Fin.lastCases with
    | last => exact hz₁ ▸ hk'.1.target
    | cast i => exact hz₂ i ▸ (hc ⟨i⟩).1.target)
  have hd' (i : Fin (N.arity + 1)) (w : X _⦋0⦌) (hw : z' i = w) :
      ∃ d : Edge x w, IsCocartesianLift p d (ρ (adjoinLast.obj N) ⟨i⟩) := by
    subst hw
    exact ⟨d ⟨i⟩, hd ⟨i⟩⟩
  obtain ⟨d₀, hd₀⟩ := hd' _ _ hz₁
  choose d₁ hd₁ using fun i ↦ hd' _ _ (hz₂ i)
  have hρ (i : ULift.{u} (Fin N.arity)) :
      ρ (adjoinLast.obj N) ⟨i.down.castSucc⟩ = adjoinLastToId.app N ≫ ρ N i :=
    (adjoinLastToId_app_comp_ρ N i.down).symm
  have hd₂ (i : ULift.{u} (Fin N.arity)) :
      IsCocartesianLift p (d₁ i.down) (adjoinLastToId.app N ≫ ρ N i) := hρ i ▸ hd₁ i.down
  obtain ⟨e, he, τ⟩ := (hop.2.1 _ N (adjoinLastToId.app N) x y hx hy z c hc).exists_edge
    (fun i ↦ d₁ i.down) fun i ↦ (hd₂ i).1
  refine ⟨x, u, e, d₀, ⟨he, ?_⟩, ?_, hd₀, hu⟩
  · exact (isCocartesianEdge_iff_forall_ρ hop.1 hop.2.1 (isInert_adjoinLastToId N) he hc
      fun i ↦ (τ i).some).2 fun i ↦ (hd₂ i).2
  refine (isCartesianEdge_iff_isMappingSpaceProduct he).2 fun w M f hw ↦ ?_
  let ε : Option (ULift.{u} (Fin N.arity)) ≃ ULift.{u} (Fin (N.arity + 1)) :=
    Equiv.ofBijective (fun o ↦ o.elim ⟨Fin.last _⟩ fun i ↦ ⟨i.down.castSucc⟩) (by
      constructor
      · rintro (- | ⟨⟨i⟩⟩) (- | ⟨⟨j⟩⟩) h <;> simp_all [Fin.ext_iff]
        all_goals omega
      · rintro ⟨i⟩
        induction i using Fin.lastCases with
        | last => exact ⟨none, rfl⟩
        | cast i => exact ⟨some ⟨i⟩, rfl⟩)
  -- Mapping spaces to `x` decompose along its components other than `u`.
  have H := ((hop.2.1 _ _ f w x hw hx _ d hd).comp_equiv ε).of_option (fun j ↦ (hd (ε j)).1) hw
    (h.isMappingSpaceProduct hp (hz₁ ▸ hu) _ hw)
  have H₁ : IsMappingSpaceProduct p (fun i ↦ adjoinLastToId.app N ≫ ρ N i) f w x
      (fun i ↦ z' i.down.castSucc) fun i ↦ d ⟨i.down.castSucc⟩ := by
    simp only [← hρ]
    exact H
  have H₂ := H₁.of_isCocartesianLift (fun i ↦ hρ i ▸ hd ⟨i.down.castSucc⟩) hd₂
  exact IsMappingSpaceProduct.of_sigma
    (H₂.comp_equiv (Equiv.uniqueSigma fun _ : PUnit.{u + 1} ↦ ULift.{u} (Fin N.arity)))
    (t := fun _ ↦ ρ N) (d := fun _ ↦ c) (c := fun _ i ↦ d₁ i.down)
    (fun _ ↦ hop.2.1 _ _ _ w y hw hy z c hc) (fun _ ↦ he) (fun _ i ↦ (hc i).1) fun _ i ↦ (τ i).some

end HigherAlgebra.Operad
