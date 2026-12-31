module

public import HigherAlgebra.MarkedSimplicialSet.ConstantObject
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# Model structures on marked simplicial sets over a vertex

Let `T` be a set of edges of `S`, and let `s` be a vertex of `S` whose degenerate edge is in `T`.
Let `MarkedOver T` and the category of marked simplicial sets have model structures. Suppose that a
map of marked simplicial sets is a cofibration or a weak equivalence if and only if the map of
constant objects is one. Then the following holds.

* The adjunction of constant objects and fibers is a Quillen adjunction
  (`MarkedOver.isQuillenAdjunction_constFiberAdjunction`).
* A map of marked simplicial sets is a fibration if and only if the map of constant objects is a
  fibration (`MarkedOver.fibration_const_map_iff`).
* The equivalence of the slice over the point with the category of marked simplicial sets identifies
  the model structures (`MarkedOver.slicePoint_iff`).
-/

public section

open CategoryTheory HomotopicalAlgebra
open HigherToposTheory (IsQuillenAdjunction MarkedSSet)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)} {s : S _⦋0⦌} (hs : SSet.const s ∈ T)
  [ModelCategory (MarkedOver T)] [ModelCategory MarkedSSet.{u}]
  (hC : ∀ ⦃X Y : MarkedSSet.{u}⦄ (α : X ⟶ Y), Cofibration ((const hs).map α) ↔ Cofibration α)
  (hW : ∀ ⦃X Y : MarkedSSet.{u}⦄ (α : X ⟶ Y),
    WeakEquivalence ((const hs).map α) ↔ WeakEquivalence α)

include hC hW

/-- The adjunction of constant objects and fibers is a Quillen adjunction. -/
theorem isQuillenAdjunction_constFiberAdjunction :
    IsQuillenAdjunction (constFiberAdjunction hs) where
  map_cofibration _ _ α hα := by
    rw [← cofibration_iff] at hα ⊢
    exact (hC α).2 hα
  map_trivialCofibration _ _ α hα := by
    rw [mem_trivialCofibrations_iff] at hα ⊢
    exact ⟨(hC α).2 hα.1, (hW α).2 hα.2⟩

/-- A map of marked simplicial sets is a fibration if and only if the map of constant objects is a
fibration. -/
theorem fibration_const_map_iff ⦃X Y : MarkedSSet.{u}⦄ (α : X ⟶ Y) :
    Fibration ((const hs).map α) ↔ Fibration α := by
  rw [fibration_iff, fibration_iff, ← trivialCofibrations_rlp, ← trivialCofibrations_rlp]
  refine ⟨fun h A B i hi ↦ ⟨fun {f g} sq ↦ ?_⟩, fun h A B i hi ↦ ⟨fun {f g} sq ↦ ?_⟩⟩
  · have := h _ ((isQuillenAdjunction_constFiberAdjunction hs hC hW).map_trivialCofibration i hi)
    have sq' : CommSq ((const hs).map f) ((const hs).map i) ((const hs).map α) ((const hs).map g) :=
      ⟨by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, sq.w]⟩
    exact ⟨⟨⟨sq'.lift.hom.left, congrArg (·.hom.left) sq'.fac_left,
      congrArg (·.hom.left) sq'.fac_right⟩⟩⟩
  · have hB : B.obj.hom.hom = SSet.const s :=
      (congrArg (·.hom) (Over.w g.hom)).symm.trans (SSet.comp_const _ _)
    have hA : A.obj.hom.hom = SSet.const s := by
      refine (congrArg (·.hom) (Over.w i.hom)).symm.trans ?_
      exact (congrArg (i.hom.left.hom ≫ ·) hB).trans (SSet.comp_const _ _)
    let e : Arrow.mk ((const hs).map i.hom.left) ≅ Arrow.mk i :=
      Arrow.isoMk (constIso hs A hA) (constIso hs B hB)
        (hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm))
    have hi' : trivialCofibrations MarkedSSet.{u} i.hom.left := by
      rw [← (trivialCofibrations _).arrow_mk_iso_iff e, mem_trivialCofibrations_iff] at hi
      exact (mem_trivialCofibrations_iff _).2 ⟨(hC _).1 hi.1, (hW _).1 hi.2⟩
    have := h _ hi'
    have sq' : CommSq f.hom.left i.hom.left α g.hom.left := ⟨congrArg (·.hom.left) sq.w⟩
    exact ⟨⟨⟨ObjectProperty.homMk (Over.homMk sq'.lift
      (MarkedSSet.hom_ext ((SSet.comp_const _ _).trans hB.symm))),
      hom_ext (congrArg (·.hom) sq'.fac_left), hom_ext (congrArg (·.hom) sq'.fac_right)⟩⟩⟩

/-- The equivalence of the slice over the point with the category of marked simplicial sets
identifies the cofibrations, the weak equivalences and the fibrations. -/
theorem slicePoint_iff ⦃X Y : Over (point hs)⦄ (f : X ⟶ Y) :
    (Cofibration f.left ↔ Cofibration ((slicePoint hs).map f)) ∧
      (WeakEquivalence f.left ↔ WeakEquivalence ((slicePoint hs).map f)) ∧
      (Fibration f.left ↔ Fibration ((slicePoint hs).map f)) := by
  rw [← hC, ← hW, ← fibration_const_map_iff hs hC hW]
  simp only [cofibration_iff, weakEquivalence_iff, fibration_iff]
  have e := (constMapSlicePointIso hs f).symm
  exact ⟨(cofibrations _).arrow_mk_iso_iff e, (weakEquivalences _).arrow_mk_iso_iff e,
    (fibrations _).arrow_mk_iso_iff e⟩

end HigherAlgebra.MarkedOver
