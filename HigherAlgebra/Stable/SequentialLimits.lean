module

public import HigherAlgebra.Stable.CompletenessCriterion
import HigherAlgebra.Limits.ColimitConeTransformations
import HigherAlgebra.Limits.OneDimensionalColimits
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.ReflectedDiagrams
import HigherAlgebra.Stable.SequentialColimits
import HigherAlgebra.Stable.TStructureOpposite

/-!
# Limits of sequences in a stable quasicategory with a t-structure

Let `C` be a stable quasicategory with a t-structure `(P, Q)`. Assume that `C` has countable
products and that `P` is closed under countable products. We show that each diagram `F : ℤ ⟶ C` has
a limit `x`, and that `x` is in `P[-1]` if `F m` is in `P` for all small `m`
(`IsTStructure.exists_edge_constantDiagrams`). The limit is given by a map `e` from the constant
diagram on `x` to `F`, with the universal property in the homotopy category of `Fun(ℤ, C)`: each map
from a constant diagram to `F` factors through `e` in a unique way.

The proof passes to the opposite quasicategory. There the opposite of `F` is again a diagram on the
integers, by the reflection of the integers, and it has a colimit by the results on colimits of
sequences (`IsTStructure.exists_isColimitDiagram_intNerve`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherToposTheory.WeakExponentialLimit (constantDiagrams)
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge mapHomotopyCategory opFunctor)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- The set `J` as a discrete quasicategory is the opposite of the constant simplicial set. -/
private def oppositeConstIso (J : Type u) :
    opFunctor.obj ((SimplicialObject.const (Type u)).obj J) ≅ nerve (Discrete J) where
  hom :=
    { app _ := TypeCat.ofHom fun t ↦ (Functor.const _).obj ⟨SSet.opObjEquiv t⟩
      naturality _ _ _ := rfl }
  inv :=
    { app _ := TypeCat.ofHom fun F ↦ SSet.opObjEquiv.symm (F.obj 0).as
      naturality _ _ g := by
        ext F
        exact congrArg SSet.opObjEquiv.symm
          (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le _)))).symm }
  hom_inv_id := rfl
  inv_hom_id := by
    ext n F i
    exact Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le i)))

/-- Countable families of objects have coproducts in the opposite of a quasicategory with countable
products, and the coproducts stay in a class that is closed under countable products. -/
private theorem exists_isColimitDiagram_op
    (hC : ∀ (J : Type u) [Countable J] (q : (SimplicialObject.const (Type u)).obj J ⟶ C),
      ∃ p : simplicialJoin (Δ[0] : SSet.{u}) ((SimplicialObject.const (Type u)).obj J) ⟶ C,
        IsLimitDiagram p ∧ simplicialJoinInr _ _ ≫ p = q)
    (hP : ∀ (J : Type u) [Countable J]
      (p : simplicialJoin (Δ[0] : SSet.{u}) ((SimplicialObject.const (Type u)).obj J) ⟶ C),
      IsLimitDiagram p → SSet.Subcomplex.range (simplicialJoinInr _ _ ≫ p) ≤ fullSubcategory C P →
        SSet.Subcomplex.range p ≤ fullSubcategory C P)
    (J : Type u) [Countable J] (X : J → C.op _⦋0⦌) :
    ∃ c : simplicialRightCone (nerve (Discrete J)) ⟶ C.op,
      simplicialRightConeDiagram.app _ ≫ c = discreteDiagram X ∧ IsColimitDiagram c ∧
        ((∀ j, oppositeObjectProperty P (mk (X j))) →
          oppositeObjectProperty P (mk (rightConePoint c))) := by
  have : C.op.Quasicategory := quasicategory_op
  have : opFunctor.{u}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  obtain ⟨q, hq⟩ := opFunctor.map_surjective ((oppositeConstIso J).hom ≫ discreteDiagram X)
  obtain ⟨p, hp, rfl⟩ := hC J q
  refine Limits.exists_isColimitDiagram_of_iso
    (B := fun Y ↦ (∀ j, oppositeObjectProperty P (mk (X j))) → oppositeObjectProperty P Y)
    (oppositeConstIso J) _ ⟨oppositeLimitConeDiagram p, ?_,
      (isLimitDiagram_iff_isColimitDiagram_opposite p).1 hp, fun hX ↦ ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ opFunctor.map p)
      (simplicialLeftConeOpIso_inv_diagram _)).trans ?_)
    exact (opFunctor.map_comp _ _).symm.trans hq
  · have h := hP J p hp (range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_)
    · obtain ⟨y, hy⟩ := SSet.opObjEquiv.symm.surjective
        ((simplicialLeftConeOpIso _).inv.app (op ⦋0⦌) ((simplicialRightConePoint.app _).app _
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))))
      have e : rightConePoint (oppositeLimitConeDiagram p) =
          SSet.opObjEquiv.symm (p.app (op ⦋0⦌) y) :=
        congrArg ((opFunctor.map p).app (op ⦋0⦌)) hy.symm
      rw [e, oppositeObjectProperty_mk]
      exact (mem_fullSubcategory_obj_zero _ _).1 (h _ ⟨y, rfl⟩)
    · have e := congrArg (fun k ↦ k.app (op ⦋0⦌) (SSet.opObjEquiv.symm v)) hq
      have := hX v
      rw [← discreteDiagram_app_zero X v] at this
      exact (oppositeObjectProperty_mk _ _).1 ((congrArg (fun y ↦ oppositeObjectProperty P (mk y))
        e).mpr this)

/-- The isomorphism between the opposite of `Fun(ℤ, C)` and `Fun(ℤ, C.op)` sends the constant
diagrams to the constant diagrams. -/
private theorem oppositeDiagramIso_constantDiagrams (C : SSet.{u}) :
    opFunctor.map (constantDiagrams intNerve C) ≫ (reflectedDiagramIso C).hom =
      constantDiagrams intNerve C.op := by
  apply uncurry_injective
  rw [uncurry_oppositeDiagramIso, constantDiagrams, constantDiagrams, uncurry_curry, uncurry_curry]
  rfl

/-- A colimit cone on the opposite of the diagram `F : ℤ ⟶ C` gives a universal map from a constant
diagram to `F`. -/
private theorem exists_edge_of_isColimitDiagram [C.op.Quasicategory]
    (F : ((ihom intNerve.{u}).obj C) _⦋0⦌) {c : simplicialRightCone intNerve.{u} ⟶ C.op}
    (hcF : SSet.functionSpaceVertexEquiv intNerve C.op (simplicialRightConeDiagram.app _ ≫ c) =
      (reflectedDiagramIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm F))
    (hc : IsColimitDiagram c) {x : C _⦋0⦌} (hx : SSet.opObjEquiv.symm x = rightConePoint c) :
    ∃ e : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) F, ∀ z : C _⦋0⦌, Function.Bijective
      fun φ : mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶
        mk ((constantDiagrams intNerve C).app (op ⦋0⦌) x) ↦ φ ≫ homMk e := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom intNerve.{u}).obj C.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (opFunctor.obj ((ihom intNerve.{u}).obj C)).Quasicategory := quasicategory_op
  let Φ := reflectedDiagramIso C
  have hconst (y : C _⦋0⦌) :
      (constantDiagrams intNerve C.op).app (op ⦋0⦌) (SSet.opObjEquiv.symm y) =
        Φ.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm ((constantDiagrams intNerve C).app (op ⦋0⦌) y)) :=
    congrArg (fun k ↦ k.app (op ⦋0⦌) (SSet.opObjEquiv.symm y))
      (oppositeDiagramIso_constantDiagrams C).symm
  -- The universal property of the colimit cone in the category of diagrams in the opposite.
  let IsUniversal (t : C _⦋0⦌ → ((ihom intNerve.{u}).obj C.op) _⦋0⦌) : Prop :=
    ∃ e : mk (Φ.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm F)) ⟶ mk (t x),
      ∀ z, Function.Bijective fun φ : mk (t x) ⟶ mk (t z) ↦ e ≫ φ
  have h₁ : IsUniversal fun y ↦
      (constantDiagrams intNerve C.op).app (op ⦋0⦌) (SSet.opObjEquiv.symm y) := by
    obtain ⟨ff⟩ := (isFullyFaithful_constantDiagrams (C := C.op)).ordinary
    have := Limits.exists_hom_bijective_of_isColimitDiagram (K := intNerve) hc
    change ∃ e : mk (SSet.functionSpaceVertexEquiv intNerve C.op
      (simplicialRightConeDiagram.app _ ≫ c)) ⟶
        (mapHomotopyCategory (constantDiagrams intNerve C.op)).obj (mk (rightConePoint c)),
        ∀ z : C.op.HomotopyCategory, Function.Bijective
          fun g : mk (rightConePoint c) ⟶ z ↦
            e ≫ (mapHomotopyCategory (constantDiagrams intNerve C.op)).map g at this
    rw [hcF, ← hx] at this
    obtain ⟨e, he⟩ := this
    exact ⟨e, fun z ↦ (Function.Bijective.of_comp_iff _ ff.homEquiv.bijective).1
      (he (mk (SSet.opObjEquiv.symm z)))⟩
  rw [funext hconst] at h₁
  obtain ⟨e, he⟩ := h₁
  -- Go back along the isomorphism between the two categories of diagrams.
  have : (mapHomotopyCategory Φ.hom).IsEquivalence :=
    (Cat.equivOfIso (SSet.hoFunctor.mapIso Φ)).isEquivalence_functor
  obtain ⟨e, rfl⟩ := (mapHomotopyCategory Φ.hom).map_surjective
    (X := mk (SSet.opObjEquiv.symm F))
    (Y := mk (SSet.opObjEquiv.symm ((constantDiagrams intNerve C).app (op ⦋0⦌) x))) e
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom e
  obtain ⟨e, rfl⟩ := opEdge_surjective (C := (ihom intNerve.{u}).obj C)
    (x := (constantDiagrams intNerve C).app (op ⦋0⦌) x) (y := F) e
  refine ⟨e, fun z ↦ (bijective_opEdge_comp_iff e).1 ?_⟩
  refine (Function.Bijective.of_comp_iff' (f := (mapHomotopyCategory Φ.hom).map)
    ⟨(mapHomotopyCategory Φ.hom).map_injective, (mapHomotopyCategory Φ.hom).map_surjective⟩ _).1 ?_
  have : (mapHomotopyCategory Φ.hom).map ∘ (fun φ : mk (SSet.opObjEquiv.symm
      ((constantDiagrams intNerve C).app (op ⦋0⦌) x)) ⟶ mk (SSet.opObjEquiv.symm
        ((constantDiagrams intNerve C).app (op ⦋0⦌) z)) ↦ homMk (opEdge e) ≫ φ) =
      (fun φ ↦ (mapHomotopyCategory Φ.hom).map (homMk (opEdge e)) ≫ φ) ∘
        (mapHomotopyCategory Φ.hom).map :=
    funext fun φ ↦ (mapHomotopyCategory Φ.hom).map_comp _ _
  rw [this]
  exact (he z).comp
    ⟨(mapHomotopyCategory Φ.hom).map_injective, (mapHomotopyCategory Φ.hom).map_surjective⟩

/-- Let `(P, Q)` be a t-structure on a stable quasicategory `C` that has countable products, and
assume that `P` is closed under countable products. Each diagram `F : ℤ ⟶ C` has a limit `x`: there
is a map `e` from the constant diagram on `x` to `F`, and composition with `e` is a bijection from
the maps from the constant diagram on `z` to the one on `x` to the maps from the constant diagram on
`z` to `F`. The object `x` is in `P[-1]` if there is an `N` such that `F m` is in `P` for all
`m ≤ N`. -/
theorem IsTStructure.exists_edge_constantDiagrams (hC : IsStable C) (h : IsTStructure P Q)
    (hp : ∀ (J : Type u) [Countable J] (q : (SimplicialObject.const (Type u)).obj J ⟶ C),
      ∃ p : simplicialJoin (Δ[0] : SSet.{u}) ((SimplicialObject.const (Type u)).obj J) ⟶ C,
        IsLimitDiagram p ∧ simplicialJoinInr _ _ ≫ p = q)
    (hP : ∀ (J : Type u) [Countable J]
      (p : simplicialJoin (Δ[0] : SSet.{u}) ((SimplicialObject.const (Type u)).obj J) ⟶ C),
      IsLimitDiagram p → SSet.Subcomplex.range (simplicialJoinInr _ _ ≫ p) ≤ fullSubcategory C P →
        SSet.Subcomplex.range p ≤ fullSubcategory C P)
    (F : ((ihom intNerve.{u}).obj C) _⦋0⦌) :
    ∃ (x : C _⦋0⦌) (e : Edge ((constantDiagrams intNerve C).app (Opposite.op ⦋0⦌) x) F),
      (∀ z : C _⦋0⦌, Function.Bijective fun φ :
        mk ((constantDiagrams intNerve C).app (Opposite.op ⦋0⦌) z) ⟶
          mk ((constantDiagrams intNerve C).app (Opposite.op ⦋0⦌) x) ↦ φ ≫ homMk e) ∧
      ∀ N : ℤ, (∀ m, m ≤ N → P (mk (towerValue F m))) → shift P (-1) (mk x) := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨c, hcG, hc, hN⟩ := (IsTStructure.op hC h).exists_isColimitDiagram_intNerve
    (isStable_op_iff.2 hC) (exists_isColimitDiagram_op hp hP)
      ((SSet.functionSpaceVertexEquiv intNerve C.op).symm
        ((reflectedDiagramIso C).hom.app (Opposite.op ⦋0⦌) (SSet.opObjEquiv.symm F)))
  obtain ⟨x, hx⟩ := SSet.opObjEquiv.symm.surjective (rightConePoint c)
  obtain ⟨e, he⟩ := exists_edge_of_isColimitDiagram F
    (((Equiv.eq_symm_apply _).1 hcG)) hc hx
  refine ⟨x, e, he, fun N hF ↦ ?_⟩
  have := hN (-N) fun m hm ↦ ?_
  · rw [← hx, shift_oppositeObjectProperty hC h.1, oppositeObjectProperty_mk] at this
    exact this
  · have := hF (-m) (by omega)
    rw [← oppositeObjectProperty_mk P, ← towerValue_reflectedDiagramIso] at this
    exact this

end HigherAlgebra.Stable
