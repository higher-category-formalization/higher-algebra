module

public import HigherAlgebra.Operad.Cartesian.SubsetDiagramObjects
public import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Product diagrams on chosen subsets

Let `q : E ⟶ N(Fin∗)` with `ev` classify diagrams on chosen subsets in a quasicategory `D`. An
object of `E` over `N` is a diagram that sends subsets of `N` to objects of `D`. The property
`productObjects ev` says that the value at each subset `S` is the product of the values at the
elements of `S`. We show that this property is preserved along all coCartesian edges. Hence the full
subcategory on it is again a coCartesian fibration, and coCartesian edges can be tested in `E`.

For a map `f : O ⟶ E` over `N(Fin∗)` with corresponding diagram `F`, we translate properties of `f`
into properties of `F`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherAlgebra.FinitePointed.ChosenSubset hiding lift
open HigherAlgebra.Quasicategories (yonedaEquiv_symm_edge_map)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge fullSubcategory
  nerveEdge)
open scoped Simplicial

universe u

noncomputable section

namespace HigherAlgebra.Operad

variable {D E O : SSet.{u}} {q : E ⟶ FinitePointed.nerve.{u}}
  {ev : pullback q (nerveMap projection.{u}) ⟶ D} {r : O ⟶ FinitePointed.nerve.{u}} {f : O ⟶ E}

/-- The image of an edge over `α` lies over `α`. -/
theorem _root_.HigherAlgebra.Quasicategory.EdgeOver.map_of_comp_eq (hf : f ≫ q = r)
    {x y : O _⦋0⦌} {e : Edge x y} {M N : FinitePointed.{u}} {α : M ⟶ N}
    (h : EdgeOver r e α) : EdgeOver q (e.map f) α := by
  subst hf
  exact h

variable [D.Quasicategory]

/-- An object of `E` has product values if its value at every subset is the product of the values at
the elements of the subset. -/
def productObjects (ev : pullback q (nerveMap projection.{u}) ⟶ D) :
    ObjectProperty E.HomotopyCategory := fun w ↦
  ∀ (A : ChosenSubset.{u})
    (h : q.app (op ⦋0⦌) (HomotopyCategory.objEquiv w) =
      ComposableArrows.mk₀ (projection.obj A)),
    IsProductAt ev (HomotopyCategory.objEquiv w) A h

omit [D.Quasicategory] in
private theorem subsetPairsMap_app_pullbackVertex (hf : f ≫ q = r) {x : O _⦋0⦌}
    {A : ChosenSubset.{u}} (h : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (projection.obj A))
    (h' : q.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = ComposableArrows.mk₀ (projection.obj A)) :
    (subsetPairsMap f hf).app (op ⦋0⦌) (pullbackVertex x A h) =
      pullbackVertex (f.app (op ⦋0⦌) x) A h' := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_pullbackVertex,
    yonedaEquiv_symm_pullbackVertex, lift_comp_subsetPairsMap]
  simp only [SSet.const_comp]

omit [D.Quasicategory] in
/-- The map between base changes sends the pair of an edge `e` and a map `g` to the pair of the
image of `e` and `g`. -/
theorem symm_pullbackEdge_comp_subsetPairsMap (hf : f ≫ q = r) {x y : O _⦋0⦌} (e : Edge x y)
    {A B : ChosenSubset.{u}} (g : A ⟶ B) (h : EdgeOver r e (projection.map g)) :
    SSet.yonedaEquiv.symm (pullbackEdge e g h).edge ≫ subsetPairsMap f hf =
      SSet.yonedaEquiv.symm (pullbackEdge (e.map f) g (h.map_of_comp_eq hf)).edge := by
  rw [yonedaEquiv_symm_pullbackEdge, yonedaEquiv_symm_pullbackEdge, lift_comp_subsetPairsMap]
  simp only [yonedaEquiv_symm_edge_map]

/-- The morphism of a diagram at an edge of `O` is the value of the universal diagram at the image
of the edge. -/
theorem isIso_pullbackArrow_subsetPairsMap_iff (hf : f ≫ q = r) {x y : O _⦋0⦌} (e : Edge x y)
    {A B : ChosenSubset.{u}} (g : A ⟶ B) (h : EdgeOver r e (projection.map g)) :
    IsIso (pullbackArrow (subsetPairsMap f hf ≫ ev) e g h) ↔
      IsIso (pullbackArrow ev (e.map f) g (h.map_of_comp_eq hf)) := by
  rw [← isEquivalenceEdge_pullbackEdge_iff, ← isEquivalenceEdge_pullbackEdge_iff,
    ← symm_pullbackEdge_comp_subsetPairsMap hf, Category.assoc]

/-- The diagram of `f` has product values at `x` if and only if the object `f x` does. -/
theorem isProductAt_subsetPairsMap_iff (hf : f ≫ q = r) (x : O _⦋0⦌) (A : ChosenSubset.{u})
    (h : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (projection.obj A))
    (h' : q.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = ComposableArrows.mk₀ (projection.obj A)) :
    IsProductAt (subsetPairsMap f hf ≫ ev) x A h ↔ IsProductAt ev (f.app (op ⦋0⦌) x) A h' := by
  refine (isProductCone_iff_exhibitsProduct _).symm.trans
    (Iff.trans ?_ (isProductCone_iff_exhibitsProduct _))
  refine Eq.to_iff (congrArg₂ IsProductCone ?_ (funext fun j ↦ ?_))
  · exact congrArg (ev.app _) (subsetPairsMap_app_pullbackVertex hf h h')
  · have hid (e : Edge (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) x)) (he : (Edge.id x).map f = e)
        (h₁ : EdgeOver q e (projection.map (toSingleton A j))) :
        SSet.yonedaEquiv.symm (pullbackEdge (Edge.id x) (toSingleton A j) (EdgeOver.id h)).edge ≫
            subsetPairsMap f hf =
          SSet.yonedaEquiv.symm (pullbackEdge e (toSingleton A j) h₁).edge := by
      subst he
      exact symm_pullbackEdge_comp_subsetPairsMap hf _ _ (EdgeOver.id h)
    rw [yonedaEquiv_symm_edge_map, yonedaEquiv_symm_edge_map]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ev) (hid (Edge.id _) (Edge.map_id _ _) (EdgeOver.id h')))

/-- The diagram of `f` is a product family if and only if all values of `f` have product values. -/
theorem isProductFamily_subsetPairsMap_iff (hf : f ≫ q = r) :
    IsProductFamily (subsetPairsMap f hf ≫ ev) ↔
      ∀ x : O _⦋0⦌, productObjects ev (HomotopyCategory.mk (f.app (op ⦋0⦌) x)) := by
  subst hf
  exact forall₃_congr fun x A h ↦ isProductAt_subsetPairsMap_iff rfl x A h h

omit [D.Quasicategory] in
/-- A degenerate edge over `N` agrees with the edge from a subset of `N` to one of its elements. -/
theorem const_comp_eq_nerveEdge_toSingleton {x : E _⦋0⦌} {N : FinitePointed.{u}}
    (hN : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N) (S : Set (ULift.{u} (Fin N.arity))) (j : S) :
    (SSet.const x : (Δ[1] : SSet.{u}) ⟶ E) ≫ q =
      nerveEdge (toSingleton (ChosenSubset.mk N S) j) ≫ nerveMap projection :=
  (congrArg (· ≫ q) (HigherToposTheory.yonedaEquiv_symm_id_edge x)).symm.trans
    (((symm_edge_comp_eq_nerveEdge_iff _ _).2 (EdgeOver.id hN)).trans
      (nerveEdge_comp_nerveMap projection (toSingleton (ChosenSubset.mk N S) j)).symm)

/-- The object `w` has product values if and only if, for the finite pointed set `N` below `w` and
every subset `S`, the values at the pairs `(w, {j})` with `j ∈ S` form a product cone with the value
at `(w, S)`. -/
theorem productObjects_iff (w : E.HomotopyCategory) {N : FinitePointed.{u}}
    (hN : q.app (op ⦋0⦌) (HomotopyCategory.objEquiv w) = ComposableArrows.mk₀ N) :
    productObjects ev w ↔ ∀ S : Set (ULift.{u} (Fin N.arity)),
      IsProductCone
        (ev.app (op ⦋0⦌) (pullbackVertex (HomotopyCategory.objEquiv w) (ChosenSubset.mk N S) hN))
        fun j : S ↦ pullback.lift (SSet.const (HomotopyCategory.objEquiv w))
          (nerveEdge (toSingleton (ChosenSubset.mk N S) j))
          (const_comp_eq_nerveEdge_toSingleton hN S j) ≫ ev := by
  have hid : (SSet.const (HomotopyCategory.objEquiv w) : (Δ[1] : SSet.{u}) ⟶ E) =
      SSet.yonedaEquiv.symm (Edge.id (HomotopyCategory.objEquiv w)).edge :=
    (HigherToposTheory.yonedaEquiv_symm_id_edge _).symm
  have key (S : Set (ULift.{u} (Fin N.arity))) :
      IsProductAt ev (HomotopyCategory.objEquiv w) (ChosenSubset.mk N S) hN ↔ IsProductCone
        (ev.app (op ⦋0⦌) (pullbackVertex (HomotopyCategory.objEquiv w) (ChosenSubset.mk N S) hN))
        fun j : S ↦ pullback.lift (SSet.const (HomotopyCategory.objEquiv w))
          (nerveEdge (toSingleton (ChosenSubset.mk N S) j))
          (const_comp_eq_nerveEdge_toSingleton hN S j) ≫ ev := by
    refine (isProductCone_iff_exhibitsProduct _).symm.trans
      (Eq.to_iff (congrArg (IsProductCone _) (funext fun j ↦ ?_)))
    rw [yonedaEquiv_symm_edge_map]
    refine congrArg (· ≫ ev) ((yonedaEquiv_symm_pullbackEdge _ _ _).trans ?_)
    exact (pullback.hom_ext (by simp only [pullback.lift_fst, hid])
      (by simp only [pullback.lift_snd]))
  refine ⟨fun H S ↦ (key S).1 (H (ChosenSubset.mk N S) hN), fun H A h ↦ ?_⟩
  obtain ⟨M, S⟩ := A
  obtain rfl : N = M := congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0)
    (hN.symm.trans h)
  exact (key S).2 (H S)

/-- The property to have product values is preserved along coCartesian edges. -/
theorem IsSubsetDiagramObject.productObjects_of_isCocartesianEdge (h : IsSubsetDiagramObject q ev)
    {x y : E _⦋0⦌} (e : Edge x y) (he : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge))
    (hx : productObjects ev (HomotopyCategory.mk x)) :
    productObjects ev (HomotopyCategory.mk y) := by
  intro B hB
  obtain ⟨M, hM⟩ : ∃ M, q.app (op ⦋0⦌) x = ComposableArrows.mk₀ M :=
    ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
  obtain ⟨α, hα⟩ := exists_edgeOver (p := q) e hM hB
  exact isProductAt_target (ChosenSubset.lift B α) hα (fun S ↦ hx (ChosenSubset.mk M S) hM)
    ((h.isCocartesianEdge_iff hα).1 he)

/-- The objects with product values form a coCartesian fibration. -/
theorem IsSubsetDiagramObject.isCocartesianFibration_productObjects
    (h : IsSubsetDiagramObject q ev) :
    IsCocartesianFibration ((fullSubcategory E (productObjects ev)).ι ≫ q) :=
  isCocartesianFibration_fullSubcategory_ι_comp h.isCocartesianFibration
    h.productObjects_of_isCocartesianEdge

/-- An object that classifies diagrams on chosen subsets in a quasicategory is a quasicategory. -/
theorem IsSubsetDiagramObject.quasicategory (h : IsSubsetDiagramObject q ev) : E.Quasicategory :=
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1
    h.isCocartesianFibration).1
  (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).1 this

/-- An edge between objects with product values is coCartesian if and only if it is coCartesian
in `E`. -/
theorem IsSubsetDiagramObject.isCocartesianEdge_productObjects_iff [E.Quasicategory]
    (h : IsSubsetDiagramObject q ev)
    (e : (Δ[1] : SSet.{u}) ⟶ fullSubcategory E (productObjects ev)) :
    IsCocartesianEdge ((fullSubcategory E (productObjects ev)).ι ≫ q) e ↔
      IsCocartesianEdge q (e ≫ (fullSubcategory E (productObjects ev)).ι) := by
  have := isCocartesianEdge_fullSubcategory_ι_comp_iff_of_isCocartesianFibration
    h.isCocartesianFibration h.productObjects_of_isCocartesianEdge
    (e := Edge.mk' (SSet.yonedaEquiv e))
  rwa [yonedaEquiv_symm_edge_map, Edge.mk'_edge, Equiv.symm_apply_apply] at this

/-- The map `f` sends coCartesian edges over maps with the property `W` to coCartesian edges if and
only if its diagram inverts them. -/
theorem IsSubsetDiagramObject.invertsOver_iff (h : IsSubsetDiagramObject q ev) (hf : f ≫ q = r)
    (W : ∀ ⦃M N : FinitePointed.{u}⦄, (M ⟶ N) → Prop) :
    InvertsOver (subsetPairsMap f hf ≫ ev) W ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ O, (∃ (M N : FinitePointed.{u}) (α : M ⟶ N),
        e ≫ r = nerveEdge α ∧ W α) → IsCocartesianEdge r e → IsCocartesianEdge q (e ≫ f) := by
  constructor
  · rintro H e ⟨M, N, α, hα, hW⟩ he
    obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
    have hα' : EdgeOver r (Edge.mk' e) α := (symm_edge_comp_eq_nerveEdge_iff _ _).1 hα
    have := (h.isCocartesianEdge_iff (hα'.map_of_comp_eq hf)).2 fun T ↦
      (isIso_pullbackArrow_subsetPairsMap_iff hf _ _ hα').1
        (H _ (ChosenSubset.lift (ChosenSubset.mk N T) α) hα' hW (isInverseImageMap_lift _ _) he)
    rwa [yonedaEquiv_symm_edge_map] at this
  · intro H x y e A B g hg hW hi he
    revert hg hW
    refine IsInverseImageMap.induction (motive := fun A g ↦ ∀ hg : EdgeOver r e (projection.map g),
      W g.1 → IsIso (pullbackArrow (subsetPairsMap f hf ≫ ev) e g hg)) (fun M α hg hW ↦ ?_) hi
    refine (isIso_pullbackArrow_subsetPairsMap_iff hf _ _ hg).2 ?_
    refine (h.isCocartesianEdge_iff (hg.map_of_comp_eq hf)).1 ?_ B.2
    rw [yonedaEquiv_symm_edge_map]
    exact H _ ⟨_, _, _, (symm_edge_comp_eq_nerveEdge_iff _ _).2 hg, hW⟩ he

end HigherAlgebra.Operad
