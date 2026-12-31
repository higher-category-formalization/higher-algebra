module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
-- `import all` unfolds `homotopyHomPrecompose` and `homotopyHomPostcompose`, which are not exposed,
-- to use `homotopyEnrichment_cylinder_naturality`.
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter6.GeometricMorphismDuality

/-!
# Natural transformations and mapping spaces

Let `η` be a natural transformation from `f` to `g`, where `f` and `g` are functors from `A` to a
quasicategory `M`. For objects `x` and `y` of `A` the two maps from `Map(x, y)` to `Map(f x, g y)`,
given by `f` and `η y` and by `g` and `η x`, agree. So if composition with `η y` is an equivalence
on the maps from `f x`, and composition with `η x` is an equivalence on the maps to `g y`, then `g`
is fully faithful as soon as `f` is.

The composition with `η y` on the maps from `f x` is the composition with the opposite of `η y` on
the maps to `f x` in the opposite quasicategory. We therefore apply the naturality to the opposite
transformation.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.LocalEquivalences (nativePrecomposition
  isIso_nativePrecomposition_iff_representedEdge)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet (Edge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {A M : SSet.{u}}

local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

/-- In a commutative square with three invertible sides the first map is invertible. -/
private theorem isIso_first {C : Type*} [Category C] {X Y Z T : C} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ T} {d : T ⟶ Z} (e : a ≫ b = c ≫ d) (hb : IsIso b) (hc : IsIso c) (hd : IsIso d) :
    IsIso a := by
  rw [← isIso_comp_right_iff a b, e]
  infer_instance

/-- In a commutative square with three invertible sides the last map is invertible. -/
private theorem isIso_last {C : Type*} [Category C] {X Y Z T : C} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ T} {d : T ⟶ Z} (e : a ≫ b = c ≫ d) (ha : IsIso a) (hb : IsIso b) (hc : IsIso c) :
    IsIso d := by
  rw [← isIso_comp_left_iff c d, ← e]
  infer_instance

/-- The opposite of a transformation, as a cylinder from `gᵒᵖ` to `fᵒᵖ`. -/
private def oppositeCylinder (W : A ⊗ (Δ[1] : SSet.{u}) ⟶ M) : A.op ⊗ (Δ[1] : SSet.{u}) ⟶ M.op :=
  A.op ◁ (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ (opTensorIso A Δ[1]).inv ≫ SSet.opFunctor.map W

private theorem lift_oppositeCylinder {f : A ⟶ M} (W : A ⊗ (Δ[1] : SSet.{u}) ⟶ M) (i j : Fin 2)
    (hij : j = i.rev) (h : lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ W = f) :
    lift (𝟙 A.op) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ oppositeCylinder W =
      SSet.opFunctor.map f := by
  subst h
  rw [oppositeCylinder, SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ SSet.opFunctor.map W) ?_
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine Prod.ext rfl ?_
  apply SSet.stdSimplex.ext
  intro k
  subst hij
  rfl

private theorem lift_const_oppositeCylinder (W : A ⊗ (Δ[1] : SSet.{u}) ⟶ M) (x : A _⦋0⦌)
    {a b : M _⦋0⦌} (e : Edge a b)
    (h : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ W = SSet.yonedaEquiv.symm e.edge) :
    lift (SSet.const (SSet.opObjEquiv.symm x)) (𝟙 (Δ[1] : SSet.{u})) ≫ oppositeCylinder W =
      SSet.yonedaEquiv.symm (opEdge e).edge := by
  apply SSet.yonedaEquiv.injective
  have hW : SSet.yonedaEquiv.symm (opEdge e).edge =
      (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (SSet.yonedaEquiv.symm e.edge) := by
    apply SSet.yonedaEquiv.injective
    rw [LeanFormalizations.Quasicategories.yonedaEquiv_map_op, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, opEdge_edge]
  rw [hW, ← h, SSet.opFunctor.map_comp]
  rfl

private theorem isIso_homotopyHomPrecompose [M.Quasicategory] {a b : M _⦋0⦌} (e : Edge a b)
    (z : M _⦋0⦌) (h : IsIso (nativePrecomposition z (SSet.yonedaEquiv.symm e.edge))) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e) (vtx M z)) :=
  (isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose e z).1
    ((isIso_nativePrecomposition_iff_representedEdge z _).1 h)

/-- Let `η` be a natural transformation from `f` to `g`. Suppose that for all `x` and `y`
composition with `η x` is an equivalence on the maps to `g y`, and composition with `η y` is an
equivalence on the maps from `f x`; the second condition is stated in the opposite quasicategory.
If `f` is fully faithful, then `g` is fully faithful. -/
theorem isFullyFaithful_of_homotopy [M.Quasicategory] {f g : A ⟶ M} (η : SSet.Homotopy f g)
    (h : ∀ x y : A _⦋0⦌, IsIso (nativePrecomposition (g.app (op ⦋0⦌) y)
      (SSet.yonedaEquiv.symm (homEdge η x).edge)))
    (h' : letI : M.op.Quasicategory := quasicategory_op
      ∀ x y : A _⦋0⦌, IsIso (nativePrecomposition (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x))
        (SSet.yonedaEquiv.symm (opEdge (homEdge η y)).edge)))
    (hf : SimplicialMap.IsFullyFaithful f) : SimplicialMap.IsFullyFaithful g := by
  let : M.op.Quasicategory := quasicategory_op
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hf ⊢
  intro x y
  have hfxy : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := hf x y
  change IsIso (homotopyHomMap g (x := x) (y := y) rfl rfl)
  have nf := geometricHomOppositeIso_naturality f x y
  have ng := geometricHomOppositeIso_naturality g x y
  have key := homotopyEnrichment_cylinder_naturality (oppositeCylinder η.h) (SSet.opFunctor.map g)
    (SSet.opFunctor.map f) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
    (lift_oppositeCylinder _ 0 1 rfl η.h₁) (lift_oppositeCylinder _ 1 0 rfl η.h₀)
    (opEdge (homEdge η y)) (opEdge (homEdge η x))
    (lift_const_oppositeCylinder _ y _ (homEdge_yoneda η y).symm)
    (lift_const_oppositeCylinder _ x _ (homEdge_yoneda η x).symm)
  have hp := geometricHomOppositeIso_postcompose (c := g.app (op ⦋0⦌) y)
    (homotopyEnrichmentEdge (opEdge (homEdge η x)))
  rw [geometricHomOppositeIso_edge] at hp
  have h₁ := isIso_first hp (Iso.isIso_hom _) (Iso.isIso_hom _)
    (isIso_homotopyHomPrecompose (homEdge η x) _ (h x y))
  have h₂ := isIso_homotopyHomPrecompose (opEdge (homEdge η y)) _ (h' x y)
  have h₃ := isIso_first nf (Iso.isIso_hom _) (Iso.isIso_hom _) hfxy
  exact isIso_last ng (isIso_first key h₁ h₃ h₂) (Iso.isIso_hom _) (Iso.isIso_hom _)

end HigherAlgebra.Quasicategories
