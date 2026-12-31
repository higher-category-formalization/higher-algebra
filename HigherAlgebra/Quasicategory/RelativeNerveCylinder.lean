module

public import HigherAlgebra.Quasicategory.EdgeTransport
import HigherToposTheory.Chapter3.RelativeNerveCocartesian

/-!
# Transport in a relative nerve

Let `F` be a functor from a category `C` to simplicial sets. The fibers of its relative nerve
`relativeNerve F ⟶ N(C)` are the values of `F`. Let `f : a ⟶ b` be a morphism of `C`. We define a
map `relativeNerveCylinder F f` from `F(a) × Δ[1]` to the relative nerve. It is a homotopy over `f`
from the inclusion of `F(a)` to the map `F(f)` followed by the inclusion of `F(b)`.

If the values of `F` are quasicategories, this homotopy is a coCartesian edge at each vertex of
`F(a)`. So `F(f)` is a transport along `f` between the fibers of the relative nerve
(`isEdgeTransport_relativeNerveProjection`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherToposTheory HigherToposTheory.RelativeNerve
open Limits MonoidalCategory Opposite SSet
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) {a b : C} (f : a ⟶ b)

/-- The maps from the value at `a` to the values at the vertices of the edge `f`. -/
private def valueMap (i : Fin 2) : F.obj a ⟶ F.obj ((ComposableArrows.mk₁ f).obj i) :=
  F.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le i)))

private theorem valueMap_comp {i j : Fin 2} (h : i ≤ j) :
    valueMap F f i ≫ F.map ((ComposableArrows.mk₁ f).map (homOfLE h)) = valueMap F f j := by
  rw [valueMap, valueMap, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The simplex of the relative nerve given by a simplex `x` of `F(a)` and a simplex `s` of the
interval. It lies over the image of `s` under the edge `f`. Its values are the images of `x`. -/
private def cylinderSimplex {d : SimplexCategory} (x : (F.obj a).obj (op d))
    (s : (Δ[1] : SSet.{u}).obj (op d)) : Simplex F d.len where
  base := (nerve C).map (stdSimplex.objEquiv s).op (ComposableArrows.mk₁ f)
  value j := SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
    SSet.yonedaEquiv.symm x ≫ valueMap F f ((stdSimplex.objEquiv s).toOrderHom j)
  compatible {i j} h := by
    rw [← Category.assoc, ← Functor.map_comp, prefixInclusion_comp]
    simp only [Category.assoc]
    exact congrArg (fun g ↦ _ ≫ _ ≫ g)
      (valueMap_comp F f ((stdSimplex.objEquiv s).toOrderHom.monotone h)).symm

/-- The homotopy in the relative nerve of `F` from the inclusion of `F(a)` to the map `F(f)`
followed by the inclusion of `F(b)`. -/
def relativeNerveCylinder : F.obj a ⊗ (Δ[1] : SSet.{u}) ⟶ relativeNerve F where
  app d := ↾fun w ↦ cylinderSimplex F f (d := d.unop) w.1 w.2
  naturality {d e} g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨v, s⟩
    change cylinderSimplex F f (d := e.unop) ((F.obj a).map g v) ((Δ[1] : SSet.{u}).map g s) =
      (cylinderSimplex F f (d := d.unop) v s).restrict g.unop
    refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    let c := valueMap F f ((stdSimplex.objEquiv s).toOrderHom (g.unop.toOrderHom j))
    change SSet.stdSimplex.map (prefixInclusion _) ≫ SSet.yonedaEquiv.symm ((F.obj a).map g v) ≫ c =
      SSet.stdSimplex.map (prefixRestriction g.unop j) ≫ SSet.stdSimplex.map (prefixInclusion _) ≫
        SSet.yonedaEquiv.symm v ≫ c
    have h : SSet.yonedaEquiv.symm ((F.obj a).map g v) =
        SSet.stdSimplex.map g.unop ≫ SSet.yonedaEquiv.symm v :=
      (SSet.yonedaEquiv_symm_naturality_left g.unop v).symm
    rw [h, Category.assoc, ← Category.assoc, ← Category.assoc (SSet.stdSimplex.map _),
      ← Functor.map_comp, ← Functor.map_comp, prefixRestriction_comp_inclusion]

/-- The homotopy lies over the edge `f`. -/
theorem relativeNerveCylinder_comp_projection :
    relativeNerveCylinder F f ≫ relativeNerveProjection F =
      snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) := by
  apply NatTrans.ext
  funext d
  ext ⟨v, s⟩
  rfl

/-- The simplices of the homotopy over a vertex of the interval. -/
private theorem cylinderSimplex_const {d : SimplexCategory} (x : (F.obj a).obj (op d))
    (s : (Δ[1] : SSet.{u}).obj (op d)) (i : Fin 2)
    (hs : ∀ j, (stdSimplex.objEquiv s).toOrderHom j = i) :
    cylinderSimplex F f x s = constantBaseSimplex F ((ComposableArrows.mk₁ f).obj i) d
      ((valueMap F f i).app _ x) := by
  obtain ⟨σ, rfl⟩ := stdSimplex.objEquiv.{u}.symm.surjective s
  obtain rfl : σ = SimplexCategory.const d ⦋1⦌ i := by
    ext j : 3
    exact (congrArg (fun t : d ⟶ ⦋1⦌ ↦ t.toOrderHom j)
      (Equiv.apply_symm_apply stdSimplex.objEquiv.{u} σ)).symm.trans (hs j)
  refine Simplex.ext_value ?_ fun j ↦ heq_of_eq ?_
  · refine ComposableArrows.ext (fun _ ↦ rfl) fun j hj ↦ ?_
    refine Eq.trans ((ComposableArrows.mk₁ f).map_id i) ?_
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  · change _ ≫ SSet.yonedaEquiv.symm x ≫ valueMap F f i =
      _ ≫ SSet.yonedaEquiv.symm ((valueMap F f i).app _ x)
    rw [SSet.yonedaEquiv_symm_comp]

/-- The homotopy starts at the inclusion of `F(a)`. -/
theorem ι₀_comp_relativeNerveCylinder :
    ι₀ ≫ relativeNerveCylinder F f = relativeNerveFiberInclusion F a := by
  apply NatTrans.ext
  funext d
  ext v
  refine (cylinderSimplex_const F f (d := d.unop) v _ 0 fun j ↦ rfl).trans ?_
  exact congrArg (constantBaseSimplex F a d.unop)
    (congrArg (fun g : F.obj a ⟶ F.obj a ↦ g.app d v) (F.map_id a))

/-- The homotopy ends at the map `F(f)` followed by the inclusion of `F(b)`. -/
theorem ι₁_comp_relativeNerveCylinder :
    ι₁ ≫ relativeNerveCylinder F f = F.map f ≫ relativeNerveFiberInclusion F b := by
  apply NatTrans.ext
  funext d
  ext v
  exact cylinderSimplex_const F f (d := d.unop) v _ 1 fun j ↦ rfl

/-- If the values of `F` are quasicategories, the homotopy is a coCartesian edge at each vertex. -/
theorem isCocartesianEdge_relativeNerveCylinder (hF : ∀ c, (F.obj c).Quasicategory)
    (x : (F.obj a) _⦋0⦌) : IsCocartesianEdge (relativeNerveProjection F)
      (lift (SSet.const x) (𝟙 _) ≫ relativeNerveCylinder F f) := by
  apply isCocartesianEdge_of_isEquivalenceInTarget hF
  -- the edge in `F(b)` that belongs to the homotopy at `x` is degenerate
  have h : edgeTargetValue (lift (SSet.const x) (𝟙 _) ≫ relativeNerveCylinder F f) =
      SSet.const ((valueMap F f 1).app _ x) := by
    change SSet.stdSimplex.map (prefixInclusion _) ≫ SSet.yonedaEquiv.symm
      ((SSet.const x : (Δ[1] : SSet.{u}) ⟶ _).app _ (stdSimplex.objEquiv.symm (𝟙 _))) ≫
        valueMap F f 1 = _
    have h : SSet.yonedaEquiv.symm ((SSet.const x : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (𝟙 _))) = SSet.const x := (Equiv.symm_apply_eq _).2 rfl
    rw [h, SSet.const_comp, SSet.comp_const]
  refine ⟨(Edge.InvStruct.invStructId ((valueMap F f 1).app _ x)).ofEq ?_⟩
  rw [h]
  exact congrArg (fun t : ⦋1⦌ ⟶ ⦋0⦌ ↦ (F.obj _).map t.op ((valueMap F f 1).app _ x))
    (Subsingleton.elim _ _)

/-- **Transport in a relative nerve.** If the values of `F` are quasicategories, the map `F(f)`
between the fibers of the relative nerve is a transport along `f`. -/
theorem isEdgeTransport_relativeNerveProjection (hF : ∀ c, (F.obj c).Quasicategory) :
    IsEdgeTransport (relativeNerveProjection F) (nerve.edgeMk f)
      ((relativeNerveFiberIso F a).hom ≫ F.map f ≫ (relativeNerveFiberIso F b).inv)
      ((relativeNerveFiberIso F a).hom ▷ _ ≫ relativeNerveCylinder F f) := by
  have h (c : C) : (relativeNerveFiberIso F c).inv ≫ pullback.fst _ _ =
    relativeNerveFiberInclusion F c := (isPullback_relativeNerveFiber F c).isoPullback_hom_fst
  refine ⟨?_, ?_, ?_, fun c ↦ ?_⟩
  · rw [SSet.ι₀_comp_assoc, ι₀_comp_relativeNerveCylinder, ← h, Iso.hom_inv_id_assoc]
  · rw [SSet.ι₁_comp_assoc, ι₁_comp_relativeNerveCylinder, ← h]
    simp only [Category.assoc]
  · rw [Category.assoc, relativeNerveCylinder_comp_projection, whiskerRight_snd_assoc]
    rfl
  · rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    exact isCocartesianEdge_relativeNerveCylinder F f hF _

end HigherAlgebra.Quasicategory
