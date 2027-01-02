module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.ActiveComparison
public import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Monoidal.RelativeTensorFunctor.ConcatenationColimits
import HigherAlgebra.Quasicategory.NerveCommaObject
import LeanFormalizations.Quasicategories.CocartesianComposition

/-!
# Cones of a map from the tensor correspondence

The tensor correspondence is the restriction of the tensor ∞-operad along the edge which omits the
middle bimodule index. A map from the correspondence to an ∞-operad has a cone for each active
object in degree one. The index of the cone consists of the active maps from objects in degree two.
We show that the cones of equivalent maps satisfy the same operadic colimit condition, and that the
maps in question restrict to maps of ∞-operads on the two ends.
-/

public section

open CategoryTheory HigherAlgebra.Monoidal.RelativeTensorFunctor Limits Opposite SSet
open HigherAlgebra.FinitePointed (IsInert)
open HigherToposTheory (AreHomotopic IsCofinal IsWeaklyContractible nerveEdge nerveVertex
  simplicialOvercategory simplicialOvercategoryHomEquiv)
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinBifunctor simplicialJoinInl)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad.RelativeTensorCriterion

noncomputable section

variable (Tens : Type u) [SmallCategory Tens]
  (eObj : Tens ≃ TensObj.{u})
  (eHom : ∀ x y : Tens, (x ⟶ y) ≃ TensHom (eObj x) (eObj y))
  (hid : ∀ x : Tens, (eHom x x (𝟙 x)).1 = ((𝟙 (eObj x).1, fun a b ↦ a = b), 𝟙 ⦋(eObj x).2.1⦌))
  (hcomp : ∀ {x y z : Tens} (f : x ⟶ y) (g : y ⟶ z),
    (eHom x z (f ≫ g)).1 =
      (((eHom x y f).1.1.1 ≫ (eHom y z g).1.1.1,
        fun a b ↦ ∃ p q, (eHom x y f).1.1.1.toFun (some a) = some p ∧
          (eHom x y f).1.1.1.toFun (some b) = some q ∧
          (eHom y z g).1.1.2 p q ∧ (p = q → (eHom x y f).1.1.2 a b)),
       (eHom y z g).1.2 ≫ (eHom x y f).1.2))

/-- The tensor correspondence: the restriction of the tensor ∞-operad along the edge which omits
the middle index. -/
abbrev Correspondence : SSet.{u} :=
  pullback (nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up))
    (nerveEdge (AsSmall.up.map d1Map.op))

/-- The projection of the tensor correspondence to the 1-simplex. -/
abbrev toInterval : Correspondence Tens eObj eHom hid hcomp ⟶ Δ[1] :=
  pullback.snd _ _

/-- The projection of the tensor correspondence to the category of finite pointed sets. -/
abbrev toFinitePointed :
    Correspondence Tens eObj eHom hid hcomp ⟶ FinitePointed.nerve.{u} :=
  pullback.fst _ _ ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp)

/-- The inclusion of an end of the tensor correspondence. -/
abbrev endInclusion (v : Fin 2) :
    pullback (toInterval Tens eObj eHom hid hcomp)
      (SSet.const (stdSimplex.objMk (OrderHom.const _ v)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶
        Correspondence Tens eObj eHom hid hcomp :=
  pullback.fst _ _

/-- The active vertex of the tensor correspondence in degree one which is given by a unary object
with the two indices `c₀` and `c₁`. -/
def unaryVertex (c₀ c₁ : Fin 2) (hc : c₀ ≤ c₁) :
    (activeSubcomplex (toFinitePointed Tens eObj eHom hid hcomp) : SSet.{u}) _⦋0⦌ :=
  (activeTensIsoNerve Tens eObj eHom hid hcomp).inv.app (op ⦋0⦌)
    (nerveVertex ⟨tensOneCatObj c₀ c₁ hc⟩)

section Cone

variable (B : (activeSubcomplex (toFinitePointed Tens eObj eHom hid hcomp) : SSet.{u}) _⦋0⦌)

/-- The universal cone over the active objects above `B`. -/
abbrev overCone :
    simplicialJoin (simplicialOvercategory (SSet.const B : (Δ[0] : SSet.{u}) ⟶ _)) Δ[0] ⟶
      (activeSubcomplex (toFinitePointed Tens eObj eHom hid hcomp) : SSet.{u}) :=
  (simplicialOvercategoryHomEquiv (SSet.const B) _ (𝟙 _)).val

/-- The index of the cone at `B`: the active maps to `B` from objects in degree two. -/
abbrev ConeIndex : SSet.{u} :=
  pullback (simplicialJoinInl _ Δ[0] ≫ overCone Tens eObj eHom hid hcomp B)
    (activeMap (pX := endInclusion Tens eObj eHom hid hcomp 0 ≫
      toFinitePointed Tens eObj eHom hid hcomp) (endInclusion Tens eObj eHom hid hcomp 0) rfl)

variable {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
  (F : Correspondence Tens eObj eHom hid hcomp ⟶ X)
  (hF : F ≫ p = toFinitePointed Tens eObj eHom hid hcomp)

/-- The cone at `B` of a map from the tensor correspondence. -/
abbrev coneAt : simplicialJoin (ConeIndex Tens eObj eHom hid hcomp B) Δ[0] ⟶
    (activeSubcomplex p : SSet.{u}) :=
  simplicialJoinBifunctor.map (pullback.fst _ _ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    overCone Tens eObj eHom hid hcomp B ≫ activeMap F hF

end Cone

/-- A map from the tensor correspondence to an ∞-operad is a map of generalized ∞-operads if it lies
over the category of finite pointed sets and sends the inert edges in the two ends to inert
edges. -/
@[expose] def IsGeneralizedOperadMap {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (F : Correspondence Tens eObj eHom hid hcomp ⟶ X) : Prop :=
  F ≫ p = toFinitePointed Tens eObj eHom hid hcomp ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ Correspondence Tens eObj eHom hid hcomp,
      ((∃ (M N : FinitePointed.{u}) (α : M ⟶ N),
          e ≫ toFinitePointed Tens eObj eHom hid hcomp = nerveEdge α ∧ IsInert α) ∧
        ∃ v : Fin 2, e ≫ toInterval Tens eObj eHom hid hcomp =
          SSet.const (stdSimplex.objMk (OrderHom.const _ v))) →
      IsInertEdge p (e ≫ F)

variable {Tens eObj eHom hid hcomp}

/-- A map of generalized ∞-operads from the tensor correspondence restricts to a map of ∞-operads on
each end. -/
theorem IsGeneralizedOperadMap.endInclusion {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {F : Correspondence Tens eObj eHom hid hcomp ⟶ X}
    (hF : IsGeneralizedOperadMap Tens eObj eHom hid hcomp p F) (v : Fin 2) :
    IsOperadMap (endInclusion Tens eObj eHom hid hcomp v ≫
        toFinitePointed Tens eObj eHom hid hcomp) p
      (endInclusion Tens eObj eHom hid hcomp v ≫ F) := by
  refine ⟨by rw [Category.assoc, hF.1], ?_⟩
  rintro e ⟨⟨M, N, α, hα, hi⟩, -⟩
  rw [← Category.assoc]
  refine hF.2 _ ⟨⟨M, N, α, (Category.assoc _ _ _).trans hα, hi⟩, v, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]

/-- The cones of homotopic maps from the tensor correspondence satisfy the same operadic colimit
condition. -/
theorem isOperadicColimit_coneAt_iff_of_areHomotopic {O C : SSet.{u}} [O.Quasicategory]
    [C.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} [InnerFibration q]
    {F F' : Correspondence Tens eObj eHom hid hcomp ⟶ C} (h : AreHomotopic F F')
    (hF : F ≫ q ≫ r = toFinitePointed Tens eObj eHom hid hcomp)
    (hF' : F' ≫ q ≫ r = toFinitePointed Tens eObj eHom hid hcomp)
    (B : (activeSubcomplex (toFinitePointed Tens eObj eHom hid hcomp) : SSet.{u}) _⦋0⦌) :
    isOperadicColimit r q (coneAt Tens eObj eHom hid hcomp B F hF) ↔
      isOperadicColimit r q (coneAt Tens eObj eHom hid hcomp B F' hF') :=
  isOperadicColimit_iff_of_areHomotopic (h.comp_left
    (simplicialJoinBifunctor.map (pullback.fst _ _ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      overCone Tens eObj eHom hid hcomp B ≫ (activeSubcomplex _).ι))

/-- At a unary object, the cone is indexed by a weakly contractible simplicial set. Up to a cofinal
map of the index it is the image of the cone of bar parameters. -/
theorem exists_isCofinal_coneAt_unaryVertex {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (F : Correspondence Tens eObj eHom hid hcomp ⟶ X)
    (hF : F ≫ p = toFinitePointed Tens eObj eHom hid hcomp) (c₀ c₁ : Fin 2) (hc : c₀ ≤ c₁) :
    let B : TensSuccCat Tens eObj eHom hid hcomp := tensOneCatObj c₀ c₁ hc
    ∃ a : nerve (MCoords B rfl → AsSmall.{u} SimplexCategoryᵒᵖ) ⟶
        ConeIndex Tens eObj eHom hid hcomp (unaryVertex Tens eObj eHom hid hcomp c₀ c₁ hc),
      IsCofinal a ∧
        IsWeaklyContractible
          (ConeIndex Tens eObj eHom hid hcomp (unaryVertex Tens eObj eHom hid hcomp c₀ c₁ hc)) ∧
        simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            coneAt Tens eObj eHom hid hcomp (unaryVertex Tens eObj eHom hid hcomp c₀ c₁ hc) F hF ≫
              (activeSubcomplex p).ι =
          relCostructuredCone (phiFunctor B rfl) ≫
            (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫ F := by
  have hX : HigherToposTheory.IsCocartesianFibration (𝟙 X) :=
    (HigherToposTheory.isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso _)
  obtain ⟨a, -, ha, hK, h, -⟩ := activeCommaComparison Tens eObj eHom hid hcomp c₀ c₁ hc X X p
    (𝟙 X) hX F hF
  exact ⟨a, ha, hK, h⟩

section Model

variable {Y Z : TensSuccCat Tens eObj eHom hid hcomp}

/-- An edge of the model of the tensor correspondence whose two ends lie in the same degree and
whose underlying map is inert goes to an inert edge. -/
theorem IsGeneralizedOperadMap.isInertEdge_nerveEdge {X : SSet.{u}}
    {p : X ⟶ FinitePointed.nerve.{u}} {F : Correspondence Tens eObj eHom hid hcomp ⟶ X}
    (hF : IsGeneralizedOperadMap Tens eObj eHom hid hcomp p F) (f : Y ⟶ Z) {v : Fin 2}
    (hY : Y.fiber = ⟨v⟩) (hZ : Z.fiber = ⟨v⟩)
    (hf : IsInert ((tensSuccCatToFin Tens eObj eHom hid hcomp).map f)) :
    IsInertEdge p (nerveEdge f ≫ (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom ≫ F) := by
  rw [← Category.assoc]
  refine hF.2 _ ⟨⟨_, _, _, ?_, hf⟩, v, ?_⟩
  · rw [Category.assoc, reassoc_of% (tensSuccIsoNerve_hom_fst Tens eObj eHom hid hcomp)]
    exact Quasicategory.nerveEdge_comp_nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp) f
  · rw [Category.assoc, tensSuccIsoNerve_hom_snd, ← Category.assoc, Iso.comp_inv_eq,
      SSet.const_comp, Quasicategory.nerveEdge_comp_nerveMap]
    apply SSet.yonedaEquiv.injective
    refine (Equiv.apply_symm_apply _ _).trans ?_
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
    fin_cases i
    · exact hY
    · exact hZ

variable (c₀ c₁ : Fin 2) (hc : c₀ ≤ c₁)

/-- A unary vertex lies over the one-point set. -/
theorem toFinitePointed_unaryVertex :
    (toFinitePointed Tens eObj eHom hid hcomp).app (op ⦋0⦌)
        (unaryVertex Tens eObj eHom hid hcomp c₀ c₁ hc).1 =
      ComposableArrows.mk₀ (FinitePointed.obj 1) := by
  have h := congrArg (· ≫ nerveMap (tensProjFin Tens eObj eHom hid hcomp))
    (tensSuccIsoNerve_hom_fst Tens eObj eHom hid hcomp)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (nerveVertex (tensOneCatObj c₀ c₁ hc))).trans (ComposableArrows.ext₀ ?_)
  exact congrArg (fun z : TensObj.{u} ↦ z.1) (eObj.apply_symm_apply (mkTensOneObj c₀ c₁ hc))

/-- A unary vertex in the coordinates of the fiber product. -/
theorem unaryVertex_val
    (h : (SSet.const (ComposableArrows.mk₀ (eObj.symm (mkTensOneObj c₀ c₁ hc))) :
        (Δ[0] : SSet.{u}) ⟶ nerve Tens) ≫
          nerveMap (tensProjDelta Tens eObj eHom hid hcomp ⋙ AsSmall.up) =
      SSet.const (stdSimplex.objMk (OrderHom.const _ (1 : Fin 2))) ≫
        nerveEdge (AsSmall.up.map d1Map.op)) :
    (unaryVertex Tens eObj eHom hid hcomp c₀ c₁ hc).1 =
      (pullback.lift _ _ h).app (op ⦋0⦌) (stdSimplex.objMk (OrderHom.const _ (0 : Fin 1))) := by
  let B : TensSuccCat Tens eObj eHom hid hcomp := tensOneCatObj c₀ c₁ hc
  let z := (tensSuccIsoNerve Tens eObj eHom hid hcomp).hom.app (op ⦋0⦌) (nerveVertex B)
  have hz : pullback.lift _ _ h = SSet.const z := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, SSet.const_comp]
      refine congrArg SSet.const (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (tensSuccIsoNerve_hom_fst Tens eObj eHom hid hcomp) (op ⦋0⦌)) (nerveVertex B)).symm)
      exact ComposableArrows.ext₀ rfl
    · rw [pullback.lift_snd, SSet.const_comp]
      refine congrArg SSet.const (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (tensSuccIsoNerve_hom_snd Tens eObj eHom hid hcomp) (op ⦋0⦌)) (nerveVertex B)).symm)
      exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
  rw [hz]
  change _ = (Correspondence Tens eObj eHom hid hcomp).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id]
  rfl

end Model

end

end HigherAlgebra.Operad.RelativeTensorCriterion
