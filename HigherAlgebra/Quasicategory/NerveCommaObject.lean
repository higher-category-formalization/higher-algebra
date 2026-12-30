module

public import HigherAlgebra.Quasicategory.DiscreteCommaLimits
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter1.ReedyStage.Filtration

/-!
# Comma objects in nerves

Let `F : C ⥤ B` be a fully faithful functor of categories that is injective on objects. Its nerve
identifies the nerve of `C` with the full simplicial subset of the nerve of `B` on the objects in
the image of `F` (`exists_nerve_iso_fullSubcategory`). For an object `x` of `B`, the comma object of
the arrows from `x` to this full simplicial subset is the nerve of the category of arrows
`x ⟶ F c`.

A family of arrows `f i : x ⟶ F (c i)` is left anodyne in this comma object if every arrow
`x ⟶ F d` factors in exactly one way through exactly one of the arrows `f i`
(`isLeftAnodyneFamily_nerveEdge`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (fullSubcategory nerveEdge nerveVertex
  simplicialLeftConeFunctor simplicialUndercategoryHomEquiv simplicialUndercategoryProjection)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (leftAnodyneExtensions leftFibrations simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C] {I : Type u}

/-! ### Vertices and edges of a nerve -/

/-- Two vertices are equal if the corresponding maps from the point are equal. -/
theorem const_vertex_injective {X : SSet.{u}} {x y : X _⦋0⦌}
    (h : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) = SSet.const y) : x = y :=
  SSet.yonedaEquiv.symm.injective
    ((SSet.yonedaEquiv_symm_zero x).trans (h.trans (SSet.yonedaEquiv_symm_zero y).symm))

/-- The source of the edge of `f : a ⟶ b` is the vertex `a`. -/
theorem δ_one_nerveEdge {a b : A} (f : a ⟶ b) :
    stdSimplex.δ 1 ≫ nerveEdge f = SSet.const (nerveVertex a) := by
  refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ((SSet.yonedaEquiv_symm_zero _).trans ?_)
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- The target of the edge of `f : a ⟶ b` is the vertex `b`. -/
theorem δ_zero_nerveEdge {a b : A} (f : a ⟶ b) :
    stdSimplex.δ 0 ≫ nerveEdge f = SSet.const (nerveVertex b) := by
  refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ((SSet.yonedaEquiv_symm_zero _).trans ?_)
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- The nerve of a functor `F` sends the edge of `f` to the edge of `F f`. -/
theorem nerveEdge_comp_nerveMap (F : A ⥤ B) {a b : A} (f : a ⟶ b) :
    nerveEdge f ≫ nerveMap F = nerveEdge (F.map f) := by
  refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-! ### Discrete families of initial objects -/

/-- Suppose that for every object `a` of `A` there is exactly one arrow to `a` from the objects
`k i`. Then the inclusion of the objects `k i` is left anodyne. -/
theorem leftAnodyneExtensions_nerveMap_discrete (k : I → A)
    (hk : ∀ a, Nonempty (Unique (Σ i, k i ⟶ a))) :
    leftAnodyneExtensions (nerveMap (Discrete.functor k)) := by
  have hu (a : A) {i j : I} (f : k i ⟶ a) (g : k j ⟶ a) :
      (⟨i, f⟩ : Σ i, k i ⟶ a) = ⟨j, g⟩ := by
    obtain ⟨_⟩ := hk a
    exact Subsingleton.elim _ _
  let G := Discrete.functor k
  have hG (i j : Discrete I) : Subsingleton (G.obj i ⟶ G.obj j) :=
    ⟨fun f g ↦ eq_of_heq (Sigma.mk.inj (hu _ (i := i.as) (j := i.as) f g)).2⟩
  have : Mono (nerveMap G) := by
    have : G.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
    refine HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective G fun i j h ↦ ?_
    exact Discrete.ext (congrArg Sigma.fst (hu (G.obj j) (i := i.as) (eqToHom h) (𝟙 (k j.as))))
  -- the comma categories of the opposite functor are points
  have hc : HigherToposTheory.IsCofinal (nerveMap G.op) := by
    refine (HigherToposTheory.isCofinal_nerveMap_iff _).2 fun ⟨a⟩ ↦ ?_
    obtain ⟨⟨⟨i, f⟩⟩, -⟩ := hk a
    let z : StructuredArrow (op a) G.op := StructuredArrow.mk (Y := op (Discrete.mk i)) f.op
    refine HigherToposTheory.isWeaklyContractible_nerve_of_isInitial (c := z) ?_
    have hz (y : StructuredArrow (op a) G.op) : z = y := by
      obtain ⟨⟨⟨⟩⟩, ⟨⟨j⟩⟩, g⟩ := y
      cases hu a f g.unop
      rfl
    exact IsInitial.ofUniqueHom (fun y ↦ eqToHom (hz y)) fun y g ↦ by
      ext
      exact Subsingleton.elim _ _
  have : Mono (opFunctor.map (nerveMap G)) := inferInstanceAs (Mono (opEquivalence.functor.map _))
  rw [LeanFormalizations.Quasicategories.leftAnodyneExtensions_iff_op_rightAnodyneExtensions,
    ← HigherToposTheory.isRightAnodyne_iff_rightAnodyneExtensions,
    ← HigherToposTheory.isCofinal_iff_isRightAnodyne_of_mono]
  have h : opFunctor.map (nerveMap G) = (HigherToposTheory.nerveOpIso _).inv ≫ nerveMap G.op ≫
      (HigherToposTheory.nerveOpIso _).hom := by
    rw [HigherToposTheory.nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rw [h]
  exact (HigherToposTheory.isCofinal_of_isIso _).comp
    (hc.comp (HigherToposTheory.isCofinal_of_isIso _))

/-! ### The image of a fully faithful functor -/

variable (F : C ⥤ B)

/-- The property of an object of the nerve of `B` to be in the image of `F`. -/
@[expose] def nerveImage : ObjectProperty (nerve B).HomotopyCategory := fun T ↦
  ∃ c, HomotopyCategory.objEquiv T = nerveVertex (F.obj c)

variable [F.Full] [F.Faithful]

/-- The nerve of a fully faithful functor that is injective on objects is an isomorphism to the full
simplicial subset on its image. -/
theorem exists_nerve_iso_fullSubcategory (hF : Function.Injective F.obj) :
    ∃ e : nerve C ≅ (fullSubcategory (nerve B) (nerveImage F) : SSet.{u}),
      e.hom ≫ (fullSubcategory (nerve B) (nerveImage F)).ι = nerveMap F := by
  have : Mono (nerveMap F) :=
    HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective F hF
  have h : Subcomplex.range (nerveMap F) = fullSubcategory (nerve B) (nerveImage F) := by
    refine le_antisymm (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun x ↦
      ⟨(x : ComposableArrows C 0).obj 0, ComposableArrows.ext₀ rfl⟩) ?_
    rintro ⟨⟨n⟩⟩ x hx
    have h (k : Fin (n + 1)) : ∃ c, F.obj c = (x : ComposableArrows B n).obj k := by
      obtain ⟨c, hc⟩ := hx (SimplexCategory.const ⦋0⦌ ⦋n⦌ k)
      exact ⟨c, (congrArg (fun y : ComposableArrows B 0 ↦ y.obj 0) hc).symm⟩
    choose c hc using h
    exact ⟨_, (HigherToposTheory.ReedyStage.liftChainOfFull F x c hc).2⟩
  refine ⟨asIso (Subcomplex.toRange (nerveMap F)) ≪≫ Subcomplex.eqToIso h, ?_⟩
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  exact Subcomplex.toRange_ι _

/-! ### Left anodyne families -/

variable {F}

private theorem joinPointStdIso_zero :
    HigherToposTheory.joinPointStdIso.{u} 0 = simplicialJoinStdIso 0 0 := by
  ext1
  apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
  · refine (LeanFormalizations.Quasicategories.prefixPointJoinStdIso_point 0).trans
      (Eq.trans ?_ (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm)
    exact congrArg stdSimplex.map (by decide)
  · refine (LeanFormalizations.Quasicategories.prefixPointJoinStdIso_base 0).trans
      (Eq.trans ?_ (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm)
    exact congrArg stdSimplex.map (by decide)

omit [F.Full] [F.Faithful] in
/-- The comma object of the arrows from `x` to the image of `F` is the nerve of the category of
arrows `x ⟶ F c`. The arrow of the vertex `y` is `y.hom`. -/
private theorem exists_nerve_iso_comma (x : B) {P : ObjectProperty (nerve B).HomotopyCategory}
    {e : nerve C ≅ (fullSubcategory (nerve B) P : SSet.{u})}
    (he : e.hom ≫ (fullSubcategory (nerve B) P).ι = nerveMap F) {σ : (Δ[0] : SSet.{u}) ⟶ nerve B}
    (hσ : σ = SSet.const (nerveVertex x)) :
    ∃ φ : nerve (StructuredArrow x F) ≅
        pullback (simplicialUndercategoryProjection σ) (fullSubcategory (nerve B) P).ι,
      ∀ y : StructuredArrow x F, (simplicialJoinStdIso 0 0).inv ≫
        (simplicialUndercategoryHomEquiv σ Δ[0]
          ((SSet.const (ComposableArrows.mk₀ y) ≫ φ.hom) ≫ pullback.fst _ _)).val =
            nerveEdge y.hom := by
  subst hσ
  let π := simplicialUndercategoryProjection (SSet.const (nerveVertex x) : Δ[0] ⟶ nerve B)
  have sq : IsPullback (pullback.snd (nerveMap F) π) (pullback.fst (nerveMap F) π ≫ e.hom) π
      (fullSubcategory (nerve B) P).ι :=
    (IsPullback.of_hasPullback (nerveMap F) π).flip.of_iso (Iso.refl _) (Iso.refl _) e
      (Iso.refl _) (by simp) (by simp) (by simp) (by simp [he])
  refine ⟨HigherToposTheory.nerveStructuredArrowIso F x ≪≫ sq.isoPullback, fun y ↦ ?_⟩
  let u : (Δ[0] : SSet.{u}) ⟶ nerve (StructuredArrow x F) :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₀ y)
  have h₁ := HigherToposTheory.nerveUndercategoryHomEquiv_nerveStructuredArrowToPullback_snd F x
    (ComposableArrows.mk₀ y)
  have h₂ := HigherToposTheory.joinPointChainEquiv_apply 0 (simplicialUndercategoryHomEquiv _ _
    (u ≫ HigherToposTheory.nerveStructuredArrowToPullback F x ≫ pullback.snd _ _)).val
  have h₄ : (SSet.const (ComposableArrows.mk₀ y) ≫
      (HigherToposTheory.nerveStructuredArrowIso F x ≪≫ sq.isoPullback).hom) ≫ pullback.fst _ _ =
        u ≫ HigherToposTheory.nerveStructuredArrowToPullback F x ≫ pullback.snd _ _ := by
    have hu : u = SSet.const (ComposableArrows.mk₀ y) := SSet.yonedaEquiv_symm_zero _
    rw [hu]
    refine (Category.assoc _ _ _).trans (congrArg (SSet.const _ ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) sq.isoPullback_hom_fst)
  apply SSet.yonedaEquiv.injective
  rw [h₄]
  rw [joinPointStdIso_zero] at h₂
  refine h₂.symm.trans (h₁.trans (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm))
  exact ComposableArrows.ext₁ rfl rfl (by simp)

/-- Let `f i : x ⟶ F (c i)` be arrows such that every arrow `x ⟶ F d` factors in exactly one way
through exactly one of them. Then they form a left anodyne family in the nerve of `B`. -/
theorem isLeftAnodyneFamily_nerveEdge (hF : Function.Injective F.obj) {x : B} {c : I → C}
    (f : ∀ i, x ⟶ F.obj (c i))
    (hf : ∀ (d : C) (g : x ⟶ F.obj d), ∃! y : Σ i, (c i ⟶ d), f y.1 ≫ F.map y.2 = g) :
    IsLeftAnodyneFamily (nerveImage F) (nerveVertex x) fun i ↦ nerveEdge (f i) := by
  obtain ⟨e, he⟩ := exists_nerve_iso_fullSubcategory F hF
  obtain ⟨φ, hφ⟩ := exists_nerve_iso_comma x he (SSet.yonedaEquiv_symm_zero (nerveVertex x))
  let k (i : I) : StructuredArrow x F := StructuredArrow.mk (f i)
  refine ⟨nerveMap (Discrete.functor k) ≫ φ.hom, leftFibrations.llp.comp_mem _ _
    (leftAnodyneExtensions_nerveMap_discrete k fun y ↦ ?_) (MorphismProperty.llp_of_isIso _ _),
    fun i ↦ ?_⟩
  · obtain ⟨⟨i, g⟩, hg, hu⟩ := hf y.right y.hom
    exact ⟨⟨⟨i, StructuredArrow.homMk g hg⟩⟩, fun ⟨j, l⟩ ↦ by
      cases hu ⟨j, l.right⟩ (StructuredArrow.w l)
      rfl⟩
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (hφ (k i)))
    refine congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) ?_
    refine (Functor.map_comp_assoc simplicialLeftConeFunctor _ _ _).symm.trans
      ((map_comp_rightCommaCone _).trans ?_)
    have h : discreteVertex i ≫ nerveMap (Discrete.functor k) =
        SSet.const (ComposableArrows.mk₀ (k i)) :=
      (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
    exact congrArg (fun g ↦ (simplicialUndercategoryHomEquiv _ _ (g ≫ pullback.fst _ _)).val)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.hom) h))

end HigherAlgebra.Quasicategory
