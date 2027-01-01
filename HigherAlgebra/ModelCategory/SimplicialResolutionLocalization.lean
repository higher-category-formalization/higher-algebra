module

public import HigherAlgebra.ModelCategory.SimplicialResolutionMaps
public import HigherAlgebra.SimplicialCategory.NerveLocalization
import HigherAlgebra.ModelCategory.SimplicialResolutionFibrations
import HigherAlgebra.SimplicialCategory.NerveEquivalences

/-!
# The localization of a model category by simplicial resolutions

Let `A` be a small model category with a functorial simplicial resolution `T`, and let `P : C₀ ⥤ A`
be a fully faithful functor whose values are the cofibrant objects of `A` up to isomorphism. The
resolutions of the values of `P` form a full simplicial subcategory `T.ResolutionCategory P` of the
simplicial objects of `A`. We show that the nerve of `C₀` maps to the simplicial nerve of this
category by a localization at the weak equivalences
(`SimplicialResolution.isLocalizationAt_toSimplicialNerve`).

By the criterion for localizations with values in a simplicial nerve, it is enough to study the
mapping spaces to a resolution as presheaves on `C₀`. Up to weak homotopy equivalence, the value of
such a presheaf at `x` is the simplicial set of maps from `P.obj x` to the resolution. Its
`n`-simplices form a representable presheaf, because each object of the resolution is a cofibrant
object that is weakly equivalent to the resolved one.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite
open HigherToposTheory
open HigherAlgebra.SimplicialCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe w u

namespace HigherAlgebra.SimplicialResolution

variable {A : Type u} [SmallCategory A] [ModelCategory A] (T : SimplicialResolution A)
  {C₀ : Type u} [SmallCategory C₀] (P : C₀ ⥤ A)

/-- The full simplicial subcategory of the simplicial objects of `A` on the resolutions of the
values of a functor `P`. -/
abbrev ResolutionCategory : Type u := (ObjectProperty.ofObj (P ⋙ T.obj).obj).FullSubcategory

/-- The functor that sends an object `x` to the resolution of `P.obj x`. -/
abbrev toResolutionCategory : C₀ ⥤ T.ResolutionCategory P :=
  ObjectProperty.lift _ (P ⋙ T.obj) (ObjectProperty.ofObj_apply _)

/-- Each object of the category of resolutions is the resolution of a value of `P`. -/
theorem toResolutionCategory_obj_surjective :
    Function.Surjective (T.toResolutionCategory P).obj := by
  rintro ⟨_, ⟨x⟩⟩
  exact ⟨x, rfl⟩

private theorem edge_comp_toSimplicialNerve {C : Type u} [SmallCategory C] [SimplicialCategory C]
    (φ : C₀ ⥤ C) {x y : C₀} (f : x ⟶ y) :
    SSet.yonedaEquiv.symm (show (nerve C₀) _⦋1⦌ from ComposableArrows.mk₁ f) ≫ toSimplicialNerve φ =
      SSet.yonedaEquiv.symm (simplicialNerveEdge (φ.map f)).edge := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg ((ordinaryToSimplicialNerve C).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable {P} [P.Full] [P.Faithful]

/-- An isomorphism of a value of `P` with the object of `n`-simplices of `Y` shows that the
presheaf of maps to this object is representable on `C₀`. -/
private noncomputable def mapsToCorepresentableBy (Y : SimplicialObject A) (n : SimplexCategoryᵒᵖ)
    {z : C₀} (e : P.obj z ≅ Y.obj n) :
    ((P.op ⋙ mapsTo Y) ⋙ (evaluation _ _).obj n).CorepresentableBy (op z) where
  homEquiv {x} := (opEquiv _ _).trans ((Functor.FullyFaithful.ofFullyFaithful P).homEquiv.trans
    (Iso.homToEquiv e))
  homEquiv_comp g f := by
    change P.map (g.unop ≫ f.unop) ≫ e.hom = P.map g.unop ≫ P.map f.unop ≫ e.hom
    rw [P.map_comp, Category.assoc]

/-- Assume that `P` is fully faithful and that its values are the cofibrant objects up to
isomorphism. Then the functor from the nerve of `C₀` to the simplicial nerve of the category of
resolutions is a localization at the weak equivalences. -/
theorem isLocalizationAt_toSimplicialNerve [LocallySmall.{w} A] [HasLimitsOfSize.{w, w} A]
    [HasColimitsOfSize.{w, w} A] (hP : ∀ x, IsCofibrant (P.obj x))
    (hP' : ∀ a : A, IsCofibrant a → ∃ x, Nonempty (P.obj x ≅ a))
    [(SimplicialNerve (T.ResolutionCategory P)).Quasicategory] :
    IsLocalizationAt (fun _ _ e ↦ WeakEquivalence (P.map
        (ComposableArrows.hom (C := C₀) (n := 1) e.edge)))
      (toSimplicialNerve (T.toResolutionCategory P)) := by
  have hT : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let W : Set ((Δ[1] : SSet.{u}) ⟶ nerve C₀) :=
    {w | WeakEquivalence (P.map (ComposableArrows.hom (C := C₀) (n := 1) (SSet.yonedaEquiv w)))}
  have hW (e : (nerve C₀) _⦋1⦌) : SSet.yonedaEquiv.symm e ∈ W ↔
      WeakEquivalence (P.map (ComposableArrows.hom (C := C₀) (n := 1) e)) := by
    change WeakEquivalence (P.map (ComposableArrows.hom (C := C₀) (n := 1)
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e)))) ↔ _
    rw [Equiv.apply_symm_apply]
  have h := HigherAlgebra.SimplicialCategory.isLocalizationAt_toSimplicialNerve
    (T.toResolutionCategory P) (fun x y ↦ kanComplex_hom.{w} T (P.obj x) (P.obj y))
    (T.toResolutionCategory_obj_surjective P) (W := W) ?_ ?_
  · have hW' : (fun x y (e : SSet.Edge x y) ↦ SSet.yonedaEquiv.symm e.edge ∈ W) =
        fun x y (e : SSet.Edge x y) ↦ WeakEquivalence (P.map
          (ComposableArrows.hom (C := C₀) (n := 1) e.edge)) :=
      funext₃ fun _ _ e ↦ propext (hW e.edge)
    exact hW' ▸ h
  · intro w hw
    obtain ⟨c, rfl⟩ := SSet.yonedaEquiv.symm.surjective w
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective c
    have hf : WeakEquivalence (P.map f) := (hW _).1 hw
    have := hP x
    have := hP y
    have key (z : C₀) : simplicialGeometricWeakEquivalences
        (eHomWhiskerRight SSet.{u} ((T.toResolutionCategory P).map f)
          ((T.toResolutionCategory P).obj z)) := by
      have hη (x : C₀) := T.simplicialGeometricWeakEquivalences_homToMapsTo_app
        (T.isInjectivelyFibrant (P.obj z)) (op (P.obj x))
      refine hT.of_postcomp _ _ (hη x) ?_
      have hn := (T.homToMapsTo (T.obj.obj (P.obj z))).naturality (P.map f).op
      refine hn ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ (hη y) ?_
      exact simplicialGeometricWeakEquivalences_mapsTo_map (P.map f) (T.isInjectivelyFibrant _)
    have he := isEquivalenceEdge_simplicialNerveEdge ((T.toResolutionCategory P).map f)
      (key x) (key y)
    exact (edge_comp_toSimplicialNerve (T.toResolutionCategory P) f).symm ▸ he
  · refine fun y ↦ ⟨P.op ⋙ mapsTo (T.obj.obj (P.obj y)),
      Functor.whiskerLeft P.op (T.homToMapsTo (T.obj.obj (P.obj y))), fun x ↦ ?_, fun n ↦ ?_⟩
    · exact T.simplicialGeometricWeakEquivalences_homToMapsTo_app
        (T.isInjectivelyFibrant (P.obj y)) (op (P.obj x.unop))
    · have hc := T.trivialCofibrations_unit (P.obj y) (op ⦋n⦌)
      have : Cofibration ((T.unit.app (P.obj y)).app (op ⦋n⦌)) := ⟨hc.1⟩
      have := hP y
      let u : P.obj y ⟶ (T.obj.obj (P.obj y)).obj (op ⦋n⦌) := (T.unit.app (P.obj y)).app (op ⦋n⦌)
      have hu : Cofibration u := ⟨hc.1⟩
      have hu' : WeakEquivalence u := ⟨hc.2⟩
      obtain ⟨z, ⟨e⟩⟩ := hP' _ (isCofibrant_of_cofibration u)
      let f : y ⟶ z := P.preimage (u ≫ e.inv)
      have hf : P.map f = u ≫ e.inv := P.map_preimage _
      refine ⟨_, terminalOpOfInitial (Functor.Elements.isInitialOfCorepresentableBy
        (mapsToCorepresentableBy _ _ e)), f, ?_, ?_⟩
      · change P.map f ≫ P.map (𝟙 z) ≫ e.hom = _
        rw [hf, P.map_id, Category.id_comp, Category.assoc, e.inv_hom_id, Category.comp_id]
        refine (Category.id_comp _).symm.trans (((T.unit.app (P.obj y)).naturality
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).trans ?_)
        exact congrArg (· ≫ _) (Category.comp_id _).symm
      · refine (hW (ComposableArrows.mk₁ f)).2 ?_
        change WeakEquivalence (P.map f)
        rw [hf]
        infer_instance

end HigherAlgebra.SimplicialResolution
