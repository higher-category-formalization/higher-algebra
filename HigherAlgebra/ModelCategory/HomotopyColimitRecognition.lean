module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
import HigherAlgebra.Localization.ColimitDiagrams
import HigherAlgebra.Localization.Composition
import HigherAlgebra.Localization.UniverseLift
import HigherAlgebra.ModelCategory.EquivalenceHomotopyColimits
import HigherAlgebra.ModelCategory.Recognition
import HigherAlgebra.ModelCategory.SimplicialResolutionFibrations
import HigherAlgebra.ModelCategory.SimplicialResolutionHomotopyColimits
import HigherAlgebra.ModelCategory.SimplicialResolutionLocalization
import HigherAlgebra.ModelCategory.SimplicialResolutions
import HigherAlgebra.SimplicialCategory.NerveCoconeColimits
import HigherToposTheory.Chapter4.WeakExponentialLimit.MappingSpaceReflection
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import HigherToposTheory.Chapter5.PresheafDiagramComparison

/-!
# Homotopy colimits and colimits in the localization of a model category

Let `A` be a combinatorial model category, and let `L` be the localization of the nerve of the
category of cofibrant objects of `A` at the weak equivalences. We show that a cocone on a small
diagram of cofibrant objects, with a cofibrant point, is a homotopy colimit in `A` if and only if
`L` carries its nerve to a colimit diagram (`isHomotopyColimit_iff_isColimitDiagram`). No simplicial
enrichment of `A` is assumed.

First let `A` be small, and choose a functorial simplicial resolution of `A`. The resolutions of the
cofibrant objects form a full simplicial subcategory of the simplicial objects of `A`, and its
mapping spaces are Kan complexes. Its simplicial nerve is a localization of the nerve of the
category of cofibrant objects at the weak equivalences. So we may take `L` to be the map to this
simplicial nerve. There, a cocone is a colimit diagram if and only if the mapping spaces to each
object carry it to a homotopy limit, and this condition says that the cocone is a homotopy colimit
in `A` (`isHomotopyColimit_iff_isColimitDiagram_small`).

For a general `A` we pass to small copies of `A` and of the category of cofibrant objects in a
common universe. The model structure, homotopy colimits and localizations all pass to these copies.
-/

public section

open CategoryTheory EnrichedOrdinaryCategory Limits MorphismProperty HomotopicalAlgebra Opposite
open HigherToposTheory
open HigherAlgebra.SimplicialCategory
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe w v u

namespace HigherAlgebra

attribute [local instance] kanQuillenModelCategory

section Small

variable {A : Type u} [SmallCategory A] [ModelCategory A]
  {C₀ : Type u} [SmallCategory C₀] (P : C₀ ⥤ A)

/-- Isomorphic functors to simplicial sets carry the same cones to homotopy limits. -/
private theorem isHomotopyLimit_mapCone_iff {C : Type u} [SmallCategory C]
    {J : Type u} [SmallCategory J] {F : J ⥤ C} (c : Cone F) {G G' : C ⥤ SSet.{u}} (e : G ≅ G') :
    IsHomotopyLimit (G.mapCone c) ↔ IsHomotopyLimit (G'.mapCone c) := by
  obtain ⟨_, _, _, -, -⟩ := KanModelStructure.combinatorial.{u}
  exact WeakExponentialLimit.isHomotopyLimit_iff_of_weakEquivalence
    WeakExponentialLimit.kanQuillen_boundary_rlp WeakExponentialLimit.kanQuillen_horn_rlp
    (G.mapCone c) (G'.mapCone c) (Functor.whiskerLeft F e.hom) (e.hom.app c.pt)
    (fun j ↦ inferInstanceAs (WeakEquivalence (e.hom.app (F.obj j))))
    (fun j ↦ e.hom.naturality (c.π.app j))

/-- Let `A` be a small combinatorial model category, and let `P` be a fully faithful functor whose
values are the cofibrant objects of `A` up to isomorphism. A cocone in the source of `P` has a
homotopy colimit as its image in `A` if and only if it becomes a colimit diagram in the localization
of the nerve of the source at the weak equivalences. -/
theorem isHomotopyColimit_iff_isColimitDiagram_small [P.Full] [P.Faithful]
    [IsLocallyPresentable.{w} A] [UnivLE.{w, u}]
    (hA : IsCombinatorialModelCategory.{w} A)
    (hP : ∀ x, IsCofibrant (P.obj x))
    (hP' : ∀ a : A, IsCofibrant a → ∃ x, Nonempty (P.obj x ≅ a))
    {D : SSet.{u}} [D.Quasicategory] {L : nerve C₀ ⟶ D}
    (hL : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (P.map (ComposableArrows.hom (C := C₀) (n := 1) e.edge))) L)
    {I : Type w} [SmallCategory I] {J : Type u} [SmallCategory J] (E : J ≌ I)
    {F : I ⥤ C₀} (c : Cocone F) :
    IsHomotopyColimit (P.mapCocone c) ↔
      IsColimitDiagram (nerveCoconeDiagram (c.whisker E.functor) ≫ L) := by
  obtain ⟨_, K, _, _, -, -, -, hK⟩ := hA.exists_generators
  obtain ⟨T⟩ := nonempty_simplicialResolution K hK
  let := hasLimitsOfSize_of_isLocallyPresentable (C := A)
  have hD (x y : T.ResolutionCategory P) : (x ⟶[SSet.{u}] y).KanComplex := by
    obtain ⟨x, rfl⟩ := T.toResolutionCategory_obj_surjective P x
    obtain ⟨y, rfl⟩ := T.toResolutionCategory_obj_surjective P y
    have := hP x
    exact T.kanComplex_hom.{w} (P.obj x) (P.obj y)
  let : (SimplicialNerve (T.ResolutionCategory P)).Quasicategory := SimplicialNerve.quasicategory _
  let E' : AsSmall.{u} J ≌ I := AsSmall.equiv.symm.trans E
  let φ := T.toResolutionCategory P
  have hφ := T.isLocalizationAt_toSimplicialNerve.{w} hP hP'
  refine Iff.trans ?_ (Localization.isColimitDiagram_comp_iff_of_isLocalizationAt hφ hL _)
  have h : nerveCoconeDiagram (c.whisker E.functor) ≫ toSimplicialNerve φ =
      nerveCoconeDiagram (φ.mapCocone (c.whisker E.functor)) ≫ ordinaryToSimplicialNerve _ := by
    rw [← WeakExponentialLimit.nerveCoconeDiagram_comp_nerveMap]
    exact (Category.assoc _ _ _).symm
  refine Iff.trans ?_ ((isColimitDiagram_comp_ordinaryToSimplicialNerve_iff hD _).symm.trans
    (iff_of_eq (congrArg IsColimitDiagram h.symm)))
  have : IsCofibrant (P.mapCocone c).pt := hP _
  refine (T.isHomotopyColimit_iff.{w} hA (fun i ↦ hP _) (P.mapCocone c) E').trans ?_
  refine ⟨fun H y ↦ ?_, fun H y hy ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := T.toResolutionCategory_obj_surjective P y
    exact H _ (hP y)
  · obtain ⟨x, ⟨e⟩⟩ := hP' y hy
    have hx : IsHomotopyLimit (((eHomFunctor SSet.{u} (SimplicialObject A)).flip.obj
      (T.obj.obj (P.obj x))).mapCone (T.obj.mapCocone ((P.mapCocone c).whisker E'.functor)).op) :=
      H (φ.obj x)
    refine (isHomotopyLimit_mapCone_iff _ ?_).1 hx
    exact (eHomFunctor SSet.{u} (SimplicialObject A)).flip.mapIso (T.obj.mapIso e)

end Small

variable {A : Type u} [Category.{v} A] [ModelCategory A]

/-- The functor from the small copy of the category of cofibrant objects to the small copy of the
model category. -/
private abbrev smallInclusion (A : Type u) [Category.{v} A] [ModelCategory A] :
    AsSmall.{w} (CofibrantObject A) ⥤ AsSmall.{w} A :=
  AsSmall.down ⋙ CofibrantObject.ι ⋙ AsSmall.up

/-- A localization of the nerve of the category of cofibrant objects at the weak equivalences gives
one of the nerve of its small copy. -/
private theorem isLocalizationAt_small {D : SSet.{max u v}} [D.Quasicategory]
    {L : nerve (CofibrantObject A) ⟶ D}
    (hL : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject A) (n := 1) e.edge)) L) :
    IsLocalizationAt (fun _ _ e ↦ WeakEquivalence ((AsSmall.down (C := CofibrantObject A)).map
      (ComposableArrows.hom (C := AsSmall.{w} (CofibrantObject A)) (n := 1) e.edge)))
      ((nerveAsSmallIso.{u, v, w} (CofibrantObject A)).inv ≫
        SSet.uliftFunctor.{w, max u v}.map L) := by
  let i := nerveAsSmallIso.{u, v, w} (CofibrantObject A)
  let W : Set ((Δ[1] : SSet.{max u v w}) ⟶ nerve (AsSmall.{w} (CofibrantObject A))) :=
    {e | WeakEquivalence ((AsSmall.down (C := CofibrantObject A)).map (ComposableArrows.hom
      (C := AsSmall.{w} (CofibrantObject A)) (n := 1) (SSet.yonedaEquiv e)))}
  have hq : ((SSet.uliftFunctor.{w, max u v}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  have h := Localization.isLocalizationAt_of_isIso_comp (W := W) (i := i.hom)
    (g := i.inv ≫ SSet.uliftFunctor.{w, max u v}.map L) ?_
  · have hW : (fun x y (e : SSet.Edge x y) ↦ SSet.yonedaEquiv.symm e.edge ∈ W) =
        fun x y (e : SSet.Edge x y) ↦ WeakEquivalence ((AsSmall.down (C := CofibrantObject A)).map
          (ComposableArrows.hom (C := AsSmall.{w} (CofibrantObject A)) (n := 1) e.edge)) :=
      funext₃ fun _ _ e ↦ by
        change WeakEquivalence (AsSmall.down.map (ComposableArrows.hom
          (C := AsSmall.{w} (CofibrantObject A)) (n := 1)
            (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)))) = _
        rw [Equiv.apply_symm_apply]
    exact hW ▸ h
  · have hU := Localization.isLocalizationAt_uliftFunctor_map.{w} hL
    have hS : (fun x y (e : SSet.Edge x y) ↦ SSet.yonedaEquiv.symm e.edge ≫ i.hom ∈ W) =
        fun x y (e : SSet.Edge x y) ↦ WeakEquivalence (ComposableArrows.hom
          (C := CofibrantObject A) (n := 1) (edgeULiftDown e).edge) :=
      funext₃ fun _ _ e ↦ by
        change WeakEquivalence (AsSmall.down.map (ComposableArrows.hom
          (C := AsSmall.{w} (CofibrantObject A)) (n := 1)
            (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ i.hom)))) = _
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
    have hL' : i.hom ≫ i.inv ≫ SSet.uliftFunctor.{w, max u v}.map L =
        SSet.uliftFunctor.{w, max u v}.map L := Iso.hom_inv_id_assoc _ _
    rw [hS, hL']
    exact hU

/-- Let `A` be a combinatorial model category, and let `c` be a cocone on a small diagram of
cofibrant objects, with a cofibrant point. Then `c` is a homotopy colimit in `A` if and only if its
image in the localization of the nerve of the category of cofibrant objects at the weak equivalences
is a colimit diagram. The universe lifts put the index and the localization in a common universe. -/
theorem isHomotopyColimit_iff_isColimitDiagram (hA : IsCombinatorialModelCategory.{w} A)
    {I : Type w} [SmallCategory I] {F : I ⥤ CofibrantObject A} (c : Cocone F)
    {D : SSet.{max u v}} [D.Quasicategory] {L : nerve (CofibrantObject A) ⟶ D}
    (hL : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject A) (n := 1) e.edge)) L) :
    letI := hA.isLocallyPresentable
    IsHomotopyColimit (CofibrantObject.ι.mapCocone c) ↔
      IsColimitDiagram (nerveCoconeDiagram
          ((AsSmall.up : CofibrantObject A ⥤ AsSmall.{w} (CofibrantObject A)).mapCocone
            (c.whisker (AsSmall.down : AsSmall.{max u v} I ⥤ I))) ≫
        (nerveAsSmallIso.{u, v, w} (CofibrantObject A)).inv ≫
          SSet.uliftFunctor.{w, max u v}.map L) := by
  let := hA.isLocallyPresentable
  let E : AsSmall.{w} A ⥤ A := AsSmall.down
  let : E.IsEquivalence := (AsSmall.equiv : A ≌ AsSmall.{w} A).isEquivalence_inverse
  obtain ⟨M, hW, hF, hM⟩ := exists_modelCategory_of_equivalence.{w}
    (AsSmall.equiv : A ≌ AsSmall.{w} A).symm inferInstance hA
  have hW' ⦃x y : AsSmall.{w} A⦄ (f : x ⟶ y) : WeakEquivalence (E.map f) ↔ WeakEquivalence f :=
    (weakEquivalence_iff _).trans ((iff_of_eq (congrFun (congrFun (congrFun hW x) y) f)).symm.trans
      (weakEquivalence_iff _).symm)
  have hF' ⦃x y : AsSmall.{w} A⦄ (f : x ⟶ y) : Fibration (E.map f) ↔ Fibration f :=
    (fibration_iff _).trans ((iff_of_eq (congrFun (congrFun (congrFun hF x) y) f)).symm.trans
      (fibration_iff _).symm)
  let := hM.isLocallyPresentable
  have hC (a : AsSmall.{w} A) : IsCofibrant a ↔ IsCofibrant (E.obj a) :=
    PresheafModels.isCofibrant_iff_of_equivalence E.asEquivalence (fun _ _ f ↦ and_congr
      ((fibration_iff _).symm.trans ((hF' f).symm.trans (fibration_iff _)))
      ((weakEquivalence_iff _).symm.trans ((hW' f).symm.trans (weakEquivalence_iff _)))) a
  have hP (x) : IsCofibrant ((smallInclusion.{w} A).obj x) :=
    (hC _).2 (AsSmall.down.obj x).2
  have hP' (a : AsSmall.{w} A) (ha : IsCofibrant a) :
      ∃ x, Nonempty ((smallInclusion.{w} A).obj x ≅ a) := by
    have := (hC a).1 ha
    exact ⟨AsSmall.up.obj (CofibrantObject.mk (E.obj a)), ⟨Iso.refl _⟩⟩
  have : (AsSmall.down : AsSmall.{w} (CofibrantObject A) ⥤ _).IsEquivalence :=
    (AsSmall.equiv : CofibrantObject A ≌ AsSmall.{w} (CofibrantObject A)).isEquivalence_inverse
  have : (AsSmall.up : A ⥤ AsSmall.{w} A).IsEquivalence :=
    (AsSmall.equiv : A ≌ AsSmall.{w} A).isEquivalence_functor
  have hq : ((SSet.uliftFunctor.{w, max u v}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  have hL' : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence ((smallInclusion.{w} A).map
      (ComposableArrows.hom (C := AsSmall.{w} (CofibrantObject A)) (n := 1) e.edge)))
      ((nerveAsSmallIso.{u, v, w} (CofibrantObject A)).inv ≫
        SSet.uliftFunctor.{w, max u v}.map L) := by
    refine cast (congrArg (IsLocalizationAt · _) (funext₃ fun _ _ e ↦ propext ?_))
      (isLocalizationAt_small.{w} hL)
    have hι {x y : CofibrantObject A} (f : x ⟶ y) :
        WeakEquivalence f ↔ WeakEquivalence (CofibrantObject.ι.map f) :=
      CofibrantObject.weakEquivalence_homMk_iff f.hom
    exact (hι _).trans (hW' ((smallInclusion.{w} A).map (ComposableArrows.hom
      (C := AsSmall.{w} (CofibrantObject A)) (n := 1) e.edge)))
  refine (isHomotopyColimit_mapCocone_iff_of_isEquivalence E hM hA hW' (fun _ _ f ↦ (hF' f).1)
    ((smallInclusion.{w} A).mapCocone ((AsSmall.up (C := CofibrantObject A)).mapCocone c))).trans ?_
  exact isHomotopyColimit_iff_isColimitDiagram_small (smallInclusion.{w} A) hM hP hP' hL'
    (AsSmall.equiv : I ≌ AsSmall.{max u v} I).symm _

end HigherAlgebra
