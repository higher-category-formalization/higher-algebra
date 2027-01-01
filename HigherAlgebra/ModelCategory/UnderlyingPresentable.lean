module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter6.SlicePresentability
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
import HigherAlgebra.Localization.Composition
import HigherAlgebra.Localization.MarkedReplacement
import HigherAlgebra.Localization.UniverseLift
import HigherAlgebra.ModelCategory.Recognition
import HigherAlgebra.ModelCategory.RelativeNerveLocalization
import HigherAlgebra.ModelCategory.ReplacementNerves
import HigherAlgebra.ModelCategory.SimplicialNerveLocalization
import HigherAlgebra.Presentable.UniverseLift
import HigherToposTheory.Chapter2.SimplicialPresheafChangeOfBaseEquivalence
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter5.CombinatorialModelPresentability
import HigherToposTheory.Chapter6.AccessibleBousfieldLocalizationsUnconditional
-- The criterion for a Quillen adjunction by its right adjoint is private there.
import all HigherToposTheory.Chapter5.EnrichedPresheafRealizationQuillen

/-!
# The underlying `∞`-category of a combinatorial model category is presentable

Let `A` be a combinatorial model category. We show that the localization of the nerve of the
category of cofibrant objects at the weak equivalences is a presentable `∞`-category
(`isPresentableQuasicategory_of_isLocalizationAt`). No simplicial enrichment of `A` is assumed, and
the universes of the objects and of the morphisms of `A` are arbitrary.

By Dugger's theorem there is a Quillen equivalence from a combinatorial simplicial model category
`N` of simplicial presheaves to `A`. It induces an equivalence between the localizations of the
categories of cofibrant objects. For `N`, this localization agrees with the localization of the
category of bifibrant objects, which is the simplicial nerve of that category. The simplicial nerve
is presentable.

The categories `A` and `N` lie in different universes. So we replace both by small copies in a
common universe, with the transported model structures, and use that presentability can be tested
after a universe lift.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.MarkedSSet HigherAlgebra.ModelCategory
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe t w v u v' u'

namespace HigherAlgebra

section Equivalence

variable {A : Type u} [Category.{v} A] [ModelCategory A] {B : Type u'} [Category.{v'} B]
  [ModelCategory B]

omit [ModelCategory A] [ModelCategory B] in
private theorem iff_inverse_map (e : A ≌ B) {P : MorphismProperty A} {Q : MorphismProperty B}
    [Q.RespectsIso] (h : P = Q.inverseImage e.functor) ⦃x y : B⦄ (f : x ⟶ y) :
    P (e.inverse.map f) ↔ Q f := by
  rw [h]
  exact Q.arrow_mk_iso_iff (Arrow.isoMk (e.counitIso.app x) (e.counitIso.app y)
    (e.counitIso.hom.naturality f).symm)

/-- An equivalence of model categories whose functor preserves and reflects weak equivalences and
fibrations is a Quillen equivalence. -/
private theorem exists_isQuillenAdjunction (e : A ≌ B)
    (hW : weakEquivalences A = (weakEquivalences B).inverseImage e.functor)
    (hF : fibrations A = (fibrations B).inverseImage e.functor) :
    ∃ q : IsQuillenAdjunction e.toAdjunction, q.WeakEquivalenceCriterion := by
  refine ⟨EnrichedPresheafWeightedRealization.isQuillenAdjunction_of_right
    (fun _ _ p hp ↦ (iff_inverse_map e hF p).2 hp)
    fun _ _ p hp ↦ ⟨(iff_inverse_map e hF p).2 hp.1, (iff_inverse_map e hW p).2 hp.2⟩,
    fun X Y _ _ f ↦ ?_⟩
  rw [weakEquivalence_iff, weakEquivalence_iff, hW, Adjunction.homEquiv_counit]
  exact ((weakEquivalences B).cancel_right_of_respectsIso _ (e.counit.app Y)).symm

end Equivalence

section AsSmall

variable {C : Type u} [Category.{v} C] [CategoryWithWeakEquivalences C]

/-- The weak equivalences of the small copy of a category. -/
private abbrev smallWeakEquivalences (C : Type u) [Category.{v} C]
    [CategoryWithWeakEquivalences C] : CategoryWithWeakEquivalences (AsSmall.{t} C) :=
  ⟨(weakEquivalences C).inverseImage AsSmall.down⟩

/-- A localization of the nerve of a category at the weak equivalences gives one of the nerve of its
small copy. -/
private theorem isLocalizationAt_asSmall {D : SSet.{max u v}} [D.Quasicategory] {L : nerve C ⟶ D}
    (hL : IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge)) L) :
    letI := smallWeakEquivalences.{t} C
    IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := AsSmall.{t} C) (n := 1) e.edge))
      ((nerveAsSmallIso.{u, v, t} C).inv ≫ SSet.uliftFunctor.{t, max u v}.map L) := by
  let := smallWeakEquivalences.{t} C
  let i := nerveAsSmallIso.{u, v, t} C
  let W : Set ((Δ[1] : SSet.{max u v t}) ⟶ nerve (AsSmall.{t} C)) :=
    {e | WeakEquivalence (ComposableArrows.hom (C := AsSmall.{t} C) (n := 1) (SSet.yonedaEquiv e))}
  have : ((SSet.uliftFunctor.{t, max u v}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  have hL' : i.hom ≫ i.inv ≫ SSet.uliftFunctor.{t, max u v}.map L =
      SSet.uliftFunctor.{t, max u v}.map L := Iso.hom_inv_id_assoc _ _
  have h := Localization.isLocalizationAt_of_isIso_comp (W := W) (i := i.hom)
    (g := i.inv ≫ SSet.uliftFunctor.{t, max u v}.map L) ?_
  · refine cast (congrArg (IsLocalizationAt · _) (funext₃ fun _ _ e ↦ ?_)) h
    change WeakEquivalence (ComposableArrows.hom (C := AsSmall.{t} C) (n := 1)
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) = _
    rw [Equiv.apply_symm_apply]
  · rw [hL']
    refine cast (congrArg (IsLocalizationAt · _) (funext₃ fun _ _ e ↦ ?_))
      (Localization.isLocalizationAt_uliftFunctor_map.{t} hL)
    change _ = WeakEquivalence (ComposableArrows.hom (C := AsSmall.{t} C) (n := 1)
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ i.hom)))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, weakEquivalence_iff, weakEquivalence_iff]
    rfl

end AsSmall

section Inclusion

variable {C B : Type u} [Category.{v} C] [Category.{v} B] [CategoryWithWeakEquivalences C]
  [(weakEquivalences C).ContainsIdentities] [(weakEquivalences C).IsStableUnderComposition]
  [ModelCategory B]

/-- Let `K` be a fully faithful functor whose essential image is the full subcategory given by `P`.
If `K` preserves and reflects weak equivalences, then the nerve of `C` and the nerve of this full
subcategory have equivalent localizations at the weak equivalences. -/
private theorem exists_categoricalEquivalences_lift (P : ObjectProperty B) (K : C ⥤ B) [K.Full]
    [K.Faithful] (hW : ∀ ⦃x y : C⦄ (f : x ⟶ y), WeakEquivalence (K.map f) ↔ WeakEquivalence f)
    (hP : ∀ x, P (K.obj x)) (hP' : ∀ b, P b → ∃ x, Nonempty (K.obj x ≅ b))
    {X Y : SSet.{max u v}} [X.Quasicategory] [Y.Quasicategory] {L : nerve C ⟶ X}
    {L' : nerve P.FullSubcategory ⟶ Y}
    (hL : IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge)) L)
    (hL' : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := P.FullSubcategory) (n := 1) e.edge)) L') :
    ∃ k : X ⟶ Y, SSet.categoricalEquivalences k := by
  have : (P.lift K hP).EssSurj := ⟨fun b ↦ (hP' b.1 b.2).imp fun _ ⟨e⟩ ↦
    ⟨P.isoMk e⟩⟩
  have : (P.lift K hP).IsEquivalence := { }
  refine exists_categoricalEquivalences_of_isLocalizationAt
    (absoluteCartesianEquivalences_relativeNerveMap_of_isEquivalence ?_ (P.lift K hP) ?_) hL hL'
  · intro x y f hf
    have : IsIso f := hf
    exact (weakEquivalence_iff _).1 ((weakEquivalence_iff_of_objectProperty B f).2
      (inferInstanceAs (WeakEquivalence (P.ι.map f))))
  · exact fun _ _ f ↦ (weakEquivalence_iff_of_objectProperty B _).trans (hW f)

end Inclusion

section SmallModel

variable {A : Type u} [Category.{v} A] [ModelCategory A] [ModelCategory (AsSmall.{t} A)]

/-- In the transported model structure on the small copy of a model category, an object is cofibrant
or fibrant if and only if it is so in the given model category. -/
private theorem isCofibrant_isFibrant_iff
    (hW : weakEquivalences (AsSmall.{t} A) = (weakEquivalences A).inverseImage AsSmall.down)
    (hF : fibrations (AsSmall.{t} A) = (fibrations A).inverseImage AsSmall.down) (a : A) :
    (IsCofibrant (AsSmall.up.{v, u, t}.obj a) ↔ IsCofibrant a) ∧
      (IsFibrant (AsSmall.up.{v, u, t}.obj a) ↔ IsFibrant a) := by
  let e : AsSmall.{t} A ≌ A := AsSmall.equiv.symm
  obtain ⟨q, -⟩ := exists_isQuillenAdjunction e hW hF
  obtain ⟨q', -⟩ := exists_isQuillenAdjunction e.symm
    (ext _ _ fun _ _ f ↦ (iff_inverse_map e hW f).symm)
    (ext _ _ fun _ _ f ↦ (iff_inverse_map e hF f).symm)
  exact ⟨⟨fun _ ↦ q.isCofibrant_obj (AsSmall.up.obj a), fun _ ↦ q'.isCofibrant_obj a⟩,
    ⟨fun _ ↦ q'.isFibrant_obj (AsSmall.up.obj a), fun _ ↦ q.isFibrant_obj a⟩⟩

/-- Let the small copy of a model category have the transported model structure. The localization of
the nerve of the category of its cofibrant objects is the universe lift of the one for the given
model category. -/
private theorem exists_categoricalEquivalences_cofibrantObject
    (hW : weakEquivalences (AsSmall.{t} A) = (weakEquivalences A).inverseImage AsSmall.down)
    (hF : fibrations (AsSmall.{t} A) = (fibrations A).inverseImage AsSmall.down)
    {D : SSet.{max u v}} [D.Quasicategory] {L : nerve (CofibrantObject A) ⟶ D}
    (hL : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject A) (n := 1) e.edge)) L)
    {Y : SSet.{max u v t}} [Y.Quasicategory] {L' : nerve (CofibrantObject (AsSmall.{t} A)) ⟶ Y}
    (hL' : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject (AsSmall.{t} A)) (n := 1) e.edge)) L') :
    ∃ k : SSet.uliftFunctor.{t, max u v}.obj D ⟶ Y, SSet.categoricalEquivalences k := by
  let := smallWeakEquivalences.{t} (CofibrantObject A)
  have : (weakEquivalences (AsSmall.{t} (CofibrantObject A))).ContainsIdentities :=
    inferInstanceAs ((weakEquivalences (CofibrantObject A)).inverseImage _).ContainsIdentities
  have : (weakEquivalences (AsSmall.{t} (CofibrantObject A))).IsStableUnderComposition :=
    inferInstanceAs ((weakEquivalences (CofibrantObject A)).inverseImage _).IsStableUnderComposition
  have : ((SSet.uliftFunctor.{t, max u v}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  have : (AsSmall.down : AsSmall.{t} (CofibrantObject A) ⥤ _).IsEquivalence :=
    (AsSmall.equiv : CofibrantObject A ≌ AsSmall.{t} (CofibrantObject A)).isEquivalence_inverse
  have : (AsSmall.up : A ⥤ AsSmall.{t} A).IsEquivalence :=
    (AsSmall.equiv : A ≌ AsSmall.{t} A).isEquivalence_functor
  exact exists_categoricalEquivalences_lift (cofibrantObjects (AsSmall.{t} A))
    (AsSmall.down ⋙ CofibrantObject.ι ⋙ AsSmall.up)
    (fun x y f ↦ by
      rw [weakEquivalence_iff, hW]
      exact ((weakEquivalence_iff _).symm.trans (weakEquivalence_iff_of_objectProperty A
        (AsSmall.down.map f)).symm).trans
          ((weakEquivalence_iff _).trans (weakEquivalence_iff f).symm))
    (fun x ↦ (isCofibrant_isFibrant_iff hW hF _).1.2 (AsSmall.down.obj x).2)
    (fun b hb ↦ ⟨AsSmall.up.obj ⟨AsSmall.down.obj b,
      (isCofibrant_isFibrant_iff hW hF (AsSmall.down.obj b)).1.1 hb⟩, ⟨Iso.refl _⟩⟩)
    (isLocalizationAt_asSmall.{t} hL) hL'

end SmallModel

section Simplicial

variable {N : Type (w + 1)} [Category.{w} N] [SimplicialCategory N] [ModelCategory N]
  [ModelCategory (AsSmall.{t} N)]

/-- Let the small copy of a combinatorial simplicial model category have the transported model
structure. The localization of the nerve of the category of its cofibrant objects at the weak
equivalences is presentable. -/
private theorem isPresentableQuasicategory_asSmall (hN : IsCombinatorialModelCategory.{w} N)
    (hS : IsSimplicialModelCategory.{w} N) (hN' : IsCombinatorialModelCategory.{w} (AsSmall.{t} N))
    (hW : weakEquivalences (AsSmall.{t} N) = (weakEquivalences N).inverseImage AsSmall.down)
    (hF : fibrations (AsSmall.{t} N) = (fibrations N).inverseImage AsSmall.down)
    {Y : SSet.{max t (w + 1)}} [Y.Quasicategory] {L : nerve (CofibrantObject (AsSmall.{t} N)) ⟶ Y}
    (hL : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject (AsSmall.{t} N)) (n := 1) e.edge)) L) :
    IsPresentableQuasicategory.{w} Y := by
  have := BifibrantNerve.quasicategory hS
  let S := AsSmall.{w + 1} (BifibrantObject N)
  let := smallWeakEquivalences.{w + 1} (BifibrantObject N)
  let := smallWeakEquivalences.{t} S
  have : (weakEquivalences S).ContainsIdentities :=
    inferInstanceAs ((weakEquivalences (BifibrantObject N)).inverseImage _).ContainsIdentities
  have : (weakEquivalences S).IsStableUnderComposition :=
    inferInstanceAs ((weakEquivalences (BifibrantObject N)).inverseImage _).IsStableUnderComposition
  have : (weakEquivalences (AsSmall.{t} S)).ContainsIdentities :=
    inferInstanceAs ((weakEquivalences S).inverseImage _).ContainsIdentities
  have : (weakEquivalences (AsSmall.{t} S)).IsStableUnderComposition :=
    inferInstanceAs ((weakEquivalences S).inverseImage _).IsStableUnderComposition
  have : ((SSet.uliftFunctor.{t, w + 1}).obj (bifibrantNerve N)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : (AsSmall.down : S ⥤ _).IsEquivalence :=
    (AsSmall.equiv : BifibrantObject N ≌ S).isEquivalence_inverse
  have : (AsSmall.down : AsSmall.{t} S ⥤ _).IsEquivalence :=
    (AsSmall.equiv : S ≌ AsSmall.{t} S).isEquivalence_inverse
  have : (AsSmall.up : N ⥤ AsSmall.{t} N).IsEquivalence :=
    (AsSmall.equiv : N ≌ AsSmall.{t} N).isEquivalence_functor
  obtain ⟨L₀, hL₀⟩ := exists_isLocalizationAt_bifibrantNerve hN hS
  have hL₁ : IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := S) (n := 1) e.edge)) L₀ := by
    refine cast (congrArg (IsLocalizationAt · _) (funext₃ fun _ _ e ↦ ?_)) hL₀
    rw [weakEquivalence_iff, weakEquivalence_iff]
    rfl
  obtain ⟨Z, _, M, hM⟩ := Localization.exists_isLocalizationAt
    (nerve (BifibrantObject (AsSmall.{t} N))) fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := BifibrantObject (AsSmall.{t} N)) (n := 1) e.edge)
  obtain ⟨k, hk⟩ := exists_categoricalEquivalences_lift (bifibrantObjects (AsSmall.{t} N))
    (AsSmall.down ⋙ AsSmall.down ⋙ BifibrantObject.ι ⋙ AsSmall.up)
    (fun x y f ↦ by
      rw [weakEquivalence_iff, hW, weakEquivalence_iff]
      exact (weakEquivalence_iff _).symm.trans ((weakEquivalence_iff_of_objectProperty N
        (AsSmall.down.map (AsSmall.down.map f))).symm.trans (weakEquivalence_iff _)))
    (fun x ↦ ⟨(isCofibrant_isFibrant_iff hW hF _).1.2 (AsSmall.down.obj (AsSmall.down.obj x)).2.1,
      (isCofibrant_isFibrant_iff hW hF _).2.2 (AsSmall.down.obj (AsSmall.down.obj x)).2.2⟩)
    (fun b hb ↦ ⟨AsSmall.up.obj (AsSmall.up.obj ⟨AsSmall.down.obj b,
      (isCofibrant_isFibrant_iff hW hF (AsSmall.down.obj b)).1.1 hb.1,
      (isCofibrant_isFibrant_iff hW hF (AsSmall.down.obj b)).2.1 hb.2⟩), ⟨Iso.refl _⟩⟩)
    (isLocalizationAt_asSmall.{t} hL₁) hM
  obtain ⟨l, hl⟩ := exists_categoricalEquivalences_of_isLocalizationAt
    (equivalentReplacementNerves_of_combinatorial _ hN').2.2.2.1 hM hL
  exact ((Presentable.isPresentableQuasicategory_uliftFunctor_obj.{w, t, w + 1}
    (isPresentableQuasicategory_bifibrantNerve hN hS)).of_categoricalEquivalences hk
      ).of_categoricalEquivalences hl

end Simplicial

/-- Let `A` be a combinatorial model category. The localization of the nerve of the category of
cofibrant objects of `A` at the weak equivalences is a presentable `∞`-category. -/
theorem isPresentableQuasicategory_of_isLocalizationAt {A : Type u} [Category.{v} A]
    [ModelCategory A] (hA : IsCombinatorialModelCategory.{w} A) {D : SSet.{max u v}}
    [D.Quasicategory] {L : nerve (CofibrantObject A) ⟶ D}
    (hL : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject A) (n := 1) e.edge)) L) :
    IsPresentableQuasicategory.{w} D := by
  have := hA.isLocallyPresentable
  obtain ⟨_, hW₁, hF₁, hM⟩ := exists_modelCategory_of_equivalence.{w}
    (ShrinkHoms.equivalence.{w} A).symm inferInstance hA
  let := kanQuillenModelCategory.{w}
  have := hM.isLocallyPresentable
  obtain ⟨J, _, F, _, hN, -, hS, -, q, hq⟩ :=
    CombinatorialModelPresentability.exists_duggerPresentation_of_combinatorial _ hM
  let := WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
  obtain ⟨_, hW₂, hF₂, hN'⟩ := exists_modelCategory_of_equivalence.{w}
    (AsSmall.equiv : (Jᵒᵖ ⥤ SSet.{w}) ≌ AsSmall.{max u v} _).symm inferInstance hN
  obtain ⟨_, hW₃, hF₃, hA'⟩ := exists_modelCategory_of_equivalence.{w}
    (AsSmall.equiv : A ≌ AsSmall.{w + 1} _).symm inferInstance hA
  obtain ⟨q₁, hq₁⟩ := exists_isQuillenAdjunction _ hW₁ hF₁
  obtain ⟨q₂, hq₂⟩ := exists_isQuillenAdjunction _ hW₂ hF₂
  let e : AsSmall.{w + 1} A ≌ A := AsSmall.equiv.symm
  obtain ⟨q₃, hq₃⟩ := exists_isQuillenAdjunction e.symm
    (ext _ _ fun _ _ f ↦ (iff_inverse_map e hW₃ f).symm)
    (ext _ _ fun _ _ f ↦ (iff_inverse_map e hF₃ f).symm)
  obtain ⟨Y, _, M, hM⟩ := Localization.exists_isLocalizationAt
    (nerve (CofibrantObject (AsSmall.{max u v} (Jᵒᵖ ⥤ SSet.{w})))) fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject (AsSmall.{max u v} _)) (n := 1) e.edge)
  obtain ⟨Z, _, M', hM'⟩ := Localization.exists_isLocalizationAt
    (nerve (CofibrantObject (AsSmall.{w + 1} A))) fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject (AsSmall.{w + 1} A)) (n := 1) e.edge)
  obtain ⟨k, hk⟩ := exists_categoricalEquivalences_of_isLocalizationAt
    (absoluteCartesianEquivalences_cofibrantMarkedNerveMap hN' hA' _
      (((q₂.comp q).comp q₁).weakEquivalenceCriterion_comp q₃
        ((q₂.comp q).weakEquivalenceCriterion_comp q₁
          (q₂.weakEquivalenceCriterion_comp q hq₂ hq) hq₁) hq₃)) hM hM'
  obtain ⟨l, hl⟩ := exists_categoricalEquivalences_cofibrantObject hW₃ hF₃ hL hM'
  have : ((SSet.uliftFunctor.{w + 1, max u v}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  exact Presentable.isPresentableQuasicategory_of_uliftFunctor
    ((isPresentableQuasicategory_iff_of_categoricalEquivalences hl).2
      ((isPresentableQuasicategory_asSmall hN hS hN' hW₂ hF₂ hM).of_categoricalEquivalences hk))

end HigherAlgebra
