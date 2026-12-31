module

public import HigherAlgebra.Quasicategories.NerveHomotopyCategory
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
import HigherAlgebra.Projective.RightExactExtension
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.FunctorHomotopyCategories
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AccessibleFunctorPresentations
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Functors that are determined by projective objects

Let `A` be an abelian category with enough projective objects, and let `N` and `C` be simplicial
sets, where `C` is a quasicategory. Suppose that a full subcategory `S` of `N` is equivalent to `A`
on homotopy categories, by a functor `H`, and let `j` be a map from the nerve of the projective
objects of `A` to `N` with values in `S` that is inverse to `H`. Let `K` be a full subcategory of
`C` that is equivalent to the nerve of a category.

We consider a class `V` of functors `N ⟶ C` such that restriction along `j` is fully faithful on
`V`, and such that every functor from the projective objects to `K` that preserves finite coproducts
is the restriction of a functor in `V`. Let `E` be the class of the functors in `V` that send the
objects of `S` with projective value under `H` to `K`. We show that `E` is equivalent to the nerve
of the category of right exact functors from `A` to the homotopy category of `K`.

Restriction along `j` gives a fully faithful functor from `E` to the functors from the projective
objects to `K`. Hence `E` is the nerve of a category. The right exact functors on `A` are the
functors on the projective objects that preserve finite coproducts, and these are the restrictions
of the functors in `E`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory homotopyCategoryFunctionSpaceComparison)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.ProjectiveObjects

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughProjectives A]
  {N C : SSet.{max u v}} [C.Quasicategory]
  {S : ObjectProperty N.HomotopyCategory} {H : N.HomotopyCategory ⥤ A}
  {j : nerve (isProjective A).FullSubcategory ⟶ N} {K : ObjectProperty C.HomotopyCategory}

omit [Abelian A] [EnoughProjectives A] [C.Quasicategory] in
/-- An object of `S` with projective value under `H` is isomorphic to a value of `j`. -/
private theorem exists_iso_of_projective
    [hS : (mapHomotopyCategory (fullSubcategory N S).ι ⋙ H).IsEquivalence]
    (hj : ∀ p, S ((mapHomotopyCategory j).obj p))
    (a : mapHomotopyCategory j ⋙ H ≅ nerveHomotopyCategoryFunctor _ ⋙ (isProjective A).ι)
    {Y : N.HomotopyCategory} (hY : S Y) (hp : Projective (H.obj Y)) :
    ∃ p, Nonempty ((mapHomotopyCategory j).obj p ≅ Y) := by
  let p : (nerve (isProjective A).FullSubcategory).HomotopyCategory :=
    mk (nerveEquiv.symm ⟨H.obj Y, hp⟩)
  obtain ⟨Y₁, h₁⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq (hj p)
  obtain ⟨Y₂, rfl⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq hY
  refine ⟨p, ⟨eqToIso h₁.symm ≪≫ (mapHomotopyCategory (fullSubcategory N S).ι).mapIso
    ((mapHomotopyCategory (fullSubcategory N S).ι ⋙ H).preimageIso ?_)⟩⟩
  exact H.mapIso (eqToIso h₁) ≪≫ a.app p

variable [K.IsClosedUnderIsomorphisms]
  [HasFiniteColimits (fullSubcategory C K : SSet.{max u v}).HomotopyCategory]
  {V : ObjectProperty ((ihom N).obj C).HomotopyCategory}
  {E : ObjectProperty ((ihom N).obj C).HomotopyCategory}
  {θ : C.HomotopyCategory ⥤ C.HomotopyCategory}
  {T : (fullSubcategory ((ihom N).obj C) E : SSet.{max u v}).HomotopyCategory ⥤
    (A ⥤ᵣ (fullSubcategory C K : SSet.{max u v}).HomotopyCategory)}

/-- Let `H` be an equivalence from the homotopy category of a full subcategory `S` of `N` to `A`,
and let `j` be a map from the nerve of the projective objects to `N` with values in `S` that is
inverse to `H`. Let `K` be a full subcategory of `C` that is equivalent to the nerve of its homotopy
category, and let `θ` be a functor that is isomorphic to the identity on `K`. Let `V` be a class of
functors from `N` to `C` on which restriction along `j` is fully faithful, and suppose that the
functors to `K` that preserve finite coproducts are restrictions of functors in `V`. Let `E` be the
class of the functors in `V` that send the objects of `S` with projective value under `H` to `K`.

Suppose that `T` sends a functor `F` in `E` to a right exact functor `f` with `f (H Y) = θ (F Y)`
for `Y` in `S`, naturally in `F` and `Y`. Then `T` is an equivalence of categories, and `E` is
equivalent to the nerve of its homotopy category. -/
theorem isEquivalence_of_restriction_projective
    [hS : (mapHomotopyCategory (fullSubcategory N S).ι ⋙ H).IsEquivalence]
    (hj : ∀ p, S ((mapHomotopyCategory j).obj p))
    (a : mapHomotopyCategory j ⋙ H ≅ nerveHomotopyCategoryFunctor _ ⋙ (isProjective A).ι)
    (hK : SSet.categoricalEquivalences
      (nerveAdjunction.unit.app (fullSubcategory C K : SSet.{max u v})))
    (t : mapHomotopyCategory (fullSubcategory C K).ι ⋙ θ ≅
      mapHomotopyCategory (fullSubcategory C K).ι)
    (hV : SimplicialMap.IsFullyFaithful
      ((fullSubcategory ((ihom N).obj C) V).ι ≫ (pre j).app C))
    (hE : ∀ F : N ⟶ C, E (functorHomotopyObj F) ↔ V (functorHomotopyObj F) ∧
      ∀ Y, S Y → Projective (H.obj Y) → K ((mapHomotopyCategory F).obj Y))
    (hess : ∀ g : nerve (isProjective A).FullSubcategory ⟶ (fullSubcategory C K : SSet.{max u v}),
      PreservesFiniteCoproducts (mapHomotopyCategory g) → ∃ F : N ⟶ C, V (functorHomotopyObj F) ∧
        AreHomotopic (j ≫ F) (g ≫ (fullSubcategory C K).ι))
    (hT : Nonempty (mapHomotopyCategory (fullSubcategory ((ihom N).obj C) E).ι ⋙
        homotopyCategoryFunctionSpaceComparison N C ⋙
          (Functor.whiskeringLeft _ _ _).obj (mapHomotopyCategory (fullSubcategory N S).ι) ⋙
            (Functor.whiskeringRight _ _ _).obj θ ≅
      T ⋙ RightExactFunctor.forget _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj (mapHomotopyCategory (fullSubcategory N S).ι ⋙ H) ⋙
          (Functor.whiskeringRight _ _ _).obj (mapHomotopyCategory (fullSubcategory C K).ι))) :
    SSet.categoricalEquivalences (nerveAdjunction.unit.app
      (fullSubcategory ((ihom N).obj C) E : SSet.{max u v})) ∧ T.IsEquivalence := by
  let Pr : SSet.{max u v} := nerve (isProjective A).FullSubcategory
  let I := (ihom Pr).map (fullSubcategory C K).ι
  have hI : SimplicialMap.IsFullyFaithful I :=
    FunctorAccessibility.isFullyFaithful_ihom_map_fullSubcategory _ _ K
  -- the values on projective objects
  have val (F : N ⟶ C) (hF : E (functorHomotopyObj F)) (p) :
      K ((mapHomotopyCategory F).obj ((mapHomotopyCategory j).obj p)) :=
    ((hE F).1 hF).2 _ (hj p) (Projective.of_iso (a.app p).symm
      ((nerveHomotopyCategoryFunctor (isProjective A).FullSubcategory).obj p).2)
  -- restriction to the projective objects, with values in the heart
  obtain ⟨κ, hκ⟩ := hI.exists_lift_of_mem_essImage
    ((fullSubcategory _ E).ι ≫ (pre j).app C) fun X ↦ by
      obtain ⟨F, hF⟩ := exists_functorHomotopyObj_eq (mk X.1)
      obtain ⟨g, hg⟩ := exists_comp_fullSubcategory_ι_eq (P := K) (j ≫ F) fun p ↦ by
        rw [mapHomotopyCategory_comp_eq_comp]
        exact val F (hF ▸ (mem_fullSubcategory_obj_zero _ _).1 X.2) p
      refine ⟨functorHomotopyObj g, ⟨eqToIso ?_⟩⟩
      refine (functorHomotopyObj_post g _).trans ?_
      rw [hg, ← functorHomotopyObj_pre, hF]
      rfl
  have fk : SimplicialMap.IsFullyFaithful κ := by
    let k : (fullSubcategory _ E : SSet.{max u v}) ⟶ fullSubcategory _ V :=
      SSet.Subcomplex.lift (fullSubcategory _ E).ι (range_le_fullSubcategory_of_vertices _ _
        fun X ↦ by
          obtain ⟨F, hF⟩ := exists_functorHomotopyObj_eq (mk X.1)
          exact hF ▸ ((hE F).1 (hF ▸ (mem_fullSubcategory_obj_zero _ _).1 X.2)).1)
    have hk : k ≫ (fullSubcategory _ V).ι = (fullSubcategory _ E).ι := SSet.Subcomplex.lift_ι _ _
    have h₁ : SimplicialMap.IsFullyFaithful k :=
      .of_comp (hk ▸ isFullyFaithful_fullSubcategory_ι E) (isFullyFaithful_fullSubcategory_ι V)
    exact .of_comp ((h₁.comp hV).of_areHomotopic hκ.symm) hI
  have hD : SSet.categoricalEquivalences (nerveAdjunction.unit.app
      ((ihom Pr).obj (fullSubcategory C K : SSet.{max u v}))) :=
    categoricalEquivalences_nerveAdjunction_unit_ihom Pr hK
  refine ⟨categoricalEquivalences_nerveAdjunction_unit_of_isFullyFaithful fk hD, ?_⟩
  -- right exact functors as functors on the projective objects
  have := isEquivalence_rightExactRestriction (A := A)
    (B := (fullSubcategory C K : SSet.{max u v}).HomotopyCategory)
  let W : (A ⥤ᵣ (fullSubcategory C K : SSet.{max u v}).HomotopyCategory) ⥤
      Pr.HomotopyCategory ⥤ (fullSubcategory C K : SSet.{max u v}).HomotopyCategory :=
    (rightExactRestriction A _ ⋙ ObjectProperty.ι _) ⋙ (Functor.whiskeringLeft _ _ _).obj
      (nerveHomotopyCategoryFunctor (isProjective A).FullSubcategory)
  have hW : W.Full ∧ W.Faithful := ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := hW
  let J := (Functor.whiskeringRight Pr.HomotopyCategory _ _).obj
    (mapHomotopyCategory (fullSubcategory C K).ι)
  let cmp := homotopyCategoryFunctionSpaceComparison Pr (fullSubcategory C K : SSet.{max u v})
  have hcmp : cmp.IsEquivalence := isEquivalence_functionSpaceComparison Pr hK
  obtain ⟨fκ⟩ := fk.ordinary
  have := fκ.full
  have := fκ.faithful
  obtain ⟨iκ⟩ := hκ.nonempty_mapHomotopyCategory_iso
  have hTW : Nonempty (mapHomotopyCategory κ ⋙ cmp ≅ T ⋙ W) := by
    obtain ⟨iR⟩ := hT
    obtain ⟨j₀, hj₀⟩ := exists_comp_fullSubcategory_ι_eq j hj
    have hj₀' : mapHomotopyCategory j₀ ⋙ mapHomotopyCategory (fullSubcategory N S).ι =
      mapHomotopyCategory j := by rw [← mapHomotopyCategory_comp_eq_comp, hj₀]
    let L := (Functor.whiskeringLeft Pr.HomotopyCategory N.HomotopyCategory
      C.HomotopyCategory).obj (mapHomotopyCategory j)
    let L₀ := (Functor.whiskeringLeft Pr.HomotopyCategory _
      C.HomotopyCategory).obj (mapHomotopyCategory j₀)
    let R := (Functor.whiskeringRight Pr.HomotopyCategory _ _).obj θ
    let i₁ : (mapHomotopyCategory κ ⋙ cmp) ⋙ J ≅ mapHomotopyCategory (fullSubcategory _ E).ι ⋙
        homotopyCategoryFunctionSpaceComparison N C ⋙ L :=
      Functor.isoWhiskerLeft (mapHomotopyCategory κ)
          (functionSpaceComparisonPost Pr (fullSubcategory C K).ι) ≪≫
        Functor.isoWhiskerRight (eqToIso (mapHomotopyCategory_comp_eq_comp κ I).symm ≪≫ iκ ≪≫
          eqToIso (mapHomotopyCategory_comp_eq_comp _ _))
            (homotopyCategoryFunctionSpaceComparison Pr C) ≪≫
          Functor.isoWhiskerLeft (mapHomotopyCategory (fullSubcategory _ E).ι)
            (functionSpaceComparisonPre C j).symm
    let i₂ : ((mapHomotopyCategory κ ⋙ cmp) ⋙ J) ⋙ R ≅ (mapHomotopyCategory κ ⋙ cmp) ⋙ J :=
      Functor.isoWhiskerLeft (mapHomotopyCategory κ ⋙ cmp)
        ((Functor.whiskeringRight Pr.HomotopyCategory _ _).mapIso t)
    let W' := RightExactFunctor.forget A (fullSubcategory C K : SSet.{max u v}).HomotopyCategory
    let i₃ : (T ⋙ W) ⋙ J ≅ (T ⋙ W' ⋙ (Functor.whiskeringLeft _ _ _).obj
        (mapHomotopyCategory (fullSubcategory N S).ι ⋙ H) ⋙ (Functor.whiskeringRight _ _ _).obj
          (mapHomotopyCategory (fullSubcategory C K).ι)) ⋙ L₀ :=
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (T ⋙ W')
        ((Functor.whiskeringLeft _ _ _).mapIso a.symm)) J ≪≫ eqToIso (by rw [← hj₀']; rfl)
    exact ⟨Functor.fullyFaithfulCancelRight J (i₂.symm ≪≫ Functor.isoWhiskerRight i₁ R ≪≫
      eqToIso (by simp only [L, ← hj₀']; rfl) ≪≫ Functor.isoWhiskerRight iR L₀ ≪≫ i₃.symm)⟩
  obtain ⟨i⟩ := hTW
  have : T.Faithful := Functor.Faithful.of_comp_iso i.symm
  have : T.Full := Functor.Full.of_comp_faithful_iso i.symm
  refine { essSurj := ⟨fun f ↦ ?_⟩ }
  obtain ⟨g, hg⟩ := exists_functorHomotopyObj_eq (cmp.objPreimage (W.obj f))
  let ig : cmp.obj (functorHomotopyObj g) ≅ W.obj f := eqToIso (by rw [hg]) ≪≫
    cmp.objObjPreimageIso (W.obj f)
  obtain ⟨ig'⟩ := nonempty_functionSpaceComparison_obj_iso g
  have hgp : PreservesFiniteCoproducts (mapHomotopyCategory g) := by
    refine ⟨fun n ↦ ?_⟩
    have : PreservesColimitsOfShape (Discrete (Fin n)) (W.obj f) :=
      inferInstanceAs (PreservesColimitsOfShape _ (nerveHomotopyCategoryFunctor
        (isProjective A).FullSubcategory ⋙ (isProjective A).ι ⋙ f.obj))
    exact preservesColimitsOfShape_of_natIso (ig.symm ≪≫ ig')
  obtain ⟨F, hF, h⟩ := hess g hgp
  -- the functor `F` lies in `E`
  obtain ⟨iF⟩ := h.nonempty_mapHomotopyCategory_iso
  have hF' : E (functorHomotopyObj F) := (hE F).2 ⟨hF, fun Y hY hp ↦ by
    obtain ⟨p, ⟨i⟩⟩ := exists_iso_of_projective hj a hY hp
    refine K.prop_of_iso ((eqToIso ?_ ≪≫ iF.app p).symm ≪≫ (mapHomotopyCategory F).mapIso i)
      (?_ : K ((mapHomotopyCategory (g ≫ (fullSubcategory C K).ι)).obj p))
    · rw [mapHomotopyCategory_comp_eq_comp]; rfl
    · rw [mapHomotopyCategory_comp_eq_comp]
      exact mapHomotopyCategory_fullSubcategory_ι_obj_mem _⟩
  obtain ⟨X, hX⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq hF'
  -- the object `X` is sent to `g`
  obtain ⟨fI⟩ := hI.ordinary
  have := fI.full
  have := fI.faithful
  let iX : (mapHomotopyCategory I).obj ((mapHomotopyCategory κ).obj X) ≅
      (mapHomotopyCategory I).obj (functorHomotopyObj g) :=
    eqToIso (by rw [mapHomotopyCategory_comp_eq_comp]; rfl) ≪≫ iκ.app X ≪≫
      eqToIso (by rw [mapHomotopyCategory_comp_eq_comp, Functor.comp_obj, hX,
        functorHomotopyObj_pre]) ≪≫ ((areHomotopic_iff_nonempty_iso _ _).1 h).some ≪≫
          eqToIso (functorHomotopyObj_post _ _).symm
  exact ⟨X, ⟨W.preimageIso (i.symm.app X ≪≫ cmp.mapIso ((mapHomotopyCategory I).preimageIso iX) ≪≫
    ig)⟩⟩

end HigherAlgebra.ProjectiveObjects
