module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter1.NerveReconstruction
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.CategoryTheory.UniqueUpToIso
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.FunctorHomotopyCategories
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.RightTExactTruncation
import HigherAlgebra.Stable.TExactFunctor
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Functors that are determined by a functor to the heart

Let `D` be a stable quasicategory with a t-structure and let `j` be a functor from an ordinary
category `A` to the heart of `D`. We consider the right t-exact functors from `D` to a stable
quasicategory `C` with a t-structure that send the images of the projective objects of `A` to the
heart of `C`. Such a functor `F` gives a functor from `A` to `C≤0`: apply `j`, then `F`, and then
the truncation. We say that `j` has the universal property for functors to `C`
(`HasUniversalRestriction`) if this construction gives an equivalence between these functors `F` and
the right exact functors from `A` to the heart of `C`.

We prove two formal consequences. If the universal property holds for functors from `D` to itself,
then `j` is right exact. If `j` and `j'` are functors from `A` to the hearts of `D` and `C` that
both have the universal property, then a functor `F : D ⟶ C` that corresponds to `j'` is an
equivalence. It preserves and detects both halves of the t-structures.

For the second statement we use that these functors can be composed. This needs the fact that for a
right t-exact functor `G` the truncation of `G x` depends only on the truncation of `x`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory homotopyCategoryFunctionSpaceComparison)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe v u w

namespace HigherAlgebra.Stable

section Definitions

variable {A : Type u} [Category.{v} A] {D C : SSet.{w}}

/-- A functor `F : D ⟶ C` between quasicategories with classes `(P, Q)` and `(P', Q')` is right
t-exact and sends the projective objects of `A`, which are viewed in `P ⊓ Q` by the functor `j`, to
`P' ⊓ Q'`. -/
@[expose] def IsRightTExactOnProjectives (P Q : ObjectProperty D.HomotopyCategory)
    (P' Q' : ObjectProperty C.HomotopyCategory)
    (j : A ⥤ (fullSubcategory D (P ⊓ Q) : SSet.{w}).HomotopyCategory) (F : D ⟶ C) : Prop :=
  (IsExact F ∧ ∀ X, P X → P' ((mapHomotopyCategory F).obj X)) ∧ ∀ a : A, Projective a →
    (P' ⊓ Q') ((mapHomotopyCategory ((fullSubcategory D (P ⊓ Q)).ι ≫ F)).obj (j.obj a))

/-- The functor `f : A ⥤ C` is isomorphic to the composite of `k : A ⥤ D`, the functor `F : D ⟶ C`
and the truncation `τ` to `C≤0`. -/
@[expose] def InducesAfterTruncation {Q' : ObjectProperty C.HomotopyCategory}
    (k : A ⥤ D.HomotopyCategory) (τ : C ⟶ (fullSubcategory C Q' : SSet.{w})) (F : D ⟶ C)
    (f : A ⥤ C.HomotopyCategory) : Prop :=
  Nonempty (k ⋙ mapHomotopyCategory F ⋙ mapHomotopyCategory (τ ≫ (fullSubcategory C Q').ι) ≅ f)

/-- The functor that sends `F : D ⟶ C` in a class `S` to the composite of `k : A ⥤ D`, `F` and the
functor `θ`. -/
@[expose] noncomputable def restrictAlong {E : Type*} [Category* E]
    (S : ObjectProperty ((ihom D).obj C).HomotopyCategory) (k : A ⥤ D.HomotopyCategory)
    (θ : C.HomotopyCategory ⥤ E) :
    (fullSubcategory _ S : SSet.{w}).HomotopyCategory ⥤ A ⥤ E :=
  mapHomotopyCategory (fullSubcategory _ S).ι ⋙ homotopyCategoryFunctionSpaceComparison D C ⋙
    (Functor.whiskeringLeft _ _ _).obj k ⋙ (Functor.whiskeringRight _ _ _).obj θ

end Definitions

section Restriction

variable {A : Type u} [Category.{v} A] {D C : SSet.{w}}
  {S : ObjectProperty ((ihom D).obj C).HomotopyCategory} {k : A ⥤ D.HomotopyCategory}

/-- The value of `restrictAlong` at the object of a functor `F`. -/
theorem nonempty_restrictAlong_obj_iso {E : Type*} [Category* E] {θ : C.HomotopyCategory ⥤ E}
    {F : D ⟶ C}
    {X : (fullSubcategory _ S : SSet.{w}).HomotopyCategory}
    (hX : (mapHomotopyCategory (fullSubcategory _ S).ι).obj X = functorHomotopyObj F) :
    Nonempty ((restrictAlong S k θ).obj X ≅ k ⋙ mapHomotopyCategory F ⋙ θ) := by
  obtain ⟨i⟩ := nonempty_functionSpaceComparison_obj_iso F
  exact ⟨((Functor.whiskeringLeft _ _ _).obj k ⋙ (Functor.whiskeringRight _ _ _).obj θ).mapIso
    ((homotopyCategoryFunctionSpaceComparison D C).mapIso (eqToIso hX) ≪≫ i)⟩

end Restriction

section Composition

variable {A : Type u} [Category.{v} A] {D C B : SSet.{w}}
  {P Q : ObjectProperty D.HomotopyCategory} {P' Q' : ObjectProperty C.HomotopyCategory}
  {P₂ Q₂ : ObjectProperty B.HomotopyCategory}
  {j : A ⥤ (fullSubcategory D (P ⊓ Q) : SSet.{w}).HomotopyCategory}
  {j' : A ⥤ (fullSubcategory C (P' ⊓ Q') : SSet.{w}).HomotopyCategory}
  {k : A ⥤ B.HomotopyCategory} {F : D ⟶ C} {G : C ⟶ B}

private theorem mapHomotopyCategory_id_eq (D : SSet.{w}) : mapHomotopyCategory (𝟙 D) = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id D)

/-- The identity is right t-exact and sends the projective objects to the heart. -/
private theorem IsRightTExactOnProjectives.id (P Q : ObjectProperty D.HomotopyCategory)
    (j : A ⥤ (fullSubcategory D (P ⊓ Q) : SSet.{w}).HomotopyCategory) :
    IsRightTExactOnProjectives P Q P Q j (𝟙 D) := by
  refine ⟨⟨.id D, fun X hX ↦ ?_⟩, fun a _ ↦ ?_⟩
  · rw [mapHomotopyCategory_id_eq]
    exact hX
  · rw [Category.comp_id]
    exact mapHomotopyCategory_fullSubcategory_ι_obj_mem _

variable [C.Quasicategory] [B.Quasicategory]

/-- The identity induces the functor `j` to the heart. -/
private theorem InducesAfterTruncation.id [D.Quasicategory]
    (j : A ⥤ (fullSubcategory D (P ⊓ Q) : SSet.{w}).HomotopyCategory)
    {τ : D ⟶ (fullSubcategory D Q : SSet.{w})}
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory D Q).ι) :
    InducesAfterTruncation (j ⋙ mapHomotopyCategory (fullSubcategory D (P ⊓ Q)).ι) τ (𝟙 D)
      (j ⋙ mapHomotopyCategory (fullSubcategory D (P ⊓ Q)).ι) := by
  obtain ⟨i⟩ := (areHomotopic_ι_comp_leftAdjoint (inf_le_right : P ⊓ Q ≤ Q)
    hτ).nonempty_mapHomotopyCategory_iso
  rw [mapHomotopyCategory_comp_eq_comp] at i
  refine ⟨eqToIso ?_ ≪≫ Functor.isoWhiskerLeft j i⟩
  rw [mapHomotopyCategory_id_eq]
  rfl

/-- Suppose that `F : D ⟶ C` gives the functor `j'` from `A` to the heart of `C`, and that
`G : C ⟶ B` gives the functor `k` from `A` to `B`. Then `F ≫ G` gives `k`. If `F` and `G` are right
t-exact and send the projective objects to the heart, then so does `F ≫ G`. -/
private theorem IsRightTExactOnProjectives.comp (hC : IsStable C) (hB : IsStable B)
    (tC : IsTStructure P' Q') (tB : IsTStructure P₂ Q₂) {τ : C ⟶ (fullSubcategory C Q' : SSet.{w})}
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q').ι)
    {τ₂ : B ⟶ (fullSubcategory B Q₂ : SSet.{w})}
    (hτ₂ : IsQuasicategoryLeftAdjoint τ₂ (fullSubcategory B Q₂).ι)
    (hF : IsRightTExactOnProjectives P Q P' Q' j F)
    (hG : IsRightTExactOnProjectives P' Q' P₂ Q₂ j' G)
    (rF : InducesAfterTruncation (j ⋙ mapHomotopyCategory (fullSubcategory D (P ⊓ Q)).ι) τ F
      (j' ⋙ mapHomotopyCategory (fullSubcategory C (P' ⊓ Q')).ι))
    (rG : InducesAfterTruncation
      (j' ⋙ mapHomotopyCategory (fullSubcategory C (P' ⊓ Q')).ι) τ₂ G k) :
    IsRightTExactOnProjectives P Q P₂ Q₂ j (F ≫ G) ∧
      InducesAfterTruncation (j ⋙ mapHomotopyCategory (fullSubcategory D (P ⊓ Q)).ι) τ₂ (F ≫ G)
        k := by
  have := tB.1
  have := tB.2.1
  obtain ⟨i⟩ := rF
  obtain ⟨i'⟩ := rG
  let J := j ⋙ mapHomotopyCategory (fullSubcategory D (P ⊓ Q)).ι
  obtain ⟨t⟩ := (areHomotopic_ι_comp_leftAdjoint le_rfl hτ).nonempty_mapHomotopyCategory_iso
  obtain ⟨m⟩ := tC.nonempty_truncation_comp_iso hC hB tB hG.1.1 hG.1.2 hτ hτ₂
  simp only [mapHomotopyCategory_comp_eq_comp] at i i' t m
  refine ⟨⟨⟨hF.1.1.comp hG.1.1, fun X hX ↦ ?_⟩, fun a ha ↦ ?_⟩, ⟨?_⟩⟩
  · rw [mapHomotopyCategory_comp_eq_comp]
    exact hG.1.2 _ (hF.1.2 _ hX)
  · have h₁ := hF.2 a ha
    have h₂ := hG.2 a ha
    simp only [mapHomotopyCategory_comp_eq_comp] at h₁ h₂ ⊢
    obtain ⟨Y, hY⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq h₁.2
    have e : (J ⋙ mapHomotopyCategory F).obj a ≅
        (j' ⋙ mapHomotopyCategory (fullSubcategory C (P' ⊓ Q')).ι).obj a :=
      (eqToIso hY).symm ≪≫ (t.app Y).symm ≪≫ (mapHomotopyCategory τ ⋙
        mapHomotopyCategory (fullSubcategory C Q').ι).mapIso (eqToIso hY) ≪≫ i.app a
    exact (P₂ ⊓ Q₂).prop_of_iso ((mapHomotopyCategory G).mapIso e.symm) h₂
  · simp only [mapHomotopyCategory_comp_eq_comp]
    exact Functor.isoWhiskerLeft (J ⋙ mapHomotopyCategory F) m ≪≫
      Functor.isoWhiskerRight i (mapHomotopyCategory G ⋙ mapHomotopyCategory τ₂ ⋙
        mapHomotopyCategory (fullSubcategory B Q₂).ι) ≪≫ i'

end Composition

section Inverse

variable {D C : SSet.{w}} [D.Quasicategory] [C.Quasicategory]
  {P Q : ObjectProperty D.HomotopyCategory} {P' Q' : ObjectProperty C.HomotopyCategory}

/-- An equivalence `F` with a right t-exact inverse `G` preserves the lower half. -/
private theorem right_of_inverse (hD : IsStable D) (hC : IsStable C) (tD : IsTStructure P Q)
    (tC : IsTStructure P' Q') {F : D ⟶ C} {G : C ⟶ D} (hG : IsExact G)
    (hGP : ∀ X, P' X → P ((mapHomotopyCategory G).obj X))
    (i : mapHomotopyCategory F ⋙ mapHomotopyCategory G ≅ 𝟭 _)
    (i' : mapHomotopyCategory G ⋙ mapHomotopyCategory F ≅ 𝟭 _) (X : D.HomotopyCategory)
    (hX : Q X) : Q' ((mapHomotopyCategory F).obj X) := by
  have : (mapHomotopyCategory G ⋙ mapHomotopyCategory F).Faithful := Functor.Faithful.of_iso i'.symm
  have := Functor.Faithful.of_comp (mapHomotopyCategory G) (mapHomotopyCategory F)
  induction X using SSet.HomotopyCategory.rec with | mk x => ?_
  refine ((tC.isTruncationPair_right hC).right_iff hC (x := F.app _ x)).2 fun a ha ↦ ?_
  have h := (tD.isTruncationPair_right hD).subsingleton_hom (x := G.app _ a) (y := x)
    ((restrictsTo_iff_map_objects _ _ _).1
      ((restrictsTo_suspension_shifts_iff hC hD hG P' P).1 hGP 1) (.mk a) ha) hX
  exact ⟨fun φ ψ ↦ (mapHomotopyCategory G).map_injective
    ((cancel_mono (i.hom.app (mk x))).1 (h.elim _ _))⟩

end Inverse

section Universal

variable {A : Type u} [Category.{v} A] {D C : SSet.{max u v}} [D.Quasicategory] [C.Quasicategory]
  {P Q : ObjectProperty D.HomotopyCategory} {P' Q' : ObjectProperty C.HomotopyCategory}
  {j : A ⥤ (fullSubcategory D (P ⊓ Q) : SSet.{max u v}).HomotopyCategory}
  {j' : A ⥤ (fullSubcategory C (P' ⊓ Q') : SSet.{max u v}).HomotopyCategory}
  {τ : C ⟶ (fullSubcategory C Q' : SSet.{max u v})}
  {τD : D ⟶ (fullSubcategory D Q : SSet.{max u v})}

omit [D.Quasicategory] [C.Quasicategory] in
variable (P Q P' Q' j) in
/-- The class of the right t-exact functors from `D` to `C` that send the projective objects of `A`
to the heart, as a class of objects of the homotopy category of `Fun(D, C)`. -/
@[expose] def projectiveHeartFunctors : ObjectProperty ((ihom D).obj C).HomotopyCategory := fun X ↦
  IsRightTExactOnProjectives P Q P' Q' j
    ((SSet.functionSpaceVertexEquiv D C).symm (SSet.HomotopyCategory.objEquiv X))

omit [D.Quasicategory] [C.Quasicategory] in
/-- The membership of a functor in the class `projectiveHeartFunctors`. -/
theorem projectiveHeartFunctors_functorHomotopyObj {F : D ⟶ C} :
    projectiveHeartFunctors P Q P' Q' j (functorHomotopyObj F) ↔
      IsRightTExactOnProjectives P Q P' Q' j F := by
  rw [projectiveHeartFunctors, functorHomotopyObj]
  exact Iff.of_eq (congrArg _ ((SSet.functionSpaceVertexEquiv D C).symm_apply_apply F))

/-- The functor `j` from `A` to the heart of `D` has the universal property for functors to `C`, if
restriction along `j` and truncation give an equivalence from the right t-exact functors from `D` to
`C` that send the projective objects to the heart, to the nerve of the category of right exact
functors from `A` to the heart of `C`. -/
@[expose] def HasUniversalRestriction (P Q : ObjectProperty D.HomotopyCategory)
    (P' Q' : ObjectProperty C.HomotopyCategory)
    (j : A ⥤ (fullSubcategory D (P ⊓ Q) : SSet.{max u v}).HomotopyCategory)
    (τ : C ⟶ (fullSubcategory C Q' : SSet.{max u v})) : Prop :=
  ∃ T : (fullSubcategory _ (projectiveHeartFunctors P Q P' Q' j)
      : SSet.{max u v}).HomotopyCategory ⥤
      (A ⥤ᵣ (fullSubcategory C (P' ⊓ Q') : SSet.{max u v}).HomotopyCategory),
    Nonempty (restrictAlong (projectiveHeartFunctors P Q P' Q' j)
        (j ⋙ mapHomotopyCategory (fullSubcategory D (P ⊓ Q)).ι)
          (mapHomotopyCategory (τ ≫ (fullSubcategory C Q').ι)) ≅
      T ⋙ RightExactFunctor.forget _ _ ⋙ (Functor.whiskeringRight _ _ _).obj
        (mapHomotopyCategory (fullSubcategory C (P' ⊓ Q')).ι)) ∧
      SSet.categoricalEquivalences (homotopyCategoryNerveComparison
        (fullSubcategory _ (projectiveHeartFunctors P Q P' Q' j) : SSet.{max u v}) ≫ nerveMap T)

namespace HasUniversalRestriction

omit [D.Quasicategory] in
/-- Two functors that give the same right exact functor to the heart are homotopic. -/
private theorem areHomotopic (h : HasUniversalRestriction P Q P' Q' j τ)
    {f : A ⥤ (fullSubcategory C (P' ⊓ Q') : SSet.{max u v}).HomotopyCategory}
    [PreservesFiniteColimits f] {F G : D ⟶ C} (hF : IsRightTExactOnProjectives P Q P' Q' j F)
    (hG : IsRightTExactOnProjectives P Q P' Q' j G)
    (rF : InducesAfterTruncation (j ⋙ mapHomotopyCategory (fullSubcategory D (P ⊓ Q)).ι) τ F
      (f ⋙ mapHomotopyCategory (fullSubcategory C (P' ⊓ Q')).ι))
    (rG : InducesAfterTruncation (j ⋙ mapHomotopyCategory (fullSubcategory D (P ⊓ Q)).ι) τ G
      (f ⋙ mapHomotopyCategory (fullSubcategory C (P' ⊓ Q')).ι)) : AreHomotopic F G := by
  obtain ⟨T, ⟨i⟩, hT'⟩ := h
  have := ((categoricalEquivalences_nerveComparison_comp_nerveMap_iff T).1 hT').2
  obtain ⟨X, hX⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq
    (projectiveHeartFunctors_functorHomotopyObj.2 hF)
  obtain ⟨Y, hY⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq
    (projectiveHeartFunctors_functorHomotopyObj.2 hG)
  obtain ⟨a⟩ := rF
  obtain ⟨b⟩ := rG
  obtain ⟨a'⟩ := nonempty_restrictAlong_obj_iso (k := j ⋙ mapHomotopyCategory
    (fullSubcategory D (P ⊓ Q)).ι) (θ := mapHomotopyCategory (τ ≫ (fullSubcategory C Q').ι)) hX
  obtain ⟨b'⟩ := nonempty_restrictAlong_obj_iso (k := j ⋙ mapHomotopyCategory
    (fullSubcategory D (P ⊓ Q)).ι) (θ := mapHomotopyCategory (τ ≫ (fullSubcategory C Q').ι)) hY
  obtain ⟨m, -⟩ := (existsUnique_iso_of_iso_comp i (b := ⟨f, ‹_›⟩) (Iso.refl _)).2
    X Y (a' ≪≫ a) (b' ≪≫ b)
  exact (areHomotopic_iff_nonempty_iso _ _).2 ⟨(eqToIso hX).symm ≪≫
    (mapHomotopyCategory (fullSubcategory _ (projectiveHeartFunctors P Q P' Q' j)).ι).mapIso m ≪≫
      eqToIso hY⟩

/-- If the universal property holds for functors from `D` to itself, then `j` is right exact. -/
theorem preservesFiniteColimits (h : HasUniversalRestriction P Q P Q j τD)
    (hτ : IsQuasicategoryLeftAdjoint τD (fullSubcategory D Q).ι) : PreservesFiniteColimits j := by
  obtain ⟨T, ⟨i⟩, -⟩ := h
  obtain ⟨X, hX⟩ := exists_mapHomotopyCategory_fullSubcategory_ι_obj_eq
    (projectiveHeartFunctors_functorHomotopyObj.2 (IsRightTExactOnProjectives.id P Q j))
  obtain ⟨a⟩ := nonempty_restrictAlong_obj_iso (k := j ⋙ mapHomotopyCategory
    (fullSubcategory D (P ⊓ Q)).ι) (θ := mapHomotopyCategory (τD ≫ (fullSubcategory D Q).ι)) hX
  obtain ⟨b⟩ := InducesAfterTruncation.id j hτ
  let m : (T.obj X).obj ≅ j := Functor.fullyFaithfulCancelRight
    (mapHomotopyCategory (fullSubcategory D (P ⊓ Q)).ι) ((i.app X).symm ≪≫ a ≪≫ b)
  have : PreservesFiniteColimits (T.obj X).obj := (T.obj X).property
  exact preservesFiniteColimits_of_natIso m

end HasUniversalRestriction

/-- Let `F : D ⟶ C` be a right t-exact functor that sends the projective objects to the heart and
gives `j'` after truncation. Suppose that `j` and `j'` have the universal property for functors to
`D` and to `C`. Then `F` is a categorical equivalence that preserves and detects both halves of the
t-structures. -/
theorem IsRightTExactOnProjectives.categoricalEquivalences_and_mem_iff (hD : IsStable D)
    (hC : IsStable C) (tD : IsTStructure P Q) (tC : IsTStructure P' Q')
    (hτ : IsQuasicategoryLeftAdjoint τ (fullSubcategory C Q').ι)
    (hτD : IsQuasicategoryLeftAdjoint τD (fullSubcategory D Q).ι)
    (u₁ : HasUniversalRestriction P Q P Q j τD) (u₂ : HasUniversalRestriction P' Q' P Q j' τD)
    (u₃ : HasUniversalRestriction P' Q' P' Q' j' τ) {F : D ⟶ C}
    (hF : IsRightTExactOnProjectives P Q P' Q' j F)
    (rF : InducesAfterTruncation (j ⋙ mapHomotopyCategory (fullSubcategory D (P ⊓ Q)).ι) τ F
      (j' ⋙ mapHomotopyCategory (fullSubcategory C (P' ⊓ Q')).ι)) :
    SSet.categoricalEquivalences F ∧
      ∀ X, (P X ↔ P' ((mapHomotopyCategory F).obj X)) ∧
        (Q X ↔ Q' ((mapHomotopyCategory F).obj X)) := by
  have := u₁.preservesFiniteColimits hτD
  have := u₃.preservesFiniteColimits hτ
  obtain ⟨G, hG, rG⟩ : ∃ G : C ⟶ D, IsRightTExactOnProjectives P' Q' P Q j' G ∧
      InducesAfterTruncation (j' ⋙ mapHomotopyCategory (fullSubcategory C (P' ⊓ Q')).ι) τD G
        (j ⋙ mapHomotopyCategory (fullSubcategory D (P ⊓ Q)).ι) := by
    obtain ⟨T, ⟨i⟩, hT'⟩ := u₂
    have := ((categoricalEquivalences_nerveComparison_comp_nerveMap_iff T).1 hT').2
    obtain ⟨⟨X, ⟨a⟩⟩, -⟩ := existsUnique_iso_of_iso_comp i (b := ⟨j, ‹_›⟩) (Iso.refl _)
    obtain ⟨G, hG⟩ := exists_functorHomotopyObj_eq ((mapHomotopyCategory
      (fullSubcategory _ (projectiveHeartFunctors P' Q' P Q j')).ι).obj X)
    obtain ⟨b⟩ := nonempty_restrictAlong_obj_iso (k := j' ⋙ mapHomotopyCategory
      (fullSubcategory C (P' ⊓ Q')).ι) (θ := mapHomotopyCategory (τD ≫ (fullSubcategory D Q).ι))
        hG.symm
    exact ⟨G, projectiveHeartFunctors_functorHomotopyObj.1
      (hG ▸ mapHomotopyCategory_fullSubcategory_ι_obj_mem X), ⟨b.symm ≪≫ a⟩⟩
  obtain ⟨p₁, p₂⟩ := hF.comp hC hD tC tD hτ hτD hG rF rG
  obtain ⟨q₁, q₂⟩ := hG.comp hD hC tD tC hτD hτ hF rG rF
  have m₁ := u₁.areHomotopic p₁ (.id P Q j) p₂ (.id j hτD)
  have m₂ := u₃.areHomotopic q₁ (.id P' Q' j') q₂ (.id j' hτ)
  obtain ⟨n₁⟩ := m₁.nonempty_mapHomotopyCategory_iso
  obtain ⟨n₂⟩ := m₂.nonempty_mapHomotopyCategory_iso
  rw [mapHomotopyCategory_comp_eq_comp, mapHomotopyCategory_id_eq] at n₁ n₂
  have := tD.1
  have := tD.2.1
  exact ⟨(SSet.categoricalEquivalences_iff_exists_inverse F).2 ⟨G,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 m₁,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 m₂⟩, fun X ↦
    ⟨⟨hF.1.2 X, fun h ↦ P.prop_of_iso (n₁.app X) (hG.1.2 _ h)⟩,
      ⟨right_of_inverse hD hC tD tC hG.1.1 hG.1.2 n₁ n₂ X, fun h ↦ Q.prop_of_iso (n₁.app X)
        (right_of_inverse hC hD tC tD hF.1.1 hF.1.2 n₂ n₁ _ h)⟩⟩⟩

end Universal

end HigherAlgebra.Stable
