module

public import HigherAlgebra.Nerve.StructuredArrowCones
public import HigherAlgebra.Quasicategory.FunctorSubcategories
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherAlgebra.Nerve.Cones
import HigherToposTheory.Chapter7.PointwiseRightKanRestriction

/-!
# Restriction along the inclusion of a full subcategory

Let `j : A ⥤ D` be the inclusion of a full subcategory of ordinary categories, and let `C` be a
quasicategory. Restriction along `j` is a trivial Kan fibration from the functors which are left Kan
extensions of their restriction to `A` to the functors on `A` which have such an extension. The same
is true for right Kan extensions.

This file states these results of Higher Topos Theory in terms of ordinary categories. The colimit
at an object `d` of `D` may be taken over any category `T` with a functor to the category of arrows
`j a ⟶ d` that has initial factorizations. If there is one arrow `j a ⟶ d` through which all others
factor uniquely, then the Kan extension condition at `d` says that this arrow goes to an
isomorphism in the homotopy category of `C`.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory SSet
open HigherAlgebra.Nerve HigherAlgebra.Quasicategory
open HigherToposTheory.FiniteLimitColimit (restrictFunctors restrictFunctors_ι)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {T A D : Type u} [SmallCategory T] [SmallCategory A] [SmallCategory D] {j : A ⥤ D} {d : D}
  {P : ObjectProperty (nerve D).HomotopyCategory} {C : SSet.{u}} [C.Quasicategory]

/-! ### One arrow through which all others factor -/

private abbrev Pt : Type u := Discrete PUnit.{u + 1}

private theorem isWeaklyContractible_nerve_pt : IsWeaklyContractible (nerve Pt.{u}) :=
  isWeaklyContractible_nerve_of_isInitial (c := ⟨⟨⟩⟩)
    (IsInitial.ofUniqueHom (fun _ ↦ 𝟙 _) fun _ _ ↦ Subsingleton.elim _ _)

private theorem hasInitialFactorizations_const {X : CostructuredArrow j d}
    (hX : ∀ x, objectsOf P x → ∀ f : x ⟶ d, ∃! g : x ⟶ j.obj X.left, g ≫ X.hom = f) :
    HasInitialFactorizations P ((Functor.const Pt.{u}).obj X) := by
  intro x hx f
  obtain ⟨g, hg, hu⟩ := hX x hx f
  refine ⟨⟨⟨⟩⟩, g, hg, fun _ g' hg' ↦ ⟨𝟙 _, ?_, fun _ _ ↦ rfl⟩⟩
  exact (congrArg (g ≫ ·) (j.map_id X.left)).trans ((Category.comp_id g).trans (hu g' hg').symm)

private theorem hasTerminalFactorizations_const {X : StructuredArrow d j}
    (hX : ∀ x, objectsOf P x → ∀ f : d ⟶ x, ∃! g : j.obj X.right ⟶ x, X.hom ≫ g = f) :
    HasTerminalFactorizations P ((Functor.const Pt.{u}).obj X) := by
  intro x hx f
  obtain ⟨g, hg, hu⟩ := hX x hx f
  refine ⟨⟨⟨⟩⟩, g, hg, fun _ g' hg' ↦ ⟨𝟙 _, ?_, fun _ _ ↦ rfl⟩⟩
  exact (congrArg (· ≫ g) (j.map_id X.right)).trans ((Category.id_comp g).trans (hu g' hg').symm)

private theorem isIso_homotopyCategoryFunctor_of_isIso (F : nerve D ⟶ C) {a b : D} (f : a ⟶ b)
    (h : IsIso f) : IsIso ((homotopyCategoryFunctor F).map f) :=
  inferInstance

/-- If all arrows to `d` from objects of `P` factor uniquely through the arrow `X`, then the left
Kan extension condition at `d` says that `X` goes to an isomorphism. -/
theorem isColimitDiagram_inducedCommaCone_iff_isIso (hj : ∀ a, objectsOf P (j.obj a))
    (X : CostructuredArrow j d)
    (hX : ∀ x, objectsOf P x → ∀ f : x ⟶ d, ∃! g : x ⟶ j.obj X.left, g ≫ X.hom = f)
    (F : nerve D ⟶ C) :
    IsColimitDiagram (inducedCommaCone P F (nerveVertex d)) ↔
      IsIso ((homotopyCategoryFunctor F).map X.hom) := by
  rw [isColimitDiagram_inducedCommaCone_iff hj (hasInitialFactorizations_const hX),
    isColimitDiagram_costructuredCone_comp_iff isWeaklyContractible_nerve_pt _ F fun _ _ _ ↦
      isIso_homotopyCategoryFunctor_of_isIso F _ (inferInstanceAs (IsIso (j.map (𝟙 X.left))))]
  exact ⟨fun h ↦ h ⟨⟨⟩⟩, fun h _ ↦ h⟩

/-- For a left Kan extension it is enough to check the condition at the objects outside `P`. -/
theorem isPointwiseLeftKan_iff_forall (F : nerve D ⟶ C) :
    IsPointwiseLeftKan P F ↔
      ∀ d, ¬ objectsOf P d → IsColimitDiagram (inducedCommaCone P F (nerveVertex d)) := by
  refine ⟨fun h d _ ↦ h _, fun h x ↦ ?_⟩
  obtain ⟨d, rfl⟩ := nerveVertex_surjective x
  by_cases hd : objectsOf P d
  · exact (isColimitDiagram_inducedCommaCone_iff_isIso (j := (objectsOf P).ι)
      (fun a ↦ a.property) (.mk (S := (objectsOf P).ι) (Y := ⟨d, hd⟩) (𝟙 d))
      (fun x _ f ↦ ⟨f, Category.comp_id f,
        fun g (hg : g ≫ 𝟙 d = f) ↦ (Category.comp_id g).symm.trans hg⟩) F).2
        (isIso_homotopyCategoryFunctor_of_isIso F _ (inferInstanceAs (IsIso (𝟙 d))))
  · exact h d hd

/-- For a right Kan extension it is enough to check the condition at the objects outside `P`. -/
theorem isPointwiseRightKan_iff_forall (F : nerve D ⟶ C) :
    IsPointwiseRightKan P F ↔
      ∀ d, ¬ objectsOf P d → IsLimitDiagram (inducedRightCommaCone P F (nerveVertex d)) := by
  refine ⟨fun h d _ ↦ h _, fun h x ↦ ?_⟩
  obtain ⟨d, rfl⟩ := nerveVertex_surjective x
  by_cases hd : objectsOf P d
  · let : (⊤_ SSet.{u}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
    let : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
    exact (isRelativeLimitDiagram_terminal_iff _).1
      (isRelativeLimitDiagram_inducedRightCommaCone_of_included _ _ F _ hd)
  · exact h d hd

/-! ### Existence of Kan extensions -/

variable (j P d) in
/-- The colimit which gives the value at `d` of a left Kan extension of `F` along `j` exists. It may
be taken over any category with a functor that has initial factorizations. -/
@[expose] def HasColimitAt (F : nerve A ⟶ C) : Prop :=
  ∃ (T : Type u) (_ : SmallCategory T) (L : T ⥤ CostructuredArrow j d),
    HasInitialFactorizations P L ∧ ∃ q : simplicialJoin (nerve T) Δ[0] ⟶ C,
      simplicialJoinInl _ _ ≫ q = nerveMap (L ⋙ CostructuredArrow.proj _ _) ≫ F ∧
        IsColimitDiagram q

variable (j P d) in
/-- The limit which gives the value at `d` of a right Kan extension of `F` along `j` exists. It may
be taken over any category with a functor that has terminal factorizations. -/
@[expose] def HasLimitAt (F : nerve A ⟶ C) : Prop :=
  ∃ (T : Type u) (_ : SmallCategory T) (L : T ⥤ StructuredArrow d j),
    HasTerminalFactorizations P L ∧ ∃ q : simplicialJoin Δ[0] (nerve T) ⟶ C,
      simplicialJoinInr _ _ ≫ q = nerveMap (L ⋙ StructuredArrow.proj _ _) ≫ F ∧
        IsLimitDiagram q

/-- The colimit at `d` exists if the nerve of `T` is weakly contractible and `F` sends the arrows
which come from `T` to isomorphisms. -/
theorem HasColimitAt.of_isWeaklyContractible (hT : IsWeaklyContractible (nerve T))
    {L : T ⥤ CostructuredArrow j d} (hL : HasInitialFactorizations P L) {F : nerve A ⟶ C}
    (h : ∀ (a b : T) (f : a ⟶ b), IsIso ((homotopyCategoryFunctor F).map (L.map f).left)) :
    HasColimitAt j d P F :=
  ⟨T, _, L, hL, exists_isColimitDiagram_of_isWeaklyContractible hT _
    ((forall_isIso_homMk_app_iff (𝟙 (nerve T))
      (nerveMap (L ⋙ CostructuredArrow.proj _ _) ≫ F)).2 fun a b f ↦
        (isIso_homotopyCategoryFunctor_nerveMap_comp_iff _ F f).2 (h a b f))⟩

/-- The colimit at `d` exists if all arrows to `d` factor uniquely through one arrow. -/
theorem HasColimitAt.of_arrow (X : CostructuredArrow j d)
    (hX : ∀ x, objectsOf P x → ∀ f : x ⟶ d, ∃! g : x ⟶ j.obj X.left, g ≫ X.hom = f)
    (F : nerve A ⟶ C) : HasColimitAt j d P F :=
  .of_isWeaklyContractible isWeaklyContractible_nerve_pt (hasInitialFactorizations_const hX)
    fun _ _ _ ↦ isIso_homotopyCategoryFunctor_of_isIso F _ (inferInstanceAs (IsIso (𝟙 X.left)))

/-- The limit at `d` exists if all arrows from `d` factor uniquely through one arrow. -/
theorem HasLimitAt.of_arrow (X : StructuredArrow d j)
    (hX : ∀ x, objectsOf P x → ∀ f : d ⟶ x, ∃! g : j.obj X.right ⟶ x, X.hom ≫ g = f)
    (F : nerve A ⟶ C) : HasLimitAt j d P F := by
  refine ⟨_, _, _, hasTerminalFactorizations_const hX,
    exists_isLimitDiagram_of_isWeaklyContractible isWeaklyContractible_nerve_pt _
      ((forall_isIso_homMk_app_iff (𝟙 (nerve Pt.{u}))
        (nerveMap ((Functor.const _).obj X ⋙ StructuredArrow.proj d j) ≫ F)).2 fun a b f ↦ ?_)⟩
  exact (isIso_homotopyCategoryFunctor_nerveMap_comp_iff _ F f).2
    (isIso_homotopyCategoryFunctor_of_isIso F _ (inferInstanceAs (IsIso (𝟙 X.right))))

/-! ### Restriction -/

/-- The functor `j` is the inclusion of the full subcategory of the objects with the property
`P`. -/
structure IsFullInclusion (j : A ⥤ D) (P : ObjectProperty (nerve D).HomotopyCategory) : Prop where
  full : j.Full
  faithful : j.Faithful
  injective : Function.Injective j.obj
  property_iff : ∀ d, objectsOf P d ↔ ∃ a, j.obj a = d

namespace IsFullInclusion

variable (h : IsFullInclusion j P)

include h

/-- The values of `j` have the property `P`. -/
theorem property (a : A) : objectsOf P (j.obj a) := (h.property_iff _).2 ⟨a, rfl⟩

/-- The nerve of `A` is isomorphic to the full subcategory of the nerve of `D` on the objects with
the property `P`, and the isomorphism is compatible with `j`. -/
theorem exists_iso_fullSubcategory : ∃ e : nerve A ≅ (fullSubcategory (nerve D) P : SSet.{u}),
    e.hom = nerveMap ((objectsOf P).lift j h.property) ≫ nerveToFullSubcategory P ∧
      e.hom ≫ (fullSubcategory (nerve D) P).ι = nerveMap j := by
  have := h.full
  have := h.faithful
  have : IsIso (nerveMap ((objectsOf P).lift j h.property)) := by
    refine isIso_nerveMap _ ⟨fun a b hab ↦ h.injective (congrArg (fun x ↦ x.obj) hab), fun x ↦ ?_⟩
    obtain ⟨a, ha⟩ := (h.property_iff _).1 x.property
    exact ⟨a, ObjectProperty.FullSubcategory.ext ha⟩
  refine ⟨asIso (nerveMap ((objectsOf P).lift j h.property) ≫ nerveToFullSubcategory P), rfl, ?_⟩
  rw [asIso_hom, Category.assoc, nerveToFullSubcategory_ι]
  rfl

/-- Let the functors with the property `R` be the left Kan extensions of the functors on `A` with
the property `R'`. If the functors with the property `R'` have the necessary colimits, then
restriction along `j` is a trivial Kan fibration. -/
theorem trivialKanFibrations_restrictFunctors {R : (nerve D ⟶ C) → Prop} {R' : (nerve A ⟶ C) → Prop}
    (hR : ∀ F, R F ↔ IsPointwiseLeftKan P F ∧ R' (nerveMap j ≫ F))
    (hR' : ∀ F, R' F → ∀ d, ¬ objectsOf P d → HasColimitAt j d P F) :
    trivialKanFibrations (restrictFunctors (nerveMap j) fun F hF ↦ ((hR F).1 hF).2) := by
  obtain ⟨e, he, he'⟩ := h.exists_iso_fullSubcategory
  refine trivialKanFibrations_restriction_of_isPointwiseLeftKan e he' (fun F ↦ ?_)
    (fun F hF x ↦ ?_) (restrictFunctors_ι _ _)
  · change R ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C F)) ↔
      _ ∧ R' ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hR F
  · obtain ⟨d, rfl⟩ := nerveVertex_surjective x
    change R' ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C _)) at hF
    rw [Equiv.symm_apply_apply] at hF
    have hd : HasColimitAt j d P F := by
      by_cases hd : objectsOf P d
      · obtain ⟨a, rfl⟩ := (h.property_iff _).1 hd
        exact .of_arrow (.mk (𝟙 _)) (fun x _ f ↦ ⟨f, Category.comp_id f,
          fun g (hg : g ≫ 𝟙 _ = f) ↦ (Category.comp_id g).symm.trans hg⟩) F
      · exact hR' F hF d hd
    obtain ⟨T, _, L, hL, q, hq, hc⟩ := hd
    refine exists_isColimitDiagram_commaLink h.property hL (e.inv ≫ F) (hq.trans ?_) hc
    rw [← Category.assoc (nerveToFullSubcategory P), ← Category.assoc]
    refine congrArg (· ≫ F) (Eq.symm ?_)
    exact (congrArg (nerveMap (L ⋙ CostructuredArrow.proj j d) ≫ ·)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) he.symm)).trans
        e.hom_inv_id)).trans (Category.comp_id _)

/-- Let the functors with the property `R` be the right Kan extensions of the functors on `A` with
the property `R'`. If the functors with the property `R'` have the necessary limits, then
restriction along `j` is a trivial Kan fibration. -/
theorem trivialKanFibrations_restrictFunctors_right {R : (nerve D ⟶ C) → Prop}
    {R' : (nerve A ⟶ C) → Prop}
    (hR : ∀ F, R F ↔ IsPointwiseRightKan P F ∧ R' (nerveMap j ≫ F))
    (hR' : ∀ F, R' F → ∀ d, ¬ objectsOf P d → HasLimitAt j d P F) :
    trivialKanFibrations (restrictFunctors (nerveMap j) fun F hF ↦ ((hR F).1 hF).2) := by
  obtain ⟨e, he, he'⟩ := h.exists_iso_fullSubcategory
  refine trivialKanFibrations_restriction_of_isPointwiseRightKan e he' (fun F ↦ ?_)
    (fun F hF x ↦ ?_) (restrictFunctors_ι _ _)
  · change R ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C F)) ↔
      _ ∧ R' ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hR F
  · obtain ⟨d, rfl⟩ := nerveVertex_surjective x
    change R' ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C _)) at hF
    rw [Equiv.symm_apply_apply] at hF
    have hd : HasLimitAt j d P F := by
      by_cases hd : objectsOf P d
      · obtain ⟨a, rfl⟩ := (h.property_iff _).1 hd
        exact .of_arrow (.mk (𝟙 _)) (fun x _ f ↦ ⟨f, Category.id_comp f,
          fun g (hg : 𝟙 _ ≫ g = f) ↦ (Category.id_comp g).symm.trans hg⟩) F
      · exact hR' F hF d hd
    obtain ⟨T, _, L, hL, q, hq, hc⟩ := hd
    refine exists_isLimitDiagram_rightCommaLink h.property hL (e.inv ≫ F) (hq.trans ?_) hc
    rw [← Category.assoc (nerveToFullSubcategory P), ← Category.assoc]
    refine congrArg (· ≫ F) (Eq.symm ?_)
    exact (congrArg (nerveMap (L ⋙ StructuredArrow.proj d j) ≫ ·)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) he.symm)).trans
        e.hom_inv_id)).trans (Category.comp_id _)

end IsFullInclusion

end HigherAlgebra.Limits
