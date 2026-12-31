module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
public import HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Transport of colimits of one shape

Let `K` be a simplicial set. We collect rules for the two properties `HasColimitsOfShape K C` and
`PreservesColimitsOfShape K F`.

* If `L ⟶ K` is cofinal and `C` has colimits of shape `L`, then it has colimits of shape `K`. The
  same is true for the preservation of colimits.
* A quasicategory that is categorically equivalent to `C` has the colimits that `C` has.
* Categorical equivalences and left adjoints preserve all colimits. The functors that preserve
  colimits of shape `K` are closed under composition and under homotopy.
* A reflective subcategory of `C` has colimits of shape `K` if `C` has them.
* Let `Q` be a class of objects of `C` that is closed under isomorphism. If `C` has colimits of
  shape `K`, then `Q` is closed under these colimits as soon as each diagram in `Q` has one colimit
  cone with cone point in `Q`. If the full subcategory on `Q` has colimits of shape `K` too, then
  `Q` is closed under them exactly when the inclusion preserves them.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {K L C D E : SSet.{u}}

/-- If `i : L ⟶ K` is cofinal and `C` has colimits of shape `L`, then `C` has colimits of shape
`K`. -/
theorem HasColimitsOfShape.of_isCofinal [C.Quasicategory] {i : L ⟶ K} (hi : IsCofinal i)
    (h : HasColimitsOfShape L C) : HasColimitsOfShape K C := fun p ↦ by
  obtain ⟨q, hq, hc⟩ := h (i ≫ p)
  exact exists_colimitDiagram_of_cofinal_restriction hi p hq hc

/-- A quasicategory that is isomorphic to one with colimits of shape `K` has them too. -/
theorem HasColimitsOfShape.of_iso [C.Quasicategory] [D.Quasicategory] (e : C ≅ D)
    (h : HasColimitsOfShape K C) : HasColimitsOfShape K D := fun p ↦ by
  obtain ⟨q, hq, hc⟩ := h (p ≫ e.inv)
  refine ⟨q ≫ e.hom, by rw [← Category.assoc, hq]; simp, ?_⟩
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.hom) q).2 hc

/-- A quasicategory that is categorically equivalent to one with colimits of shape `K` has them
too. -/
theorem HasColimitsOfShape.of_categoricalEquivalences [C.Quasicategory] [D.Quasicategory]
    {F : D ⟶ C} (hF : SSet.categoricalEquivalences F) (h : HasColimitsOfShape K C) :
    HasColimitsOfShape K D := by
  obtain ⟨G, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse F).1 hF
  exact IsLocalizationFunctor.hasColimitsOfShape ⟨F, isQuasicategoryLeftAdjoint_of_areHomotopic_id
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂)
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁),
      AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences hF⟩ h

/-! ### Functors that preserve colimits -/

/-- A categorical equivalence preserves colimits of every shape. -/
theorem PreservesColimitsOfShape.of_categoricalEquivalences [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (h : SSet.categoricalEquivalences F) : PreservesColimitsOfShape K F :=
  fun c hc ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences h c).2 hc

/-- A left adjoint preserves colimits of every shape. -/
theorem PreservesColimitsOfShape.of_isQuasicategoryLeftAdjoint {F : C ⟶ D} {G : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint F G) : PreservesColimitsOfShape K F :=
  fun c hc ↦ h.isColimitDiagram_comp c hc

/-- Composites of functors that preserve colimits of shape `K` preserve them. -/
theorem PreservesColimitsOfShape.comp {F : C ⟶ D} {G : D ⟶ E}
    (hF : PreservesColimitsOfShape K F) (hG : PreservesColimitsOfShape K G) :
    PreservesColimitsOfShape K (F ≫ G) := fun c hc ↦ by
  rw [← Category.assoc]
  exact hG _ (hF c hc)

/-- If `i : L ⟶ K` is cofinal, then a functor that preserves colimits of shape `L`
preserves colimits of shape `K`. -/
theorem PreservesColimitsOfShape.of_isCofinal [C.Quasicategory] [D.Quasicategory] {i : L ⟶ K}
    (hi : IsCofinal i) {F : C ⟶ D} (h : PreservesColimitsOfShape L F) :
    PreservesColimitsOfShape K F := fun c hc ↦ by
  refine (hi.isColimitDiagram_reindex_iff (c ≫ F)).1 ?_
  exact Category.assoc (simplicialRightConeFunctor.map i) c F ▸
    h _ ((hi.isColimitDiagram_reindex_iff c).2 hc)

/-- A functor homotopic to one that preserves colimits of shape `K` preserves them. -/
theorem PreservesColimitsOfShape.of_areHomotopic [D.Quasicategory] {F G : C ⟶ D}
    (h : AreHomotopic F G) (hF : PreservesColimitsOfShape K F) : PreservesColimitsOfShape K G :=
  fun c hc ↦ (isColimitDiagram_comp_iff_of_areHomotopic h c).1 (hF c hc)

/-! ### Full subcategories -/

variable [C.Quasicategory] {Q : ObjectProperty C.HomotopyCategory}

/-- A reflective subcategory has the colimits of shape `K` if the quasicategory has them. -/
theorem HasColimitsOfShape.of_isReflectiveSubcategory (hQ : IsReflectiveSubcategory Q)
    (h : HasColimitsOfShape K C) :
    HasColimitsOfShape K (HigherToposTheory.fullSubcategory C Q : SSet.{u}) := by
  obtain ⟨T, hT⟩ := hQ
  exact (isLocalizationFunctor_of_leftAdjoint_fullSubcategory Q hT).hasColimitsOfShape h

/-- Let `Q` be closed under isomorphism and let `C` have colimits of shape `K`. Then `Q` is closed
under these colimits exactly when each diagram in `Q` has a colimit cone whose cone point is in
`Q`. -/
theorem stableUnderColimitsOfShape_iff_exists (hQ : Q.IsClosedUnderIsomorphisms)
    (h : HasColimitsOfShape K C) :
    StableUnderColimitsOfShape Q K ↔
      ∀ p : K ⟶ C, (∀ k : K _⦋0⦌, Q (mk (p.app (op ⦋0⦌) k))) →
        ∃ c : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ c = p ∧
          IsColimitDiagram c ∧ Q (mk (colimitConeApex c)) := by
  rw [stableUnderColimitsOfShape_iff]
  refine ⟨fun H p hp ↦ ?_, fun H c hc hk ↦ ?_⟩
  · obtain ⟨c, h₁, h₂⟩ := h p
    exact ⟨c, h₁, h₂, H c h₂ (by rw [show simplicialRightConeDiagram.app K ≫ c = p from h₁]
                                 exact hp)⟩
  · obtain ⟨r, h₁, h₂, h₃⟩ := H _ hk
    obtain ⟨i⟩ := h₂.nonempty_apex_iso hc (by rw [h₁]; exact AreHomotopic.refl _)
    exact hQ.of_iso i h₃

/-- Let `Q` be closed under isomorphism, and let `C` and the full subcategory on `Q` have colimits
of shape `K`. Then `Q` is closed under these colimits exactly when the inclusion preserves them. -/
theorem stableUnderColimitsOfShape_iff_preservesColimitsOfShape
    (hQ : Q.IsClosedUnderIsomorphisms) (h : HasColimitsOfShape K C)
    (h' : HasColimitsOfShape K (HigherToposTheory.fullSubcategory C Q : SSet.{u})) :
    StableUnderColimitsOfShape Q K ↔
      PreservesColimitsOfShape K (HigherToposTheory.fullSubcategory C Q).ι := by
  refine ⟨fun H c hc ↦ H.isColimitDiagram_comp_ι h hc,
    fun H ↦ (stableUnderColimitsOfShape_iff_exists hQ h).2 fun p hp ↦ ?_⟩
  let p' : K ⟶ (HigherToposTheory.fullSubcategory C Q : SSet.{u}) :=
    SSet.Subcomplex.lift p (range_le_fullSubcategory_of_vertices _ _ hp)
  obtain ⟨c, h₁, h₂⟩ := h' p'
  refine ⟨c ≫ (HigherToposTheory.fullSubcategory C Q).ι, ?_, H c h₂, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (HigherToposTheory.fullSubcategory C Q).ι) h₁).trans
        (SSet.Subcomplex.lift_ι _ _))
  · exact (congrArg (fun x ↦ Q (mk x)) (colimitConeApex_comp_app c _)).mpr
      ((mem_fullSubcategory_obj_zero Q _).1 (Subtype.property _))

end HigherAlgebra.Limits
