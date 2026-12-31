module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Compact generation detected by right adjoints

Fix a regular cardinal κ. Suppose a family of right adjoints out of a presentable
quasicategory jointly reflects equivalences. If the targets are κ-accessible and
the right adjoints preserve small κ-filtered colimits, the source is κ-compactly
generated.

We use the full subcategory of small κ-filtered colimits of κ-compact objects.
Its inclusion has a right adjoint. Each member of the family inverts the counit.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u v

namespace HigherAlgebra.Presentable

section Adjunction

variable {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A}
  {X Y : B}

/-- Adjunction identifies the two tests by postcomposition. -/
private theorem bijective_postcomp_iff (a : L ⊣ R) (Z : A) (f : X ⟶ Y) :
    Function.Bijective (fun g : L.obj Z ⟶ X => g ≫ f) ↔
      Function.Bijective (fun g : Z ⟶ R.obj X => g ≫ R.map f) := by
  rw [← Function.Bijective.of_comp_iff' (a.homEquiv Z Y).bijective (fun g => g ≫ f),
    ← Function.Bijective.of_comp_iff (fun g => g ≫ R.map f) (a.homEquiv Z X).bijective]
  exact iff_of_eq (congrArg Function.Bijective (funext fun g => a.homEquiv_naturality_right g f))

private theorem bijective_postcomp_counit [L.Full] [L.Faithful] (a : L ⊣ R) (Z : A) :
    Function.Bijective (fun g : L.obj Z ⟶ L.obj (R.obj X) => g ≫ a.counit.app X) := by
  rw [bijective_postcomp_iff a Z]
  convert! (Iso.homCongr (Iso.refl Z) (asIso (R.map (a.counit.app X)))).bijective using 1
  funext g
  simp

end Adjunction

variable {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}

/-- A small fully faithful presentation of all compact objects at the specified rank. -/
private theorem compactModel (hD : IsPresentableQuasicategory.{u, u+1} D) (κ : Cardinal.{u}) :
    ∃ (B : SSet.{u+1}) (_ : B.Quasicategory) (_ : FunctorToTypes.Small.{u} B) (g : B ⟶ D),
      SimplicialMap.IsFullyFaithful g ∧ ∀ x : D _⦋0⦌,
        essentialImageProperty g (HomotopyCategory.mk x) ↔
          IsKappaCompactObject.{u+1, u, u} κ x := by
  let P : ObjectProperty D.HomotopyCategory :=
    fun x => IsKappaCompactObject.{u+1, u, u} κ (HomotopyCategory.objEquiv x)
  let : (fullSubcategory D P : SSet.{u+1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨B, hs, hB, e, he⟩ := hD.1.isEssentiallySmallQuasicategory_kappaCompactObjects κ
  have h := (SimplicialMap.isGeometricEquivalence_iff e).mp
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)
  refine ⟨B, hB, hs, e ≫ (fullSubcategory D P).ι,
    SimplicialMap.IsFullyFaithful.comp h.1 (isFullyFaithful_fullSubcategory_ι P),
    fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨b, ⟨i⟩⟩
    let y := e.app (op ⦋0⦌) (HomotopyCategory.objEquiv b)
    exact IsKappaCompactObject.of_iso (x := y.val) i ((mem_fullSubcategory_obj_zero P _).mp y.2)
  · intro hx
    let y : (fullSubcategory D P : SSet.{u+1}) _⦋0⦌ :=
      ⟨x, (mem_fullSubcategory_obj_zero P x).mpr hx⟩
    obtain ⟨b, ⟨i⟩⟩ := h.2.mem_essImage (HomotopyCategory.mk y)
    exact ⟨b, ⟨(mapHomotopyCategory (fullSubcategory D P).ι).mapIso i⟩⟩

private theorem inClosure {B : SSet.{u+1}} [B.Quasicategory] {g : B ⟶ D}
    (hD : IsPresentableQuasicategory.{u, u+1} D)
    (hg : SimplicialMap.IsFullyFaithful g)
    (he : ∀ x : D _⦋0⦌, essentialImageProperty g (HomotopyCategory.mk x) ↔
      IsKappaCompactObject.{u+1, u, u} κ x)
    (hC : IsKappaAccessibleQuasicategory.{u+1, u, u} C κ)
    {L : C ⟶ D} {R : D ⟶ C} (a : IsQuasicategoryLeftAdjoint L R)
    (hr : IsSmallKappaContinuous.{u+1, u, u} R κ) (x : C _⦋0⦌) :
    kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk (L.app (op ⦋0⦌) x)) := by
  obtain ⟨_, A, _, _, f, _, hf, hgen⟩ := hC
  obtain ⟨K, _, hK, d, q, hq, hc, ⟨e⟩⟩ := hgen x
  refine kappaFilteredColimitObjects_of_iso ((mapHomotopyCategory L).mapIso e)
    (kappaFilteredColimitObjects_colimitConeApex_of_essentialImage hD.2 hg hK (q ≫ L)
      (a.isColimitDiagram_comp q hc) ?_)
  intro k
  rw [← Category.assoc, hq]
  exact (he _).mpr (a.isKappaCompactObject_image hr (hf (d.app (op ⦋0⦌) k)))

/-- A presentable quasicategory is κ-compactly generated if it admits a jointly
conservative family of right adjoints to κ-accessible quasicategories, each
preserving small κ-filtered colimits. Joint conservativity is tested in the
homotopy categories. -/
theorem isKappaCompactlyGenerated_of_jointlyConservative
    (hD : IsPresentableQuasicategory.{u, u+1} D) (hκ : κ.IsRegular)
    {I : Type v} {A : I → SSet.{u+1}}
    (hA : ∀ i, IsKappaAccessibleQuasicategory.{u+1, u, u} (A i) κ)
    (R : ∀ i, D ⟶ A i)
    (hadj : ∀ i, ∃ L, IsQuasicategoryLeftAdjoint L (R i))
    (hR : ∀ i, IsSmallKappaContinuous.{u+1, u, u} (R i) κ)
    (detect : ∀ {x y : D.HomotopyCategory} (f : x ⟶ y),
      (∀ i, IsIso ((mapHomotopyCategory (R i)).map f)) → IsIso f) :
    IsKappaCompactlyGeneratedQuasicategory.{u, u+1} D κ := by
  obtain ⟨B, hB, hs, g, hg, he⟩ := compactModel hD κ
  let P := kappaFilteredColimitObjects.{u} g κ
  have hc (b : B _⦋0⦌) : IsKappaCompactObject.{u+1, u, u} κ (g.app (op ⦋0⦌) b) :=
    (he _).mp ⟨HomotopyCategory.mk b, ⟨Iso.refl _⟩⟩
  have col : HasSmallKappaFilteredColimits.{u+1, u, u} D κ :=
    ⟨inferInstance, hκ, fun _ d => hD.2 d⟩
  -- The full subcategory modelling Ind of the compact objects is closed under small colimits.
  have hp : IsStableUnderSmallColimits.{u} P := by
    refine isStableUnderSmallColimits_kappaFilteredColimitObjects.{u,0,u} hD.2 hκ hg hc ?_
    intro V hV c hcol hbase
    exact (he _).mpr (IsKappaCompactObject.of_isColimitDiagram_isKappaSmall.{u,u+1,u}
      col hV c hcol fun k => (he _).mp (hbase k))
  have hpg (b : B _⦋0⦌) : P (HomotopyCategory.mk (g.app (op ⦋0⦌) b)) :=
    kappaFilteredColimitObjects_apply hκ b
  let E : SSet.{u+1} := fullSubcategory D P
  let j : E ⟶ D := (fullSubcategory D P).ι
  let : E.Quasicategory := fullSubcategory_quasicategory P
  have hE := isPresentableQuasicategory_fullSubcategory_of_isStableUnderSmallColimits
    hκ hD.1.1 hD.2 hp hg hc hpg le_rfl
  have acc := isKappaAccessibleQuasicategory_fullSubcategory_of_isStableUnderSmallColimits
    hκ hD.2 hp hg hc hpg le_rfl
  obtain ⟨G, a⟩ := ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable
    hE hD.1.1 (F := j) (hp.preservesSmallColimits_ι hD.2)
  have hj : SimplicialMap.IsFullyFaithful j := isFullyFaithful_fullSubcategory_ι P
  obtain ⟨ff⟩ := a.isFullyFaithful_iff_nonempty_fullyFaithful.mp hj
  let : (mapHomotopyCategory j).Full := ff.full
  let : (mapHomotopyCategory j).Faithful := ff.faithful
  obtain ⟨adj⟩ := a.nonempty_adjunction
  -- The counit induces bijections on maps out of the images of the left adjoints.
  have iso (x : D.HomotopyCategory) : IsIso (adj.counit.app x) := by
    apply detect
    intro i
    let : (A i).Quasicategory := (hA i).1.quasicategory
    obtain ⟨L, hL⟩ := hadj i
    obtain ⟨b⟩ := hL.nonempty_adjunction
    apply isIso_of_yoneda_map_bijective
    intro z
    apply (bijective_postcomp_iff b z _).mp
    induction z using HomotopyCategory.rec with | mk y =>
      let t : E _⦋0⦌ := ⟨L.app (op ⦋0⦌) y, (mem_fullSubcategory_obj_zero P _).mpr
        (inClosure hD hg he (hA i) hL (hR i) y)⟩
      exact bijective_postcomp_counit adj (HomotopyCategory.mk t)
  have surj : (mapHomotopyCategory j).EssSurj :=
    ⟨fun x => ⟨(mapHomotopyCategory G).obj x, ⟨asIso (adj.counit.app x)⟩⟩⟩
  exact ⟨hD, isKappaAccessibleQuasicategory_of_categoricalEquivalences
    (categoricalEquivalences_of_isFullyFaithful hj surj) acc⟩

end HigherAlgebra.Presentable
