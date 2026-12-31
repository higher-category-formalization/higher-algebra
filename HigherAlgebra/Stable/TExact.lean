module

public import HigherAlgebra.Stable.ClosedUnderFiberSequences
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.PointwiseTruncationPair
import HigherAlgebra.Stable.TStructureInvariance
import HigherAlgebra.Stable.TruncationFunctors

/-!
# Exact functors that preserve a t-structure

Let `C` and `D` be stable quasicategories with t-structures. A functor is t-exact (`IsTExact`) if it
is exact and preserves the classes `C≥0` and `C≤0`. It then preserves all classes `C≥n` and `C≤n`,
and also the truncations, because it preserves the fiber sequence of a truncation.

If the classes on `C` are the preimages of those on `D`, then the functor also reflects truncations.
A fully faithful t-exact functor reflects the two classes, because each class is determined by the
maps to or from the other one. So an inverse of a t-exact equivalence is t-exact.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- A functor `F` is t-exact for the classes `P`, `Q` on `C` and `P'`, `Q'` on `D` if it is exact
and sends `P` to `P'` and `Q` to `Q'`. Here `P` and `Q` stand for the classes `C≥0` and `C≤0` of a
t-structure. -/
@[expose] def IsTExact {C D : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory)
    (P' Q' : ObjectProperty D.HomotopyCategory) (F : C ⟶ D) : Prop :=
  IsExact F ∧ ∀ X, (P X → P' ((SSet.mapHomotopyCategory F).obj X)) ∧
    (Q X → Q' ((SSet.mapHomotopyCategory F).obj X))

private theorem exists_edge {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    ∃ (x y : C _⦋0⦌) (e : SSet.Edge x y), SSet.yonedaEquiv.symm e.edge = f :=
  ⟨_, _, exists_edge_yonedaEquiv_symm f rfl rfl⟩

namespace IsTExact

section Basic

variable {C D E : SSet.{u}} {P Q : ObjectProperty C.HomotopyCategory}
  {P' Q' : ObjectProperty D.HomotopyCategory} {P'' Q'' : ObjectProperty E.HomotopyCategory}
  {F : C ⟶ D} {G : D ⟶ E}

/-- A functor is t-exact if it is exact and preserves both classes on the vertices. -/
theorem of_vertices (hF : IsExact F) (hP : ∀ x : C _⦋0⦌, P (mk x) → P' (mk (F.app (op ⦋0⦌) x)))
    (hQ : ∀ x : C _⦋0⦌, Q (mk x) → Q' (mk (F.app (op ⦋0⦌) x))) : IsTExact P Q P' Q' F := by
  refine ⟨hF, fun X ↦ ?_⟩
  induction X using SSet.HomotopyCategory.rec with | mk x => exact ⟨hP x, hQ x⟩

/-- A t-exact functor sends an object of the first class to an object of the first class. -/
theorem left (hF : IsTExact P Q P' Q' F) {x : C _⦋0⦌} (hx : P (mk x)) :
    P' (mk (F.app (op ⦋0⦌) x)) :=
  (hF.2 _).1 hx

/-- A t-exact functor sends an object of the second class to an object of the second class. -/
theorem right (hF : IsTExact P Q P' Q' F) {x : C _⦋0⦌} (hx : Q (mk x)) :
    Q' (mk (F.app (op ⦋0⦌) x)) :=
  (hF.2 _).2 hx

/-- Composites of t-exact functors are t-exact. -/
theorem comp (hF : IsTExact P Q P' Q' F) (hG : IsTExact P' Q' P'' Q'' G) :
    IsTExact P Q P'' Q'' (F ≫ G) :=
  .of_vertices (hF.1.comp hG.1) (fun _ hx ↦ hG.left (hF.left hx))
    fun _ hx ↦ hG.right (hF.right hx)

/-- A functor to a full subcategory is t-exact if its composite with the inclusion is t-exact. -/
theorem of_comp_ι [D.Quasicategory] {R : ObjectProperty D.HomotopyCategory}
    {F : C ⟶ (fullSubcategory D R : SSet.{u})}
    (hF : IsTExact P Q P' Q' (F ≫ (fullSubcategory D R).ι)) :
    IsTExact P Q (restrictClass R P') (restrictClass R Q') F :=
  .of_vertices hF.1.of_comp_fullSubcategory_ι (fun _ hx ↦ hF.left hx) fun _ hx ↦ hF.right hx

end Basic

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {P Q : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory}
  {F : C ⟶ D}

/-- The inclusion of a full subcategory that is closed under fiber sequences is t-exact for the
restricted classes. -/
theorem ι {R : ObjectProperty C.HomotopyCategory} (hC : IsStable C)
    (hR : IsClosedUnderFiberSequences R) :
    IsTExact (restrictClass R P) (restrictClass R Q) P Q (fullSubcategory C R).ι :=
  ⟨hR.isExact_ι hC, fun _ ↦ ⟨id, id⟩⟩

/-- A t-exact functor sends `C≥n` to `D≥n`. -/
theorem shift_left (hF : IsTExact P Q P' Q' F) (hC : IsStable C) (hD : IsStable D)
    (hP' : P'.IsClosedUnderIsomorphisms) {n : ℤ} {x : C _⦋0⦌} (hx : shift P n (mk x)) :
    shift P' n (mk (F.app (op ⦋0⦌) x)) := by
  have := shift_mono (Q := P'.inverseImage (SSet.mapHomotopyCategory F)) (fun X ↦ (hF.2 X).1) n _ hx
  rwa [shift_inverseImage hC hD hF.1 hP'] at this

/-- A t-exact functor sends `C≤n` to `D≤n`. -/
theorem shift_right (hF : IsTExact P Q P' Q' F) (hC : IsStable C) (hD : IsStable D)
    (hQ' : Q'.IsClosedUnderIsomorphisms) {n : ℤ} {x : C _⦋0⦌} (hx : shift Q n (mk x)) :
    shift Q' n (mk (F.app (op ⦋0⦌) x)) := by
  have := shift_mono (Q := Q'.inverseImage (SSet.mapHomotopyCategory F)) (fun X ↦ (hF.2 X).2) n _ hx
  rwa [shift_inverseImage hC hD hF.1 hQ'] at this

/-- A t-exact functor preserves the localizations with respect to `C≤n`. It sends the fiber sequence
of such a localization to a fiber sequence of the same kind. -/
theorem isLocalizationMorphism (hF : IsTExact P Q P' Q' F) (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q') {n : ℤ} {f : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : IsLocalizationMorphism (shift Q n) f) :
    IsLocalizationMorphism (shift Q' n) (f ≫ F) := by
  obtain ⟨x, y, e, rfl⟩ := exists_edge f
  obtain ⟨a, k, hk⟩ := hC.exists_hasFiberSequence_left e
  have ha := (h.isTruncationPair_add_one hC n).left_of_isLocalizationMorphism hC hk hf
  rw [← yonedaEquiv_symm_edge_map]
  exact (h'.isTruncationPair_add_one hD n).isLocalizationMorphism hD (hk.map hF.1)
    (hF.shift_left hC hD h'.1 ha) (hF.shift_right hC hD h'.2.1 hf.prop_target)

/-- A fully faithful t-exact functor reflects the two classes. -/
theorem of_isFullyFaithful (hF : IsTExact P Q P' Q' F) (hf : SimplicialMap.IsFullyFaithful F)
    (hC : IsStable C) (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q')
    (x : C _⦋0⦌) : (P' (mk (F.app (op ⦋0⦌) x)) ↔ P (mk x)) ∧
      (Q' (mk (F.app (op ⦋0⦌) x)) ↔ Q (mk x)) := by
  have key (y z : C _⦋0⦌)
      (H : Subsingleton (mk (F.app (op ⦋0⦌) y) ⟶ mk (F.app (op ⦋0⦌) z))) :
      Subsingleton (mk y ⟶ mk z) :=
    let e := hf.ordinary.some.homEquiv (X := mk y) (Y := mk z)
    ⟨fun φ ψ ↦ e.injective (H.elim (e φ) (e ψ))⟩
  refine ⟨⟨fun hx ↦ ?_, hF.left⟩, ⟨fun hx ↦ ?_, hF.right⟩⟩
  · rw [← shift_zero hC h.1]
    rw [← shift_zero hD h'.1] at hx
    exact ((h.isTruncationPair hC 0).left_iff hC).2 fun b hb ↦ key _ _
      ((h'.isTruncationPair hD 0).subsingleton_hom hx (hF.shift_right hC hD h'.2.1 hb))
  · rw [← shift_zero hC h.2.1]
    rw [← shift_zero hD h'.2.1] at hx
    exact ((h.isTruncationPair_add_one hC 0).right_iff hC).2 fun a ha ↦ key _ _
      ((h'.isTruncationPair_add_one hD 0).subsingleton_hom (hF.shift_left hC hD h'.1 ha) hx)

/-- A t-exact categorical equivalence has a t-exact inverse. -/
theorem exists_inverse (hF : IsTExact P Q P' Q' F) (hf : SSet.categoricalEquivalences F)
    (hC : IsStable C) (hD : IsStable D) (h : IsTStructure P Q) (h' : IsTStructure P' Q') :
    ∃ G : D ⟶ C, IsTExact P' Q' P Q G ∧ AreHomotopic (F ≫ G) (𝟙 C) ∧
      AreHomotopic (G ≫ F) (𝟙 D) := by
  obtain ⟨G, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse F).1 hf
  have hG : SSet.categoricalEquivalences G :=
    (SSet.categoricalEquivalences_iff_exists_inverse G).2 ⟨F, h₂, h₁⟩
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at h₁ h₂
  have hff := ((SimplicialMap.isGeometricEquivalence_iff F).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).2 hf)).1
  have key := hF.of_isFullyFaithful hff hC hD h h'
  exact ⟨G, .of_vertices (.of_categoricalEquivalences hG)
    (fun x hx ↦ (key _).1.1 (h'.1.of_iso (h₂.iso_app_zero x).some.symm hx))
    fun x hx ↦ (key _).2.1 (h'.2.1.of_iso (h₂.iso_app_zero x).some.symm hx), h₁, h₂⟩

end IsTExact

/-- Let `F` be an exact functor, and suppose that the preimages of the classes `P'` and `Q'` form a
t-structure. Then a map is a localization with respect to `C≤n` exactly when its image is a
localization with respect to `D≤n`. -/
theorem IsExact.isLocalizationMorphism_iff {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {P' Q' : ObjectProperty D.HomotopyCategory} {F : C ⟶ D} (hF : IsExact F) (hC : IsStable C)
    (hD : IsStable D) (h : IsTStructure (P'.inverseImage (SSet.mapHomotopyCategory F))
      (Q'.inverseImage (SSet.mapHomotopyCategory F))) (h' : IsTStructure P' Q') {n : ℤ}
    {f : (Δ[1] : SSet.{u}) ⟶ C} :
    IsLocalizationMorphism (shift Q' n) (f ≫ F) ↔
      IsLocalizationMorphism (shift (Q'.inverseImage (SSet.mapHomotopyCategory F)) n) f := by
  refine ⟨fun hf ↦ ?_,
    IsTExact.isLocalizationMorphism ⟨hF, fun _ ↦ ⟨_root_.id, _root_.id⟩⟩ hC hD h h'⟩
  obtain ⟨x, y, e, rfl⟩ := exists_edge f
  obtain ⟨a, k, hk⟩ := hC.exists_hasFiberSequence_left e
  rw [← yonedaEquiv_symm_edge_map] at hf
  have ha := (h'.isTruncationPair_add_one hD n).left_of_isLocalizationMorphism hD (hk.map hF) hf
  refine (h.isTruncationPair_add_one hC n).isLocalizationMorphism hC hk ?_ ?_
  · rw [shift_inverseImage hC hD hF h'.1]
    exact ha
  · rw [shift_inverseImage hC hD hF h'.2.1]
    exact hf.prop_target

end HigherAlgebra.Stable
