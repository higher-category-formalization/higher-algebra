module

public import HigherAlgebra.Quasicategories.RelativeLinks
public import HigherToposTheory.Chapter1.SliceNerve
import HigherAlgebra.Quasicategories.LinkFibrations
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
-- The isomorphism between the nerve of a slice and the slice of the nerve is private.
import all HigherToposTheory.Chapter6.SheafPlusUnit

/-!
# Equivalences of relative slices

A functor which induces an equivalence on ordinary slice categories induces an equivalence on the
slices of the nerves. Equivalences of relative slices are stable under base change along categorical
fibrations.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {C D S : SSet.{u}}

private theorem homEquiv_fst {A : SSet.{u}} (i : A ⟶ C) (σ : S ⟶ C) :
    (simplicialOvercategoryHomEquiv σ _ (pullback.fst _ i)).val = linkEvaluation i σ := by
  have h := linkEvaluation_on_probe i σ (𝟙 _)
  rw [Category.id_comp, ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp] at h
  exact h.symm

private theorem linkPostcomp_fst {σ : S ⟶ C} (f : C ⟶ D) {τ : S ⟶ D} (h : σ ≫ f = τ) :
    linkPostcomp (i := 𝟙 C) (i' := 𝟙 D) (σ := σ) (g := f) (g₀ := f) rfl h ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ simplicialOvercategoryChange σ (𝟙 S) f (by rw [Category.id_comp, h]) := by
  apply (simplicialOvercategoryHomEquiv τ _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_naturality]
  rw [homEquiv_fst, homEquiv_fst, linkPostcomp_evaluation, ← prod_id,
    simplicialJoinBifunctor.map_id, Category.id_comp]

/-- If a functor induces an equivalence on the slice categories over `a`, then its nerve induces an
equivalence on the slices over `a`. -/
theorem categoricalEquivalences_linkPostcomp_nerveMap {A B : Type u} [SmallCategory A]
    [SmallCategory B]
    (F : A ⥤ B) (a : A) [(Over.post (X := a) F).IsEquivalence] {τ : (Δ[0] : SSet.{u}) ⟶ nerve B}
    (h : SSet.const (nerveEquiv.symm a) ≫ nerveMap F = τ) :
    categoricalEquivalences (linkPostcomp (i := 𝟙 (nerve A)) (i' := 𝟙 (nerve B)) (g := nerveMap F)
        (g₀ := nerveMap F) rfl h) := by
  obtain rfl : SSet.const ((nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm a)) = τ :=
    (SSet.const_comp _ _).symm.trans h
  have h₁ := CoveringSievePlus.nerveSliceIso_natural F (nerveEquiv.symm a)
  have h₂ : categoricalEquivalences (nerveMap (Over.post (X := a) F)) :=
    categoricalEquivalences_nerveMap _
  have h₃ : categoricalEquivalences (CoveringSievePlus.sliceMap (nerveMap F)
      (a := nerveEquiv.symm a) rfl) := by
    rw [← MorphismProperty.cancel_right_of_respectsIso categoricalEquivalences _
      (CoveringSievePlus.nerveSliceIso _).hom, h₁]
    exact (MorphismProperty.cancel_left_of_respectsIso categoricalEquivalences _ _).2 h₂
  rw [← MorphismProperty.cancel_right_of_respectsIso categoricalEquivalences _ (pullback.fst _ _),
    linkPostcomp_fst, MorphismProperty.cancel_left_of_respectsIso categoricalEquivalences]
  exact h₃

private theorem quasicategory_slice [C.Quasicategory] (σ : S ⟶ C) :
    (relativeLink (𝟙 C) σ).Quasicategory :=
  (SSet.quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
    (quasicategoryIsofibrations_of_isRightFibration
      (isRightFibration_simplicialOvercategoryProjection σ))).1

/-- The base change of an equivalence of quasicategories along a categorical fibration is an
equivalence. -/
private theorem categoricalEquivalences_baseChange {X E : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {k : C ⟶ D} (hk : categoricalEquivalences k) {p : X ⟶ D}
    (hp : categoricalFibrations p) {l : E ⟶ C} {m : E ⟶ X} (sq : IsPullback l m k p) :
    categoricalEquivalences m :=
  have hp' := (categoricalFibrations_iff_quasicategoryIsofibrations _).1 hp
  categoricalEquivalences_of_pullbackMap (r := k) (p := 𝟙 D) (q := 𝟙 X) sq
    (IsPullback.of_vert_isIso ⟨(Category.comp_id p).trans (Category.id_comp p).symm⟩)
    hp' hp' rfl ((Category.comp_id p).trans (Category.id_comp p).symm) hk
    (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) sq.w.symm rfl

/-- Relative slices and base change. Let `i : X ⟶ Y` be a map over `D` of categorical fibrations,
and let `i' : X' ⟶ Y'` be its base change along `k : C ⟶ D`. If `k` induces an equivalence on the
slices over a point of `C`, then the relative slices of `i'` and `i` at a point over it are
equivalent. -/
theorem categoricalEquivalences_linkPostcomp_of_isPullback {X Y X' Y' : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {k : C ⟶ D} {i : X ⟶ Y} {i' : X' ⟶ Y'} {p : Y ⟶ D}
    {r : X ⟶ D} {p' : Y' ⟶ C} {r' : X' ⟶ C} {y : Y' ⟶ Y} {x : X' ⟶ X}
    (hp : categoricalFibrations p) (hr : categoricalFibrations r) (hY : IsPullback p' y k p)
    (hX : IsPullback r' x k r) (w : i' ≫ y = x ≫ i) (w₁ : i ≫ p = r) (w₂ : i' ≫ p' = r')
    {σ : (Δ[0] : SSet.{u}) ⟶ Y'} {τ : (Δ[0] : SSet.{u}) ⟶ Y} (h : σ ≫ y = τ)
    (hk : categoricalEquivalences (linkPostcomp (i := 𝟙 C) (i' := 𝟙 D) (σ := σ ≫ p') (g := k)
      (g₀ := k) rfl rfl)) :
    categoricalEquivalences (linkPostcomp (i := i') (i' := i) w h) := by
  have hτ : τ ≫ p = (σ ≫ p') ≫ k := by rw [← h, Category.assoc, ← hY.w, Category.assoc]
  have sq := isPullback_linkPostcomp (i := i') (i₁ := 𝟙 C) (i₂ := i) (i₃ := 𝟙 D) hY hX
    (w₂.trans (Category.comp_id _).symm) w rfl (w₁.trans (Category.comp_id _).symm)
    (σ := σ) rfl h rfl hτ
  have hf := categoricalFibrations_linkPostcomp (i := i) (i' := 𝟙 D) hp hr
    (w₁.trans (Category.comp_id _).symm) hτ
  have : (relativeLink (𝟙 C) (σ ≫ p')).Quasicategory := quasicategory_slice _
  have : (relativeLink (𝟙 D) ((σ ≫ p') ≫ k)).Quasicategory := quasicategory_slice _
  exact categoricalEquivalences_baseChange hk hf sq

end

end HigherAlgebra.Quasicategory
