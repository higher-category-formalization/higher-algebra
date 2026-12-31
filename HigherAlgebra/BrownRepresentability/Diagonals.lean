module

public import HigherAlgebra.BrownRepresentability.Detection
public import HigherAlgebra.BrownRepresentability.Differences
import HigherToposTheory.Chapter6.SelfProductSquares

/-!
# Diagonals and differences

Let `C` be a quasicategory with an initial object `O`. We consider an object `T` with an arrow
`e : T ⟶ O` and an operation on the sets of morphisms `T ⟶ Z` of the homotopy category that behaves
like the difference in a group (`HasDifferences`). The sets of morphisms need not be groups.

Let `𝒯` be a family of such objects that contains, for each member `T`, the pushout of
`O ⟵ T ⟶ O`. Consider the morphisms `f` for which composition with `f` is bijective on the morphisms
from each member of `𝒯`. The main result `isStableUnderDiagonals_of_hasDifferences` says that this
class is stable under the diagonals of slices.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.SliceClassification (sliceOver sliceProj structEdge)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories (IsInitial exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u w

namespace HigherAlgebra.BrownRepresentability

variable {C : SSet.{w}} [C.Quasicategory]

/-- Two morphisms `t ⟶ x` of a slice over `y` agree if their images factor in the same way through
an initial object `o`, and morphisms from pushouts of `o ⟵ t ⟶ o` lift along `x ⟶ y`. -/
private theorem eq_of_map_eq_comp (hC : AdmitsSmallColimits.{u} C) {y : C _⦋0⦌}
    {t o x : (sliceOver y) _⦋0⦌} (ho : IsInitial C ((sliceProj y).app (op ⦋0⦌) o))
    {e : Edge ((sliceProj y).app (op ⦋0⦌) t) ((sliceProj y).app (op ⦋0⦌) o)}
    (hx : ∀ {s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C} {c : C _⦋0⦌} {i j : Edge _ c}, IsPushoutSquare s →
      IsSquareWithSides s e e i j → ∀ g : mk c ⟶ mk y,
        ∃ g' : mk c ⟶ mk ((sliceProj y).app (op ⦋0⦌) x), g' ≫ homMk (structEdge y x) = g)
    (m : mk o ⟶ mk x) {b₁ b₂ : mk t ⟶ mk x}
    (h₁ : (mapHomotopyCategory (sliceProj y)).map b₁ =
      homMk e ≫ (mapHomotopyCategory (sliceProj y)).map m)
    (h₂ : (mapHomotopyCategory (sliceProj y)).map b₂ =
      homMk e ≫ (mapHomotopyCategory (sliceProj y)).map m) : b₁ = b₂ := by
  have : (sliceOver y).Quasicategory := quasicategory_simplicialOvercategory _
  have hπ := isRightFibration_simplicialOvercategoryProjection
    (SSet.const y : (Δ[0] : SSet.{w}) ⟶ C)
  obtain ⟨m, rfl⟩ : ∃ e : Edge o x, homMk e = m := exists_edge_of_homotopyCategory_hom m
  obtain ⟨b₁, rfl⟩ : ∃ e : Edge t x, homMk e = b₁ := exists_edge_of_homotopyCategory_hom b₁
  obtain ⟨b₂, rfl⟩ : ∃ e : Edge t x, homMk e = b₂ := exists_edge_of_homotopyCategory_hom b₂
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h₁ h₂
  obtain ⟨t₁, ht₁, hb₁⟩ := exists_edge_of_comp_eq hπ b₁ m e h₁.symm
  obtain ⟨t₂, ht₂, hb₂⟩ := exists_edge_of_comp_eq hπ b₂ m e h₂.symm
  obtain ⟨s, c, i, j, -, hs, h⟩ := exists_isPushoutSquare_slice hC t₁ t₂
  have hs' := h.comp (sliceProj y)
  rw [ht₁, ht₂] at hs'
  obtain ⟨g, hg⟩ := hx hs hs' (homMk (structEdge y c))
  obtain ⟨g, -⟩ := exists_map_sliceProj_eq g hg
  obtain ⟨hi⟩ :=
    (SimplicialMap.IsHInitial.of_isInitial (isInitial_slice ho)).isInitial_homotopyCategory
  rw [← hb₁, ← hb₂, hi.hom_ext (homMk m) (homMk i ≫ g), ← Category.assoc, h.homMk_comp_eq,
    Category.assoc, hi.hom_ext (homMk j ≫ g) (homMk i ≫ g)]

/-- The surjectivity part of the main result, for one object `t` of the family. -/
private theorem exists_comp_diagonal_eq (hC : AdmitsSmallColimits.{u} C) {y O T : C _⦋0⦌}
    (hO : IsInitial C O) {e : Edge T O} (he : HasDifferences (homMk e))
    {x P : (sliceOver y) _⦋0⦌} {p q : mk P ⟶ mk x} {δ : mk x ⟶ mk P}
    (hP : IsLimit (BinaryFan.mk p q)) (hp : δ ≫ p = 𝟙 _) (hq : δ ≫ q = 𝟙 _)
    (hx : ∀ {s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C} {c : C _⦋0⦌} {i j : Edge O c}, IsPushoutSquare s →
      IsSquareWithSides s e e i j → ∀ g : mk c ⟶ mk y,
        ∃ g' : mk c ⟶ mk ((sliceProj y).app (op ⦋0⦌) x), g' ≫ homMk (structEdge y x) = g)
    (hT : Function.Injective fun g : mk T ⟶ mk ((sliceProj y).app (op ⦋0⦌) x) ↦
      g ≫ homMk (structEdge y x))
    (g : mk T ⟶ mk ((sliceProj y).app (op ⦋0⦌) P)) :
    ∃ g' : mk T ⟶ mk ((sliceProj y).app (op ⦋0⦌) x),
      g' ≫ (mapHomotopyCategory (sliceProj y)).map δ = g := by
  have : (sliceOver y).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨hO'⟩ := (SimplicialMap.IsHInitial.of_isInitial hO).isInitial_homotopyCategory
  obtain ⟨f', hf'⟩ : ∃ f : Edge O y, homMk f = hO'.to (mk y) :=
    exists_edge_of_homotopyCategory_hom (x := mk O) (y := mk y) _
  obtain ⟨o, rfl, rfl⟩ := exists_structEdge_eq f'
  let U := mapHomotopyCategory (sliceProj y)
  let D : mk ((sliceProj y).app (op ⦋0⦌) x) ⟶ mk ((sliceProj y).app (op ⦋0⦌) P) := U.map δ
  let p' : mk ((sliceProj y).app (op ⦋0⦌) P) ⟶ mk ((sliceProj y).app (op ⦋0⦌) x) := U.map p
  let q' : mk ((sliceProj y).app (op ⦋0⦌) P) ⟶ mk ((sliceProj y).app (op ⦋0⦌) x) := U.map q
  have hDp : D ≫ p' = 𝟙 _ := (U.map_comp δ p).symm.trans ((congrArg U.map hp).trans (U.map_id _))
  have hDq : D ≫ q' = 𝟙 _ := (U.map_comp δ q).symm.trans ((congrArg U.map hq).trans (U.map_id _))
  -- Both components of `g` are the same morphism `a`.
  have hpq : g ≫ q' = g ≫ p' := hT (by
    simp only [Category.assoc]
    exact congrArg (g ≫ ·) ((map_comp_structEdge q).trans (map_comp_structEdge p).symm))
  refine ⟨g ≫ p', ?_⟩
  obtain ⟨d, hd, hdw, hd'⟩ := he
  obtain ⟨m, hm⟩ : ∃ m : mk o ⟶ mk x, U.map m = hO'.to _ :=
    exists_map_sliceProj_eq _ (hO'.hom_ext _ _)
  -- The difference `v` of `g` and `a ≫ D` has null components.
  let v := d g ((g ≫ p') ≫ D)
  have hvp : v ≫ p' = homMk e ≫ U.map m := by
    rw [hd, Category.assoc (g ≫ p'), hDp, Category.comp_id]
    exact hdw _ _
  have hvq : v ≫ q' = homMk e ≫ U.map m := by
    rw [hd, Category.assoc (g ≫ p'), hDq, Category.comp_id, hpq]
    exact hdw _ _
  -- So `v` is null, by the preceding lemma in the slice.
  have hv : v = (homMk e ≫ U.map m) ≫ D := by
    obtain ⟨f, hf⟩ : ∃ f : Edge T y, homMk f = v ≫ homMk (structEdge y P) :=
      exists_edge_of_homotopyCategory_hom (x := mk T) (y := mk y) _
    clear_value v
    obtain ⟨t, rfl, rfl⟩ := exists_structEdge_eq f
    obtain ⟨v, rfl⟩ := exists_map_sliceProj_eq (v := t) (v' := P) v hf.symm
    have h := eq_of_map_eq_comp hC hO hx m (b₁ := v ≫ p) (b₂ := v ≫ q)
      ((U.map_comp v p).trans hvp) ((U.map_comp v q).trans hvq)
    have hvD : v = (v ≫ p) ≫ δ := by
      refine BinaryFan.IsLimit.hom_ext hP ?_ ?_
      · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hp).trans (Category.comp_id _))).symm
      · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq).trans
          ((Category.comp_id _).trans h))).symm
    exact (congrArg U.map hvD).trans ((U.map_comp _ _).trans
      (congrArg (· ≫ D) ((U.map_comp v p).trans hvp)))
  exact (hd' g ((g ≫ p') ≫ D) (hv.trans
    ((Category.assoc _ _ _).trans (hdw _ (U.map m ≫ D)).symm))).symm

/-- **Stability under diagonals.** Let `C` have small colimits and let `O` be an initial object. Let
`T i` be a family of objects with morphisms `e i : T i ⟶ O` that have differences. Suppose that for
each `i` some member of the family is a pushout of `O ⟵ T i ⟶ O`. Then the morphisms `f` for which
all maps `Hom(T i, X) ⟶ Hom(T i, Y)` given by `f` are bijective form a class that is stable
under diagonals. -/
theorem isStableUnderDiagonals_of_hasDifferences (hC : AdmitsSmallColimits.{u} C) {O : C _⦋0⦌}
    (hO : IsInitial C O) {ι : Type*} {T : ι → C _⦋0⦌} (e : ∀ i, Edge (T i) O)
    (he : ∀ i, HasDifferences (homMk (e i)))
    (hT : ∀ i, ∃ (j : ι) (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C) (a b : Edge O (T j)),
      IsPushoutSquare s ∧ IsSquareWithSides s (e i) (e i) a b) :
    IsStableUnderDiagonals (C := C) fun X _ f ↦
      ∀ i, Function.Bijective fun g : mk (T i) ⟶ X ↦ g ≫ f := by
  intro y x P p q δ ⟨hP⟩ hp hq hx i
  constructor
  · intro g g' h
    have h' := congrArg (· ≫ (mapHomotopyCategory (sliceProj y)).map p) h
    simp only [Category.assoc, ← Functor.map_comp, hp] at h'
    exact ((congrArg (g ≫ ·) ((mapHomotopyCategory (sliceProj y)).map_id _)).trans
      (Category.comp_id _)).symm.trans (h'.trans ((congrArg (g' ≫ ·)
        ((mapHomotopyCategory (sliceProj y)).map_id _)).trans (Category.comp_id _)))
  · intro g
    refine exists_comp_diagonal_eq hC hO (he i) hP hp hq ?_ (hx i).1 g
    intro s c a b hs h f
    obtain ⟨j, s', a', b', hs', h'⟩ := hT i
    obtain ⟨φ⟩ := hs.nonempty_iso hs' h h'
    obtain ⟨f', hf'⟩ := (hx j).2 (φ.inv ≫ f)
    exact ⟨φ.hom ≫ f', (Category.assoc _ _ _).trans
      ((congrArg (φ.hom ≫ ·) hf').trans (φ.hom_inv_id_assoc f))⟩

end HigherAlgebra.BrownRepresentability
