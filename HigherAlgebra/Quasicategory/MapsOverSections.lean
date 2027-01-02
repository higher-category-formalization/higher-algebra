module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import LeanFormalizations.Quasicategories.CofinalComposition
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.OverMappingPrecomposition
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Families of maps in full subcomplexes of section spaces

A family of maps over `S` lies in `mapsOverSubcomplex a q P` if and only if each of its members
has the property `P` (`exists_comp_mapsOverSubcomplex_ι_iff`). So a map between simplicial sets of
maps over `S` restricts to such subcomplexes if it respects the properties
(`exists_mapsOverSubcomplex_map`). We describe the members of a family after restriction and after
base change.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B K S S' X X' : SSet.{u}} {a : A ⟶ S} {q : X ⟶ S} {a' : B ⟶ S'} {q' : X' ⟶ S'}
  {P : (A ⟶ X) → Prop} {P' : (B ⟶ X') → Prop}

/-- Families of maps over `S` correspond to maps over `S` from a product. -/
theorem overMappingSpaceHomEquiv_eq (q : X ⟶ S) (a : A ⟶ S) (K : SSet.{u}) :
    overMappingSpaceHomEquiv (Over.mk a) (Over.mk q) K = sectionSpaceHomEquiv q a K :=
  Equiv.ext fun g ↦ Subtype.ext (overMappingSpaceHomEquiv_val a q g)

/-- The member at `x` of a family of maps over `S`. For sections of `q` itself, this is
`HigherToposTheory.sectionOfVertex`. -/
noncomputable abbrev sectionAt (g : K ⟶ sectionSpace q a) (x : K _⦋0⦌) : A ⟶ X :=
  lift (𝟙 A) (SSet.const x) ≫ (sectionSpaceHomEquiv q a K g).val

/-- The members of a family of maps over `S` are maps over `S`. -/
@[reassoc]
theorem sectionAt_comp (g : K ⟶ sectionSpace q a) (x : K _⦋0⦌) : sectionAt g x ≫ q = a := by
  rw [Category.assoc, (sectionSpaceHomEquiv q a K g).2, lift_fst_assoc, Category.id_comp]

/-- The members of a restricted family are restrictions. -/
theorem sectionAt_restrictTo {b : B ⟶ S} (k : B ⟶ A) (h : k ≫ a = b) (g : K ⟶ sectionSpace q a)
    (x : K _⦋0⦌) : sectionAt (g ≫ sectionSpaceRestrictTo q k h) x = k ≫ sectionAt g x := by
  rw [sectionAt, sectionSpaceHomEquiv_restrictTo, lift_whiskerRight_assoc, Category.id_comp,
    sectionAt, comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- The members of the base change of a family. -/
@[reassoc]
theorem sectionAt_baseChange_fst {a'' : B ⟶ S} (σ : S' ⟶ S) (h : a' ≫ σ = a'')
    (g : K ⟶ sectionSpace q a'') (x : K _⦋0⦌) :
    sectionAt (g ≫ sectionSpaceBaseChange q σ a' a'' h) x ≫ pullback.fst q σ = sectionAt g x := by
  rw [sectionAt, sectionSpaceHomEquiv_comp_parameter, sectionSpaceBaseChange,
    Equiv.apply_symm_apply, Category.assoc, Category.assoc, pullback.lift_fst,
    ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id]

/-- A family of maps over `S` lies in `mapsOverSubcomplex` if and only if its members do. -/
theorem exists_comp_mapsOverSubcomplex_ι_iff (g : K ⟶ sectionSpace q a) :
    (∃ l : K ⟶ (mapsOverSubcomplex a q P : SSet.{u}), l ≫ (mapsOverSubcomplex a q P).ι = g) ↔
      ∀ x, P (sectionAt g x) := by
  have h := exists_comp_mapsOverInclusion_iff (a := a) (p := q) (Q := P)
    (sectionSpaceHomEquiv q a K g).val
  rw [and_iff_right (sectionSpaceHomEquiv q a K g).2] at h
  refine Iff.trans ⟨fun ⟨l, hl⟩ ↦ ⟨l, ?_⟩, fun ⟨l, hl⟩ ↦ ⟨l, ?_⟩⟩ h
  · rw [mapsOverInclusion, ← Category.assoc, hl]
    exact (curry_uncurry _).symm
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc]
    exact hl.trans (curry_uncurry _)

/-- The members of the inclusion of `mapsOverSubcomplex a q P` have the property `P`. -/
theorem prop_sectionAt (g : K ⟶ (mapsOverSubcomplex a q P : SSet.{u})) (x : K _⦋0⦌) :
    P (sectionAt (g ≫ (mapsOverSubcomplex a q P).ι) x) :=
  (exists_comp_mapsOverSubcomplex_ι_iff _).1 ⟨g, rfl⟩ x

/-- A map over `S` is a vertex of the simplicial set of maps over `S`. -/
theorem exists_sectionAt_eq (F : A ⟶ X) (hF : F ≫ q = a) :
    ∃ g : (Δ[0] : SSet.{u}) ⟶ sectionSpace q a, ∀ x, sectionAt g x = F :=
  ⟨(sectionSpaceHomEquiv q a _).symm ⟨fst _ _ ≫ F, by rw [Category.assoc, hF]⟩, fun x ↦ by
    rw [sectionAt, Equiv.apply_symm_apply, lift_fst_assoc, Category.id_comp]⟩

/-- A constant family of maps over `S`. -/
theorem sectionSpaceHomEquiv_const (t : K ⟶ Δ[0]) (g : Δ[0] ⟶ sectionSpace q a) :
    (sectionSpaceHomEquiv q a K (t ≫ g)).val =
      fst _ _ ≫ sectionAt g (stdSimplex.obj₀Equiv.symm 0) := by
  rw [sectionSpaceHomEquiv_comp_parameter, sectionAt, ← Category.assoc]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- Two vertices of the simplicial set of maps over `S` are equal if they define the same map. -/
theorem sectionSpace_hom_ext_of_sectionAt {g g' : (Δ[0] : SSet.{u}) ⟶ sectionSpace q a}
    (h : sectionAt g (stdSimplex.obj₀Equiv.symm 0) = sectionAt g' (stdSimplex.obj₀Equiv.symm 0)) :
    g = g' := by
  rw [← Category.id_comp g, ← Category.id_comp g']
  exact sectionSpace_hom_ext (by rw [sectionSpaceHomEquiv_const, sectionSpaceHomEquiv_const, h])

/-- If restriction along `i` is a trivial Kan fibration on the maps over `S` with the property `P`,
then maps over `S` extend along `i` to maps with this property. -/
theorem exists_extension_of_trivialKanFibrations_restrictTo {b : B ⟶ S} {i : B ⟶ A}
    (hb : i ≫ a = b)
    (h : trivialKanFibrations ((mapsOverSubcomplex a q P).ι ≫ sectionSpaceRestrictTo q i hb))
    (g : B ⟶ X) (hg : g ≫ q = b) : ∃ F : A ⟶ X, F ≫ q = a ∧ P F ∧ i ≫ F = g := by
  obtain ⟨v, hv⟩ := exists_sectionAt_eq g hg
  obtain ⟨w, hw⟩ := trivialKanFibrations_surjective_app h (op ⦋0⦌) (SSet.yonedaEquiv v)
  have hw : SSet.yonedaEquiv.symm w ≫ (mapsOverSubcomplex a q P).ι ≫
      sectionSpaceRestrictTo q i hb = v := by
    rw [SSet.yonedaEquiv_symm_comp, hw, Equiv.symm_apply_apply]
  refine ⟨sectionAt (SSet.yonedaEquiv.symm w ≫ (mapsOverSubcomplex a q P).ι)
    (stdSimplex.obj₀Equiv.symm 0), sectionAt_comp _ _, prop_sectionAt _ _, ?_⟩
  rw [← sectionAt_restrictTo (q := q) i hb, Category.assoc, hw, hv]

/-- A map between simplicial sets of maps restricts to subcomplexes that it respects. -/
theorem exists_mapsOverSubcomplex_map (φ : sectionSpace q a ⟶ sectionSpace q' a')
    (h : ∀ {K : SSet.{u}} (g : K ⟶ sectionSpace q a) (x),
      P (sectionAt g x) → P' (sectionAt (g ≫ φ) x)) :
    ∃ l : (mapsOverSubcomplex a q P : SSet.{u}) ⟶ (mapsOverSubcomplex a' q' P' : SSet.{u}),
      l ≫ (mapsOverSubcomplex a' q' P').ι = (mapsOverSubcomplex a q P).ι ≫ φ :=
  (exists_comp_mapsOverSubcomplex_ι_iff _).2 fun x ↦ h _ x <| by
    simpa using prop_sectionAt (𝟙 (mapsOverSubcomplex a q P : SSet.{u})) x

/-- An isomorphism between simplicial sets of maps restricts to an isomorphism between subcomplexes
that correspond to each other. -/
theorem exists_mapsOverSubcomplex_isIso (φ : sectionSpace q a ⟶ sectionSpace q' a') [IsIso φ]
    (h : ∀ {K : SSet.{u}} (g : K ⟶ sectionSpace q a) (x),
      P (sectionAt g x) ↔ P' (sectionAt (g ≫ φ) x)) :
    ∃ l : (mapsOverSubcomplex a q P : SSet.{u}) ⟶ (mapsOverSubcomplex a' q' P' : SSet.{u}),
      IsIso l ∧ l ≫ (mapsOverSubcomplex a' q' P').ι = (mapsOverSubcomplex a q P).ι ≫ φ := by
  obtain ⟨l, hl⟩ := exists_mapsOverSubcomplex_map (P := P) (P' := P') φ fun g x ↦ (h g x).1
  obtain ⟨l', hl'⟩ := exists_mapsOverSubcomplex_map (P := P') (P' := P) (inv φ) fun g x hg ↦
    (h _ x).2 (by simpa using hg)
  refine ⟨l, ⟨l', ?_, ?_⟩, hl⟩
  · simp [← cancel_mono (mapsOverSubcomplex a q P).ι, hl', reassoc_of% hl]
  · simp [← cancel_mono (mapsOverSubcomplex a' q' P').ι, hl, reassoc_of% hl']

/-- Composition with a base change `k : X' ⟶ X` of `σ : S' ⟶ S` identifies maps over `S'` into `X'`
with maps over `S` into `X`. -/
theorem exists_sectionSpace_isIso_of_isPullback {k : X' ⟶ X} {σ : S' ⟶ S} (sq : IsPullback k q' q σ)
    {a : B ⟶ S} (ha : a' ≫ σ = a) :
    ∃ J : sectionSpace q' a' ⟶ sectionSpace q a, IsIso J ∧ ∀ {K : SSet.{u}} (g : K ⟶ _),
      (sectionSpaceHomEquiv q a K (g ≫ J)).val = (sectionSpaceHomEquiv q' a' K g).val ≫ k := by
  let e := sectionSpaceHomEquiv q' a' _ (𝟙 _)
  let e' := sectionSpaceHomEquiv q a _ (𝟙 _)
  let J : sectionSpace q' a' ⟶ sectionSpace q a := (sectionSpaceHomEquiv q a _).symm
    ⟨e.val ≫ k, by rw [Category.assoc, sq.w, reassoc_of% e.2, ha]⟩
  let J' : sectionSpace q a ⟶ sectionSpace q' a' := (sectionSpaceHomEquiv q' a' _).symm
    ⟨sq.lift e'.val (fst _ _ ≫ a') (by rw [e'.2, Category.assoc, ha]), sq.lift_snd _ _ _⟩
  have hJ {K : SSet.{u}} (g : K ⟶ _) :
      (sectionSpaceHomEquiv q a K (g ≫ J)).val = (sectionSpaceHomEquiv q' a' K g).val ≫ k := by
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc,
      ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id]
  have hJ' {K : SSet.{u}} (g : K ⟶ _) :
      (sectionSpaceHomEquiv q' a' K (g ≫ J')).val ≫ k = (sectionSpaceHomEquiv q a K g).val := by
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, Category.assoc, sq.lift_fst,
      ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id]
  refine ⟨J, ⟨J', sectionSpace_hom_ext (sq.hom_ext ?_ ?_), sectionSpace_hom_ext ?_⟩, hJ⟩
  · rw [hJ', ← Category.id_comp J, hJ]
  · exact (sectionSpaceHomEquiv q' a' _ _).2.trans (sectionSpaceHomEquiv q' a' _ _).2.symm
  · rw [hJ, ← Category.id_comp J', hJ']

/-- Restriction along an isomorphism of shapes is an isomorphism. -/
instance isIso_sectionSpaceRestrictTo {b : B ⟶ S} (k : B ⟶ A) [IsIso k] (h : k ≫ a = b) :
    IsIso (sectionSpaceRestrictTo q k h) := by
  refine ⟨sectionSpaceRestrictTo q (inv k) (by rw [← h, IsIso.inv_hom_id_assoc]), ?_, ?_⟩ <;>
  · rw [sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr q (by simp) _ _).trans (sectionSpaceRestrictTo_id q _
      (Category.id_comp _))

end HigherAlgebra.Quasicategory
