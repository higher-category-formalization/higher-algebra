module

public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherToposTheory.Chapter2.JoyalNotRightProper
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Sections of inner fibrations in subcategories of quasicategories

Let `C` be a subcategory of quasicategories with the closure properties of
`LimitClosedCatSubcategory`, and let `p` be an inner fibration whose fibers are objects of `C`.
Suppose that for every edge of the base the sections of `p` over this edge form an object of `C`
and that functors to it are detected by the evaluations at the vertices. Then the same holds for the
sections over any simplicial set.

For categorical fibrations this is `LimitClosedCatSubcategory.sectionsIn_of_edges`. An inner
fibration over an arbitrary simplicial set need not be a categorical fibration, but its pullback to
a simplex is one. So the known statement applies over simplices, and restriction of sections along
a monomorphism into a simplex is a categorical fibration. The general case follows by induction over
the skeleta.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open HigherToposTheory.LimitClosedCatSubcategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

section Restriction

variable {X S : SSet.{u}} {p : X ⟶ S}

private theorem sectionSpaceHomEquiv_comp_baseChange_fst (p : X ⟶ S) {B D K : SSet.{u}}
    (σ : D ⟶ S) (a : B ⟶ D) (b : B ⟶ S) (hb : a ≫ σ = b) (h : K ⟶ sectionSpace p b) :
    (sectionSpaceHomEquiv (pullback.snd p σ) a K (h ≫ sectionSpaceBaseChange p σ a b hb)).val ≫
      pullback.fst p σ = (sectionSpaceHomEquiv p b K h).val := by
  rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceBaseChange, Equiv.apply_symm_apply,
    Category.assoc, pullback.lift_fst, ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id]

/-- The comparison of the sections of `p` along a map that factors through `σ` with the sections of
the pullback of `p` along `σ` commutes with restriction. -/
theorem sectionSpaceRestrictTo_baseChange (p : X ⟶ S) {A B D : SSet.{u}} (σ : D ⟶ S)
    (k : A ⟶ B) {a : B ⟶ D} {a' : A ⟶ D} (h : k ≫ a = a') {b : B ⟶ S} {b' : A ⟶ S}
    (hb : a ≫ σ = b) (hb' : a' ≫ σ = b') (h' : k ≫ b = b') :
    sectionSpaceRestrictTo p k h' ≫ sectionSpaceBaseChange p σ a' b' hb' =
      sectionSpaceBaseChange p σ a b hb ≫ sectionSpaceRestrictTo (pullback.snd p σ) k h := by
  apply (sectionSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [sectionSpaceHomEquiv_comp_baseChange_fst, sectionSpaceHomEquiv_restrictTo, Category.assoc,
      ← Category.id_comp (sectionSpaceRestrictTo p k _), sectionSpaceHomEquiv_restrictTo,
      ← sectionSpaceHomEquiv_comp_baseChange_fst p σ a b hb, Category.id_comp]
  · exact (sectionSpaceHomEquiv _ _ _ _).property.trans (sectionSpaceHomEquiv _ _ _ _).property.symm

/-- The pullback of an inner fibration to a simplex is a categorical fibration. -/
theorem categoricalFibrations_pullback_snd_stdSimplex [InnerFibration p] {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ S) : categoricalFibrations (pullback.snd p σ) := by
  have : (Δ[n] : SSet.{u}).Quasicategory := HigherToposTheory.quasicategory_stdSimplex n
  have : (pullback p σ).Quasicategory := quasicategory_of_innerFibration (pullback.snd p σ)
  exact categoricalFibrations_stdSimplex_of_quasicategory _

/-- For an inner fibration, restriction of sections along a monomorphism into a simplex is a
categorical fibration. -/
theorem categoricalFibrations_sectionSpaceRestrictTo_stdSimplex [InnerFibration p] {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ S) {A : SSet.{u}} (k : A ⟶ Δ[n]) [Mono k] {g : A ⟶ S}
    (h : k ≫ σ = g) : categoricalFibrations (sectionSpaceRestrictTo p k h) := by
  rw [← categoricalFibrations.cancel_right_of_respectsIso _ (sectionSpaceBaseChange p σ k g h),
    sectionSpaceRestrictTo_baseChange p σ k (Category.comp_id k) (Category.id_comp σ),
    categoricalFibrations.cancel_left_of_respectsIso]
  exact categoricalFibrations_sectionSpaceRestrictTo
    (categoricalFibrations_pullback_snd_stdSimplex σ) k _

private theorem sectionSpace_sigma_hom_ext {I : Type u} {A : I → SSet.{u}} {g : ∐ A ⟶ S}
    {g' : ∀ i, A i ⟶ S} (h : ∀ i, Sigma.ι A i ≫ g = g' i) {L : SSet.{u}}
    {a b : L ⟶ sectionSpace p g} (e : ∀ i, a ≫ sectionSpaceRestrictTo p (Sigma.ι A i) (h i) =
      b ≫ sectionSpaceRestrictTo p (Sigma.ι A i) (h i)) : a = b := by
  obtain rfl : (fun i => Sigma.ι A i ≫ g) = g' := funext h
  exact Fan.IsLimit.hom_ext (isLimitSectionSpaceFan (coproductIsCoproduct A) p g) _ _ e

/-- Restriction of sections along a coproduct of maps is a categorical fibration if this holds for
each of the maps. -/
theorem categoricalFibrations_sectionSpaceRestrictTo_sigmaMap {I : Type u} {A B : I → SSet.{u}}
    (k : ∀ i, A i ⟶ B i) (g : ∐ B ⟶ S) {g' : ∐ A ⟶ S} (h : Limits.Sigma.map k ≫ g = g')
    (H : ∀ i, categoricalFibrations (sectionSpaceRestrictTo p (k i)
      (rfl : k i ≫ Sigma.ι B i ≫ g = k i ≫ Sigma.ι B i ≫ g))) :
    categoricalFibrations (sectionSpaceRestrictTo p (Limits.Sigma.map k) h) := by
  intro K L j hj
  have := fun i => H i j hj
  have hA (i : I) : Sigma.ι A i ≫ g' = k i ≫ Sigma.ι B i ≫ g := by
    rw [← h, Limits.Sigma.ι_map_assoc]
  have comm (i : I) : sectionSpaceRestrictTo p (Limits.Sigma.map k) h ≫
      sectionSpaceRestrictTo p (Sigma.ι A i) (hA i) =
        sectionSpaceRestrictTo p (Sigma.ι B i) rfl ≫ sectionSpaceRestrictTo p (k i) rfl := by
    rw [sectionSpaceRestrictTo_comp, sectionSpaceRestrictTo_comp]
    exact sectionSpaceRestrictTo_congr p (Limits.Sigma.ι_map _ _) _ _
  refine ⟨fun {f t} sq => ?_⟩
  have sq' (i : I) : CommSq (f ≫ sectionSpaceRestrictTo p (Sigma.ι B i) rfl) j
      (sectionSpaceRestrictTo p (k i) rfl) (t ≫ sectionSpaceRestrictTo p (Sigma.ι A i) (hA i)) :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (comm i).symm).trans (sq.w_assoc _))⟩
  have hB := isLimitSectionSpaceFan (coproductIsCoproduct B) p g
  let l : L ⟶ sectionSpace p g := Fan.IsLimit.lift hB fun i => (sq' i).lift
  have hl (i : I) : l ≫ sectionSpaceRestrictTo p (Sigma.ι B i) rfl = (sq' i).lift :=
    Fan.IsLimit.fac hB _ i
  refine ⟨⟨⟨l, sectionSpace_sigma_hom_ext (fun _ => rfl) fun i => ?_,
    sectionSpace_sigma_hom_ext hA fun i => ?_⟩⟩⟩
  · rw [Category.assoc, hl, (sq' i).fac_left]
  · rw [Category.assoc, comm]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hl i)).trans (sq' i).fac_right)

end Restriction

section Induction

variable {C : LimitClosedCatSubcategory.{u, u}} {X S : SSet.{u}} {p : X ⟶ S}

/-- The conditions on sections along `g ≫ σ` can be checked for the pullback along `σ`. -/
theorem sectionsIn_comp_iff (hfib : ∀ s, C.Obj (vertexSections p s)) {D T : SSet.{u}}
    (σ : D ⟶ S) (g : T ⟶ D) :
    C.SectionsIn p (g ≫ σ) ↔ C.SectionsIn (pullback.snd p σ) g := by
  let β := asIso (sectionSpaceBaseChange p σ g (g ≫ σ) rfl)
  have key {Z : SSet.{u}} (f : Z ⟶ sectionSpace p (g ≫ σ)) (t : T _⦋0⦌) :
      C.Mor ((f ≫ β.hom) ≫ sectionVertexEvaluation (pullback.snd p σ) g t) ↔
        C.Mor (f ≫ sectionVertexEvaluation p (g ≫ σ) t) := by
    have e := sectionSpaceRestrictTo_baseChange p σ (yonedaEquiv.symm t)
      (yonedaEquiv_symm_comp_vertex g t) rfl (yonedaEquiv_symm_comp_vertex σ _)
      (yonedaEquiv_symm_comp_vertex (g ≫ σ) t)
    rw [Category.assoc, sectionVertexEvaluation, asIso_hom, ← e, ← Category.assoc]
    exact C.mor_comp_isIso_iff _ (hfib _) _
  constructor
  · intro h
    refine ⟨C.obj_of_iso β h.1, fun hZ f => ?_⟩
    rw [← C.mor_comp_iso_iff β.symm (C.obj_of_iso β h.1) f, h.2 hZ]
    refine forall_congr' fun t => ?_
    rw [← key, Category.assoc f, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
  · intro h
    refine ⟨C.obj_of_iso β.symm h.1, fun hZ f => ?_⟩
    rw [← C.mor_comp_iso_iff β (C.obj_of_iso β.symm h.1) f, h.2 hZ]
    exact forall_congr' fun t => key f t

private theorem sectionsIn_simplex [InnerFibration p] (hfib : ∀ s, C.Obj (vertexSections p s))
    (hedge : ∀ σ : (Δ[1] : SSet.{u}) ⟶ S, C.SectionsIn p σ) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ S) : C.SectionsIn p σ := by
  rw [← Category.id_comp σ, sectionsIn_comp_iff hfib]
  exact sectionsIn_of_edges (categoricalFibrations_pullback_snd_stdSimplex σ)
    (fun s => C.obj_of_iso (asIso (sectionSpaceBaseChange p σ (yonedaEquiv.symm s) _ rfl))
      (C.obj_sectionSpace_vertex hfib _))
    (fun τ => (sectionsIn_comp_iff hfib σ τ).1 (hedge _)) _ _

/-- If the sections along `g` and along `k ≫ g` satisfy the conditions, then restriction of sections
along `k` is a morphism of `C`. -/
theorem mor_sectionSpaceRestrictTo (hfib : ∀ s, C.Obj (vertexSections p s))
    {A B : SSet.{u}} {g : B ⟶ S} {g' : A ⟶ S} (hB : C.SectionsIn p g) (hA : C.SectionsIn p g')
    (k : A ⟶ B) (h : k ≫ g = g') : C.Mor (sectionSpaceRestrictTo p k h) := by
  rw [hA.2 hB.1]
  intro x
  rw [sectionSpaceRestrictTo_sectionVertexEvaluation, C.mor_comp_eqToHom_iff hfib]
  exact hB.mor_sectionVertexEvaluation _

/-- Sections over a pushout along a monomorphism `i`, if restriction of sections along `i` is a
categorical fibration. -/
private theorem sectionsIn_of_isPushout (hfib : ∀ s, C.Obj (vertexSections p s))
    {A B T T' : SSet.{u}} {a : A ⟶ T} {i : A ⟶ B} {j : T ⟶ T'} {b : B ⟶ T'}
    (h : IsPushout a i j b) (g : T' ⟶ S) (hi : i ≫ b ≫ g = a ≫ j ≫ g)
    (hcf : categoricalFibrations (sectionSpaceRestrictTo p i hi)) (hT : C.SectionsIn p (j ≫ g))
    (hB : C.SectionsIn p (b ≫ g)) (hA : C.SectionsIn p (a ≫ j ≫ g)) : C.SectionsIn p g := by
  obtain ⟨hP, -, -, hdet⟩ := C.pullback
    (isPullback_sectionSpaceRestrictTo_of_isPushout h p (g := g) rfl rfl rfl hi) hcf
    hT.1 hB.1 hA.1 (mor_sectionSpaceRestrictTo hfib hT hA _ _)
    (mor_sectionSpaceRestrictTo hfib hB hA _ _)
  refine ⟨hP, fun hZ f => ?_⟩
  rw [hdet hZ, hT.2 hZ, hB.2 hZ]
  simp only [Category.assoc, sectionSpaceRestrictTo_sectionVertexEvaluation]
  refine ⟨fun ⟨h₁, h₂⟩ x => ?_, fun hx => ⟨fun t => hx _, fun y => hx _⟩⟩
  obtain ⟨t, rfl⟩ | ⟨y, rfl⟩ := isPushout_vertex_cases h x
  exacts [h₁ t, h₂ y]

/-- Sections over the union of a sequence of shapes, if the restrictions of sections are
categorical fibrations. -/
private theorem sectionsIn_of_isColimit_nat (hfib : ∀ s, C.Obj (vertexSections p s))
    {D : ℕ ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c) (g : c.pt ⟶ S)
    (hcf : ∀ n, categoricalFibrations (sectionSpaceRestrictTo p (D.map (homOfLE (Nat.le_succ n)))
      (c.w_assoc _ g))) (hD : ∀ n, C.SectionsIn p (c.ι.app n ≫ g)) : C.SectionsIn p g := by
  obtain ⟨hP, -, hdet⟩ := C.tower (isLimitSectionSpaceCone hc p g) (fun n => (hD n).1) hcf
    fun n => mor_sectionSpaceRestrictTo hfib (hD (n + 1)) (hD n) _ (c.w_assoc _ g)
  refine ⟨hP, fun hZ f => ?_⟩
  have key (n : ℕ) : C.Mor (f ≫ sectionSpaceRestriction (c.ι.app n) p g) ↔
      ∀ t, C.Mor (f ≫ sectionVertexEvaluation p g ((c.ι.app n).app _ t)) := by
    rw [(hD n).2 hZ]
    simp only [Category.assoc, sectionSpaceRestriction_sectionVertexEvaluation]
  refine (hdet hZ f).trans ((forall_congr' key).trans ⟨fun h x => ?_, fun h n t => h _⟩)
  have hc₀ := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) hc
  obtain ⟨n, t, rfl⟩ := Types.jointly_surjective_of_isColimit hc₀ x
  exact h n t

private theorem categoricalFibrations_sectionSpaceRestrictTo_cells [InnerFibration p]
    (T : SSet.{u}) (d : ℕ) {g : _ ⟶ S} {g' : _ ⟶ S}
    (h : relativeCellComplexOfMono.l (⊥ : T.Subcomplex).ι d ≫ g = g') :
    categoricalFibrations (sectionSpaceRestrictTo p _ h) :=
  categoricalFibrations_sectionSpaceRestrictTo_sigmaMap _ _ h fun _ =>
    categoricalFibrations_sectionSpaceRestrictTo_stdSimplex _ _ _

private theorem sectionsIn_skeletonStage [InnerFibration p]
    (hfib : ∀ s, C.Obj (vertexSections p s))
    (hedge : ∀ σ : (Δ[1] : SSet.{u}) ⟶ S, C.SectionsIn p σ) (d : ℕ) (T : SSet.{u})
    (g : T ⟶ S) : C.SectionsIn p ((skeletonStage T d).ι ≫ g) := by
  induction d generalizing T with
  | zero =>
    have h : skeletonStage T 0 = ⊥ := by simp [skeletonStage]
    exact .of_iso (Subcomplex.eqToIso h.symm) _ (sectionsIn_bot _)
  | succ d ih =>
    have hpo := relativeCellComplexOfMono.isPushout (⊥ : T.Subcomplex).ι d
    refine sectionsIn_of_isPushout hfib hpo _ (by rw [← hpo.w_assoc])
      (categoricalFibrations_sectionSpaceRestrictTo_cells T d _) ?_ ?_ ?_
    · rw [← Category.assoc, Subcomplex.homOfLE_ι]
      exact ih T g
    · exact .of_isColimit_cofan (coproductIsCoproduct _) _ fun _ => sectionsIn_simplex hfib hedge _
    · exact .of_isColimit_cofan (coproductIsCoproduct _) _ fun _ => .of_skeletonStage d _ (ih _ _)

/-- Let `p` be an inner fibration whose fibers are objects of `C`. If the sections over every edge
of the base form an object of `C` and functors to it are detected by evaluation at the vertices,
then the same holds for the sections over every simplicial set. -/
theorem sectionsIn_of_edges_of_innerFibration [InnerFibration p]
    (hfib : ∀ s, C.Obj (vertexSections p s))
    (hedge : ∀ σ : (Δ[1] : SSet.{u}) ⟶ S, C.SectionsIn p σ) (T : SSet.{u}) (g : T ⟶ S) :
    C.SectionsIn p g := by
  refine sectionsIn_of_isColimit_nat hfib (relativeCellComplex T).isColimit g (fun n => ?_)
    fun n => sectionsIn_skeletonStage hfib hedge n T g
  have hpo := relativeCellComplexOfMono.isPushout (⊥ : T.Subcomplex).ι n
  have sq := isPullback_sectionSpaceRestrictTo_of_isPushout hpo p
    (g := (skeletonStage T (n + 1)).ι ≫ g) (gT := (skeletonStage T n).ι ≫ g)
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι]) rfl rfl
    (by rw [← hpo.w_assoc, ← Category.assoc _ _ g, Subcomplex.homOfLE_ι])
  exact categoricalFibrations.of_isPullback sq.flip
    (categoricalFibrations_sectionSpaceRestrictTo_cells T n _)

end Induction

end HigherAlgebra.Fibrations
