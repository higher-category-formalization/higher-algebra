module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherAlgebra.Quasicategory.MappingSpaceComponents
-- The projection of the localization correspondence has no public description as the restriction of
-- the projection of the cylinder, so its definition is unfolded.
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

/-!
# Localization morphisms and outer horns

Let `X` be a quasicategory and `P` a property of its objects. An edge `f` whose target has the
property `P` is a localization morphism for `P` if composition with `f` is an equivalence on the
mapping spaces into the objects with `P`. This is a filling condition: `f` is a localization
morphism if and only if every outer horn `Λ[n, 0] ⟶ X` extends to `Δ[n]` if its first edge is `f`
and its vertices other than the first one have the property `P`.

The edges that are inverted by the objects with the property `P` satisfy the two out of three
property (`arrowsInvertedBy_twoOfThree`). Hence two localization morphisms with the same source
differ by an isomorphism (`exists_isIso_of_isLocalizationMorphism`), and the composite of a
localization morphism with an isomorphism is a localization morphism
(`isLocalizationMorphism_of_comp_isIso`).

As a consequence, if `q : X ⟶ Δ[N]` is a map to a simplex, then composition with a `q`-coCartesian
edge with target over `i` is an equivalence on the mapping spaces into the objects over the vertices
`j ≥ i`.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory hiding firstOuterHornInitialEdge firstOuterHornInitialEdge_ι
open LeanFormalizations.Quasicategories (firstOuterHornInitialEdge firstOuterHornInitialEdge_ι)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X : SSet.{u}} {N : ℕ}

/-- The source of the map given by an edge. -/
theorem edgeSource_yonedaEquiv_symm {x y : X _⦋0⦌} (e : Edge x y) :
    edgeSource (SSet.yonedaEquiv.symm e.edge) = x := by
  have h := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
  rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h

/-- The target of the map given by an edge. -/
theorem edgeTarget_yonedaEquiv_symm {x y : X _⦋0⦌} (e : Edge x y) :
    edgeTarget (SSet.yonedaEquiv.symm e.edge) = y := by
  have h := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
  rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h

/-! ### Cancellation -/

private theorem isSEquivalence_arrowsInvertedBy_iff (P : ObjectProperty X.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsSEquivalence (arrowsInvertedBy P) f ↔ f ∈ arrowsInvertedBy P := by
  rw [← Set.mem_ofPred_eq (p := IsSEquivalence (arrowsInvertedBy P)),
    sEquivalences_eq_arrowsInvertedBy]
  refine ⟨fun h ↦ arrowsInvertedBy_anti (fun z hz ↦ ?_) h,
    fun h z hz ↦ (HypercompletePresentation.isLocal_iff _ z).1 hz f h⟩
  induction z using HomotopyCategory.rec with
  | mk z => exact (HypercompletePresentation.isLocal_iff _ z).2 fun g hg ↦ hg z hz

variable [X.Quasicategory] in
/-- If two edges of a triangle are inverted by a class of objects, then so is the third one. -/
theorem arrowsInvertedBy_twoOfThree (P : ObjectProperty X.HomotopyCategory)
    (σ : (Δ[2] : SSet.{u}) ⟶ X) :
    (stdSimplex.δ 2 ≫ σ ∈ arrowsInvertedBy P → stdSimplex.δ 0 ≫ σ ∈ arrowsInvertedBy P →
      stdSimplex.δ 1 ≫ σ ∈ arrowsInvertedBy P) ∧
    (stdSimplex.δ 2 ≫ σ ∈ arrowsInvertedBy P → stdSimplex.δ 1 ≫ σ ∈ arrowsInvertedBy P →
      stdSimplex.δ 0 ≫ σ ∈ arrowsInvertedBy P) ∧
    (stdSimplex.δ 0 ≫ σ ∈ arrowsInvertedBy P → stdSimplex.δ 1 ≫ σ ∈ arrowsInvertedBy P →
      stdSimplex.δ 2 ≫ σ ∈ arrowsInvertedBy P) := by
  simp only [← isSEquivalence_arrowsInvertedBy_iff]
  exact isSEquivalence_twoOfThree _ σ

variable [X.Quasicategory] in
/-- An equivalence is inverted by every class of objects. -/
theorem mem_arrowsInvertedBy_of_isEquivalenceEdge (P : ObjectProperty X.HomotopyCategory)
    {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : HigherToposTheory.IsEquivalenceEdge f) :
    f ∈ arrowsInvertedBy P :=
  (isSEquivalence_arrowsInvertedBy_iff P f).1 (isSEquivalence_of_isEquivalenceEdge _ hf)

variable [X.Quasicategory] in
/-- Let `h` be the composite of `f` and `g` in the homotopy category. If `f` is inverted by a class
of objects, then `g` is inverted if and only if `h` is, and similarly for `g` and `f`. -/
theorem mem_arrowsInvertedBy_iff_of_comp (P : ObjectProperty X.HomotopyCategory) {x y z : X _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (w : homMk f ≫ homMk g = homMk h) :
    (SSet.yonedaEquiv.symm f.edge ∈ arrowsInvertedBy P →
      (SSet.yonedaEquiv.symm g.edge ∈ arrowsInvertedBy P ↔
        SSet.yonedaEquiv.symm h.edge ∈ arrowsInvertedBy P)) ∧
    (SSet.yonedaEquiv.symm g.edge ∈ arrowsInvertedBy P →
      (SSet.yonedaEquiv.symm f.edge ∈ arrowsInvertedBy P ↔
        SSet.yonedaEquiv.symm h.edge ∈ arrowsInvertedBy P)) := by
  obtain ⟨τ⟩ := nonempty_compStruct_iff.2 w
  obtain ⟨h₁, h₂, h₃⟩ := arrowsInvertedBy_twoOfThree P (SSet.yonedaEquiv.symm τ.simplex)
  simp only [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀, τ.d₁, τ.d₂] at h₁ h₂ h₃
  exact ⟨fun hf ↦ ⟨h₁ hf, h₂ hf⟩, fun hg ↦ ⟨fun hf ↦ h₁ hf hg, h₃ hg⟩⟩

variable [X.Quasicategory] in
/-- Two localization morphisms with the same source differ by an isomorphism of the homotopy
category. -/
theorem exists_isIso_of_isLocalizationMorphism {P : ObjectProperty X.HomotopyCategory}
    {x y y' : X _⦋0⦌} {e : Edge x y} {e' : Edge x y'}
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge))
    (h' : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e'.edge)) :
    ∃ g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk y', IsIso g ∧ homMk e ≫ g = homMk e' := by
  have hy := ((isLocalizationMorphism_iff_isIso_precompose_edge P e).1 h).1
  have hy' := ((isLocalizationMorphism_iff_isIso_precompose_edge P e').1 h').1
  obtain ⟨g, hg⟩ := (h.bijective_homMk_comp hy').2 (homMk e')
  obtain ⟨k, hk⟩ := (h'.bijective_homMk_comp hy).2 (homMk e)
  dsimp only at hg hk
  refine ⟨g, ⟨k, (h.bijective_homMk_comp hy).1 ?_, (h'.bijective_homMk_comp hy').1 ?_⟩, hg⟩
  · simp only [← Category.assoc, hg, hk, Category.comp_id]
  · simp only [← Category.assoc, hg, hk, Category.comp_id]

variable [X.Quasicategory] in
/-- A localization morphism followed by an isomorphism of the homotopy category is a localization
morphism. -/
theorem isLocalizationMorphism_of_comp_isIso {P : ObjectProperty X.HomotopyCategory}
    [P.IsClosedUnderIsomorphisms] {x y y' : X _⦋0⦌} {e : Edge x y} {e' : Edge x y'}
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge))
    {g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk y'} (hg : IsIso g)
    (w : homMk e ≫ g = homMk e') :
    IsLocalizationMorphism P (SSet.yonedaEquiv.symm e'.edge) := by
  obtain ⟨d, hd⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
  have hd' : IsIso (homMk d) := by rwa [hd]
  rw [← hd] at w
  rw [isLocalizationMorphism_iff_mem_arrowsInvertedBy, edgeTarget_yonedaEquiv_symm] at h ⊢
  refine ⟨(P.prop_iff_of_isIso g).1 h.1, ((mem_arrowsInvertedBy_iff_of_comp P w).2 ?_).1 h.2⟩
  exact mem_arrowsInvertedBy_of_isEquivalenceEdge P
    (isIso_homMk_of_edge_eq d _ (Equiv.apply_symm_apply _ _).symm hd')

/-! ### Vertices of an outer horn -/

/-- The vertex `k` of the outer horn. -/
private def hornVertex {n : ℕ} (k : Fin (0 + n + 3)) : (Λ[0 + n + 2, 0] : SSet.{u}) _⦋0⦌ :=
  SSet.horn.const (0 + n) 0 k (op ⦋0⦌)

private theorem eq_hornVertex {n : ℕ} (v : (Λ[0 + n + 2, 0] : SSet.{u}) _⦋0⦌) :
    v = hornVertex (stdSimplex.obj₀Equiv v.val) :=
  Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)

private theorem eq_ι_hornVertex {n : ℕ} (v : (Δ[0 + n + 2] : SSet.{u}) _⦋0⦌) :
    v = (horn (0 + n + 2) 0).ι.app (op ⦋0⦌) (hornVertex (stdSimplex.obj₀Equiv v)) :=
  stdSimplex.obj₀Equiv.injective rfl

private theorem initialEdge_app {n : ℕ} (i : Fin 2) :
    (firstOuterHornInitialEdge.{u} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      hornVertex ⟨i.val, by omega⟩ := by
  apply Subtype.ext
  refine (ConcreteCategory.congr_hom (congr_app (firstOuterHornInitialEdge_ι.{u} n) (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm i)).trans ?_
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

private theorem edgeTarget_eq {n : ℕ} {f : (Δ[1] : SSet.{u}) ⟶ X}
    {d : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X} (hd : firstOuterHornInitialEdge n ≫ d = f) :
    edgeTarget f = d.app (op ⦋0⦌) (hornVertex 1) := by
  subst hd
  exact (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ (initialEdge_app 1))

/-- The coordinates of a simplex of a standard simplex are the images of its vertices. -/
private theorem app_coe {B : SSet.{u}} {m : ℕ} (d : B ⟶ Δ[N]) (s : B _⦋m⦌) (i : Fin (m + 1)) :
    (d.app (op ⦋m⦌) s) i =
      (d.app (op ⦋0⦌) (B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op s)) 0 := by
  rw [NatTrans.naturality_apply]
  rfl

/-- Maps to a standard simplex are determined by their values on vertices. -/
private theorem hom_ext_vertices {B : SSet.{u}} {f g : B ⟶ Δ[N]}
    (h : ∀ b : B _⦋0⦌, f.app (op ⦋0⦌) b = g.app (op ⦋0⦌) b) : f = g := by
  ext ⟨m⟩ b
  induction m with | _ m
  exact SSet.stdSimplex.ext _ _ fun i ↦
    (app_coe f b i).trans ((congrArg (fun x : (Δ[N] : SSet.{u}) _⦋0⦌ ↦ x 0) (h _)).trans
      (app_coe g b i).symm)

private theorem monotone_app {m : ℕ} (c : (Δ[m] : SSet.{u}) ⟶ Δ[N]) :
    Monotone fun k : Fin (m + 1) ↦ (c.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) 0 := by
  intro a b hab
  let s : (Δ[m] : SSet.{u}) _⦋1⦌ := stdSimplex.edge _ a b hab
  have := stdSimplex.monotone_apply (c.app (op ⦋1⦌) s) (Fin.zero_le 1)
  exact ((app_coe c s 0).symm.trans_le this).trans_eq (app_coe c s 1)

/-- A map from an outer horn to a standard simplex extends to the simplex if the vertex `1` is
sent to the smallest value among the vertices other than `0`. -/
private theorem exists_extension {n : ℕ} (d : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ Δ[N])
    (hd : ∀ k : Fin (0 + n + 3), 1 ≤ k →
      (d.app (op ⦋0⦌) (hornVertex 1)) 0 ≤ (d.app (op ⦋0⦌) (hornVertex k)) 0) :
    ∃ c : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[N], (horn (0 + n + 2) 0).ι ≫ c = d := by
  let φ (k : Fin (0 + n + 3)) : Fin (N + 1) := (d.app (op ⦋0⦌) (hornVertex k)) 0
  have hφ : Monotone φ := by
    intro a b hab
    by_cases h : ({0, a, b} : Finset (Fin (0 + n + 3))).card ≤ 0 + n + 2
    · let s := SSet.horn.edge.{u} (0 + n + 2) 0 a b hab h
      have hm : (d.app (op ⦋1⦌) s) 0 ≤ (d.app (op ⦋1⦌) s) 1 :=
        stdSimplex.monotone_apply _ (Fin.zero_le _)
      rw [app_coe d s 0, app_coe d s 1, eq_hornVertex ((Λ[0 + n + 2, 0] : SSet.{u}).map _ s),
        eq_hornVertex ((Λ[0 + n + 2, 0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op s)]
        at hm
      exact hm
    · have h3 := Finset.card_le_three (a := (0 : Fin (0 + n + 3))) (b := a) (c := b)
      obtain rfl : n = 0 := by omega
      by_cases ha : a = 0
      · subst ha
        exact absurd (by simpa using Finset.card_le_two (a := (0 : Fin (0 + 0 + 3))) (b := b)) h
      by_cases ha' : a = b
      · subst ha'
        exact le_rfl
      obtain rfl : a = 1 := by
        apply Fin.ext
        have h₁ : a.val ≠ 0 := fun h ↦ ha (Fin.ext h)
        have h₂ : a.val < b.val := lt_of_le_of_ne hab fun h ↦ ha' (Fin.ext h)
        have h₃ := b.isLt
        change a.val = 1
        omega
      exact hd b hab
  refine ⟨SSet.stdSimplex.map (SimplexCategory.mkHom ⟨φ, hφ⟩), hom_ext_vertices fun v ↦ ?_⟩
  rw [eq_hornVertex v]
  apply SSet.stdSimplex.ext
  intro i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-! ### The filling condition -/

/-- The map to `Δ[1]` that sends the first vertex to `0` and all others to `1`. -/
private def firstVertex (m : ℕ) : (Δ[m] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.mkHom ⟨fun k ↦ if k = 0 then 0 else 1, fun a b h ↦ by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (Fin.le_zero_iff.1 (h₂ ▸ h)) h₁
    · exact le_rfl⟩)

private theorem initialEdge_firstVertex (n : ℕ) :
    firstOuterHornInitialEdge.{u} n ≫ (horn (0 + n + 2) 0).ι ≫ firstVertex _ = 𝟙 _ := by
  refine hom_ext_vertices fun v ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  change (firstVertex _).app _ ((horn (0 + n + 2) 0).ι.app _
    ((firstOuterHornInitialEdge.{u} n).app _ _)) = _
  rw [initialEdge_app]
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

private theorem firstVertex_app_zero (n : ℕ) : stdSimplex.obj₀Equiv
    (((horn (0 + n + 2) 0).ι ≫ firstVertex.{u} _).app (op ⦋0⦌) (hornVertex 0)) = 0 :=
  rfl

private theorem exists_lift_correspondence {B : SSet.{u}} (P : ObjectProperty X.HomotopyCategory)
    (a : B ⟶ X) (t : B ⟶ Δ[1]) (h : ∀ v, stdSimplex.obj₀Equiv (t.app (op ⦋0⦌) v) = 1 →
      P (HomotopyCategory.mk (a.app (op ⦋0⦌) v))) :
    ∃ l : B ⟶ localizationCorrespondenceTotal X P,
      l ≫ (localizationCorrespondenceSubcomplex X P).ι = lift a t :=
  ⟨Subcomplex.lift (lift a t) (range_le_fullSubcategory_of_vertices _ _ h),
    Subcomplex.lift_ι _ _⟩

variable [X.Quasicategory]

/-- An edge `f` is a localization morphism for `P` if and only if its target has the property `P`
and every outer horn extends to a simplex if its first edge is `f` and its vertices other than the
first one have the property `P`. -/
theorem isLocalizationMorphism_iff_forall_horn (P : ObjectProperty X.HomotopyCategory)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocalizationMorphism P f ↔ P (HomotopyCategory.mk (edgeTarget f)) ∧
      ∀ (n : ℕ) (d : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X), firstOuterHornInitialEdge n ≫ d = f →
        (∀ v : (Λ[0 + n + 2, 0] : SSet.{u}) _⦋0⦌, stdSimplex.obj₀Equiv v.val ≠ 0 →
          P (HomotopyCategory.mk (d.app (op ⦋0⦌) v))) →
        ∃ D : (Δ[0 + n + 2] : SSet.{u}) ⟶ X, (horn (0 + n + 2) 0).ι ≫ D = d := by
  let i := (localizationCorrespondenceSubcomplex X P).ι
  refine ⟨fun h ↦ ?_, fun ⟨hf, h⟩ ↦ (isLocalizationMorphism_iff_isCocartesianEdge P f hf).2 ?_⟩
  · have hf := ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P f).1 h).1
    refine ⟨hf, fun n d hd hP ↦ ?_⟩
    replace h := (isLocalizationMorphism_iff_isCocartesianEdge P f hf).1 h
    rw [isCocartesianEdge_iff_hasLift_firstOuterHorn] at h
    obtain ⟨l, hl⟩ := exists_lift_correspondence P d ((horn (0 + n + 2) 0).ι ≫ firstVertex _) (by
      refine fun v hv ↦ hP v fun h₀ ↦ ?_
      rw [eq_hornVertex v, h₀] at hv
      exact absurd ((firstVertex_app_zero.{u} n).symm.trans hv) (by decide))
    have w : l ≫ localizationCorrespondenceProj X P = (horn (0 + n + 2) 0).ι ≫ firstVertex _ := by
      change l ≫ i ≫ snd _ _ = _
      rw [← Category.assoc, hl, CartesianMonoidalCategory.lift_snd]
    obtain ⟨⟨L, hL, -⟩⟩ := h n ⟨w⟩ (by
      rw [← cancel_mono i, Category.assoc, hl, liftLocalizationEdge_ι,
        CartesianMonoidalCategory.comp_lift, hd, initialEdge_firstVertex])
    exact ⟨L ≫ i ≫ fst _ _, by
      rw [reassoc_of% hL, reassoc_of% hl, CartesianMonoidalCategory.lift_fst]⟩
  · rw [isCocartesianEdge_iff_hasLift_firstOuterHorn]
    intro n d c sq hd
    have hw : d ≫ i ≫ snd _ _ = (horn (0 + n + 2) 0).ι ≫ c := sq.w
    have hc₁ : c.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.obj₀Equiv.symm 1 := by
      have h₁ : firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫ c = 𝟙 _ := by
        rw [← sq.w, reassoc_of% hd, liftLocalizationEdge_proj]
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1))
      exact congrArg (fun x ↦ c.app (op ⦋0⦌) ((horn (0 + n + 2) 0).ι.app (op ⦋0⦌) x))
        (initialEdge_app 1).symm
    have hs (v) : (d.app (op ⦋0⦌) v).val.2 = c.app (op ⦋0⦌) v.val := by
      have := ConcreteCategory.congr_hom (congr_app hw (op ⦋0⦌)) v
      exact this
    obtain ⟨D, hD⟩ := h n (d ≫ i ≫ fst _ _) (by
      rw [reassoc_of% hd, liftLocalizationEdge_ι_assoc, CartesianMonoidalCategory.lift_fst])
      fun v hv ↦ (mem_fullSubcategory_obj_zero _ _).1 (d.app (op ⦋0⦌) v).property (by
        refine (congrArg stdSimplex.obj₀Equiv (hs v)).trans (le_antisymm (Fin.le_last _) ?_)
        have := monotone_app c (Fin.one_le_of_ne_zero hv)
        dsimp only at this
        rw [hc₁, Equiv.symm_apply_apply] at this
        exact this)
    obtain ⟨l, hl⟩ := exists_lift_correspondence P D c (by
      intro v hv
      rw [eq_ι_hornVertex v] at hv ⊢
      have h₅ := ConcreteCategory.congr_hom (congr_app hD (op ⦋0⦌))
        (hornVertex (stdSimplex.obj₀Equiv v))
      exact (congrArg (fun x ↦ P (HomotopyCategory.mk x)) h₅).mpr
        ((mem_fullSubcategory_obj_zero _ _).1 (d.app (op ⦋0⦌) _).property
          ((congrArg stdSimplex.obj₀Equiv (hs _)).trans hv)))
    refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
    · rw [← cancel_mono i, Category.assoc, hl]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hD, Category.assoc]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc, hw]
    · change l ≫ i ≫ snd _ _ = _
      rw [← Category.assoc, hl, CartesianMonoidalCategory.lift_snd]

/-- Let `q` be a map to a standard simplex. A `q`-coCartesian edge with target over `i` is inverted
by the objects over the vertices `j ≥ i`. -/
theorem mem_arrowsInvertedBy_of_isCocartesianEdge {P : ObjectProperty X.HomotopyCategory}
    {q : X ⟶ Δ[N]} {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : IsCocartesianEdge q f)
    (hP : ∀ z, P (HomotopyCategory.mk z) →
      (q.app (op ⦋0⦌) (edgeTarget f)) 0 ≤ (q.app (op ⦋0⦌) z) 0) :
    f ∈ arrowsInvertedBy P := by
  let P' : ObjectProperty X.HomotopyCategory := fun z ↦
    (q.app (op ⦋0⦌) (edgeTarget f)) 0 ≤ (q.app (op ⦋0⦌) (HomotopyCategory.objEquiv z)) 0
  refine arrowsInvertedBy_anti (P' := P') (fun z hz ↦ ?_)
    ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P' f).1
      ((isLocalizationMorphism_iff_forall_horn P' f).2
        ⟨le_refl ((q.app (op ⦋0⦌) (edgeTarget f)) 0), fun n d hd hP' ↦ ?_⟩)).2
  · induction z using HomotopyCategory.rec with | mk z => exact hP z hz
  · obtain ⟨e, he⟩ := exists_extension (d ≫ q) fun k hk ↦ by
      have : (q.app (op ⦋0⦌) (edgeTarget f)) 0 ≤
          (q.app (op ⦋0⦌) (d.app (op ⦋0⦌) (hornVertex k))) 0 :=
        hP' (hornVertex k) fun h ↦ absurd (h ▸ hk : (1 : Fin (0 + n + 3)) ≤ 0) (by simp)
      rw [edgeTarget_eq hd] at this
      exact this
    obtain ⟨⟨D, hD, -⟩⟩ := (isCocartesianEdge_iff_hasLift_firstOuterHorn q f).1 hf n ⟨he.symm⟩ hd
    exact ⟨D, hD⟩

end HigherAlgebra.Quasicategory
