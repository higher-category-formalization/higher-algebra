module

public import HASpec.Ch03.S01.S02.I005
import HigherToposTheory.Chapter1.TypesPushouts
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import all HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateSuccessor
import all HigherToposTheory.Chapter4.PointwiseKanExtensionFiltration
import LeanFormalizations.Quasicategories.CategoricalAnodynePushouts
import LeanFormalizations.Quasicategories.CategoricalEquivalenceSequential
import Mathlib.CategoryTheory.Limits.Connected
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexUnions

open CategoryTheory Limits Opposite
open HigherToposTheory (simplicialOvercategoryHomEquiv simplicialOvercategoryProjection
  simplicialJoin simplicialJoinBifunctor fullSubcategory mem_fullSubcategory_obj_zero)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (simplicialJoinColor
  isPullback_simplicialJoinInl_color isPullback_simplicialJoinInr_color)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

noncomputable section

/-- The slice in HA 3.1.2.5 presents the same evaluation as the pinned relative
link, with the two legs of the pullback interchanged. -/
private theorem sliceJoin_evaluation {A C S : SSet.{u}} (j : A ⟶ C) (σ : S ⟶ C) :
    simplicialJoinBifunctor.map
      ((pullbackSymmetry j (simplicialOvercategoryProjection σ)).hom ×ₘ 𝟙 S) ≫
        linkEvaluation j σ =
      (simplicialOvercategoryHomEquiv σ _ (pullback.snd j _)).val := by
  rw [linkEvaluation_on_probe, pullbackSymmetry_hom_comp_fst]

private abbrev cutEndpoint (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)

/-- The cut condition used in the reviewed statement, with both target maps
shown explicitly. -/
private def cutSubcomplex {A R C : SSet.{u}} (j : A ⟶ C) (r : R ⟶ C) :
    C.Subcomplex where
  obj d := {x | ∃ α : d.unop ⟶ ⦋1⦌,
    (∃ l : pullback (SSet.stdSimplex.map α)
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶ A,
      l ≫ j = pullback.fst _ _ ≫ SSet.yonedaEquiv.symm x) ∧
    (∃ t : pullback (SSet.stdSimplex.map α)
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶ R,
      t ≫ r = pullback.fst _ _ ≫ SSet.yonedaEquiv.symm x)}
  map g x hx := by
    obtain ⟨α, ⟨l, hl⟩, ⟨t, ht⟩⟩ := hx
    let f (i : Fin 2) :
        pullback (SSet.stdSimplex.map (g.unop ≫ α))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶
        pullback (SSet.stdSimplex.map α)
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
      pullback.lift (pullback.fst _ _ ≫ SSet.stdSimplex.map g.unop) (pullback.snd _ _)
        (by rw [Category.assoc, ← Functor.map_comp, pullback.condition])
    refine ⟨g.unop ≫ α, ⟨f 0 ≫ l, ?_⟩, ⟨f 1 ≫ t, ?_⟩⟩
    · rw [Category.assoc, hl, ← Category.assoc, show f 0 ≫ pullback.fst _ _ = _ from
          pullback.lift_fst _ _ _, Category.assoc, SSet.yonedaEquiv_symm_naturality_left,
          Quiver.Hom.op_unop]
    · rw [Category.assoc, ht, ← Category.assoc, show f 1 ≫ pullback.fst _ _ = _ from
          pullback.lift_fst _ _ _, Category.assoc, SSet.yonedaEquiv_symm_naturality_left,
          Quiver.Hom.op_unop]

/-- Evaluation of a slice cell has its required factorizations over the two
vertices of the actual join coordinate. -/
private theorem range_linkEvaluation_le_cutSubcomplex
    {A R C : SSet.{u}} (j : A ⟶ C) (r : R ⟶ C) :
    SSet.Subcomplex.range (linkEvaluation j r) ≤ cutSubcomplex j r := by
  intro d _ hx
  obtain ⟨x, rfl⟩ := hx
  let L := relativeLink j r
  let ev : LeanFormalizations.Quasicategories.simplicialJoin L R ⟶ C := linkEvaluation j r
  let t : SSet.stdSimplex.obj d.unop ⟶ LeanFormalizations.Quasicategories.simplicialJoin L R :=
    SSet.yonedaEquiv.symm x
  let c := simplicialJoinColor L R
  let α := SSet.stdSimplex.preimage (t ≫ c)
  have hα : SSet.stdSimplex.map α = t ≫ c := SSet.stdSimplex.map_preimage _
  have hx : SSet.yonedaEquiv.symm ((linkEvaluation j r).app d x) = t ≫ ev :=
    (SSet.yonedaEquiv_symm_comp x ev).symm
  refine ⟨α, ?_, ?_⟩
  · have h := isPullback_simplicialJoinInl_color L R
    rw [SSet.stdSimplex.δ_one_eq_const] at h
    have w : (pullback.fst (SSet.stdSimplex.map α) (cutEndpoint.{u} 0) ≫ t) ≫ c =
        pullback.snd _ _ ≫ cutEndpoint 0 := by
      rw [Category.assoc, ← hα, pullback.condition]
    refine ⟨h.lift _ _ w ≫ linkProjection j r, ?_⟩
    have he : LeanFormalizations.Quasicategories.simplicialJoinInl L R ≫ ev =
        linkProjection j r ≫ j := linkEvaluation_inl j r
    rw [hx, Category.assoc, ← he, ← Category.assoc, h.lift_fst, Category.assoc]
  · have h := isPullback_simplicialJoinInr_color L R
    rw [SSet.stdSimplex.δ_zero_eq_const] at h
    have w : (pullback.fst (SSet.stdSimplex.map α) (cutEndpoint.{u} 1) ≫ t) ≫ c =
        pullback.snd _ _ ≫ cutEndpoint 1 := by
      rw [Category.assoc, ← hα, pullback.condition]
    refine ⟨h.lift _ _ w, ?_⟩
    have he : LeanFormalizations.Quasicategories.simplicialJoinInr L R ≫ ev = r :=
      linkEvaluation_inr j r
    rw [hx, ← he, ← Category.assoc, h.lift_fst, Category.assoc]

/-- The attaching map of the first cell indeed factors through the actual
`K₀` cut condition. -/
private theorem range_sliceJoinBoundary_le_cutSubcomplex
    {A C : SSet.{u}} (j : A ⟶ C) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C) :
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map (𝟙 (relativeLink j σ) ×ₘ (SSet.boundary n).ι) ≫
        linkEvaluation j σ) ≤ cutSubcomplex j ((SSet.boundary n).ι ≫ σ) := by
  rw [linkEvaluation_restrict]
  intro d x hx
  obtain ⟨y, rfl⟩ := hx
  exact range_linkEvaluation_le_cutSubcomplex j _ d ⟨_, rfl⟩

private theorem stdMap_eq_cutEndpoint {m : ℕ} (f : ⦋m⦌ ⟶ ⦋1⦌)
    (i : Fin 2) (h : ∀ v, f.toOrderHom v = i) :
    SSet.stdSimplex.{u}.map f = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) := by
  let v := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  have hv : SSet.stdSimplex.{u}.map v = cutEndpoint i := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
    rfl
  let p := SimplexCategory.const ⦋m⦌ ⦋0⦌ 0
  have hf : f = p ≫ v := by
    ext x : 3
    exact h x
  rw [hf, Functor.map_comp, hv, SSet.comp_const]

/-- Restricting along any operator entirely in one fiber gives a probe of
the factor specified by the cut. -/
private theorem cutFactor_restrict {C R : SSet.{u}} {m p : ℕ}
    (α : ⦋m⦌ ⟶ ⦋1⦌) (g : ⦋p⦌ ⟶ ⦋m⦌) (i : Fin 2) (hg : ∀ v, α.toOrderHom (g.toOrderHom v) = i)
    (x : C _⦋m⦌) (r : R ⟶ C)
    (t : pullback (SSet.stdSimplex.map α) (cutEndpoint.{u} i) ⟶ R)
    (ht : t ≫ r = pullback.fst _ _ ≫ SSet.yonedaEquiv.symm x) :
    ∃ z : (Δ[p] : SSet.{u}) ⟶ R,
      z ≫ r = SSet.yonedaEquiv.symm (C.map g.op x) := by
  let q := SSet.stdSimplex.isTerminalObj₀.from (Δ[p] : SSet.{u})
  have w : SSet.stdSimplex.map g ≫ SSet.stdSimplex.map α = q ≫ cutEndpoint i := by
    rw [← Functor.map_comp, stdMap_eq_cutEndpoint _ i hg, SSet.comp_const]
  refine ⟨pullback.lift (SSet.stdSimplex.map g) q w ≫ t, ?_⟩
  rw [Category.assoc, ht, pullback.lift_fst_assoc, SSet.yonedaEquiv_symm_naturality_left]

/-- Every vertex labeled one by a boundary cut is outside the full subcategory
and every vertex labeled zero is inside it. -/
private theorem cutFactor_vertex {C R : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (r : R ⟶ C)
    (hout : ∀ v : R _⦋0⦌, r.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌))
    {m : ℕ} (x : C _⦋m⦌) (α : ⦋m⦌ ⟶ ⦋1⦌)
    (l : pullback (SSet.stdSimplex.map α) (cutEndpoint.{u} 0) ⟶ (fullSubcategory C P : SSet.{u}))
    (hl : l ≫ (fullSubcategory C P).ι = pullback.fst _ _ ≫ SSet.yonedaEquiv.symm x)
    (t : pullback (SSet.stdSimplex.map α) (cutEndpoint.{u} 1) ⟶ R)
    (ht : t ≫ r = pullback.fst _ _ ≫ SSet.yonedaEquiv.symm x)
    (v : Fin (m + 1)) :
    P (vertexAt x v) ↔ α.toOrderHom v = 0 := by
  let g := SimplexCategory.const ⦋0⦌ ⦋m⦌ v
  have readVertex (i : Fin 2) (hi : α.toOrderHom v = i) (S : SSet.{u}) (b : S ⟶ C)
      (f : pullback (SSet.stdSimplex.map α) (cutEndpoint.{u} i) ⟶ S)
      (hf : f ≫ b = pullback.fst _ _ ≫ SSet.yonedaEquiv.symm x) :
      ∃ z : S _⦋0⦌, b.app (op ⦋0⦌) z = C.map g.op x := by
    obtain ⟨z, hz⟩ := cutFactor_restrict α g i (fun _ ↦ hi) x b f hf
    exact ⟨SSet.yonedaEquiv z, by
      rw [← SSet.yonedaEquiv_comp, hz, Equiv.apply_symm_apply]⟩
  constructor
  · intro h
    by_contra h0
    have h1 : α.toOrderHom v = 1 := by
      generalize α.toOrderHom v = w at h0 ⊢
      fin_cases w <;> first | contradiction | rfl
    obtain ⟨z, hz⟩ := readVertex 1 h1 R r t ht
    apply hout z
    rw [hz, mem_fullSubcategory_obj_zero]
    exact h
  · intro h
    obtain ⟨z, hz⟩ := readVertex 0 h _ _ l hl
    apply (mem_fullSubcategory_obj_zero P _).1
    rw [← hz]
    exact z.property

/-- A cut presentation fixes the right block starting at the first outside
vertex, even if the right-hand factor has degenerate simplices. -/
private theorem cutSubcomplex_suffix_factor {C R : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (r : R ⟶ C)
    (hout : ∀ v : R _⦋0⦌, r.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌))
    {m : ℕ} {x : C _⦋m⦌} {a : Fin (m + 1)} (ha : IsFirstOutside P x a)
    (hx : x ∈ (cutSubcomplex (fullSubcategory C P).ι r).obj (op ⦋m⦌)) :
    ∃ y : (Δ[m - a.val] : SSet.{u}) ⟶ R, y ≫ r = SSet.yonedaEquiv.symm (suffix x a) := by
  obtain ⟨α, ⟨l, hl⟩, ⟨t, ht⟩⟩ := hx
  have h0 : α.toOrderHom a ≠ 0 := fun h ↦ ha.1 ((cutFactor_vertex P r hout x α l hl t ht a).2 h)
  have h1 : α.toOrderHom a = 1 := by
    generalize α.toOrderHom a = w at h0 ⊢
    fin_cases w <;> first | contradiction | rfl
  apply cutFactor_restrict α (suffixInclusion a) 1 _ x r t ht
  intro v
  have hv : a ≤ (suffixInclusion a).toOrderHom v := by
    rw [Fin.le_def, suffixInclusion_apply_val]
    exact Nat.le_add_right _ _
  have h := α.toOrderHom.monotone hv
  rw [h1] at h
  apply le_antisymm _ h
  exact Fin.le_last _

/-- Restrict the pinned suffix-cell pushout to smaller stages when the attaching
map takes values in the smaller old stage. -/
private theorem isPushout_sliceCell_of_largerStage
    {A B C : SSet.{u}} (a : A ⟶ B) [Mono a] (ev : B ⟶ C)
    {L M N : C.Subcomplex} (hMN : M ≤ N)
    (hboundary : SSet.Subcomplex.range (a ≫ ev) ≤ L)
    (hboundaryM : SSet.Subcomplex.range (a ≫ ev) ≤ M)
    (hcompare : ∀ d (y : B.obj d), ev.app d y ∈ L.obj d → ev.app d y ∈ M.obj d)
    (heval : SSet.Subcomplex.range ev ≤ N)
    (hbig : IsPushout
      (SSet.Subcomplex.lift (a ≫ ev) hboundaryM) a
      (SSet.Subcomplex.homOfLE hMN) (SSet.Subcomplex.lift ev heval)) :
    IsPushout (SSet.Subcomplex.lift (a ≫ ev) hboundary) a
      (SSet.Subcomplex.homOfLE (le_sup_left : L ≤ L ⊔ SSet.Subcomplex.range ev))
      (SSet.Subcomplex.lift ev le_sup_right) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun d ↦ by
    let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
    have hb := hbig.map E
    have : Mono (a.app d) := (NatTrans.mono_iff_mono_app a).1 inferInstance d
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono
      (r' := L.ι.app d) (b' := ev.app d) (k := (L ⊔ SSet.Subcomplex.range ev).ι.app d)
      ?_ rfl rfl ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun _ _ ⟨_, h⟩ ↦ (CategoryTheory.mono_iff_injective _).1 inferInstance h, ?_⟩
      intro x y h
      have h' : ev.app d y = x.val := h.symm
      let xM : M.obj d := ⟨x.val, h' ▸ hcompare d y (h'.symm ▸ x.property)⟩
      have hp := Types.isPullback_of_isPushout hb.flip
        ((CategoryTheory.mono_iff_injective (a.app d)).1 inferInstance)
      rw [Types.isPullback_iff] at hp
      obtain ⟨z, hz₁, hz₂⟩ := hp.2.2 y xM (Subtype.ext h')
      exact ⟨z, Subtype.ext (congrArg (fun t : M.obj d ↦ t.val) hz₂), hz₁⟩
    · ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨x, hx | ⟨y, hy⟩⟩ := x
      · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    · intro x y hx _ h
      exact HigherToposTheory.eq_of_isPushout_of_notMem_range hb.flip hx (Subtype.ext h))⟩

/-- A surjective suffix of the fixed nondegenerate simplex cannot factor
through its boundary. This uses uniqueness of the ordinal operator, even
when the simplex map into the ambient category is not monic. -/
private theorem not_mem_cutBoundary_of_epi_suffix {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hnd : SSet.yonedaEquiv σ ∈ C.nonDegenerate n)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌))
    {m : ℕ} {x : C _⦋m⦌} {a : Fin (m + 1)} (ha : IsFirstOutside P x a)
    (f : ⦋m - a.val⦌ ⟶ ⦋n⦌) [Epi f]
    (hf : suffix x a = C.map f.op (SSet.yonedaEquiv σ)) :
    x ∉ (cutSubcomplex (fullSubcategory C P).ι ((SSet.boundary n).ι ≫ σ)).obj (op ⦋m⦌) := by
  intro hx
  let b := (SSet.boundary n).ι
  have hb : ∀ v : (∂Δ[n] : SSet.{u}) _⦋0⦌,
      (b ≫ σ).app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌) :=
    fun v ↦ hout v.val
  obtain ⟨y, hy⟩ := cutSubcomplex_suffix_factor P (b ≫ σ) hb ha hx
  let g := SSet.stdSimplex.preimage (y ≫ b)
  have hg : SSet.stdSimplex.map g = y ≫ b := SSet.stdSimplex.map_preimage _
  have hz : suffix x a = C.map g.op (SSet.yonedaEquiv σ) := by
    rw [SSet.yonedaEquiv_naturality, hg, Category.assoc, hy, Equiv.apply_symm_apply]
  have hfg := C.unique_nonDegenerate_map (suffix x a) f ⟨SSet.yonedaEquiv σ, hnd⟩ hf
    g ⟨SSet.yonedaEquiv σ, hnd⟩ hz
  have hmem : SSet.yonedaEquiv (SSet.stdSimplex.map g) ∈
      (SSet.boundary n).obj (op ⦋m - a.val⦌) := by
    rw [hg, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv y).property
  obtain ⟨v, hv⟩ := (SSet.mem_boundary_iff_notMem_range _).1 hmem
  apply hv
  change v ∈ Set.range g.toOrderHom
  exact (SimplexCategory.epi_iff_surjective.1 (hfg ▸ ‹Epi f›)) v

/-- The first stage really is the pushout of the joined boundary over the
cut subcomplex defined using the boundary of the fixed simplex. -/
private theorem isPushout_sliceJoin_firstStage {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (s : OutsideSimplex P)
    (hnd : s.2.val ∈ C.nonDegenerate s.1)
    (hout : ∀ v : (Δ[s.1] : SSet.{u}) _⦋0⦌,
      (SSet.yonedaEquiv.symm s.2.val).app (op ⦋0⦌) v ∉
        (fullSubcategory C P).obj (op ⦋0⦌)) :
    let K0 := cutSubcomplex (fullSubcategory C P).ι
      ((SSet.boundary s.1).ι ≫ SSet.yonedaEquiv.symm s.2.val)
    let a := outsideCellBoundary P s
    let ev := outsideCellEvaluation P s
    IsPushout (SSet.Subcomplex.lift (a ≫ ev) (range_sliceJoinBoundary_le_cutSubcomplex _ _))
      a (SSet.Subcomplex.homOfLE (le_sup_left : K0 ≤ K0 ⊔ SSet.Subcomplex.range ev))
      (SSet.Subcomplex.lift ev le_sup_right) := by
  let U : Set (OutsideSimplex P) := {t | t.1 < s.1}
  have hU : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ U := fun _ h ↦ h
  have hN := suffixStage_mono P (Set.subset_insert s U)
  have hB := range_outsideCellBoundary_le_stage P s hU
  have hE := range_outsideCellEvaluation_le P (U := insert s U) ⟨s, Set.mem_insert s U⟩
  have hBig := isPushout_outsideCell_successor P s hU
    (fun t ht ↦ Nat.le_of_lt (show t.1 < s.1 from ht))
    (fun h ↦ Nat.lt_irrefl _ h) hnd
  have : Mono (outsideCellBoundary P s) :=
    HigherToposTheory.simplicialJoin_map_mono (𝟙 _) (SSet.boundary s.1).ι
  refine isPushout_sliceCell_of_largerStage _ _ hN _ hB ?_ hE hBig
  rintro ⟨⟨m⟩⟩ y hy
  by_contra h
  have hn : ¬ FactorsCellBoundary P s (SSet.yonedaEquiv.symm y) := by
    rintro ⟨z, hz⟩
    apply h
    apply hB (op ⦋m⦌)
    refine ⟨SSet.yonedaEquiv z, ?_⟩
    rw [← SSet.yonedaEquiv_comp, ← Category.assoc, hz, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  obtain ⟨a, ha, _, f, hf, hz⟩ := interior_cell_cut P s (SSet.yonedaEquiv.symm y) hn
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at ha hz
  let : Epi f := hf
  have hnd' : SSet.yonedaEquiv (SSet.yonedaEquiv.symm s.2.val) ∈ C.nonDegenerate s.1 := by
    simpa only [Equiv.apply_symm_apply] using hnd
  exact not_mem_cutBoundary_of_epi_suffix P _ hnd' hout ha f
    (by simpa only [Equiv.apply_symm_apply] using hz) hy

/-- Composing the right target map carries the same cut witness forward. -/
private theorem cutSubcomplex_le_of_factor {A R S C : SSet.{u}}
    (j : A ⟶ C) (q : R ⟶ S) (r : S ⟶ C) :
    cutSubcomplex j (q ≫ r) ≤ cutSubcomplex j r := by
  rintro d x ⟨α, hl, t, ht⟩
  exact ⟨α, hl, t ≫ q, (Category.assoc _ _ _).trans ht⟩

/-- Transport the first-stage pushout to the order of the pullback legs in
the reviewed HA statement. -/
private theorem sliceJoin_firstComparison {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hn : SSet.yonedaEquiv σ ∈ C.nonDegenerate n)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌)) :
    let C0 := fullSubcategory C P
    let K0 := cutSubcomplex C0.ι ((SSet.boundary n).ι ≫ σ)
    let K := cutSubcomplex C0.ι σ
    let K1 := K0 ⊔ SSet.Subcomplex.range (linkEvaluation C0.ι σ)
    let L := pullback C0.ι (simplicialOvercategoryProjection σ)
    let ev := (simplicialOvercategoryHomEquiv σ L (pullback.snd _ _)).val
    let a := simplicialJoinBifunctor.map (𝟙 L ×ₘ (SSet.boundary n).ι)
    ∃ (b : simplicialJoin L ∂Δ[n] ⟶ (K0 : SSet.{u})) (e : pushout a b ≅ (K1 : SSet.{u}))
      (_hK : K1 ≤ K),
      b ≫ K0.ι = a ≫ ev ∧
      pushout.inl a b ≫ e.hom ≫ K1.ι = ev ∧
      pushout.inr a b ≫ e.hom ≫ K1.ι = K0.ι := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  let σ := SSet.yonedaEquiv.symm x
  let j := (fullSubcategory C P).ι
  have houtside : ¬ P (vertexAt x 0) := by
    let v : (Δ[n] : SSet.{u}) _⦋0⦌ :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
    have h := hout v
    rw [mem_fullSubcategory_obj_zero] at h
    exact h
  let s : OutsideSimplex P := ⟨n, ⟨x, houtside⟩⟩
  have hnd : s.2.val ∈ C.nonDegenerate s.1 := by
    rwa [Equiv.apply_symm_apply] at hn
  let K0 := cutSubcomplex j ((SSet.boundary n).ι ≫ σ)
  let K1 := K0 ⊔ SSet.Subcomplex.range (linkEvaluation j σ)
  let b0 := SSet.Subcomplex.lift
    (outsideCellBoundary P s ≫ outsideCellEvaluation P s)
    (range_sliceJoinBoundary_le_cutSubcomplex j σ)
  let c0 := SSet.Subcomplex.lift (linkEvaluation j σ) (le_sup_right :
      SSet.Subcomplex.range (linkEvaluation j σ) ≤ K1)
  let j0 := SSet.Subcomplex.homOfLE (le_sup_left : K0 ≤ K1)
  let e0 := pullbackSymmetry j (simplicialOvercategoryProjection σ)
  let eB := simplicialJoinBifunctor.mapIso (Iso.prod e0 (Iso.refl (∂Δ[n] : SSet.{u})))
  let eS := simplicialJoinBifunctor.mapIso (Iso.prod e0 (Iso.refl (Δ[n] : SSet.{u})))
  let b := eB.hom ≫ b0
  let c := eS.hom ≫ c0
  let a := simplicialJoinBifunctor.map (𝟙 (pullback j (simplicialOvercategoryProjection σ)) ×ₘ
    (SSet.boundary n).ι)
  have he : eB.hom ≫ outsideCellBoundary P s = a ≫ eS.hom := by
    change simplicialJoinBifunctor.map (e0.hom ×ₘ 𝟙 (∂Δ[n] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.boundary n).ι) =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.boundary n).ι) ≫
        simplicialJoinBifunctor.map (e0.hom ×ₘ 𝟙 (Δ[n] : SSet.{u}))
    simp only [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  have hp0 : IsPushout (outsideCellBoundary P s) b0 c0 j0 :=
    (isPushout_sliceJoin_firstStage P s hnd hout).flip
  have hp : IsPushout a b c j0 := by
    refine hp0.of_iso' eB eS (Iso.refl _) (Iso.refl _) he ?_ ?_ ?_
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  refine ⟨b, hp.isoPushout.symm, sup_le (cutSubcomplex_le_of_factor _ _ _)
    (range_linkEvaluation_le_cutSubcomplex _ _), ?_, ?_, ?_⟩
  · change (eB.hom ≫ b0) ≫ K0.ι = a ≫ _
    rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, he, Category.assoc]
    exact congrArg (a ≫ ·) (sliceJoin_evaluation j σ)
  · rw [Iso.symm_hom, ← Category.assoc, hp.inl_isoPushout_inv]
    change (eS.hom ≫ c0) ≫ K1.ι = _
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    exact sliceJoin_evaluation j σ
  · rw [Iso.symm_hom, ← Category.assoc, hp.inr_isoPushout_inv]
    exact SSet.Subcomplex.homOfLE_ι _

/-- The locally used categorical equivalence in the printed degenerate
attachment is already available at the pinned HTT revision. -/
private theorem sliceJoin_degenerateBoundary {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (s : OutsideSimplex P)
    (hdeg : s.2.val ∈ C.degenerate s.1) :
    SSet.categoricalAnodyneExtensions (outsideDegenerateBoundary P s).ι := by
  refine ⟨inferInstance, categoricalEquivalences_degenerateLinkJoinedBoundary_ι _ ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- The surjective reindexings of the fixed simplex form the indices of the
printed filtration. -/
private def SliceDegeneracy {C : SSet.{u}} {P : ObjectProperty C.HomotopyCategory}
    {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C) (s : OutsideSimplex P) : Prop :=
  ∃ f : ⦋s.1⦌ ⟶ ⦋n⦌, Epi f ∧ SSet.stdSimplex.map f ≫ σ = SSet.yonedaEquiv.symm s.2.val

private abbrev sliceStage {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C) (U : Set (OutsideSimplex P)) : C.Subcomplex :=
  cutSubcomplex (fullSubcategory C P).ι ((SSet.boundary n).ι ≫ σ) ⊔ suffixStage P U

private theorem range_comp_le_range {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    SSet.Subcomplex.range (f ≫ g) ≤ SSet.Subcomplex.range g := by
  rw [SSet.Subcomplex.range_comp]
  exact SSet.Subcomplex.image_le_range _ _

private theorem range_linkEvaluation_restrict {A B C D : SSet.{u}}
    (j : A ⟶ C) (σ : B ⟶ C) (k : D ⟶ B) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (relativeLink j σ) ×ₘ k) ≫ linkEvaluation j σ) ≤
      SSet.Subcomplex.range (linkEvaluation j (k ≫ σ)) := by
  rw [linkEvaluation_restrict]
  exact range_comp_le_range _ _

/-- A shape strictly smaller than the new index either factors through the
base boundary or gives an earlier degeneracy index. -/
private theorem range_linkOf_lower_face {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌))
    {U : Set (OutsideSimplex P)} {d : ℕ}
    (hU : ∀ t : OutsideSimplex P, SliceDegeneracy σ t → t.1 < d → t ∈ U)
    {m : ℕ} (hm : m < d) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    SSet.Subcomplex.range (linkEvaluation (fullSubcategory C P).ι
      (SSet.stdSimplex.map f ≫ σ)) ≤ sliceStage P σ U := by
  by_cases h : Epi f
  · let ρ := SSet.stdSimplex.map f ≫ σ
    let y := SSet.yonedaEquiv ρ
    have hy : ¬ P (vertexAt y 0) := by
      let q : ⦋0⦌ ⟶ ⦋m⦌ := SimplexCategory.const ⦋0⦌ ⦋m⦌ 0
      let v : (Δ[m] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm q
      have hv := hout ((SSet.stdSimplex.map f).app _ v)
      rw [mem_fullSubcategory_obj_zero] at hv
      change ¬ P (SSet.HomotopyCategory.mk (ρ.app (op ⦋0⦌) v)) at hv
      change ¬ P (SSet.HomotopyCategory.mk (C.map q.op y))
      have he : ρ.app (op ⦋0⦌) v = C.map q.op y := by
        calc
          _ = (SSet.yonedaEquiv.symm y).app (op ⦋0⦌) v := by
            rw [Equiv.symm_apply_apply]
          _ = _ := SSet.yonedaEquiv_symm_app_objEquiv_symm y q
      rwa [← he]
    let t : OutsideSimplex P := ⟨m, ⟨y, hy⟩⟩
    have ht : SSet.yonedaEquiv.symm t.2.val = ρ := Equiv.symm_apply_apply _ _
    have htU : t ∈ U := hU t ⟨f, h, ht.symm⟩ hm
    exact (show SSet.Subcomplex.range (linkEvaluation (fullSubcategory C P).ι ρ) ≤
        SSet.Subcomplex.range (outsideCellEvaluation P t) by rw [outsideCellEvaluation, ht]).trans
      ((range_outsideCellEvaluation_le P ⟨t, htU⟩).trans le_sup_right)
  · obtain ⟨q, hq⟩ := exists_stdSimplex_boundary_lift_of_not_surjective f
      (fun hs ↦ h (SimplexCategory.epi_iff_surjective.2 hs))
    rw [← hq, Category.assoc]
    exact (range_linkEvaluation_le_cutSubcomplex _ _).trans
      ((cutSubcomplex_le_of_factor _ _ _).trans le_sup_left)

private theorem range_join_right_mono {L R S : SSet.{u}} (f : R ⟶ S) [Mono f] :
    SSet.Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 L ×ₘ (SSet.Subcomplex.range f).ι)) =
    SSet.Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 L ×ₘ f)) := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso (Iso.prod (Iso.refl L) (asIso (SSet.Subcomplex.toRange f)))
  have he : e.hom ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 L ×ₘ (SSet.Subcomplex.range f).ι) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 L ×ₘ f) := by
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 L ×ₘ SSet.Subcomplex.toRange f) ≫ _ = _
    rw [← Functor.map_comp, prod_comp, Category.id_comp, SSet.Subcomplex.toRange_ι]
  rw [← he, SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top e.hom,
    SSet.Subcomplex.image_top]

private theorem range_join_left_mono {L R S : SSet.{u}} (f : R ⟶ S) [Mono f] :
    SSet.Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((SSet.Subcomplex.range f).ι ×ₘ 𝟙 L)) =
    SSet.Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 L)) := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso (Iso.prod (asIso (SSet.Subcomplex.toRange f)) (Iso.refl L))
  have he : e.hom ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((SSet.Subcomplex.range f).ι ×ₘ 𝟙 L) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 L) := by
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.Subcomplex.toRange f ×ₘ 𝟙 L) ≫ _ = _
    rw [← Functor.map_comp, prod_comp, Category.id_comp, SSet.Subcomplex.toRange_ι]
  rw [← he, SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top e.hom,
    SSet.Subcomplex.image_top]

/-- At a positive-dimensional index, the ordinary right boundary has exactly
the proper cofaces. Each of these is covered by the preceding HA stage. -/
private theorem range_ordinarySliceBoundary_le {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {n d : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌))
    {U : Set (OutsideSimplex P)}
    (hU : ∀ t : OutsideSimplex P, SliceDegeneracy σ t → t.1 < d + 1 → t ∈ U)
    (f : ⦋d + 1⦌ ⟶ ⦋n⦌) :
    let ρ := SSet.stdSimplex.map f ≫ σ
    let i := (fullSubcategory C P).ι
    SSet.Subcomplex.range (simplicialJoinBifunctor.map
      (𝟙 (relativeLink i ρ) ×ₘ (SSet.boundary (d + 1)).ι) ≫ linkEvaluation i ρ) ≤
      sliceStage P σ U := by
  let ρ := SSet.stdSimplex.map f ≫ σ
  let i := (fullSubcategory C P).ι
  let L := relativeLink i ρ
  let E : LeanFormalizations.Quasicategories.simplicialJoin (relativeLink i ρ) _ ⟶ C :=
    linkEvaluation i ρ
  change SSet.Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 L ×ₘ (SSet.boundary (d + 1)).ι) ≫ E) ≤ _
  have hB := SSet.boundary_eq_iSup.{u} (d + 1)
  simp_rw [← SSet.stdSimplex.range_δ] at hB
  rw [SSet.Subcomplex.range_comp, hB]
  have hu := LeanFormalizations.Quasicategories.simplicialJoin_range_iSup_right L
    (fun k : Fin (d + 2) ↦ SSet.Subcomplex.range (SSet.stdSimplex.δ.{u} k))
  rw [hu, SSet.Subcomplex.image_iSup]
  apply iSup_le
  intro k
  rw [range_join_right_mono, ← SSet.Subcomplex.range_comp]
  trans SSet.Subcomplex.range (linkEvaluation i (SSet.stdSimplex.δ k ≫ ρ))
  · exact range_linkEvaluation_restrict i ρ _
  · change SSet.Subcomplex.range (linkEvaluation i
      (SSet.stdSimplex.map (SimplexCategory.δ k) ≫ SSet.stdSimplex.map f ≫ σ)) ≤ _
    rw [← Category.assoc, ← Functor.map_comp]
    exact range_linkOf_lower_face P σ hout hU (Nat.lt_succ_self d) _

/-- The proper quotient of a surjective reindexing again belongs to the
printed family, with strictly smaller dimension. -/
private theorem range_quotientSliceBoundary_le {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {n d : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌))
    {U : Set (OutsideSimplex P)}
    (hU : ∀ t : OutsideSimplex P, SliceDegeneracy σ t → t.1 < d → t ∈ U)
    (f : ⦋d⦌ ⟶ ⦋n⦌)
    (hdeg : SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ σ) ∈ C.degenerate d) :
    let ρ := SSet.stdSimplex.map f ≫ σ
    let i := (fullSubcategory C P).ι
    SSet.Subcomplex.range (simplicialJoinBifunctor.map
      ((degenerateLink i ρ).ι ×ₘ 𝟙 (Δ[d] : SSet.{u})) ≫ linkEvaluation i ρ) ≤
      sliceStage P σ U := by
  let ρ := SSet.stdSimplex.map f ≫ σ
  let i := (fullSubcategory C P).ι
  let E : LeanFormalizations.Quasicategories.simplicialJoin (relativeLink i ρ) _ ⟶ C :=
    linkEvaluation i ρ
  let : Nonempty (DegeneracyFactorization ρ) := DegeneracyFactorization.nonempty_iff.2 hdeg
  change SSet.Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    ((degenerateLink i ρ).ι ×ₘ 𝟙 (Δ[d] : SSet.{u})) ≫ E) ≤ _
  rw [SSet.Subcomplex.range_comp, degenerateLink]
  have hu := LeanFormalizations.Quasicategories.simplicialJoin_range_iSup_left
    (Δ[d] : SSet.{u}) (fun a : DegeneracyFactorization ρ ↦
      SSet.Subcomplex.range (degenerationLinkMap i a))
  rw [hu, SSet.Subcomplex.image_iSup]
  apply iSup_le
  intro a
  rw [range_join_left_mono, ← SSet.Subcomplex.range_comp]
  have he := degenerationLinkMap_eval i a (𝟙 _)
  rw [Category.id_comp] at he
  change SSet.Subcomplex.range (simplicialJoinBifunctor.map
    (degenerationLinkMap i a ×ₘ 𝟙 (Δ[d] : SSet.{u})) ≫ linkEvaluation i ρ) ≤ _
  rw [he, ← Category.assoc]
  trans SSet.Subcomplex.range (linkEvaluation i a.simplex)
  · exact range_comp_le_range _ _
  · let := isSplitEpi_of_epi a.quotient
    let g := CategoryTheory.section_ a.quotient ≫ f
    have hg : SSet.stdSimplex.map g ≫ σ = a.simplex := by
      change SSet.stdSimplex.map (CategoryTheory.section_ a.quotient ≫ f) ≫ σ = _
      rw [Functor.map_comp, Category.assoc]
      change SSet.stdSimplex.map (CategoryTheory.section_ a.quotient) ≫ ρ = _
      calc
        _ = SSet.stdSimplex.map (CategoryTheory.section_ a.quotient) ≫
            SSet.stdSimplex.map a.quotient ≫ a.simplex :=
          congrArg (SSet.stdSimplex.map (CategoryTheory.section_ a.quotient) ≫ ·) a.factor.symm
        _ = _ := by
          rw [← Category.assoc, ← Functor.map_comp, IsSplitEpi.id,
            CategoryTheory.Functor.map_id SSet.stdSimplex, Category.id_comp]
    rw [← hg]
    exact range_linkOf_lower_face P σ hout hU a.proper g


/-- The next HA stage is the pushout of the same enlarged joined boundary
as the pinned suffix step, along the actual attaching map to the earlier
degeneracy stage. -/
private theorem categoricalAnodyne_sliceStage_insert {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hnd : SSet.yonedaEquiv σ ∈ C.nonDegenerate n)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌))
    {U : Set (OutsideSimplex P)} (s : OutsideSimplex P)
    (hU : ∀ t : OutsideSimplex P, SliceDegeneracy σ t → t.1 < s.1 → t ∈ U)
    (hd : ∀ t ∈ U, t.1 ≤ s.1) (hs : s ∉ U)
    (hσ : SliceDegeneracy σ s) (hn : n < s.1) :
    SSet.categoricalAnodyneExtensions (SSet.Subcomplex.homOfLE
      (sup_le_sup_left (suffixStage_mono P (Set.subset_insert s U)) _ :
       sliceStage P σ U ≤ sliceStage P σ (insert s U))) := by
  obtain ⟨f, hf, hρ⟩ := hσ
  let : Epi f := hf
  let ρ := SSet.yonedaEquiv.symm s.2.val
  have hρ' : SSet.stdSimplex.map f ≫ σ = ρ := hρ
  let i := (fullSubcategory C P).ι
  let E := outsideCellEvaluation P s
  let T := outsideDegenerateBoundary P s
  have hdeg : s.2.val ∈ C.degenerate s.1 := by
    rw [SSet.mem_degenerate_iff]
    refine ⟨n, hn, f, hf, SSet.yonedaEquiv σ, ?_⟩
    rw [SSet.yonedaEquiv_naturality, hρ, Equiv.apply_symm_apply]
  have hdeg' : SSet.yonedaEquiv ρ ∈ C.degenerate s.1 := by
    simpa only [ρ, Equiv.apply_symm_apply] using hdeg
  have hface : SSet.Subcomplex.range (outsideCellBoundary P s ≫ E) ≤ sliceStage P σ U := by
    obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.1 ≠ 0)
    change SSet.Subcomplex.range
      (simplicialJoinBifunctor.map (𝟙 (relativeLink i ρ) ×ₘ (SSet.boundary s.1).ι) ≫
        linkEvaluation i ρ) ≤ _
    rw [← hρ']
    cases s with
    | mk m t =>
      change m = d + 1 at hd'
      subst m
      exact range_ordinarySliceBoundary_le P σ hout hU f
  have hquot : SSet.Subcomplex.range
      (simplicialJoinBifunctor.map ((degenerateLink i ρ).ι ×ₘ 𝟙 (Δ[s.1] : SSet.{u})) ≫ E) ≤
      sliceStage P σ U := by
    change SSet.Subcomplex.range
      (simplicialJoinBifunctor.map ((degenerateLink i ρ).ι ×ₘ 𝟙 (Δ[s.1] : SSet.{u})) ≫
        linkEvaluation i ρ) ≤ _
    rw [← hρ'] at hdeg' ⊢
    exact range_quotientSliceBoundary_le P σ hout hU f hdeg'
  have hbound : SSet.Subcomplex.range (T.ι ≫ E) ≤ sliceStage P σ U := by
    rw [← SSet.Subcomplex.image_eq_range]
    change ((_ ⊔ _) : (simplicialJoin (cellLink P s) (Δ[s.1] : SSet.{u})).Subcomplex).image E ≤ _
    apply (SSet.Subcomplex.image_le_iff _ _ _).2
    apply sup_le
    · exact (SSet.Subcomplex.image_le_iff _ _ _).1 (by
        rw [← SSet.Subcomplex.range_comp]
        exact hquot)
    · exact (SSet.Subcomplex.image_le_iff _ _ _).1 (by
        rw [← SSet.Subcomplex.range_comp]
        exact hface)
  let V : Set (OutsideSimplex P) := U ∪ {t | t.1 < s.1}
  have hV : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ V := fun _ h ↦ Or.inr h
  have hsV : s ∉ V := by
    rintro (h | h)
    · exact hs h
    · exact Nat.lt_irrefl _ h
  have hdV : ∀ t ∈ V, t.1 ≤ s.1 := by
    rintro t (h | h)
    · exact hd t h
    · exact Nat.le_of_lt h
  have hVM := suffixStage_mono P (Set.subset_insert s V)
  have hbV := range_outsideDegenerateBoundary_le_stage P s hV hdeg
  have hEV := range_outsideCellEvaluation_le P (U := insert s V) ⟨s, Set.mem_insert s V⟩
  have hpV := isPushout_degenerate_outsideCell_successor P s hV hdV hsV hdeg
  have hcompare : ∀ q (y : (simplicialJoin (cellLink P s) (Δ[s.1] : SSet.{u})).obj q),
      E.app q y ∈ (sliceStage P σ U).obj q → E.app q y ∈ (suffixStage P V).obj q := by
    rintro ⟨⟨m⟩⟩ y (hy | hy)
    · by_contra h
      have hnB : ¬ FactorsCellBoundary P s (SSet.yonedaEquiv.symm y) := by
        rintro ⟨z, hz⟩
        apply h
        apply range_outsideCellBoundary_le_stage P s hV
        refine ⟨SSet.yonedaEquiv z, ?_⟩
        rw [← SSet.yonedaEquiv_comp, ← Category.assoc, hz, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
      obtain ⟨a, ha, _, g, hg, hgf⟩ :=
        interior_cell_cut P s (SSet.yonedaEquiv.symm y) hnB
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at ha hgf
      have hg' : Epi g := hg
      have hcomp : suffix (E.app (op ⦋m⦌) y) a =
          C.map (g ≫ f).op (SSet.yonedaEquiv σ) := by
        have hs' : s.2.val = C.map f.op (SSet.yonedaEquiv σ) := by
          rw [SSet.yonedaEquiv_naturality, hρ, Equiv.apply_symm_apply]
        rw [hgf, hs', op_comp, Functor.map_comp_apply]
      exact not_mem_cutBoundary_of_epi_suffix P σ hnd hout ha (g ≫ f) hcomp hy
    · exact suffixStage_mono P (show U ⊆ V from Set.subset_union_left) _ hy
  have hp := isPushout_sliceCell_of_largerStage T.ι E hVM hbound hbV hcompare hEV hpV
  have ht := SSet.categoricalAnodyneExtensions_of_isPushout hp.flip
    (sliceJoin_degenerateBoundary P s hdeg)
  have e : sliceStage P σ (insert s U) =
      sliceStage P σ U ⊔ SSet.Subcomplex.range E := by
    simp only [sliceStage, suffixStage_insert, sup_assoc, E]
  refine ⟨inferInstance, ?_⟩
  apply SSet.categoricalEquivalences.of_postcomp _ (SSet.Subcomplex.eqToIso e).hom
    (SSet.categoricalEquivalences.of_isIso _)
  exact ht.2

/-- The full subcategory lies in every cut subcomplex using the constant
zero cut and its empty one-fiber. -/
private theorem fullSubcategory_le_cutSubcomplex {C R : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (r : R ⟶ C) :
    fullSubcategory C P ≤ cutSubcomplex (fullSubcategory C P).ι r := by
  rintro ⟨⟨m⟩⟩ x hx
  let α := SimplexCategory.const ⦋m⦌ ⦋1⦌ 0
  have hα := stdMap_eq_cutEndpoint.{u} α 0 (fun _ ↦ rfl)
  let D := pullback (SSet.stdSimplex.map α) (cutEndpoint.{u} 1)
  have hEmpty (d : SimplexCategoryᵒᵖ) (z : D.obj d) : False := by
    let d0 : D ⟶ Δ[m] := pullback.fst _ _
    let d1 : D ⟶ Δ[0] := pullback.snd _ _
    have he : d0 ≫ SSet.stdSimplex.map α = d1 ≫ cutEndpoint 1 := pullback.condition
    have hz : d0 ≫ SSet.stdSimplex.map α = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
      rw [hα, SSet.comp_const]
    have ho : d1 ≫ cutEndpoint 1 = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) :=
      SSet.comp_const _ _
    have e' := congrArg (fun k : D ⟶ (Δ[1] : SSet.{u}) ↦
      (SSet.stdSimplex.objEquiv (k.app d z)).toOrderHom 0) (hz.symm.trans (he.trans ho))
    exact Fin.zero_ne_one e'
  let b : D ⟶ R :=
    { app d := TypeCat.ofHom (fun z ↦ (hEmpty d z).elim)
      naturality {_ _} _ := by
        apply ConcreteCategory.hom_ext
        intro z
        exact (hEmpty _ z).elim }
  refine ⟨α, ⟨pullback.fst _ _ ≫ SSet.yonedaEquiv.symm ⟨x, hx⟩, ?_⟩, ⟨b, ?_⟩⟩
  · rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
    rfl
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    exact (hEmpty d z).elim

/-- An index whose suffix factors through the base simplex is accounted for
by the boundary cut or by a surjective reindexing. -/
private theorem suffixStage_singleton_le_sliceStage {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    {U : Set (OutsideSimplex P)} (hU : ∀ s, SliceDegeneracy σ s → s ∈ U)
    (s : OutsideSimplex P) (f : ⦋s.1⦌ ⟶ ⦋n⦌)
    (hf : SSet.stdSimplex.map f ≫ σ = SSet.yonedaEquiv.symm s.2.val) :
    suffixStage P {s} ≤ sliceStage P σ U := by
  by_cases he : Epi f
  · apply (suffixStage_mono P _).trans le_sup_right
    intro t ht
    rw [Set.mem_singleton_iff.mp ht]
    exact hU s ⟨f, he, hf⟩
  · rw [show ({s} : Set (OutsideSimplex P)) = insert s ∅ by simp, suffixStage_insert,
      suffixStage_empty]
    apply sup_le ((fullSubcategory_le_cutSubcomplex P _).trans le_sup_left)
    obtain ⟨q, hq⟩ := exists_stdSimplex_boundary_lift_of_not_surjective f
      (fun hf' ↦ he (SimplexCategory.epi_iff_surjective.2 hf'))
    change SSet.Subcomplex.range (linkEvaluation _ (SSet.yonedaEquiv.symm s.2.val)) ≤ _
    rw [← hf, ← hq, Category.assoc]
    exact (range_linkEvaluation_le_cutSubcomplex _ _).trans
      ((cutSubcomplex_le_of_factor _ _ _).trans le_sup_left)

/-- Every simplex of the reviewed cut subcomplex is represented by the
filtration after all surjective reindexings are admitted. -/
private theorem cutSubcomplex_le_sliceStage {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌))
    {U : Set (OutsideSimplex P)} (hU : ∀ s, SliceDegeneracy σ s → s ∈ U) :
    cutSubcomplex (fullSubcategory C P).ι σ ≤ sliceStage P σ U := by
  rintro ⟨⟨m⟩⟩ x hx
  by_cases hC : x ∈ (fullSubcategory C P).obj (op ⦋m⦌)
  · exact Or.inr (Or.inl hC)
  obtain ⟨a, ha, _⟩ := existsUnique_firstOutside P hC
  obtain ⟨α, ⟨l, hl⟩, ⟨t, ht⟩⟩ := hx
  have rightLabel : ∀ v : Fin (m + 1), a ≤ v → α.toOrderHom v = 1 := by
    intro v hv
    have h0 : α.toOrderHom a ≠ 0 := fun h ↦ ha.1 ((cutFactor_vertex P σ hout x α l hl t ht a).2 h)
    have h1 : α.toOrderHom a = 1 := by
      generalize α.toOrderHom a = k at h0 ⊢
      fin_cases k <;> first | contradiction | rfl
    have h := α.toOrderHom.monotone hv
    rw [h1] at h
    exact le_antisymm (Fin.le_last _) h
  by_cases hz : a = 0
  · subst a
    obtain ⟨y, hy⟩ := cutFactor_restrict α (𝟙 ⦋m⦌) 1
      (fun v ↦ rightLabel v (Fin.zero_le _)) x σ t ht
    rw [op_id, Functor.map_id_apply] at hy
    let s : OutsideSimplex P := ⟨m, ⟨x, ha.1⟩⟩
    let f := SSet.stdSimplex.preimage y
    have hf : SSet.stdSimplex.map f ≫ σ = SSet.yonedaEquiv.symm s.2.val := by
      rw [SSet.stdSimplex.map_preimage, hy]
    exact suffixStage_singleton_le_sliceStage P σ hU s f hf _
      (mem_suffixStage_of_outside_zero P ha.1 {s} rfl)
  · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ hz (Fin.ext h))
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (by have := a.isLt; omega : p + 1 ≤ m)
    have e : m = p + q + 1 := by omega
    clear hq
    subst m
    let g := AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌
    let k := AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌
    have hg : ∀ v, a ≤ g.toOrderHom v := by
      intro v
      rw [Fin.le_def, hp, AugmentedSimplexCategory.inr'_eval]
      exact Nat.le_add_right _ _
    have ga : g.toOrderHom 0 = a := by
      apply Fin.ext
      rw [hp, AugmentedSimplexCategory.inr'_eval]
      rfl
    have ho : ¬ P (vertexAt (C.map g.op x) 0) := by
      rw [vertexAt_map, ga]
      exact ha.1
    have hpre : ∀ v : Fin (p + 1), P (vertexAt x (k.toOrderHom v)) := by
      intro v
      apply ha.2
      rw [Fin.lt_def, hp, AugmentedSimplexCategory.inl'_eval]
      exact v.isLt
    obtain ⟨y, hy⟩ := cutFactor_restrict α g 1 (fun v ↦ rightLabel _ (hg v)) x σ t ht
    let f := SSet.stdSimplex.preimage y
    let s : OutsideSimplex P := ⟨q, ⟨C.map g.op x, ho⟩⟩
    have hf : SSet.stdSimplex.map f ≫ σ = SSet.yonedaEquiv.symm s.2.val := by
      rw [SSet.stdSimplex.map_preimage, hy]
    exact suffixStage_singleton_le_sliceStage P σ hU s f hf _
      (mem_suffixStage_of_mixed P x hpre ho {s} rfl)

/-- Every cell indexed by a surjective reindexing takes values in the
reviewed cut subcomplex. -/
private theorem sliceStage_le_cutSubcomplex {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    {U : Set (OutsideSimplex P)} (hU : ∀ s ∈ U, SliceDegeneracy σ s) :
    sliceStage P σ U ≤ cutSubcomplex (fullSubcategory C P).ι σ := by
  apply sup_le (cutSubcomplex_le_of_factor _ _ _)
  apply sup_le (fullSubcategory_le_cutSubcomplex P σ)
  apply iSup_le
  rintro ⟨s, hs⟩
  obtain ⟨f, _, hf⟩ := hU s hs
  change SSet.Subcomplex.range (linkEvaluation _ (SSet.yonedaEquiv.symm s.2.val)) ≤ _
  rw [← hf]
  exact (range_linkEvaluation_le_cutSubcomplex _ _).trans (cutSubcomplex_le_of_factor _ _ _)

/-- Use the first vertex to view a simplex disjoint from the full
subcategory as one of the Book's suffix indices. -/
private def outsideIndex {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌)) : OutsideSimplex P := by
  refine ⟨n, ⟨SSet.yonedaEquiv σ, ?_⟩⟩
  let q := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
  let v : (Δ[n] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm q
  have hv := hout v
  rw [mem_fullSubcategory_obj_zero] at hv
  change ¬ P (SSet.HomotopyCategory.mk (C.map q.op (SSet.yonedaEquiv σ)))
  rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv σ) q,
    Equiv.symm_apply_apply]
  exact hv

private theorem finite_sliceDegeneracy_dimension {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌))
    (d : ℕ) : ({s | SliceDegeneracy σ s ∧ s.1 = d} : Set (OutsideSimplex P)).Finite := by
  let idx (f : ⦋d⦌ ⟶ ⦋n⦌) : OutsideSimplex P :=
    outsideIndex P (SSet.stdSimplex.map f ≫ σ) (fun v ↦ hout ((SSet.stdSimplex.map f).app _ v))
  apply (Set.finite_range idx).subset
  rintro ⟨m, s⟩ ⟨⟨f, _, hf⟩, rfl⟩
  refine ⟨f, congrArg (Sigma.mk _) (Subtype.ext ?_)⟩
  change SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ σ) = s.val
  rw [hf, Equiv.apply_symm_apply]

private theorem sliceStage_mono {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C) :
    Monotone (sliceStage P σ) :=
  fun _ _ h ↦ sup_le_sup_left (suffixStage_mono P h) _

private theorem categoricalEquivalences_homOfLE_of_eq {C : SSet.{u}}
    {L M N : C.Subcomplex} (e : M = N) (hM : L ≤ M) (hN : L ≤ N)
    (h : SSet.categoricalEquivalences (SSet.Subcomplex.homOfLE hM)) :
    SSet.categoricalEquivalences (SSet.Subcomplex.homOfLE hN) := by
  subst N
  exact h

/-- Finitely many degeneracies in a single dimension can be attached in
any order within that dimension. -/
private theorem categoricalEquivalences_sliceStage_adjoin {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hnd : SSet.yonedaEquiv σ ∈ C.nonDegenerate n)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌))
    {d : ℕ} (hn : n < d) {U V : Set (OutsideSimplex P)} (hFinite : V.Finite)
    (hU : ∀ t : OutsideSimplex P, SliceDegeneracy σ t → t.1 < d → t ∈ U)
    (hd : ∀ t ∈ U, t.1 < d)
    (hV : ∀ t ∈ V, SliceDegeneracy σ t ∧ t.1 = d) :
    SSet.categoricalEquivalences (SSet.Subcomplex.homOfLE
      (sliceStage_mono P σ (show U ⊆ U ∪ V from Set.subset_union_left))) := by
  induction V, hFinite using Set.Finite.induction_on with
  | empty =>
    have eq : U = U ∪ ∅ := (Set.union_empty U).symm
    exact categoricalEquivalences_homOfLE_of_eq (congrArg (sliceStage P σ) eq)
      le_rfl _ (SSet.categoricalEquivalences.id_mem _)
  | @insert s V hs hFinite ih =>
    obtain ⟨hσ, hsd⟩ := hV s (Set.mem_insert s V)
    have hVV : ∀ t ∈ V, SliceDegeneracy σ t ∧ t.1 = d :=
      fun t ht ↦ hV t (Set.mem_insert_of_mem s ht)
    have hs' : s ∉ U ∪ V := by
      rintro (h | h)
      · exact (Nat.ne_of_lt (hd s h)) hsd
      · exact hs h
    have hUV : ∀ t ∈ U ∪ V, t.1 ≤ s.1 := by
      rintro t (h | h)
      · exact Nat.le_of_lt (hsd ▸ hd t h)
      · exact Nat.le_of_eq ((hVV t h).2.trans hsd.symm)
    have hStep := (categoricalAnodyne_sliceStage_insert P σ hnd hout s
      (fun t ht hlt ↦ Or.inl (hU t ht (hsd ▸ hlt))) hUV hs' hσ (hsd ▸ hn)).2
    have eq : U ∪ insert s V = insert s (U ∪ V) := by
      ext t
      simp only [Set.mem_union, Set.mem_insert_iff]
      tauto
    have hc := SSet.categoricalEquivalences.comp_mem _ _ (ih hVV) hStep
    rw [SSet.Subcomplex.homOfLE_comp] at hc
    exact categoricalEquivalences_homOfLE_of_eq (congrArg (sliceStage P σ) eq.symm) _ _ hc

private def sliceDegreeStage {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C) (k : ℕ) : C.Subcomplex :=
  sliceStage P σ {s | SliceDegeneracy σ s ∧ s.1 ≤ n + k}

private theorem sliceDegreeStage_mono {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C) : Monotone (sliceDegreeStage P σ) := by
  intro k l h
  apply sliceStage_mono P σ
  rintro t ⟨ht, hd⟩
  exact ⟨ht, hd.trans (Nat.add_le_add_left h n)⟩

private theorem sliceDegreeStage_zero {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌)) :
    sliceDegreeStage P σ 0 =
      cutSubcomplex (fullSubcategory C P).ι ((SSet.boundary n).ι ≫ σ) ⊔
        SSet.Subcomplex.range (linkEvaluation (fullSubcategory C P).ι σ) := by
  let s := outsideIndex P σ hout
  have eq : ({t | SliceDegeneracy σ t ∧ t.1 ≤ n + 0} : Set (OutsideSimplex P)) = {s} := by
    ext t
    constructor
    · rintro ⟨⟨f, hf, he⟩, hd⟩
      have : Epi f := hf
      have hdim := le_antisymm hd (SimplexCategory.len_le_of_epi f)
      rcases t with ⟨m, t⟩
      change m = n at hdim
      subst m
      rw [SimplexCategory.eq_id_of_epi f, CategoryTheory.Functor.map_id SSet.stdSimplex,
        Category.id_comp] at he
      apply congrArg (Sigma.mk n)
      apply Subtype.ext
      change t.val = SSet.yonedaEquiv σ
      exact SSet.yonedaEquiv.symm.injective (by
        rw [Equiv.symm_apply_apply]
        exact he.symm)
    · intro h
      change t = s at h
      subst t
      change (∃ f : ⦋n⦌ ⟶ ⦋n⦌, Epi f ∧
        SSet.stdSimplex.map f ≫ σ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv σ)) ∧ n ≤ n + 0
      refine ⟨⟨𝟙 _, inferInstance, ?_⟩, Nat.le_refl _⟩
      rw [CategoryTheory.Functor.map_id SSet.stdSimplex, Category.id_comp, Equiv.symm_apply_apply]
  rw [sliceDegreeStage, eq, show ({s} : Set (OutsideSimplex P)) = insert s ∅ by simp]
  change _ ⊔ suffixStage P (insert s ∅) = _
  rw [suffixStage_insert, suffixStage_empty, ← sup_assoc,
    sup_eq_left.2 (fullSubcategory_le_cutSubcomplex _ _)]
  change _ ⊔ SSet.Subcomplex.range (linkEvaluation _ (SSet.yonedaEquiv.symm
    (SSet.yonedaEquiv σ))) = _
  rw [Equiv.symm_apply_apply]

private theorem categoricalEquivalences_sliceDegreeStage_succ {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hnd : SSet.yonedaEquiv σ ∈ C.nonDegenerate n)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌))
    (k : ℕ) :
    SSet.categoricalEquivalences (SSet.Subcomplex.homOfLE
      (sliceDegreeStage_mono P σ (Nat.le_succ k))) := by
  let U : Set (OutsideSimplex P) := {s | SliceDegeneracy σ s ∧ s.1 ≤ n + k}
  let V : Set (OutsideSimplex P) := {s | SliceDegeneracy σ s ∧ s.1 = n + k + 1}
  have eq : ({s | SliceDegeneracy σ s ∧ s.1 ≤ n + (k + 1)} : Set (OutsideSimplex P)) = U ∪ V := by
    ext s
    change (SliceDegeneracy σ s ∧ s.1 ≤ n + (k + 1)) ↔
      (SliceDegeneracy σ s ∧ s.1 ≤ n + k) ∨ (SliceDegeneracy σ s ∧ s.1 = n + k + 1)
    constructor
    · rintro ⟨hs, hd⟩
      by_cases h : s.1 ≤ n + k
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, by omega⟩
    · rintro (⟨hs, h⟩ | ⟨hs, h⟩) <;> exact ⟨hs, by omega⟩
  change SSet.categoricalEquivalences (SSet.Subcomplex.homOfLE
    (_ : sliceStage P σ U ≤ sliceStage P σ {s | SliceDegeneracy σ s ∧ s.1 ≤ n + (k+1)}))
  have h := categoricalEquivalences_sliceStage_adjoin P σ hnd hout
    (U := U) (V := V) (d := n + k + 1) (by omega)
    (finite_sliceDegeneracy_dimension P σ hout _) (fun t ht h ↦ ⟨ht, by omega⟩)
    (fun t ht ↦ Nat.lt_succ_of_le ht.2) (fun _ ht ↦ ht)
  exact categoricalEquivalences_homOfLE_of_eq (congrArg (sliceStage P σ) eq.symm) _ _ h

/-- The colimit of the dimension stages is the cut subcomplex itself. -/
private theorem iSup_sliceDegreeStage {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hout : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      σ.app (op ⦋0⦌) v ∉ (fullSubcategory C P).obj (op ⦋0⦌)) :
    (⨆ k, sliceDegreeStage P σ k) = cutSubcomplex (fullSubcategory C P).ι σ := by
  let U (k : ℕ) : Set (OutsideSimplex P) := {s | SliceDegeneracy σ s ∧ s.1 ≤ n + k}
  apply le_antisymm
  · exact iSup_le fun k ↦ sliceStage_le_cutSubcomplex P σ (fun s (hs : s ∈ U k) ↦ hs.1)
  · have h := cutSubcomplex_le_sliceStage P σ hout (U := ⋃ k, U k) (fun s hs ↦
      Set.mem_iUnion.2 ⟨s.1, hs, Nat.le_add_left _ _⟩)
    change _ ≤ _ ⊔ suffixStage P (⋃ k, U k) at h
    rw [suffixStage_iUnion] at h
    apply h.trans
    refine sup_le (le_sup_left.trans (le_iSup (sliceDegreeStage P σ) 0)) ?_
    exact iSup_le fun k ↦ le_sup_right.trans (le_iSup (sliceDegreeStage P σ) k)

/-- **Higher Algebra, Lemma 3.1.2.5.** The literal simplex-slice
pushout maps by a categorical trivial cofibration into the reviewed cut
subcomplex. The filtration adjoins the surjective reindexings in dimension
order, grouping the finitely many indices of each dimension before taking
the sequential colimit. -/
public theorem simplexSliceJoinTrivialCofibration :
    HASpec.simplexSliceJoinTrivialCofibration.{u} := by
  intro C hC P n σ
  dsimp only
  intro hnd hout
  obtain ⟨b, e, hK, hb, hl, hr⟩ := sliceJoin_firstComparison P σ hnd hout
  have hFiltration : SSet.categoricalEquivalences (SSet.Subcomplex.homOfLE hK) := by
    let A := sliceDegreeStage P σ
    let hA := sliceDegreeStage_mono P σ
    let K := cutSubcomplex (fullSubcategory C P).ι σ
    have hUnion : (⨆ k, A k) = K := iSup_sliceDegreeStage P σ hout
    have hFirst (k : ℕ) :
        SSet.categoricalEquivalences (SSet.Subcomplex.homOfLE (hA (Nat.zero_le k))) := by
      induction k with
      | zero =>
        rw [SSet.Subcomplex.homOfLE_refl]
        exact SSet.categoricalEquivalences.id_mem _
      | succ k ih =>
        rw [← SSet.Subcomplex.homOfLE_comp (hA (Nat.zero_le k)) (hA (Nat.le_succ k))]
        exact SSet.categoricalEquivalences.comp_mem _ _ ih
          (categoricalEquivalences_sliceDegreeStage_succ P σ hnd hout k)
    let F : ℕ ⥤ SSet.{u} := (Functor.const ℕ).obj (A 0 : SSet.{u})
    let G : ℕ ⥤ SSet.{u} := hA.functor ⋙ SSet.Subcomplex.toSSetFunctor
    let η : F ⟶ G :=
      { app k := SSet.Subcomplex.homOfLE (hA (Nat.zero_le k))
        naturality {_ _} f := by
          change 𝟙 _ ≫ _ = _ ≫ SSet.Subcomplex.homOfLE (hA (leOfHom f))
          rw [Category.id_comp, SSet.Subcomplex.homOfLE_comp] }
    have hη := SSet.categoricalEquivalences_colimMap_of_sequence η hFirst
    let cF : ColimitCocone F := ⟨constCocone ℕ (A 0 : SSet.{u}), isColimitConstCocone _ _⟩
    have hLUB : IsLUB (Set.range hA.functor.obj) K := hUnion ▸ isLUB_iSup
    let c := Preorder.colimitCoconeOfIsLUB hA.functor hLUB
    let cG : ColimitCocone G :=
      ⟨SSet.Subcomplex.toSSetFunctor.mapCocone c.cocone,
        isColimitOfPreserves SSet.Subcomplex.toSSetFunctor c.isColimit⟩
    let eF := colimit.isoColimitCocone cF
    let eG := colimit.isoColimitCocone cG
    have hF0 : eF.inv = colimit.ι F 0 := by
      have h := colimit.isoColimitCocone_ι_inv cF 0
      change 𝟙 _ ≫ eF.inv = _ at h
      rwa [Category.id_comp] at h
    have heq : eF.inv ≫ colimMap η ≫ eG.hom =
        SSet.Subcomplex.homOfLE (show A 0 ≤ K from hUnion ▸ le_iSup A 0) := by
      rw [hF0, ι_colimMap_assoc]
      rw [show colimit.ι G 0 ≫ eG.hom = cG.cocone.ι.app 0 from
        colimit.isoColimitCocone_ι_hom cG 0]
      rfl
    have h0 := SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso eF.inv)
      (SSet.categoricalEquivalences.comp_mem _ _ hη (SSet.categoricalEquivalences.of_isIso eG.hom))
    rw [heq] at h0
    let e0 := SSet.Subcomplex.eqToIso (sliceDegreeStage_zero P σ hout).symm
    have hcomp : e0.hom ≫ SSet.Subcomplex.homOfLE (show A 0 ≤ K from hUnion ▸ le_iSup A 0) =
        SSet.Subcomplex.homOfLE hK := by
      apply (cancel_mono K.ι).1
      rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.homOfLE_ι]
      rfl
    rw [← hcomp]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso e0.hom) h0
  let j := SSet.Subcomplex.homOfLE hK
  let i := e.hom ≫ j
  refine ⟨b, i, hb, ?_, ?_, ?_, ?_⟩
  · change pushout.inl _ b ≫ (e.hom ≫ j) ≫ (cutSubcomplex (fullSubcategory C P).ι σ).ι = _
    rw [Category.assoc e.hom j, SSet.Subcomplex.homOfLE_ι]
    exact hl
  · change pushout.inr _ b ≫ (e.hom ≫ j) ≫ (cutSubcomplex (fullSubcategory C P).ι σ).ι = _
    rw [Category.assoc e.hom j, SSet.Subcomplex.homOfLE_ι]
    exact hr
  · change Mono i
    dsimp only [i, j]
    infer_instance
  · exact HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences i
      (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso e.hom)
        hFiltration)

end

end HABook
