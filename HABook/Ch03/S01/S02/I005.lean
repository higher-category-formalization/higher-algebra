module

public import HASpec.Ch03.S01.S02.I005
import HigherToposTheory.Chapter1.TypesPushouts
import HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateSuccessor
import all HigherToposTheory.Chapter4.PointwiseKanExtensionFiltration
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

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

/-- The locally used categorical equivalence in the printed degenerate
attachment is already available at the pinned HTT revision. -/
private theorem sliceJoin_degenerateBoundary {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (s : OutsideSimplex P)
    (hdeg : s.2.val ∈ C.degenerate s.1) :
    SSet.categoricalAnodyneExtensions (outsideDegenerateBoundary P s).ι := by
  refine ⟨inferInstance, categoricalEquivalences_degenerateLinkJoinedBoundary_ι _ ?_⟩
  rwa [Equiv.apply_symm_apply]

end

end HABook
