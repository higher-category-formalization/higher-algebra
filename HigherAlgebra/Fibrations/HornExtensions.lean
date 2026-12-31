module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Fibrations.InnerHornPreimages
import HigherAlgebra.Fibrations.PartialLifts
import HigherAlgebra.SimplicialSet.StandardSimplexVertices
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Extending inner fibrations from the horn `Λ[3, 2]`

Let `p : C ⟶ Λ[3, 2]` be an inner fibration such that each object over `1` has a coCartesian edge to
an object over `2`. Then `p` is the pullback of a map from a quasicategory `C'` to `Δ[3]`, and
`C ⟶ C'` is a categorical equivalence. The coCartesian edges give a retraction of `C` onto its part
over the face without the vertex `1`, and this retraction gives the extension.
-/

open CategoryTheory MonoidalCategory Limits Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.SimplicialSet (yonedaEquiv_apply)
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

variable {C S : SSet.{u}}

/-- Constant edges are coCartesian for an inner fibration over the horn `Λ[3, 2]`. The horn is not a
quasicategory, so we pass to the pullback to a face. -/
private theorem isCocartesianEdge_const_horn (p : C ⟶ (horn 3 (2 : Fin 4) : SSet.{u}))
    [InnerFibration p] (x : C _⦋0⦌) :
    IsCocartesianEdge p (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) := by
  refine (isCocartesianEdge_iff_hasLift_firstOuterHorn p _).2 fun n d c sq hd ↦ ?_
  obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range _ _).1 (SSet.yonedaEquiv c).property
  obtain ⟨c', hc'⟩ : ∃ c' : Δ[0 + n + 2] ⟶ (Δ[2] : SSet.{u}), c' ≫ horn.ι (2 : Fin 4) j hj = c := by
    have h : Subcomplex.range (c ≫ (horn 3 (2 : Fin 4)).ι) ≤ stdSimplex.face {j}ᶜ := by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, stdSimplex.mem_face_iff]
      intro k
      rw [Finset.mem_compl, Finset.mem_singleton]
      exact fun h ↦ hj' ⟨k, h⟩
    refine ⟨Subcomplex.lift _ h ≫ (stdSimplex.faceSingletonComplIso j).inv, ?_⟩
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, horn.ι_ι,
      ← stdSimplex.faceSingletonComplIso_hom_ι, Iso.inv_hom_id_assoc, Subcomplex.lift_ι]
  have : Mono (horn.ι.{u} (2 : Fin 4) j hj) :=
    mono_of_mono_fac (horn.ι_ι (2 : Fin 4) j hj)
  let P := IsPullback.of_hasPullback p (horn.ι.{u} (2 : Fin 4) j hj)
  let d' := P.lift d ((horn (0 + n + 2) 0).ι ≫ c') (by rw [sq.w, Category.assoc, hc'])
  let e := LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ d'
  have he : e = SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
    have h : e ≫ pullback.fst p (horn.ι.{u} (2 : Fin 4) j hj) = SSet.const x := by
      rw [Category.assoc, P.lift_fst, hd]
    rw [← cancel_mono (pullback.fst p (horn.ι.{u} (2 : Fin 4) j hj)), SSet.const_comp, h]
    refine congrArg _ (Eq.trans ?_ congr($(h).app _ (stdSimplex.obj₀Equiv.symm 0)).symm)
    simp
  have : (Δ[2] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 2
  have : InnerFibration (pullback.snd p (horn.ι.{u} (2 : Fin 4) j hj)) := inferInstance
  have hc := (isCocartesianEdge_iff_shared (pullback.snd p (horn.ι.{u} (2 : Fin 4) j hj)) _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_const _
      (e.app _ (stdSimplex.obj₀Equiv.symm 0)))
  rw [← he] at hc
  obtain ⟨⟨l⟩⟩ := (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 hc n
    ⟨P.lift_snd _ _ _⟩ rfl
  refine ⟨⟨⟨l.l ≫ pullback.fst _ _, ?_, ?_⟩⟩⟩
  · rw [reassoc_of% l.fac_left, P.lift_fst]
  · rw [Category.assoc, P.w, reassoc_of% l.fac_right, hc']

/-- Let `C` be the pullback of `C' ⟶ S` to a subcomplex `L`. A coCartesian edge of `C ⟶ L` is
coCartesian for `C' ⟶ S`, if `L` contains each simplex of `S` with the same initial vertex. -/
theorem isCocartesianEdge_comp_of_isPullback {C' : SSet.{u}} {L : S.Subcomplex} {i : C ⟶ C'}
    {p : C ⟶ (L : SSet.{u})} {p' : C' ⟶ S} (P : IsPullback i p p' L.ι)
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsCocartesianEdge p f)
    (hL : ∀ (n : ℕ) (c : Δ[n] ⟶ S), c.app _ (stdSimplex.obj₀Equiv.symm 0) =
      (p.app _ (f.app _ (stdSimplex.obj₀Equiv.symm 0))).val →
        SSet.yonedaEquiv c ∈ L.obj (op ⦋n⦌)) :
    IsCocartesianEdge p' (f ≫ i) := by
  have hi : Mono i := (MorphismProperty.monomorphisms SSet.{u}).of_isPullback P.flip
    (inferInstanceAs (Mono L.ι))
  refine (isCocartesianEdge_iff_hasLift_firstOuterHorn p' _).2 fun n d c sq hd ↦ ?_
  have hc : Subcomplex.range c ≤ L := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    refine hL _ c ?_
    have h₁ : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫
        (horn (0 + n + 2) 0).ι ≫ c = f ≫ p ≫ L.ι := by
      rw [← sq.w, reassoc_of% hd, P.w]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι] at h₁
    refine Eq.trans ?_ congr($(h₁).app _ (stdSimplex.obj₀Equiv.symm 0))
    refine congrArg (c.app _) (stdSimplex.ext _ _ fun k ↦ ?_)
    rfl
  let d' := P.lift d ((horn (0 + n + 2) 0).ι ≫ L.lift c hc) (by
    rw [sq.w, Category.assoc, Subcomplex.lift_ι])
  obtain ⟨⟨l⟩⟩ := (isCocartesianEdge_iff_hasLift_firstOuterHorn p _).1 hf n (d := d')
    (c := L.lift c hc) ⟨P.lift_snd _ _ _⟩ (by
      rw [← cancel_mono i, Category.assoc, P.lift_fst, hd])
  refine ⟨⟨⟨l.l ≫ i, ?_, ?_⟩⟩⟩
  · rw [reassoc_of% l.fac_left, P.lift_fst]
  · rw [Category.assoc, P.w, reassoc_of% l.fac_right, Subcomplex.lift_ι]

/-- For a simplex of `Δ[3]` outside `Λ[3, 2]`, a face that lies in `Λ[3, 2]` has no vertex `1`, or
it lies in the given inner horn. -/
private theorem mem_face_or_mem_horn {n : ℕ} {i : Fin (n + 3)} {s : (Δ[n + 2] : SSet.{u}) ⟶ Δ[3]}
    (h₀ : 0 < i) (hn : i < Fin.last (n + 2))
    (hs : SSet.yonedaEquiv s ∉ (horn 3 (2 : Fin 4)).obj (op ⦋n + 2⦌)) (m : SimplexCategoryᵒᵖ)
    (x : (Δ[n + 2] : SSet.{u}).obj m) (hx : s.app m x ∈ (horn 3 (2 : Fin 4)).obj m) :
    s.app m x ∈ (stdSimplex.face {(1 : Fin 4)}ᶜ).obj m ∨ x ∈ (horn (n + 2) i).obj m := by
  obtain ⟨⟨m⟩⟩ := m
  let σ := SSet.yonedaEquiv s
  have hσ (k : Fin (m + 1)) : s.app (op ⦋m⦌) x k = σ (x k) := by
    have : s.app (op ⦋m⦌) x = (Δ[3] : SSet.{u}).map (stdSimplex.objEquiv x).op σ := by
      rw [← SSet.yonedaEquiv.symm_apply_apply s]
      rfl
    rw [this]
    rfl
  have hmem (j : Fin 4) (hj : j ≠ 2) : ∃ k, σ k = j := by
    by_contra h
    exact hs ((mem_horn_iff_notMem_range _ _).2 ⟨j, hj, h⟩)
  refine or_iff_not_imp_right.2 fun hx' ↦ ?_
  have hmem' (j : Fin (n + 3)) (hj : j ≠ i) : ∃ k, x k = j := by
    by_contra h
    exact hx' ((mem_horn_iff_notMem_range _ _).2 ⟨j, hj, h⟩)
  rw [stdSimplex.mem_face_iff]
  intro k
  rw [Finset.mem_compl, Finset.mem_singleton]
  intro hk
  obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range _ _).1 hx
  apply hj'
  obtain ⟨a, ha⟩ := hmem 0 (by decide)
  obtain ⟨b, hb⟩ := hmem 3 (by decide)
  obtain ⟨a', ha'⟩ := hmem' 0 h₀.ne
  obtain ⟨b', hb'⟩ := hmem' (Fin.last _) hn.ne'
  have h₁ : s.app (op ⦋m⦌) x a' = 0 := by
    rw [hσ, ha']
    exact Fin.le_zero_iff.1 ((stdSimplex.monotone_apply σ (Fin.zero_le a)).trans ha.le)
  have h₂ : s.app (op ⦋m⦌) x b' = 3 := by
    rw [hσ, hb']
    exact Fin.last_le_iff.1 (hb.ge.trans (stdSimplex.monotone_apply σ (Fin.le_last b)))
  fin_cases j
  · exact ⟨a', h₁⟩
  · exact ⟨k, hk⟩
  · exact (hj rfl).elim
  · exact ⟨b', h₂⟩

/-- An inner fibration over the horn `Λ[3, 2]` extends to a map from a quasicategory to `Δ[3]`, if
each object over `1` has a coCartesian edge to an object over `2`. The inclusion in the extension is
a categorical equivalence. -/
theorem exists_quasicategory_horn_extension (p : C ⟶ (horn 3 (2 : Fin 4) : SSet.{u}))
    [InnerFibration p]
    (he : ∀ x : C _⦋0⦌, stdSimplex.obj₀Equiv (p.app _ x).val = 1 →
      ∃ f : (Δ[1] : SSet.{u}) ⟶ C, f.app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
        stdSimplex.obj₀Equiv (p.app _ (f.app _ (stdSimplex.obj₀Equiv.symm 1))).val = 2 ∧
          IsCocartesianEdge p f) :
    ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (i : C ⟶ C') (p' : C' ⟶ Δ[3]),
      IsPullback i p p' (horn 3 (2 : Fin 4)).ι ∧ categoricalEquivalences i := by
  let L : (Δ[3] : SSet.{u}).Subcomplex := horn 3 (2 : Fin 4)
  let F : (Δ[3] : SSet.{u}).Subcomplex := stdSimplex.face {(1 : Fin 4)}ᶜ
  have hLF : F ≤ L := face_le_horn 1 2 (by decide)
  let h := advanceHomotopy.{u} (2 : Fin 4)
  have h₀ : ι₀ ≫ h = 𝟙 _ := ι₀_advanceHomotopy _
  have hF : F.ι ▷ _ ≫ h = fst _ _ ≫ F.ι := ι_whiskerRight_advanceHomotopy 2 1 rfl
  have hL : Subcomplex.range (L.ι ▷ _ ≫ h) ≤ L := by
    rintro ⟨⟨m⟩⟩ _ ⟨⟨x, t⟩, rfl⟩
    exact advanceHomotopy_mem_horn 2 x.2 t
  let ρ := L.lift _ hL
  have hρ : ρ ≫ L.ι = L.ι ▷ _ ≫ h := Subcomplex.lift_ι _ _
  have memF (x : (Δ[3] : SSet.{u}) _⦋0⦌) (hx : x ∉ F.obj (op ⦋0⦌)) :
      stdSimplex.obj₀Equiv x = 1 := by
    by_contra h
    refine hx ((stdSimplex.mem_face_iff _ _).2 fun k ↦ ?_)
    rw [Finset.mem_compl, Finset.mem_singleton]
    rwa [Fin.fin_one_eq_zero k]
  obtain ⟨H, hH₀, hHF, hHp, -⟩ := exists_cocartesian_push p (F.preimage L.ι) ρ
    (by rw [← cancel_mono L.ι, Category.assoc, hρ, ι₀_comp_assoc, h₀]; rfl)
    (by
      have h' : (F.preimage L.ι).ι ≫ L.ι = F.fromPreimage L.ι ≫ F.ι := rfl
      rw [← cancel_mono L.ι, Category.assoc, hρ, Category.assoc, h', ← comp_whiskerRight_assoc, h',
        comp_whiskerRight, Category.assoc, hF, CartesianMonoidalCategory.whiskerRight_fst_assoc])
    (fun x _ ↦ isCocartesianEdge_const_horn p x) (fun x hx ↦ by
      have hx' := memF _ hx
      obtain ⟨f, hf, hf', hfc⟩ := he x hx'
      refine ⟨f, hf, ?_, hfc⟩
      rw [← cancel_mono L.ι, Category.assoc, Category.assoc, hρ, ← Category.assoc (lift _ _),
        CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact comp_eq_advanceHomotopy (p := p ≫ L.ι)
        (congrArg (fun k : Fin 4 ↦ k.val + 1) hx') hf hf')
  have hr' (n) (x) (hx : x ∈ F.obj n) : (ι₁ ≫ h).app n x = x :=
    congr($(hF).app n (⟨x, hx⟩, (SSet.const (stdSimplex.obj₀Equiv.symm 1) : F.toSSet ⟶ Δ[1]).app n
      ⟨x, hx⟩))
  obtain ⟨C', hC', i, p', P⟩ := exists_isPullback_quasicategory p (r := ι₁ ≫ h) (R := ι₁ ≫ H)
    (by
      rw [Category.assoc, reassoc_of% hHp, hρ, ι₁_comp_assoc, ι₁_comp_assoc, Category.assoc])
    F hLF (by
      rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
      refine (stdSimplex.mem_face_iff _ _).2 fun k ↦ ?_
      rw [Finset.mem_compl, Finset.mem_singleton]
      intro hk
      replace hk := (advanceHomotopy_apply 2 x _ k).symm.trans hk
      split_ifs at hk with h
      · exact absurd hk (by decide)
      · exact h ⟨by rw [hk]; rfl, rfl⟩)
    hr' (fun n c hc ↦ congr($(hHF).app n (⟨c, hc⟩,
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : C ⟶ Δ[1]).app n c)))
    fun n i s h₀ hn hs ↦ mem_face_or_mem_horn h₀ hn hs
  refine ⟨C', hC', i, p', P, ?_⟩
  have hp' : InnerFibration p' :=
    (innerFibration_iff_quasicategory_of_iso_nerve.{u, u} (stdSimplex.isoNerve 3) p').2 hC'
  rw [← P.isoPullback_hom_fst]
  refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_pullback_fst_horn p' 2 1 rfl (by decide) fun y hy ↦ ?_)
  have hyF : p'.app _ y ∈ L.obj (op ⦋0⦌) := by
    rw [horn_obj_zero]
    trivial
  let z : (L : SSet.{u}) _⦋0⦌ := ⟨p'.app _ y, hyF⟩
  let a := P.lift (SSet.const y : Δ[0] ⟶ C') (SSet.const z) (by
    rw [SSet.const_comp, SSet.const_comp]
    rfl)
  let x := a.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hx : i.app _ x = y :=
    congr($(P.lift_fst _ _ _).app _ (stdSimplex.obj₀Equiv.symm 0)).trans (by simp)
  have hx' : p.app _ x = z :=
    congr($(P.lift_snd _ _ _).app _ (stdSimplex.obj₀Equiv.symm 0)).trans (by simp)
  obtain ⟨f, hf, hf', hfc⟩ := he x (by rw [hx']; exact hy)
  refine ⟨f ≫ i, isCocartesianEdge_comp_of_isPullback P hfc fun n c hc ↦ ?_,
    (congrArg (i.app _) hf).trans hx, ?_⟩
  · refine (mem_horn_iff_notMem_range _ _).2 ⟨0, by decide, ?_⟩
    rintro ⟨k, hk⟩
    have h₁ : SSet.yonedaEquiv c 0 = 1 := by
      rw [yonedaEquiv_apply, hc, hf, hx']
      exact hy
    exact absurd (h₁.ge.trans
      ((stdSimplex.monotone_apply (SSet.yonedaEquiv c) (Fin.zero_le k)).trans hk.le)) (by decide)
  · refine Eq.trans ?_ hf'
    exact congr(stdSimplex.obj₀Equiv ($(P.w).app _ (f.app _ (stdSimplex.obj₀Equiv.symm 1))))

end HigherAlgebra.Fibrations
