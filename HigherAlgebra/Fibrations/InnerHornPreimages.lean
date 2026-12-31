module

public import HigherAlgebra.Fibrations.EdgeHomotopies
public import HigherAlgebra.Fibrations.DeformationEquivalences
import HigherAlgebra.SimplicialSet.StandardSimplexVertices
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Preimages of inner horns

Let `p : C ⟶ Δ[n]` be an inner fibration and `0 < i < n`. If each object over `i - 1` has a
coCartesian edge to an object over `i`, then the inclusion of the preimage of the horn `Λ[n, i]`
in `C` is a categorical equivalence. The coCartesian edges give a deformation of `C` into the
simplices without vertices over `i - 1`.
-/

open CategoryTheory MonoidalCategory Limits Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.SimplicialSet (yonedaEquiv_apply)
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

/-- Let `ρ` be a homotopy on `S` that starts at the identity and is constant on `A`. If each vertex
of `C` over a vertex outside `A` has a coCartesian edge along `ρ`, then `ρ` lifts to a homotopy on
`C` that starts at the identity, is constant over `A` and has coCartesian edges. -/
theorem exists_cocartesian_push {C S : SSet.{u}} (p : C ⟶ S) [InnerFibration p] (A : S.Subcomplex)
    (ρ : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ ρ = 𝟙 S) (hA : A.ι ▷ _ ≫ ρ = fst _ _ ≫ A.ι)
    (hc : ∀ x : C _⦋0⦌, p.app _ x ∈ A.obj (op ⦋0⦌) →
      IsCocartesianEdge p (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C))
    (he : ∀ x : C _⦋0⦌, p.app _ x ∉ A.obj (op ⦋0⦌) → ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
      e.app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
        e ≫ p = lift (SSet.const (p.app _ x)) (𝟙 _) ≫ ρ ∧ IsCocartesianEdge p e) :
    ∃ H : C ⊗ Δ[1] ⟶ C, ι₀ ≫ H = 𝟙 C ∧
      (A.preimage p).ι ▷ _ ≫ H = fst _ _ ≫ (A.preimage p).ι ∧ H ≫ p = p ▷ _ ≫ ρ ∧
      ∀ x : C _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H) :=
  exists_cocartesian_homotopy (A.preimage p) (𝟙 C) (fst _ _ ≫ (A.preimage p).ι) (p ▷ _ ≫ ρ)
    rfl (by rw [ι₀_comp_assoc, h₀, Category.id_comp, Category.comp_id])
    (by
      have h : (A.preimage p).ι ≫ p = A.fromPreimage p ≫ A.ι := rfl
      rw [Category.assoc, h, ← comp_whiskerRight_assoc, h, comp_whiskerRight, Category.assoc, hA,
        CartesianMonoidalCategory.whiskerRight_fst_assoc])
    (fun x ↦ hc _ x.2)
    fun x hx ↦ by
      obtain ⟨e, he₀, hep, he⟩ := he x hx
      refine ⟨e, he₀, ?_, he⟩
      rw [hep, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]

/-- The map `(j, t) ↦ j` with the exception `(i - 1, 1) ↦ i`. -/
@[expose] def advanceVertex {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) × Fin 2 →o Fin (n + 1) where
  toFun x := if x.1.val + 1 = i.val ∧ x.2 = 1 then i else x.1
  monotone' x y h := by
    obtain ⟨h₁, h₂⟩ := Prod.le_def.1 h
    dsimp only
    rw [Fin.le_def] at h₁ h₂ ⊢
    split_ifs <;> omega

/-- The homotopy on `Δ[n]` from the identity to the map that sends `i - 1` to `i` and fixes the
other vertices. -/
@[expose] def advanceHomotopy {n : ℕ} (i : Fin (n + 1)) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app m := ↾fun x ↦ stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ((advanceVertex i).comp
      ((stdSimplex.asOrderHom x.1).prod (stdSimplex.asOrderHom x.2))))

/-- The value of the homotopy on the vertices of a simplex. -/
theorem advanceHomotopy_apply {n : ℕ} (i : Fin (n + 1)) {m : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌)
    (t : (Δ[1] : SSet.{u}) _⦋m⦌) (k : Fin (m + 1)) :
    (advanceHomotopy i).app (op ⦋m⦌) (x, t) k =
      if (x k).val + 1 = i.val ∧ t k = 1 then i else x k := rfl

/-- The homotopy starts at the identity. -/
theorem ι₀_advanceHomotopy {n : ℕ} (i : Fin (n + 1)) :
    ι₀ ≫ advanceHomotopy.{u} i = 𝟙 _ := by
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m =>
  apply stdSimplex.ext
  intro k
  exact ite_eq_right (fun h ↦ Fin.zero_ne_one h.2)

/-- The homotopy is constant on the face without the vertex `i - 1`. -/
theorem ι_whiskerRight_advanceHomotopy {n : ℕ} (i j : Fin (n + 1)) (h : j.val + 1 = i.val) :
    (stdSimplex.face.{u} {j}ᶜ).ι ▷ _ ≫ advanceHomotopy i = fst _ _ ≫ (stdSimplex.face {j}ᶜ).ι := by
  ext ⟨m⟩ ⟨⟨x, hx⟩, t⟩
  induction m using SimplexCategory.rec with | _ m =>
  apply stdSimplex.ext
  intro k
  refine ite_eq_right ?_
  rintro ⟨h', -⟩
  change (x k).val + 1 = i.val at h'
  have := (stdSimplex.mem_face_iff _ _).1 hx k
  rw [Finset.mem_compl, Finset.mem_singleton] at this
  exact this (Fin.ext (by omega))

/-- The homotopy preserves the horn `Λ[n, i]`. -/
theorem advanceHomotopy_mem_horn {n : ℕ} (i : Fin (n + 1)) {m : ℕ}
    {x : (Δ[n] : SSet.{u}) _⦋m⦌} (hx : x ∈ (horn n i).obj (op ⦋m⦌)) (t : (Δ[1] : SSet.{u}) _⦋m⦌) :
    (advanceHomotopy i).app (op ⦋m⦌) (x, t) ∈ (horn n i).obj (op ⦋m⦌) := by
  obtain ⟨l, hl, hl'⟩ := (mem_horn_iff_notMem_range _ _).1 hx
  refine (mem_horn_iff_notMem_range _ _).2 ⟨l, hl, ?_⟩
  rintro ⟨k, hk⟩
  rw [advanceHomotopy_apply] at hk
  split_ifs at hk with h
  · exact hl hk.symm
  · exact hl' ⟨k, hk⟩

/-- An edge with source `x` over `i - 1` and target over `i` lies over the homotopy at `x`. -/
theorem comp_eq_advanceHomotopy {n : ℕ} {C : SSet.{u}} {p : C ⟶ Δ[n]} {i : Fin (n + 1)}
    {x : C _⦋0⦌} (hx : (stdSimplex.obj₀Equiv (p.app _ x)).val + 1 = i.val)
    {e : (Δ[1] : SSet.{u}) ⟶ C} (h₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = x)
    (h₁ : stdSimplex.obj₀Equiv (p.app _ (e.app _ (stdSimplex.obj₀Equiv.symm 1))) = i) :
    e ≫ p = lift (SSet.const (p.app _ x)) (𝟙 _) ≫ advanceHomotopy i := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro k
  rw [yonedaEquiv_apply, yonedaEquiv_apply]
  fin_cases k
  · exact (congrArg (fun z ↦ stdSimplex.obj₀Equiv (p.app _ z)) h₀).trans
      (ite_eq_right (fun h ↦ Fin.zero_ne_one h.2)).symm
  · refine h₁.trans (ite_eq_left ⟨?_, rfl⟩).symm
    exact hx

/-- If each object over `j = i - 1` has a coCartesian edge to an object over `i`, then the inclusion
of the preimage of the inner horn `Λ[n, i]` is a categorical equivalence. -/
theorem categoricalEquivalences_preimage_horn {n : ℕ} {C : SSet.{u}} (p : C ⟶ Δ[n])
    [InnerFibration p] (i j : Fin (n + 1)) (hj : j.val + 1 = i.val) (hi : i.val < n)
    (he : ∀ x : C _⦋0⦌, stdSimplex.obj₀Equiv (p.app _ x) = j →
      ∃ e : (Δ[1] : SSet.{u}) ⟶ C, IsCocartesianEdge p e ∧
        e.app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
          stdSimplex.obj₀Equiv (p.app _ (e.app _ (stdSimplex.obj₀Equiv.symm 1))) = i) :
    categoricalEquivalences ((horn n i).preimage p).ι := by
  have mem (x : C _⦋0⦌) : p.app _ x ∈ (stdSimplex.face.{u} {j}ᶜ).obj (op ⦋0⦌) ↔
      stdSimplex.obj₀Equiv (p.app _ x) ≠ j := by
    rw [stdSimplex.mem_face_iff]
    simp only [Finset.mem_compl, Finset.mem_singleton]
    exact ⟨fun h ↦ h 0, fun h k ↦ by rwa [Fin.fin_one_eq_zero k]⟩
  obtain ⟨H, h₀, hc, hp, -⟩ := exists_cocartesian_push p (stdSimplex.face {j}ᶜ)
    (advanceHomotopy i) (ι₀_advanceHomotopy i) (ι_whiskerRight_advanceHomotopy i j hj)
    (fun x _ ↦ (isCocartesianEdge_iff_shared p _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const p x))
    (fun x hx ↦ by
      rw [mem, not_not] at hx
      obtain ⟨e, h, h₀, h₁⟩ := he x hx
      exact ⟨e, h₀, comp_eq_advanceHomotopy (by rw [hx, hj]) h₀ h₁, h⟩)
  have hH (m : ℕ) (x : C _⦋m⦌) (t : (Δ[1] : SSet.{u}) _⦋m⦌) (k : Fin (m + 1)) :
      p.app _ (H.app _ (x, t)) k =
        if (p.app _ x k).val + 1 = i.val ∧ t k = 1 then i else p.app _ x k :=
    congrArg (fun f ↦ f.app (op ⦋m⦌) (x, t) k) hp
  apply categoricalEquivalences_of_deformation _ H h₀
  · rintro ⟨m⟩ _ ⟨x, rfl⟩
    induction m using SimplexCategory.rec with | _ m =>
    refine (mem_horn_iff_notMem_range _ _).2 ⟨j, fun h ↦ by rw [h] at hj; omega, ?_⟩
    rintro ⟨k, hk⟩
    replace hk := (hH m x _ k).symm.trans hk
    split_ifs at hk with h
    · rw [hk] at hj; omega
    · exact h ⟨by rw [hk, hj], rfl⟩
  · rintro ⟨⟨m⟩⟩ _ ⟨⟨⟨x, hx⟩, t⟩, rfl⟩
    have h : p.app _ (H.app (op ⦋m⦌) (x, t)) = (advanceHomotopy i).app _ (p.app _ x, t) :=
      congr($(hp).app (op ⦋m⦌) (x, t))
    change p.app _ (H.app (op ⦋m⦌) (x, t)) ∈ (horn n i).obj (op ⦋m⦌)
    rw [h]
    exact advanceHomotopy_mem_horn i hx t
  · rintro m σ hσ v rfl
    have h : (Fin.last n) ∈ Set.range (p.app _ (SSet.yonedaEquiv σ)) := by
      by_contra h
      exact hσ ((mem_horn_iff_notMem_range _ _).2
        ⟨Fin.last n, fun h' ↦ by rw [← h', Fin.val_last] at hi; omega, h⟩)
    let v := σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (m + 1)))
    have hv : stdSimplex.obj₀Equiv (p.app _ v) = Fin.last n := by
      obtain ⟨k, hk⟩ := h
      refine (yonedaEquiv_apply (σ ≫ p) (Fin.last (m + 1))).symm.trans (Fin.last_le_iff.1 ?_)
      rw [← hk]
      exact stdSimplex.monotone_apply (SSet.yonedaEquiv (σ ≫ p)) (Fin.le_last k)
    have hv' : p.app _ v ∈ (stdSimplex.face.{u} {j}ᶜ).obj (op ⦋0⦌) := (mem v).2 (by
      rw [hv]
      rintro rfl
      rw [Fin.val_last] at hj
      omega)
    let w : (((stdSimplex.face.{u} {j}ᶜ).preimage p : C.Subcomplex) : SSet.{u}) _⦋0⦌ := ⟨v, hv'⟩
    have := congrArg (lift (SSet.const w) (𝟙 _) ≫ ·) hc
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp,
      CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp] at this
    exact this

/-- The version of `categoricalEquivalences_preimage_horn` for the pullback along the inclusion of
the horn. -/
theorem categoricalEquivalences_pullback_fst_horn {n : ℕ} {C : SSet.{u}} (p : C ⟶ Δ[n])
    [InnerFibration p] (i j : Fin (n + 1)) (hj : j.val + 1 = i.val) (hi : i.val < n)
    (he : ∀ x : C _⦋0⦌, stdSimplex.obj₀Equiv (p.app _ x) = j →
      ∃ e : (Δ[1] : SSet.{u}) ⟶ C, IsCocartesianEdge p e ∧
        e.app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
          stdSimplex.obj₀Equiv (p.app _ (e.app _ (stdSimplex.obj₀Equiv.symm 1))) = i) :
    categoricalEquivalences (pullback.fst p (horn n i).ι) := by
  have P := (Subcomplex.isPullback_fromPreimage (horn n i) p).flip
  rw [← P.isoPullback_inv_fst]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_preimage_horn p i j hj hi he)

end HigherAlgebra.Fibrations
