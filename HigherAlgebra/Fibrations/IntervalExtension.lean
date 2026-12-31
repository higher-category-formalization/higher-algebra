module

public import HigherAlgebra.Fibrations.InnerHornPreimages
public import HigherAlgebra.Fibrations.DeformationExtension
public import HigherToposTheory.Chapter2.CartesianFibrations
import HigherAlgebra.Fibrations.HomotopyEdges
import HigherAlgebra.SimplicialSet.StandardSimplexVertices
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Extensions over an interval

A coCartesian fibration `π : P ⟶ Δ[1]` deforms into its fiber over `1` along coCartesian edges
(`exists_deformation_of_isCocartesianFibration`). We use this deformation to extend a family of maps
from `P` to the total space of an inner fibration, if the family is given on the fibers over `0` and
`1` and a homotopy along coCartesian edges relates the two parts (`exists_extension_over_interval`).
The members of the extended family preserve coCartesian edges with target over `1`.
-/

open CategoryTheory MonoidalCategory Limits Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.SimplicialSet (yonedaEquiv_apply)
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

variable {P Y L M : SSet.{u}}

/-- A simplex belongs to the face of the vertex `i` if and only if all its vertices are `i`. -/
private theorem mem_face_singleton {n m : ℕ} (i : Fin (n + 1)) (x : (Δ[n] : SSet.{u}) _⦋m⦌) :
    x ∈ (stdSimplex.face {i}).obj (op ⦋m⦌) ↔ ∀ k, x k = i := by
  rw [stdSimplex.mem_face_iff]
  simp only [Finset.mem_singleton]

/-- The elements of `Fin 2`. -/
private theorem fin_two (a : Fin 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- The homotopy at a vertex starts at this vertex. -/
private theorem advanceHomotopy_const_zero (y : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (lift (SSet.const y) (𝟙 _) ≫ advanceHomotopy 1).app _ (stdSimplex.obj₀Equiv.symm 0) = y := by
  refine Eq.trans (b := (SSet.const y : Δ[1] ⟶ Δ[1]).app _ (stdSimplex.obj₀Equiv.symm 0)) ?_
    (by simp)
  apply stdSimplex.ext
  intro k
  exact ite_eq_right fun h ↦ Fin.zero_ne_one h.2

/-- At time `1` the homotopy has the value `1`. -/
private theorem advanceHomotopy_one_eq {m : ℕ} (x t : (Δ[1] : SSet.{u}) _⦋m⦌) (k : Fin (m + 1))
    (h : t k = 1) : (advanceHomotopy (1 : Fin 2)).app (op ⦋m⦌) (x, t) k = 1 := by
  rw [advanceHomotopy_apply]
  split_ifs with h'
  · rfl
  · exact (fin_two (x k)).resolve_left fun h'' ↦ h' ⟨by rw [h'']; rfl, h⟩

/-- On the fiber over `i` the projection is constant. -/
theorem ι_preimage_face_comp (π : P ⟶ Δ[1]) (i : Fin 2) :
    ((stdSimplex.face {i}).preimage π).ι ≫ π = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  ext ⟨⟨m⟩⟩ ⟨x, hx⟩ k
  exact congrArg Fin.val ((mem_face_singleton _ _).1 hx k)

/-- The homotopy moves the vertex `0` along the interval. -/
theorem const_zero_whiskerRight_advanceHomotopy :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : P ⟶ Δ[1]) ▷ _ ≫ advanceHomotopy (1 : Fin 2) =
      snd _ _ := by
  ext ⟨⟨m⟩⟩ ⟨x, t⟩ k
  refine congrArg Fin.val ((advanceHomotopy_apply (1 : Fin 2) _ t k).trans ?_)
  obtain h | h := fin_two (t k)
  · exact (ite_eq_right fun h' ↦ Fin.zero_ne_one (h.symm.trans h'.2)).trans h.symm
  · exact (ite_eq_left ⟨rfl, h⟩).trans h.symm

/-- A coCartesian fibration over `Δ[1]` deforms into its fiber over `1` along coCartesian edges. -/
theorem exists_deformation_of_isCocartesianFibration {π : P ⟶ Δ[1]}
    (hπ : IsCocartesianFibration π) :
    ∃ (h : P ⊗ Δ[1] ⟶ P) (ρ : P ⟶ ((stdSimplex.face {(1 : Fin 2)}).preimage π : P.Subcomplex)),
      ι₀ ≫ h = 𝟙 P ∧ ι₁ ≫ h = ρ ≫ Subcomplex.ι _ ∧
      ((stdSimplex.face {(1 : Fin 2)}).preimage π).ι ▷ _ ≫ h = fst _ _ ≫ Subcomplex.ι _ ∧
      h ≫ π = π ▷ _ ≫ advanceHomotopy 1 ∧
      ∀ x : P _⦋0⦌, IsCocartesianEdge π (lift (SSet.const x) (𝟙 _) ≫ h) := by
  obtain ⟨_, hπ'⟩ := (isCocartesianFibration_iff_exists_isCocartesianEdge π).1 hπ
  have : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  have hA := ι_whiskerRight_advanceHomotopy.{u} (1 : Fin 2) 0 rfl
  rw [show ({0}ᶜ : Finset (Fin 2)) = {1} by decide] at hA
  obtain ⟨h, h₀, hc, hp, hh⟩ := exists_cocartesian_push π (stdSimplex.face {(1 : Fin 2)})
    (advanceHomotopy 1) (ι₀_advanceHomotopy 1) hA
    (fun x _ ↦ (isCocartesianEdge_iff_shared π _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const π x))
    (fun x _ ↦ by
      obtain ⟨e, h₀, h₁, he⟩ := hπ' (lift (SSet.const (π.app _ x)) (𝟙 _) ≫ advanceHomotopy 1)
        (SSet.const x) (by
          rw [SSet.const_comp, stdSimplex.δ_one_eq_const, SSet.const_comp]
          exact congrArg SSet.const (advanceHomotopy_const_zero _).symm)
      refine ⟨e, ?_, h₁, he⟩
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h₀
      have := congrArg SSet.yonedaEquiv h₀
      rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this)
  refine ⟨h, Subcomplex.lift (ι₁ ≫ h) ?_, h₀, rfl, hc, hp, hh⟩
  rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
  refine (mem_face_singleton 1 _).2 fun k ↦ ?_
  exact congr($(hp).app (op ⦋m⦌) (x, _) k).trans (advanceHomotopy_one_eq _ _ k rfl)

/-- Let `h` be a deformation of `P` into the fiber over `1` along coCartesian edges, with end `ρ`.
Let `f₁` be a family of maps `P ⟶ Y` over `ℓ` with parameters in `M₀`, let `f₂` be an extension of
its restriction to the fiber over `1` to parameters in `M`, and let `K` be a homotopy along
coCartesian edges on the fiber over `0` that ends at `f₂ ∘ ρ` and is `f₁ ∘ h` for parameters in
`M₀`. Then `f₁` extends to a family `G` with parameters in `M` that is `f₂` over `1` and the start
of `K` over `0`. The members of `G` preserve coCartesian edges with target over `1`. -/
theorem exists_extension_over_interval [L.Quasicategory] {q : Y ⟶ L} [InnerFibration q]
    {π : P ⟶ Δ[1]} [InnerFibration π] (ℓ : (Δ[1] : SSet.{u}) ⟶ L) (h : P ⊗ Δ[1] ⟶ P)
    (ρ : P ⟶ ((stdSimplex.face {(1 : Fin 2)}).preimage π : P.Subcomplex))
    (h₀ : ι₀ ≫ h = 𝟙 P) (h₁ : ι₁ ≫ h = ρ ≫ Subcomplex.ι _)
    (hc : ((stdSimplex.face {(1 : Fin 2)}).preimage π).ι ▷ _ ≫ h = fst _ _ ≫ Subcomplex.ι _)
    (hp : h ≫ π = π ▷ _ ≫ advanceHomotopy 1)
    (hh : ∀ x : P _⦋0⦌, IsCocartesianEdge π (lift (SSet.const x) (𝟙 _) ≫ h))
    (M₀ : M.Subcomplex) (f₁ : P ⊗ (M₀ : SSet.{u}) ⟶ Y)
    (f₂ : (((stdSimplex.face {(1 : Fin 2)}).preimage π : P.Subcomplex) : SSet.{u}) ⊗ M ⟶ Y)
    (K : ((((stdSimplex.face {(0 : Fin 2)}).preimage π : P.Subcomplex) : SSet.{u}) ⊗ M) ⊗ Δ[1] ⟶ Y)
    (hf₁ : f₁ ≫ q = fst _ _ ≫ π ≫ ℓ) (hf₂ : f₂ ≫ q = fst _ _ ≫ Subcomplex.ι _ ≫ π ≫ ℓ)
    (hK : K ≫ q = snd _ _ ≫ ℓ) (hK' : ∀ v, IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ K))
    (h₁₂ : Subcomplex.ι _ ▷ _ ≫ f₁ = _ ◁ M₀.ι ≫ f₂)
    (h₁₃ : (_ ◁ M₀.ι) ▷ _ ≫ K =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ Subcomplex.ι _ ▷ _ ≫ h) (fst _ _ ≫ snd _ _) ≫ f₁)
    (h₂₃ : ι₁ ≫ K = (Subcomplex.ι _ ≫ ρ) ▷ M ≫ f₂) :
    ∃ G : P ⊗ M ⟶ Y, G ≫ q = fst _ _ ≫ π ≫ ℓ ∧ _ ◁ M₀.ι ≫ G = f₁ ∧
      Subcomplex.ι _ ▷ _ ≫ G = ι₀ ≫ K ∧ Subcomplex.ι _ ▷ _ ≫ G = f₂ ∧
      ∀ (m : M _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ P), IsCocartesianEdge π e →
        stdSimplex.obj₀Equiv (π.app _ (e.app _ (stdSimplex.obj₀Equiv.symm 1))) = 1 →
        IsCocartesianEdge q (e ≫ lift (𝟙 _) (SSet.const m) ≫ G) := by
  have : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  have : P.Quasicategory := quasicategory_of_innerFibration π
  have hf (i j : Fin 2) (hij : i ≠ j) (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
      x ∉ (stdSimplex.face {i}).obj _ → x ∈ (stdSimplex.face {j}).obj _ := by
    rw [mem_face_singleton, mem_face_singleton]
    intro h k
    obtain rfl := Fin.fin_one_eq_zero k
    have : x 0 ≠ i := fun h' ↦ h fun k ↦ by rwa [Fin.fin_one_eq_zero k]
    obtain h | h := fin_two (x 0) <;> obtain rfl | rfl := fin_two i <;>
      obtain rfl | rfl := fin_two j <;> simp_all
  obtain ⟨Φ, hΦq, hΦ₁, hΦ₀, hΦ₂, hΦe⟩ := exists_homotopy_extension_of_deformation (q := q) (π ≫ ℓ)
    ((stdSimplex.face {(0 : Fin 2)}).preimage π) ((stdSimplex.face {(1 : Fin 2)}).preimage π)
    (fun ⟨⟨m⟩⟩ x hx hx' ↦ Fin.zero_ne_one
      (((mem_face_singleton _ _).1 hx 0).symm.trans ((mem_face_singleton _ _).1 hx' 0)))
    (fun x ↦ hf 0 1 Fin.zero_ne_one (π.app _ x)) (fun n σ hσ ↦ by
      refine (mem_face_singleton _ _).2 fun k ↦ ?_
      obtain rfl := Fin.fin_one_eq_zero k
      refine (yonedaEquiv_apply (σ ≫ π) (Fin.last (n + 1))).symm.trans ?_
      refine (fin_two _).resolve_left fun h' ↦ ?_
      refine hσ ((mem_face_singleton _ _).2 fun k ↦ ?_)
      have := stdSimplex.monotone_apply (SSet.yonedaEquiv (σ ≫ π)) (Fin.le_last k)
      exact Fin.le_zero_iff.1 (this.trans h'.le)) h ρ h₁ hc M₀ f₁ f₂ K hf₁ hf₂ (by
      rw [hK, ← Category.assoc h, hp, Category.assoc, ← comp_whiskerRight_assoc,
        ι_preimage_face_comp, reassoc_of% const_zero_whiskerRight_advanceHomotopy,
        CartesianMonoidalCategory.lift_snd_assoc]) h₁₂ h₁₃ h₂₃
  have hG₂ : ((stdSimplex.face {(1 : Fin 2)}).preimage π).ι ▷ _ ≫ ι₀ ≫ Φ = f₂ := by
    rw [← ι₀_comp_assoc, hΦ₂]
    rfl
  refine ⟨ι₀ ≫ Φ, ?_, ?_, ?_, hG₂, fun m e he h' ↦ ?_⟩
  · rw [Category.assoc, hΦq]
    exact congr(fst P M ≫ $h₀ ≫ π ≫ ℓ)
  · rw [← ι₀_comp_assoc, hΦ₁]
    refine Eq.trans ?_ (Category.id_comp f₁)
    have : ι₀ ≫ lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ h) (fst _ _ ≫ snd _ _) =
      𝟙 (P ⊗ (M₀ : SSet.{u})) := by
      ext n x
      · exact congr($(h₀).app n x.1)
      · rfl
    rw [← this]
    rfl
  · rw [← ι₀_comp_assoc, hΦ₀]
  · have e₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) ∈
        ((stdSimplex.face {(1 : Fin 2)}).preimage π).obj _ :=
      (mem_face_singleton _ _).2 fun k ↦ by obtain rfl := Fin.fin_one_eq_zero k; exact h'
    let H : P ⊗ Δ[1] ⟶ Y := lift (𝟙 _) (SSet.const m) ▷ _ ≫ Φ
    have H₁ (z : P _⦋0⦌) (hz : z ∈ ((stdSimplex.face {(1 : Fin 2)}).preimage π).obj _) :
        lift (SSet.const z) (𝟙 _) ≫ H = SSet.const (f₂.app _ (⟨z, hz⟩, m)) := by
      let w : ((((stdSimplex.face {(1 : Fin 2)}).preimage π : P.Subcomplex) : SSet.{u}) ⊗ M) _⦋0⦌ :=
        (⟨z, hz⟩, m)
      refine (congrArg (lift (SSet.const w) (𝟙 _) ≫ ·) hΦ₂).trans ?_
      rw [CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    have H₀ (z : P _⦋0⦌) : IsCocartesianEdge q (lift (SSet.const z) (𝟙 _) ≫ H) := by
      by_cases hz : z ∈ ((stdSimplex.face {(0 : Fin 2)}).preimage π).obj _
      · let w : ((((stdSimplex.face {(0 : Fin 2)}).preimage π : P.Subcomplex) :
          SSet.{u}) ⊗ M) _⦋0⦌ := (⟨z, hz⟩, m)
        rw [show lift (SSet.const z) (𝟙 _) ≫ H = lift (SSet.const w) (𝟙 _) ≫ K by
          rw [← hΦ₀]
          rfl]
        exact hK' _
      · rw [H₁ z (hf 0 1 Fin.zero_ne_one _ hz)]
        exact (isCocartesianEdge_iff_shared q _).2
          (LeanFormalizations.Quasicategories.isCocartesianEdge_const q _)
    let w : (((stdSimplex.face {(1 : Fin 2)}).preimage π : P.Subcomplex) : SSet.{u}) _⦋0⦌ := ⟨_, e₁⟩
    have h₂ := (isCocartesianEdge_iff_of_cylinder h e (hh _)
      (y := e.app _ (stdSimplex.obj₀Equiv.symm 1)) (by
        refine (congrArg (lift (SSet.const w) (𝟙 _) ≫ ·) hc).trans ?_
        rw [CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
        rfl)).1 (by rwa [h₀, Category.comp_id])
    have h₃ := isCocartesianEdge_comp_of_comp_eq_const h₂ (q := q)
      (s := stdSimplex.obj₀Equiv.symm 1) (by
        rw [h₁, Category.assoc, Category.assoc, ι_preimage_face_comp, SSet.comp_const,
          SSet.comp_const]) (lift (𝟙 _) (SSet.const m) ≫ ι₀ ≫ Φ)
    have h₄ := (isCocartesianEdge_iff_of_cylinder H e (H₀ _) (H₁ _ e₁)).2 (by
      rw [show e ≫ ι₁ ≫ H = (e ≫ lift (𝟙 _) (SSet.const m)) ≫ ι₁ ≫ Φ from rfl, hΦe]
      rw [h₁] at h₃
      rw [← hG₂]
      exact h₃)
    exact h₄

end HigherAlgebra.Fibrations
