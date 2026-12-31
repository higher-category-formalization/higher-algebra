module

public import HigherAlgebra.SimplicialSet.JoinPrism.Cell
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
-- Use HA's existing classification of simplices into left, right and mixed
-- cases, including the uniqueness of the mixed simplex with given blocks.
import all HigherAlgebra.SimplicialSet.JoinSimplices

/-!
# Filtration of the prism on a join

Start from the union of `(U ⋆ D) × Δ[m]` and `(A ⋆ D) × ∂Δ[m]` inside
`(A ⋆ D) × Δ[m]`. At stage `k`, also allow all simplices whose vertices
on the `A` side have parameter strictly below `k`.

A simplex first present at stage `i + 1` has a left vertex at height `i`.
Its right vertices follow all left vertices, so their heights are at
least `i`. The two blocks therefore lift through the corresponding
intervals of the cell in the prism argument of HA B.1.9.
-/

open CategoryTheory Opposite SSet MonoidalCategory
open HigherToposTheory (simplicialJoin simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
  simplicialJoinStdIso simplicialJoinStdIso_inl simplicialJoinStdIso_inr)
open HigherAlgebra.SimplicialSet (joinCases uniqueMixedSimplices_simplicialJoin)
open AugmentedSimplexCategory (inl' inr')
open CartesianMonoidalCategory (lift)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.SimplicialSet.JoinPrism

@[expose] public section
noncomputable section

section

variable {A : SSet.{u}} (U : A.Subcomplex) (D : SSet.{u}) (m : ℕ)

/-- The union of the two prescribed faces of the prism. -/
abbrev boundaryPart :=
  (Subcomplex.range (simplicialJoinBifunctor.map (U.ι ×ₘ 𝟙 D))).unionProd (boundary.{u} m)

/-- On the left side of the join, all parameter coordinates are strictly below `k`. -/
def before (A : SSet.{u}) (D : SSet.{u}) (m k : ℕ) :
    (simplicialJoin A D ⊗ (Δ[m] : SSet.{u})).Subcomplex where
  obj d := {z | ∀ (v : ⦋0⦌ ⟶ d.unop),
    (simplicialJoin A D).map v.op z.1 ∈ Set.range ((simplicialJoinInl A D).app (op ⦋0⦌)) →
    (stdSimplex.asOrderHom z.2 (v.toOrderHom 0)).val < k}
  map f := by
    intro z hz v hv
    apply hz (v ≫ f.unop)
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact hv

/-- The boundary together with all simplices whose left vertices have height below `k`. -/
def stage (k : ℕ) := boundaryPart U D m ⊔ before A D m k

/-- Raising the bound on left vertices enlarges the stage. -/
theorem increasing : Monotone (stage U D m) := by
  intro k l h
  apply sup_le_sup_left
  intro d z hz v hv
  exact lt_of_lt_of_le (hz v hv) h

/-- Every simplex with no left vertex is already in the prescribed boundary. -/
@[simp] theorem start : stage U D m 0 = boundaryPart U D m := by
  apply sup_eq_left.mpr
  rintro ⟨⟨n⟩⟩ z hz
  apply (Subcomplex.mem_unionProd_iff _ _ z).mpr
  right
  by_contra h
  have h₀ : ∀ k, (simplicialJoinBifunctor.map (U.ι ×ₘ 𝟙 D)).app _ k ≠ z.1 :=
    fun k hk ↦ h ⟨k, hk⟩
  obtain ⟨d, a, _, ha⟩ := exists_vertex_zero_of_notMem_range U.ι z.1 h₀
  exact Nat.not_lt_zero _ (hz (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) ⟨_, ha.symm⟩)

/-- After the last height, the entire prism has been included. -/
@[simp] theorem finish : stage U D m (m + 1) = ⊤ := by
  apply top_unique
  intro d z _
  exact Or.inr fun _ _ ↦ Fin.isLt _

end

variable {A D : SSet.{u}} {i r p q n : ℕ}

private theorem blocks_ext {f g : (Δ[p + q + 1] : SSet.{u}) ⟶ Δ[n]}
    (h : stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ f = stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ g)
    (k : stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ f = stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ g) :
    f = g := by
  apply (cancel_epi (simplicialJoinStdIso p q).hom).mp
  have hl : simplicialJoinInl Δ[p] Δ[q] ≫ (simplicialJoinStdIso p q).hom ≫ f =
      simplicialJoinInl Δ[p] Δ[q] ≫ (simplicialJoinStdIso p q).hom ≫ g := by
    rw [← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inl]
    exact h
  have hr : simplicialJoinInr Δ[p] Δ[q] ≫ (simplicialJoinStdIso p q).hom ≫ f =
      simplicialJoinInr Δ[p] Δ[q] ≫ (simplicialJoinStdIso p q).hom ≫ g := by
    rw [← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inr]
    exact k
  exact LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext hl hr

/-- A simplex belongs to the image of the cell if its parameter factors through
the front segment on every A-face and the back segment on every D-face. -/
private theorem factor_cell (t : (Δ[n] : SSet.{u}) ⟶ simplicialJoin A D)
    (σ : (Δ[n] : SSet.{u}) ⟶ Δ[i + r])
    (hl : ∀ (k : ℕ) (a : ⦋k⦌ ⟶ ⦋n⦌) (x : (Δ[k] : SSet.{u}) ⟶ A),
      stdSimplex.map a ≫ t = x ≫ simplicialJoinInl A D →
      ∃ f : (Δ[k] : SSet.{u}) ⟶ Δ[i], f ≫ front i r = stdSimplex.map a ≫ σ)
    (hr : ∀ (k : ℕ) (a : ⦋k⦌ ⟶ ⦋n⦌) (y : (Δ[k] : SSet.{u}) ⟶ D),
      stdSimplex.map a ≫ t = y ≫ simplicialJoinInr A D →
      ∃ g : (Δ[k] : SSet.{u}) ⟶ Δ[r], g ≫ back i r = stdSimplex.map a ≫ σ) :
    ∃ z : (Δ[n] : SSet.{u}) ⟶ simplicialJoin (A ⊗ Δ[i]) (D ⊗ Δ[r]),
      z ≫ cell A D i r = lift t σ := by
  cases joinCases t with
  | inl x =>
    obtain ⟨f, hf⟩ := hl _ (𝟙 _) x (by simp)
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at hf
    refine ⟨lift x f ≫ simplicialJoinInl _ _, ?_⟩
    rw [Category.assoc, inl_cell, CartesianMonoidalCategory.comp_lift]
    simp [hf]
  | inr y =>
    obtain ⟨g, hg⟩ := hr _ (𝟙 _) y (by simp)
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at hg
    refine ⟨lift y g ≫ simplicialJoinInr _ _, ?_⟩
    rw [Category.assoc, inr_cell, CartesianMonoidalCategory.comp_lift]
    simp [hg]
  | @mixed p q w x y a b =>
    obtain ⟨f, hf⟩ := hl _ _ x a
    obtain ⟨g, hg⟩ := hr _ _ y b
    obtain ⟨z, ⟨zl, zr⟩, _⟩ := uniqueMixedSimplices_simplicialJoin
      (A ⊗ Δ[i]) (D ⊗ Δ[r]) (lift x f) (lift y g)
    have left : stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ z ≫ cell A D i r =
        lift (x ≫ simplicialJoinInl A D) (stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ σ) := by
      rw [← Category.assoc, zl, Category.assoc, inl_cell, CartesianMonoidalCategory.comp_lift]
      simp [hf]
    have right : stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ z ≫ cell A D i r =
        lift (y ≫ simplicialJoinInr A D) (stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ σ) := by
      rw [← Category.assoc, zr, Category.assoc, inr_cell, CartesianMonoidalCategory.comp_lift]
      simp [hg]
    refine ⟨z, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst]
      refine (uniqueMixedSimplices_simplicialJoin A D x y).unique ⟨?_, ?_⟩ ⟨a, b⟩
      · rw [← Category.assoc, left, CartesianMonoidalCategory.lift_fst]
      · rw [← Category.assoc, right, CartesianMonoidalCategory.lift_fst]
    · rw [CartesianMonoidalCategory.lift_snd]
      apply blocks_ext (p := p) (q := q)
      · rw [← Category.assoc, left, CartesianMonoidalCategory.lift_snd]
      · rw [← Category.assoc, right, CartesianMonoidalCategory.lift_snd]

open LeanFormalizations.Quasicategories (simplicialJoinColor simplicialJoinInl_color
  simplicialJoinInr_color)

private theorem order_of_blocks {t : (simplicialJoin A D) _⦋n⦌}
    {u v : ⦋0⦌ ⟶ ⦋n⦌}
    (hu : (simplicialJoin A D).map u.op t ∈ Set.range ((simplicialJoinInl A D).app (op ⦋0⦌)))
    (hv : (simplicialJoin A D).map v.op t ∈ Set.range ((simplicialJoinInr A D).app (op ⦋0⦌))) :
    u.toOrderHom 0 < v.toOrderHom 0 := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  let w := (simplicialJoinColor A D).app (op ⦋n⦌) t
  have l : w (u.toOrderHom 0) = 0 := by
    have e : simplicialJoinInl A D ≫ simplicialJoinColor A D =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      exact (simplicialJoinInl_color A D).trans (by rw [stdSimplex.δ_one_eq_const, SSet.comp_const])
    change ((Δ[1] : SSet.{u}).map u.op ((simplicialJoinColor A D).app _ t)) 0 = _
    erw [← NatTrans.naturality_apply, ← hx, ← NatTrans.comp_app_apply, e]
    rfl
  have h : w (v.toOrderHom 0) = 1 := by
    have e : simplicialJoinInr A D ≫ simplicialJoinColor A D =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      exact (simplicialJoinInr_color A D).trans (by rw [stdSimplex.δ_zero_eq_const, SSet.comp_const])
    change ((Δ[1] : SSet.{u}).map v.op ((simplicialJoinColor A D).app _ t)) 0 = _
    erw [← NatTrans.naturality_apply, ← hy, ← NatTrans.comp_app_apply, e]
    rfl
  by_contra! hv
  have bad : w (v.toOrderHom 0) ≤ w (u.toOrderHom 0) := stdSimplex.monotone_apply w hv
  rw [h, l] at bad
  exact (by decide : ¬(1 : Fin 2) ≤ 0) bad

private theorem segment_factor {d k n m : ℕ} (h : k + m ≤ n)
    (t : (Δ[d] : SSet.{u}) ⟶ Δ[n])
    (hs : ∀ b, k ≤ ((SSet.yonedaEquiv t) b).val ∧ ((SSet.yonedaEquiv t) b).val ≤ k + m) :
    ∃ f : (Δ[d] : SSet.{u}) ⟶ Δ[m],
      f ≫ stdSimplex.map (SimplexCategory.subinterval k m h) = t := by
  have e := (HigherToposTheory.mem_segmentFace_iff k m n (SSet.yonedaEquiv t)).mpr hs
  rw [← HigherToposTheory.range_subinterval k m n h] at e
  obtain ⟨s, hs⟩ := e
  exact ⟨SSet.yonedaEquiv.symm s, by rw [SSet.yonedaEquiv_symm_comp, hs, Equiv.symm_apply_apply]⟩

private theorem block_vertex {X Y : SSet.{u}} (a : ⦋p⦌ ⟶ ⦋n⦌)
    {t : (Δ[n] : SSet.{u}) ⟶ X} {x : (Δ[p] : SSet.{u}) ⟶ Y} {f : Y ⟶ X}
    (h : stdSimplex.map a ≫ t = x ≫ f) (b : Fin (p + 1)) :
    X.map ((SimplexCategory.const ⦋0⦌ ⦋p⦌ b) ≫ a).op (SSet.yonedaEquiv t) ∈
      Set.range (f.app (op ⦋0⦌)) := by
  rw [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply,
      SSet.yonedaEquiv_naturality, h, SSet.yonedaEquiv_comp, ← NatTrans.naturality_apply]
  exact ⟨_, rfl⟩

/-- Recover membership in a cell from inequalities at the individual vertices. -/
private theorem mem_cell_of_vertices
    (z : (simplicialJoin A D ⊗ (Δ[i + r] : SSet.{u})) _⦋n⦌)
    (hA : ∀ v : ⦋0⦌ ⟶ ⦋n⦌,
      (simplicialJoin A D).map v.op z.1 ∈ Set.range ((simplicialJoinInl A D).app (op ⦋0⦌)) →
        (stdSimplex.asOrderHom z.2 (v.toOrderHom 0)).val ≤ i)
    (hD : ∀ v : ⦋0⦌ ⟶ ⦋n⦌,
      (simplicialJoin A D).map v.op z.1 ∈ Set.range ((simplicialJoinInr A D).app (op ⦋0⦌)) →
        i ≤ (stdSimplex.asOrderHom z.2 (v.toOrderHom 0)).val) :
    z ∈ (Subcomplex.range (cell A D i r)).obj (op ⦋n⦌) := by
  let t := SSet.yonedaEquiv.symm z.1
  let σ := SSet.yonedaEquiv.symm z.2
  suffices ∃ w : (Δ[n] : SSet.{u}) ⟶ simplicialJoin (A ⊗ Δ[i]) (D ⊗ Δ[r]),
      w ≫ cell A D i r = lift t σ by
    obtain ⟨w, hw⟩ := this
    refine ⟨SSet.yonedaEquiv w, ?_⟩
    rw [← SSet.yonedaEquiv_comp, hw]
    apply Prod.ext
    · change SSet.yonedaEquiv t = z.1
      exact Equiv.apply_symm_apply _ _
    · change SSet.yonedaEquiv σ = z.2
      exact Equiv.apply_symm_apply _ _
  apply factor_cell
  · intro k a x hx
    apply segment_factor
    intro b
    have h := block_vertex a hx b
    dsimp only [t] at h
    rw [Equiv.apply_symm_apply] at h
    dsimp only [σ]
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, Nat.zero_add]
    exact ⟨Nat.zero_le _, hA _ h⟩
  · intro k a y hy
    apply segment_factor
    intro b
    have h := block_vertex a hy b
    dsimp only [t] at h
    rw [Equiv.apply_symm_apply] at h
    dsimp only [σ]
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact ⟨hD _ h, Nat.le_of_lt_succ (Fin.isLt _)⟩

/-- Each simplex newly present at stage `i + 1` has a vertex in `A` of height `i`.
All vertices in `D` come later in the simplex, hence at least as high. -/
theorem stage_le_sup_range (U : A.Subcomplex) (D : SSet.{u}) (i r : ℕ) :
    stage U D (i + r) (i + 1) ≤ stage U D (i + r) i ⊔ Subcomplex.range (cell A D i r) := by
  rintro ⟨⟨n⟩⟩ z (hz | hz)
  · exact Or.inl (Or.inl hz)
  by_cases h : z ∈ (before A D (i + r) i).obj (op ⦋n⦌)
  · exact Or.inl (Or.inr h)
  right
  apply mem_cell_of_vertices
  · exact fun v hv ↦ Nat.le_of_lt_succ (hz v hv)
  · intro v hv
    by_contra! low
    apply h
    intro u hu
    have le := (stdSimplex.asOrderHom z.2).monotone (order_of_blocks hu hv).le
    exact lt_of_le_of_lt le low

end
end
end HigherAlgebra.SimplicialSet.JoinPrism
