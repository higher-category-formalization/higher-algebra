module

public import HigherAlgebra.DGCategory.Nerve.CubeFamily
import HigherAlgebra.DGCategory.Nerve.CubeExtension

/-!
# The lifting property for boundaries in terms of cube families

`CubeFamily.restrict` restricts a family of elements for chains of subsets along a monotone map. The
main result `CubeFamily.exists_isFunctorial_of_faces` is the lifting property of the comparison map
from the homotopy coherent nerve to the differential graded nerve for the boundary of the simplex of
dimension `r + 2`. It is formulated for families that come from simplicial functors. It assumes that
the horn that omits the face `1` has already been filled.
-/

@[expose] public section

open CategoryTheory Finset HigherAlgebra.DGNerve
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory.CubeFamily

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C} {l n : ℕ}

open Classical in
/-- The restriction of a family of chains along a monotone map. -/
noncomputable def restrict (α : Fin (l + 1) →o Fin (n + 1))
    (z : Σ X : Fin (n + 1) → C, CubeFamily D X) : Σ X : Fin (l + 1) → C, CubeFamily D X :=
  ⟨fun j => z.1 (α j), fun a b m x =>
    if IsPathChain a b x then z.2 (α a) (α b) m fun r => (x r).image α else 0⟩

/-- If the elements of `c'` are the elements of `c` for the image subsets under `α`, then `c'` is
the restriction of `c`. -/
private theorem restrict_eq (α : Fin (l + 1) →o Fin (n + 1)) {X : Fin (n + 1) → C}
    {c : CubeFamily D X} {c' : CubeFamily D fun j => X (α j)} (hc' : c'.IsFunctorial)
    (h : ∀ a b m x, IsPathChain a b x → c (α a) (α b) m (fun r => (x r).image α) = c' a b m x) :
    restrict α ⟨X, c⟩ = ⟨fun j => X (α j), c'⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext a b m x
  by_cases hx : IsPathChain a b x
  · exact (ite_eq_left hx).trans (h a b m x hx)
  · exact (ite_eq_right hx).trans (hc'.eq_zero hx).symm

private theorem apply_eq_of_restrict_eq (α : Fin (l + 1) →o Fin (n + 1)) {X : Fin (n + 1) → C}
    {c c' : CubeFamily D X} (h : restrict α ⟨X, c⟩ = restrict α ⟨X, c'⟩) {a b : Fin (l + 1)}
    {m : ℕ} {x : Fin (m + 1) → Finset (Fin (l + 1))} (hx : IsPathChain a b x) :
    c (α a) (α b) m (fun r => (x r).image α) = c' (α a) (α b) m fun r => (x r).image α := by
  have h1 := congrFun (congrFun₂ (congrFun (eq_of_heq (Sigma.mk.inj_iff.1 h).2) a) b m) x
  exact (ite_eq_left hx).symm.trans (h1.trans (ite_eq_left hx))

private theorem coeff_eq_of_pullback_eq {α : Fin (l + 1) →o Fin (n + 1)} (hα : StrictMono α)
    {X : Fin (n + 1) → C} {f g : ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)} {m : ℤ},
      HasEnds I a b m → (D.Map (X a) (X b)).X m}
    (h : D.pullback α ⟨X, f⟩ = D.pullback α ⟨X, g⟩) {J : Finset (Fin (l + 1))}
    {a b : Fin (l + 1)} {z : ℤ} (hJ : HasEnds J a b z) :
    f (J.image α) (hJ.image α hα.injective.injOn) =
      g (J.image α) (hJ.image α hα.injective.injOn) := by
  have h1 := eq_of_heq (heq_snd h hJ hJ rfl rfl rfl)
  rwa [pullback_snd_of_injOn α _ hJ hα.injective.injOn,
    pullback_snd_of_injOn α _ hJ hα.injective.injOn] at h1

/-- The lifting property for boundaries in terms of families. Here `c` is a family for `Fin (r + 3)`
with the correct faces for `j ≠ 1`, `z` is a family for the face that omits `1`, and `y` is a
coherent family with the same faces. -/
theorem exists_isFunctorial_of_faces {r : ℕ} {X : Fin (r + 3) → C} {c : CubeFamily D X}
    (hc : c.IsFunctorial) {z : Σ X : Fin (r + 2) → C, CubeFamily D X} (hz : z.2.IsFunctorial)
    (h : ∀ j : Fin (r + 2), restrict (SimplexCategory.δ j).toOrderHom z =
      restrict (SimplexCategory.δ j).toOrderHom
        (restrict (SimplexCategory.δ (1 : Fin (r + 3))).toOrderHom ⟨X, c⟩))
    {y : D.Family (r + 2)} (hy : D.IsCoherent y)
    (h' : ∀ j ≠ 1, D.pullback (SimplexCategory.δ j).toOrderHom c.toFamily =
      D.pullback (SimplexCategory.δ j).toOrderHom y)
    (h1 : z.2.toFamily = D.pullback (SimplexCategory.δ (1 : Fin (r + 3))).toOrderHom y) :
    ∃ c' : CubeFamily D X, c'.IsFunctorial ∧ c'.toFamily = y ∧
      restrict (SimplexCategory.δ 1).toOrderHom ⟨X, c'⟩ = z ∧
      ∀ j ≠ 1, restrict (SimplexCategory.δ j).toOrderHom ⟨X, c'⟩ =
        restrict (SimplexCategory.δ j).toOrderHom ⟨X, c⟩ := by
  have hδ {n : ℕ} (j : Fin (n + 2)) : StrictMono (SimplexCategory.δ j).toOrderHom :=
    Fin.strictMono_succAbove j
  have hδ' {n : ℕ} (j i : Fin (n + 2)) :
      i ∈ Set.range (SimplexCategory.δ j).toOrderHom ↔ i ≠ j := Fin.exists_succAbove_eq_iff
  -- the objects are the same
  obtain ⟨Y, f⟩ := y
  obtain rfl : X = Y := by
    funext i
    obtain ⟨j, hj, hij⟩ : ∃ j : Fin (r + 3), j ≠ 1 ∧ i ≠ j := by
      by_cases hi : i = 0
      · exact ⟨Fin.last _, by simp [Fin.ext_iff], hi ▸ Fin.last_pos.ne⟩
      · exact ⟨0, by simp, hi⟩
    obtain ⟨i, rfl⟩ := (hδ' j i).2 hij
    exact congrFun (congrArg Sigma.fst (h' j hj)) i
  obtain ⟨Z, c₁⟩ := z
  obtain rfl : Z = fun j => X ((SimplexCategory.δ (1 : Fin (r + 3))).toOrderHom j) :=
    congrArg Sigma.fst h1
  obtain ⟨c', hc', h2, h3, h4⟩ := exists_isFunctorial_extension (o := 1) (F := D.coeff ⟨X, f⟩)
    (Fin.lt_def.2 (by simp)) (Fin.lt_def.2 (by simp)) (hδ 1) (hδ' 1) hc hz
    (fun {a b m x} hx ⟨j, hj, hj'⟩ => by
      obtain ⟨j, rfl⟩ := (hδ' 1 j).2 hj
      obtain ⟨a, b, x, rfl, rfl, hx', rfl⟩ := hx.exists_image (hδ j) fun i hi =>
        (hδ' j i).2 fun h => hj' (mem_image_of_mem _ (h ▸ hi))
      have h5 := apply_eq_of_restrict_eq (c' := (restrict _ ⟨X, c⟩).2) _ (h j) hx'
      exact h5.trans (ite_eq_left (hx'.image _)))
    ((isCoherent_iff _).1 hy)
    (fun J a b z hJ => by
      refine (coeff_of _ (hJ.image _ (hδ 1).injective.injOn)).trans ?_
      refine (pullback_snd_of_injOn _ (⟨X, f⟩ : D.Family (r + 2)) hJ
        (hδ 1).injective.injOn).symm.trans ?_
      exact (eq_of_heq (heq_snd h1 hJ hJ rfl rfl rfl)).symm)
    (fun I a b z hI ⟨j, hj, hj'⟩ => by
      obtain ⟨a, b, J, rfl, rfl, hJ, rfl⟩ := hI.exists_image (hδ j) fun i hi =>
        (hδ' j i).2 fun h => hj' (h ▸ hi)
      exact (coeff_of _ hI).trans (coeff_eq_of_pullback_eq (hδ j) (h' j hj) hJ).symm)
  refine ⟨c', hc',
    family_ext rfl fun I a b z hI => heq_of_eq ((h4 I a b z hI).trans (coeff_of _ hI)),
    restrict_eq _ hz h3, fun j hj => ?_⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext a b m x
  classical
  refine ite_congr rfl (fun hx => h2 _ _ _ _ (hx.image _) ⟨j, hj, fun h => ?_⟩) fun _ => rfl
  obtain ⟨i, -, hi⟩ := mem_image.1 h
  exact (hδ' j j).1 ⟨i, hi⟩ rfl

end HigherAlgebra.DGCategory.CubeFamily
