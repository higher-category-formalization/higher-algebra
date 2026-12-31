module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# Chains on a product of two simplices

An `m`-simplex of the product of `⦋p⦌` and `⦋k⦌` is a pair of monotone maps from `⦋m⦌`. We study the
free abelian groups `ProductChains p k m` on these pairs. They are functorial in `⦋p⦌` and `⦋k⦌`.
The boundary of a chain is the alternating sum of its faces. The cone with vertex `(0, 0)` raises
the degree by one. In positive degrees, the boundary of the cone of `z` is `z` minus the cone of the
boundary of `z` (`ProductChains.boundary_cone`).

For a family of chains `G p k` in `ProductChains p k m`, we take the alternating sums of the images
under the faces of `⦋p⦌` and of `⦋k⦌`. The chain `ProductChains.totalBoundary` is the sum of these
two chains with a sign. We also define the subgroup of degenerate chains.
-/

@[expose] public section

open CategoryTheory Finset
open SSet.Augmented.StandardSimplex (shift)
open scoped Simplicial

namespace HigherAlgebra.DoldKan

/-- The `m`-simplices of the product of `⦋p⦌` and `⦋k⦌`. -/
abbrev ProductSimplex (p k m : ℕ) : Type := (⦋m⦌ ⟶ ⦋p⦌) × (⦋m⦌ ⟶ ⦋k⦌)

/-- The chains of degree `m` on the product of `⦋p⦌` and `⦋k⦌`. -/
abbrev ProductChains (p k m : ℕ) : Type := ProductSimplex p k m →₀ ℤ

namespace ProductChains

variable {p k p' k' p'' k'' m : ℕ}

section Map

/-- The map of chains given by two monotone maps. -/
noncomputable def map (a : ⦋p⦌ ⟶ ⦋p'⦌) (b : ⦋k⦌ ⟶ ⦋k'⦌) (m : ℕ) :
    ProductChains p k m →+ ProductChains p' k' m :=
  Finsupp.mapDomain.addMonoidHom fun x => (x.1 ≫ a, x.2 ≫ b)

/-- The value of `map` on a simplex. -/
@[simp]
theorem map_single (a : ⦋p⦌ ⟶ ⦋p'⦌) (b : ⦋k⦌ ⟶ ⦋k'⦌) (x : ProductSimplex p k m) (n : ℤ) :
    map a b m (Finsupp.single x n) = Finsupp.single (x.1 ≫ a, x.2 ≫ b) n :=
  Finsupp.mapDomain_single

/-- `map` respects composition. -/
theorem map_map (a : ⦋p⦌ ⟶ ⦋p'⦌) (b : ⦋k⦌ ⟶ ⦋k'⦌) (a' : ⦋p'⦌ ⟶ ⦋p''⦌) (b' : ⦋k'⦌ ⟶ ⦋k''⦌)
    (z : ProductChains p k m) : map a' b' m (map a b m z) = map (a ≫ a') (b ≫ b') m z :=
  DFunLike.congr_fun (f := (map a' b' m).comp (map a b m)) (by ext : 2; simp) z

/-- `map` respects identities. -/
theorem map_id (z : ProductChains p k m) : map (𝟙 _) (𝟙 _) m z = z :=
  DFunLike.congr_fun (g := AddMonoidHom.id _) (by ext : 2; simp) z

/-- The boundary of a chain. -/
noncomputable def boundary (m : ℕ) : ProductChains p k (m + 1) →+ ProductChains p k m :=
  ∑ c : Fin (m + 2), (-1 : ℤ) ^ (c : ℕ) •
    (Finsupp.mapDomain.addMonoidHom fun x =>
      (SimplexCategory.δ c ≫ x.1, SimplexCategory.δ c ≫ x.2) :
      ProductChains p k (m + 1) →+ ProductChains p k m)

/-- The boundary of a simplex. -/
theorem boundary_single (x : ProductSimplex p k (m + 1)) (n : ℤ) :
    boundary m (Finsupp.single x n) = ∑ c : Fin (m + 2), (-1 : ℤ) ^ (c : ℕ) •
      Finsupp.single (SimplexCategory.δ c ≫ x.1, SimplexCategory.δ c ≫ x.2) n := by
  simp [boundary, -Finsupp.smul_single]

/-- `map` is compatible with boundaries. -/
theorem boundary_map (a : ⦋p⦌ ⟶ ⦋p'⦌) (b : ⦋k⦌ ⟶ ⦋k'⦌) (z : ProductChains p k (m + 1)) :
    boundary m (map a b (m + 1) z) = map a b m (boundary m z) :=
  DFunLike.congr_fun (f := (boundary m).comp (map a b (m + 1))) (g := (map a b m).comp (boundary m))
    (by ext : 2; simp [boundary_single]) z

end Map

section Cone

/-- The cone of a chain with vertex `(0, 0)`. -/
noncomputable def cone : ProductChains p k m →+ ProductChains p k (m + 1) :=
  Finsupp.mapDomain.addMonoidHom fun x => (shift x.1, shift x.2)

/-- The cone of a simplex. -/
theorem cone_single (x : ProductSimplex p k m) (n : ℤ) :
    cone (Finsupp.single x n) = Finsupp.single (shift x.1, shift x.2) n :=
  Finsupp.mapDomain_single

/-- A map that preserves `0` is compatible with cones. -/
theorem shift_comp (φ : ⦋m⦌ ⟶ ⦋p⦌) (a : ⦋p⦌ ⟶ ⦋p'⦌) (ha : a.toOrderHom 0 = 0) :
    shift φ ≫ a = shift (φ ≫ a) := by
  ext l : 3
  induction l using Fin.cases with
  | zero => exact ha
  | succ l => rfl

/-- `map` is compatible with cones if the two maps preserve `0`. -/
theorem map_cone (a : ⦋p⦌ ⟶ ⦋p'⦌) (b : ⦋k⦌ ⟶ ⦋k'⦌) (ha : a.toOrderHom 0 = 0)
    (hb : b.toOrderHom 0 = 0) (z : ProductChains p k m) :
    map a b (m + 1) (cone z) = cone (map a b m z) :=
  DFunLike.congr_fun (f := (map a b (m + 1)).comp cone) (g := cone.comp (map a b m)) (by
    ext : 2
    simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, cone_single, map_single,
      shift_comp _ _ ha, shift_comp _ _ hb]) z

/-- The first face of a cone is the base. -/
theorem δ_zero_shift (φ : ⦋m⦌ ⟶ ⦋p⦌) : SimplexCategory.δ (0 : Fin (m + 2)) ≫ shift φ = φ := by
  ext l : 3
  rfl

/-- The other faces of a cone are cones of faces. -/
theorem δ_succ_shift (φ : ⦋m + 1⦌ ⟶ ⦋p⦌) (c : Fin (m + 2)) :
    SimplexCategory.δ c.succ ≫ shift φ = shift (SimplexCategory.δ c ≫ φ) := by
  ext l : 3
  induction l using Fin.cases with
  | zero =>
    change (shift φ).toOrderHom (c.succ.succAbove 0) = 0
    rw [Fin.succ_succAbove_zero]; rfl
  | succ l =>
    change (shift φ).toOrderHom (c.succ.succAbove l.succ) = φ.toOrderHom (c.succAbove l)
    rw [Fin.succ_succAbove_succ]; rfl

/-- The cone is a contraction in positive degrees. -/
theorem boundary_cone (z : ProductChains p k (m + 1)) :
    boundary (m + 1) (cone z) = z - cone (boundary m z) :=
  DFunLike.congr_fun (f := (boundary (m + 1)).comp cone)
    (g := AddMonoidHom.id _ - cone.comp (boundary m)) (by
    ext x : 2
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      Finsupp.singleAddHom_apply, cone_single, boundary_single, Fin.sum_univ_succ (n := m + 2),
      δ_zero_shift, δ_succ_shift, map_sum, map_zsmul]
    rw [Fin.val_zero, pow_zero, one_smul, sub_eq_add_neg, ← sum_neg_distrib]
    refine congrArg (_ + ·) (sum_congr rfl fun c _ => ?_)
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]) z

end Cone

section DoubleComplex

/-- The alternating sum of the images under the faces of `⦋p⦌`. -/
noncomputable def leftBoundary (G : ∀ p k, ProductChains p k m) :
    ∀ p k, ProductChains p k m
  | 0, _ => 0
  | p + 1, k =>
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • map (SimplexCategory.δ i) (𝟙 _) m (G p k)

/-- The alternating sum of the images under the faces of `⦋k⦌`. -/
noncomputable def rightBoundary (G : ∀ p k, ProductChains p k m) :
    ∀ p k, ProductChains p k m
  | _, 0 => 0
  | p, k + 1 =>
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • map (𝟙 _) (SimplexCategory.δ i) m (G p k)

/-- The total differential of the double complex. -/
noncomputable def totalBoundary (G : ∀ p k, ProductChains p k m) (p k : ℕ) :
    ProductChains p k m :=
  leftBoundary G p k + (-1 : ℤ) ^ p • rightBoundary G p k

/-- A double alternating sum over faces is zero if the terms satisfy the simplicial identity. -/
theorem sum_sum_eq_zero {n : ℕ} {B : Type*} [AddCommGroup B] (G : Fin (n + 2) → Fin (n + 3) → B)
    (h : ∀ i j : Fin (n + 2), i ≤ j → G i j.succ = G j i.castSucc) :
    ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) • ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • G i j = 0 := by
  classical
  simp only [smul_sum, smul_smul, ← pow_add]
  rw [← sum_product']
  let S : Finset (Fin (n + 3) × Fin (n + 2)) := univ.filter fun x => (x.1 : ℕ) ≤ x.2
  rw [univ_product_univ, ← sum_add_sum_compl S, add_comm, ← eq_neg_iff_add_eq_zero,
    ← sum_neg_distrib]
  refine sum_bij (fun x hx => (x.2.castSucc, x.1.pred fun h => by simp [S, h] at hx)) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hx
    simp only [compl_filter, not_le, mem_filter, mem_univ, true_and, Fin.val_castSucc,
      Fin.val_pred, S] at hx ⊢
    lia
  · rintro ⟨j, i⟩ hx ⟨j', i'⟩ hx' e
    simp only [Prod.mk.injEq, Fin.castSucc_inj, Fin.pred_inj] at e
    rw [e.1, e.2]
  · rintro ⟨j, i⟩ hx
    simp only [mem_filter, mem_univ, true_and, S] at hx
    refine ⟨(i.succ, ⟨j, by lia⟩), ?_, rfl⟩
    simp only [compl_filter, not_le, mem_filter, mem_univ, true_and, Fin.val_succ, S]
    lia
  · rintro ⟨j, i⟩ hx
    simp only [compl_filter, not_le, mem_filter, mem_univ, true_and, S] at hx
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; simp at hx)
    simp only [Fin.pred_succ]
    rw [h i j (by rw [Fin.le_def]; simp at hx; lia), ← neg_smul, Fin.val_succ, Fin.val_castSucc]
    exact congrArg (· • G j i.castSucc) (by
      rw [Nat.add_right_comm, add_comm (i : ℕ), pow_succ, mul_neg_one])

private theorem leftBoundary_leftBoundary (G : ∀ p k, ProductChains p k m) (p k : ℕ) :
    leftBoundary (leftBoundary G) p k = 0 := by
  match p with
  | 0 => rfl
  | 1 => simp [leftBoundary]
  | p + 2 =>
    simp only [leftBoundary, map_sum, map_zsmul, map_map]
    exact sum_sum_eq_zero (fun i j => map (SimplexCategory.δ i ≫ SimplexCategory.δ j)
      (𝟙 _ ≫ 𝟙 _) m (G p k)) fun i j h => by rw [SimplexCategory.δ_comp_δ h]

private theorem rightBoundary_rightBoundary (G : ∀ p k, ProductChains p k m) (p k : ℕ) :
    rightBoundary (rightBoundary G) p k = 0 := by
  match k with
  | 0 => rfl
  | 1 => simp [rightBoundary]
  | k + 2 =>
    simp only [rightBoundary, map_sum, map_zsmul, map_map]
    exact sum_sum_eq_zero (fun i j => map (𝟙 _ ≫ 𝟙 _)
      (SimplexCategory.δ i ≫ SimplexCategory.δ j) m (G p k)) fun i j h => by
        rw [SimplexCategory.δ_comp_δ h]

private theorem leftBoundary_rightBoundary (G : ∀ p k, ProductChains p k m) (p k : ℕ) :
    leftBoundary (rightBoundary G) p k = rightBoundary (leftBoundary G) p k := by
  match p, k with
  | 0, 0 => rfl
  | 0, k + 1 => simp [leftBoundary, rightBoundary]
  | p + 1, 0 => simp [leftBoundary, rightBoundary]
  | p + 1, k + 1 =>
    simp only [leftBoundary, rightBoundary, map_sum, map_zsmul, map_map, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [smul_comm, Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp]

/-- The total differential of the total differential is zero. -/
theorem totalBoundary_totalBoundary (G : ∀ p k, ProductChains p k m) (p k : ℕ) :
    totalBoundary (totalBoundary G) p k = 0 := by
  have h₁ : leftBoundary (totalBoundary G) p k =
      -((-1 : ℤ) ^ p • leftBoundary (rightBoundary G) p k) := by
    refine Eq.trans ?_ ((congrArg (· - _) (leftBoundary_leftBoundary G p k)).trans (zero_sub _))
    match p with
    | 0 => simp [leftBoundary]
    | p + 1 =>
      rw [sub_eq_add_neg]
      simp only [leftBoundary, totalBoundary, map_add, map_zsmul, smul_add, sum_add_distrib,
        smul_sum, ← sum_neg_distrib]
      refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
      rw [smul_comm, pow_succ, mul_neg_one, neg_smul, neg_neg]
  have h₂ : rightBoundary (totalBoundary G) p k = rightBoundary (leftBoundary G) p k := by
    refine Eq.trans ?_ ((congrArg (fun z => _ + (-1 : ℤ) ^ p • z)
      (rightBoundary_rightBoundary G p k)).trans (by rw [smul_zero, add_zero]))
    match k with
    | 0 => simp [rightBoundary]
    | k + 1 =>
      simp only [rightBoundary, totalBoundary, map_add, map_zsmul, smul_add, sum_add_distrib,
        smul_sum]
      refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
      rw [smul_comm]
  rw [totalBoundary, h₁, h₂, leftBoundary_rightBoundary, neg_add_cancel]

/-- The total differential at `(p, k)` only depends on the chains at the neighbours of `(p, k)`. -/
theorem totalBoundary_congr {G G' : ∀ p k, ProductChains p k m}
    (h : ∀ p' k', p' + k' + 1 = p + k → G p' k' = G' p' k') :
    totalBoundary G p k = totalBoundary G' p k := by
  refine congrArg₂ (fun x y => x + (-1 : ℤ) ^ p • y) ?_ ?_
  · match p with
    | 0 => rfl
    | p + 1 => simp only [leftBoundary, h p k (by lia)]
  · match k with
    | 0 => rfl
    | k + 1 => simp only [rightBoundary, h p k (by lia)]

/-- The total differential commutes with the boundary. -/
theorem boundary_totalBoundary (G : ∀ p k, ProductChains p k (m + 1)) :
    boundary m (totalBoundary G p k) = totalBoundary (fun p k => boundary m (G p k)) p k := by
  rw [totalBoundary, totalBoundary, _root_.map_add, map_zsmul]
  refine congrArg₂ (fun x y => x + (-1 : ℤ) ^ p • y) ?_ ?_
  · match p with
    | 0 => exact map_zero _
    | p + 1 => simp only [leftBoundary, map_sum, map_zsmul, boundary_map]
  · match k with
    | 0 => exact map_zero _
    | k + 1 => simp only [rightBoundary, map_sum, map_zsmul, boundary_map]

end DoubleComplex

section Degenerate

/-- The subgroup of degenerate chains. -/
noncomputable def degenerate (p k : ℕ) : ∀ m : ℕ, AddSubgroup (ProductChains p k m)
  | 0 => ⊥
  | m + 1 => AddSubgroup.closure {z | ∃ (i : Fin (m + 1)) (x : ProductSimplex p k m),
      z = Finsupp.single (SimplexCategory.σ i ≫ x.1, SimplexCategory.σ i ≫ x.2) 1}

/-- A degenerate simplex is a degenerate chain. -/
theorem single_mem_degenerate (i : Fin (m + 1)) (a : ⦋m⦌ ⟶ ⦋p⦌) (b : ⦋m⦌ ⟶ ⦋k⦌) :
    Finsupp.single (SimplexCategory.σ i ≫ a, SimplexCategory.σ i ≫ b) 1 ∈
      degenerate p k (m + 1) :=
  AddSubgroup.subset_closure ⟨i, (a, b), rfl⟩

/-- The images of degenerate chains are degenerate. -/
theorem map_mem_degenerate (a : ⦋p⦌ ⟶ ⦋p'⦌) (b : ⦋k⦌ ⟶ ⦋k'⦌) {z : ProductChains p k m}
    (hz : z ∈ degenerate p k m) : map a b m z ∈ degenerate p' k' m := by
  cases m with
  | zero => rw [AddSubgroup.mem_bot.1 hz, map_zero]; exact zero_mem _
  | succ m =>
    refine (AddSubgroup.closure_le ((degenerate p' k' (m + 1)).comap (map a b (m + 1)))).2 ?_ hz
    rintro _ ⟨i, x, rfl⟩
    change map a b (m + 1) _ ∈ degenerate p' k' (m + 1)
    rw [map_single, Category.assoc, Category.assoc]
    exact single_mem_degenerate i _ _

/-- The cone of a degeneracy is a degeneracy. -/
theorem shift_σ_comp (i : Fin (m + 1)) (φ : ⦋m⦌ ⟶ ⦋p⦌) :
    shift (SimplexCategory.σ i ≫ φ) = SimplexCategory.σ i.succ ≫ shift φ := by
  ext l : 3
  induction l using Fin.cases with
  | zero => rfl
  | succ l =>
    change φ.toOrderHom (i.predAbove l) = (shift φ).toOrderHom (i.succ.predAbove l.succ)
    rw [Fin.succ_predAbove_succ]; rfl

/-- The cones of degenerate chains are degenerate. -/
theorem cone_mem_degenerate {z : ProductChains p k m} (hz : z ∈ degenerate p k m) :
    cone z ∈ degenerate p k (m + 1) := by
  cases m with
  | zero => rw [AddSubgroup.mem_bot.1 hz, map_zero]; exact zero_mem _
  | succ m =>
    refine (AddSubgroup.closure_le ((degenerate p k (m + 2)).comap cone)).2 ?_ hz
    rintro _ ⟨i, x, rfl⟩
    change cone _ ∈ degenerate p k (m + 2)
    rw [cone_single, shift_σ_comp, shift_σ_comp]
    exact single_mem_degenerate i.succ _ _

/-- Let `F` be a function on the endomorphisms of `⦋p⦌` whose values at the endomorphisms with a
repeated value lie in `D`. Then the alternating sum of the values at the composites of the faces
with a fixed degeneracy lies in `D`. -/
theorem sum_δ_σ_mem (i : Fin (p + 1)) {B : Type*} [AddCommGroup B] (F : (⦋p⦌ ⟶ ⦋p⦌) → B)
    (D : AddSubgroup B) (h : ∀ γ : ⦋p⦌ ⟶ ⦋p⦌, ¬ Function.Injective γ.toOrderHom → F γ ∈ D) :
    ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • F (SimplexCategory.δ j ≫ SimplexCategory.σ i) ∈ D := by
  classical
  have hi : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [← add_sum_erase univ _ (mem_univ i.castSucc),
    ← add_sum_erase (univ.erase i.castSucc) _ (mem_erase.2 ⟨hi.symm, mem_univ i.succ⟩),
    ← add_assoc]
  refine D.add_mem ?_ (D.sum_mem fun j hj => D.zsmul_mem (h _ ?_) _)
  · rw [SimplexCategory.δ_comp_σ_self, SimplexCategory.δ_comp_σ_succ]
    simp [pow_succ]
  · simp only [mem_erase, mem_univ, and_true] at hj
    intro hinj
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj.1.symm
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hj.2.symm
    have : a = b := hinj (by
      change i.predAbove (j.succAbove a) = i.predAbove (j.succAbove b)
      rw [ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self])
    exact hi (hb.symm.trans ((congrArg _ this.symm).trans ha))

end Degenerate

section Eval

variable {B : Type*} [AddCommGroup B]

/-- The homomorphism on chains with given values on the simplices. -/
noncomputable def eval (G : ProductSimplex p k m → B) : ProductChains p k m →+ B :=
  Finsupp.liftAddHom fun x => zmultiplesHom B (G x)

/-- The value of `eval` on a simplex. -/
@[simp]
theorem eval_single (G : ProductSimplex p k m → B) (x : ProductSimplex p k m) (n : ℤ) :
    eval G (Finsupp.single x n) = n • G x := by
  simp [eval]

/-- The value of `eval` on the image of a chain. -/
theorem eval_map (a : ⦋p⦌ ⟶ ⦋p'⦌) (b : ⦋k⦌ ⟶ ⦋k'⦌) (G : ProductSimplex p' k' m → B)
    (z : ProductChains p k m) :
    eval G (map a b m z) = eval (fun x => G (x.1 ≫ a, x.2 ≫ b)) z :=
  DFunLike.congr_fun (f := (eval G).comp (map a b m)) (by ext; simp) z

/-- The value of `eval` on a cone. -/
theorem eval_cone (G : ProductSimplex p k (m + 1) → B) (z : ProductChains p k m) :
    eval G (cone z) = eval (fun x => G (shift x.1, shift x.2)) z :=
  DFunLike.congr_fun (f := (eval G).comp cone) (by
    ext
    simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, cone_single, eval_single]) z

/-- A homomorphism applied to `eval`. -/
theorem apply_eval {B' : Type*} [AddCommGroup B'] (F : B →+ B') (G : ProductSimplex p k m → B)
    (z : ProductChains p k m) : F (eval G z) = eval (fun x => F (G x)) z :=
  DFunLike.congr_fun (f := F.comp (eval G)) (by ext; simp) z

/-- `eval` of the zero function. -/
theorem eval_zero (z : ProductChains p k m) : eval (fun _ => (0 : B)) z = 0 :=
  DFunLike.congr_fun (g := (0 : ProductChains p k m →+ B)) (by ext; simp) z

/-- If a function vanishes on degenerate simplices, then its extension vanishes on degenerate
chains. -/
theorem eval_eq_zero {G : ProductSimplex p k (m + 1) → B}
    (h : ∀ i a b, G (SimplexCategory.σ i ≫ a, SimplexCategory.σ i ≫ b) = 0)
    {z : ProductChains p k (m + 1)} (hz : z ∈ degenerate p k (m + 1)) : eval G z = 0 := by
  refine (AddSubgroup.closure_le (eval G).ker).2 ?_ hz
  rintro _ ⟨i, x, rfl⟩
  exact (eval_single G _ _).trans ((congrArg _ (h i x.1 x.2)).trans (smul_zero _))

/-- The extension of an alternating sum over the faces. -/
theorem eval_boundary {G : ProductSimplex p k m → B} {G' : ProductSimplex p k (m + 1) → B}
    (h : ∀ x, G' x = ∑ c : Fin (m + 2), (-1 : ℤ) ^ (c : ℕ) •
      G (SimplexCategory.δ c ≫ x.1, SimplexCategory.δ c ≫ x.2)) (z : ProductChains p k (m + 1)) :
    eval G' z = eval G (boundary m z) :=
  DFunLike.congr_fun (g := (eval G).comp (boundary m)) (by ext; simp [boundary_single, h]) z

end Eval

end ProductChains

end HigherAlgebra.DoldKan
