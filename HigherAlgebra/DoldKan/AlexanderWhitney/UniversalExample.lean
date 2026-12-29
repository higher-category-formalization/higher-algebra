module

public import HigherAlgebra.Additive.FreeMultiAdditive
public import HigherAlgebra.Homology.MultiAdditiveTotalDesc
public import Mathlib.AlgebraicTopology.DoldKan.Notations
public import HigherAlgebra.SimplexCategory.Block
public import Mathlib.Algebra.Homology.Homotopy
import HigherAlgebra.Additive.MultiAdditiveComposition
import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# The universal example for the Alexander–Whitney map

Let `F` be a multi-additive functor of variables `j` in a finite linear order `J`, and let `X j` be
simplicial objects. The natural maps between the values of `F` on the terms of the `X j` are formal
sums of families of simplicial operators. We study these formal sums. They are the morphisms of the
category `Free ℤ (J → SimplexCategoryᵒᵖ)`, and they come from the multi-additive functor `freePi`
and the simplicial objects `freeSimplex J`. The object `freeTerm p` stands for the value of `F` on
the terms `(X j) _⦋p j⦌`. The complex `K[freeDiagonal J]` stands for the alternating face map
complex of `F` applied levelwise to `X`.

* The formal sums of families of maps `⦋m⦌ ⟶ ⦋p j⦌`, for all `m`, form an acyclic complex. The
  operator `cone`, which adds the vertex `0` in front of every simplex, is a contraction.
* So we can define a family of maps `freeInverse m p` from `freeTerm p` to the complex of the
  diagonal by recursion, see `freeInverse_comp_diagonalD`. It gives a chain map in the direction
  opposite to the Alexander–Whitney map.
* For the same reason an endomorphism of the complex of the diagonal is null-homotopic if it is zero
  in degree `0`, see `nonempty_homotopy_zero`.
* In `freeInverse m p` we count the families of maps whose restriction to the block of each variable
  is the identity. The sum of their coefficients is `1`, see `map_freeInverse_eq`. All other
  families have a restriction to a block that is not injective.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open CategoryTheory.SimplicialObject HigherAlgebra.MultiAdditive HigherAlgebra.SimplexCategory
open scoped Simplicial DoldKan

universe v v' u u' w

namespace HigherAlgebra.DoldKan

variable (J : Type w) [Fintype J] [LinearOrder J]

/-- The universal family of simplicial objects. Each of them is the embedding of the opposite of
the simplex category into the category of formal sums of its morphisms. -/
noncomputable abbrev freeSimplex : ∀ _ : J, SimplicialObject (Free ℤ SimplexCategoryᵒᵖ) :=
  fun _ => Free.embedding ℤ SimplexCategoryᵒᵖ

/-- The value of the universal multi-additive functor on the universal family of simplicial
objects. -/
noncomputable abbrev freeDiagonal : SimplicialObject (Free ℤ (J → SimplexCategoryᵒᵖ)) :=
  Functor.pi' (freeSimplex J) ⋙ freePi fun _ => SimplexCategoryᵒᵖ

variable {J}

/-- The value of the universal multi-additive functor on the terms of degrees `p`. -/
noncomputable abbrev freeTerm (p : J → ℕ) : Free ℤ (J → SimplexCategoryᵒᵖ) :=
  (Free.embedding ℤ (J → SimplexCategoryᵒᵖ)).obj fun j => op ⦋p j⦌

/-- The morphism that belongs to a family of maps of simplices. -/
@[expose] noncomputable def freeOp {p q : J → ℕ} (φ : ∀ j, ⦋q j⦌ ⟶ ⦋p j⦌) :
    freeTerm p ⟶ freeTerm q :=
  (Free.embedding ℤ (J → SimplexCategoryᵒᵖ)).map (X := fun j => op ⦋p j⦌) (Y := fun j => op ⦋q j⦌)
    fun j => (φ j).op

omit [Fintype J] [LinearOrder J] in
/-- Families of maps of simplices are composed in each variable. -/
theorem freeOp_comp {p q r : J → ℕ} (φ : ∀ j, ⦋q j⦌ ⟶ ⦋p j⦌) (ψ : ∀ j, ⦋r j⦌ ⟶ ⦋q j⦌) :
    freeOp φ ≫ freeOp ψ = freeOp fun j => ψ j ≫ φ j :=
  ((Free.embedding ℤ (J → SimplexCategoryᵒᵖ)).map_comp _ _).symm

omit [Fintype J] [LinearOrder J] in
/-- Additive maps out of a group of formal sums are determined on families of maps of simplices. -/
theorem freeTerm_addHom_ext {p q : J → ℕ} {M : Type*} [AddCommGroup M]
    {f g : (freeTerm p ⟶ freeTerm q) →+ M} (h : ∀ φ, f (freeOp φ) = g (freeOp φ)) : f = g :=
  free_addHom_ext fun φ => h fun j => (φ j).unop

/-- The additive map with given values on families of maps of simplices. -/
noncomputable def freeOpHom {p q : J → ℕ} {M : Type*} [AddCommGroup M]
    (f : (∀ j, ⦋q j⦌ ⟶ ⦋p j⦌) → M) : (freeTerm p ⟶ freeTerm q) →+ M :=
  freeAddHom fun φ => f fun j => (φ j).unop

omit [Fintype J] [LinearOrder J] in
/-- The values of `freeOpHom f` on families of maps of simplices. -/
@[simp]
theorem freeOpHom_freeOp {p q : J → ℕ} {M : Type*} [AddCommGroup M]
    (f : (∀ j, ⦋q j⦌ ⟶ ⦋p j⦌) → M) (φ : ∀ j, ⦋q j⦌ ⟶ ⦋p j⦌) : freeOpHom f (freeOp φ) = f φ :=
  freeAddHom_map _ _

/-- The simplicial operators of the diagonal. -/
theorem freeDiagonal_map {m n : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    (freeDiagonal J).map φ.op = freeOp (p := fun _ => m) (q := fun _ => n) fun _ => φ :=
  freePi_map_map (C := fun _ : J => SimplexCategoryᵒᵖ) (X := fun _ => op ⦋m⦌)
    (Y := fun _ => op ⦋n⦌) fun _ => φ.op

variable (J) in
/-- The differential of the complex of the diagonal. -/
@[expose] noncomputable def diagonalD (m : ℕ) :
    freeTerm (fun _ : J => m + 1) ⟶ freeTerm fun _ => m :=
  K[freeDiagonal J].d (m + 1) m


/-- The differential of a family of simplices is the alternating sum of its faces. -/
theorem freeOp_comp_diagonalD {p : J → ℕ} {m : ℕ} (φ : ∀ j, ⦋m + 1⦌ ⟶ ⦋p j⦌) :
    freeOp φ ≫ diagonalD J m =
      ∑ k : Fin (m + 2), (-1 : ℤ) ^ (k : ℕ) • freeOp fun j => SimplexCategory.δ k ≫ φ j := by
  refine (congrArg (freeOp φ ≫ ·) (AlternatingFaceMapComplex.obj_d_eq (freeDiagonal J) m)).trans ?_
  refine (Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  refine (Preadditive.comp_zsmul _ _ _).trans (congrArg _ ?_)
  exact (congrArg (freeOp φ ≫ ·) (freeDiagonal_map _)).trans (freeOp_comp _ _)

section Cone

open SSet.Augmented.StandardSimplex

private lemma δ_zero_comp_shift {a b : ℕ} (φ : ⦋a⦌ ⟶ ⦋b⦌) :
    SimplexCategory.δ 0 ≫ shift φ = φ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  change Matrix.vecCons 0 φ.toOrderHom (Fin.succAbove 0 l) = _
  simp

private lemma δ_succ_comp_shift {a b : ℕ} (φ : ⦋a + 1⦌ ⟶ ⦋b⦌) (k : Fin (a + 2)) :
    SimplexCategory.δ k.succ ≫ shift φ = shift (SimplexCategory.δ k ≫ φ) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  change Matrix.vecCons 0 φ.toOrderHom (k.succ.succAbove l) =
    Matrix.vecCons 0 (fun l => φ.toOrderHom (k.succAbove l)) l
  induction l using Fin.cases with
  | zero => simp
  | succ l => simp

/-- The cone operator. It adds the vertex `0` in front of the vertices of each simplex. -/
private noncomputable def cone {p : J → ℕ} (m : ℕ) :
    (freeTerm p ⟶ freeTerm fun _ => m) →+ (freeTerm p ⟶ freeTerm fun _ => m + 1) :=
  freeOpHom fun φ => freeOp fun j => shift (φ j)

/-- The sum of the coefficients of a formal sum. -/
private noncomputable def degree {p q : J → ℕ} : (freeTerm p ⟶ freeTerm q) →+ ℤ :=
  freeOpHom fun _ => 1

private lemma cone_comp_diagonalD {p : J → ℕ} (m : ℕ)
    (x : freeTerm p ⟶ freeTerm fun _ => m + 1) :
    cone (m + 1) x ≫ diagonalD J (m + 1) = x - cone m (x ≫ diagonalD J m) := by
  refine DFunLike.congr_fun (freeTerm_addHom_ext
    (f := (Preadditive.rightComp _ (diagonalD J (m + 1))).comp (cone (m + 1)))
    (g := AddMonoidHom.id _ - (cone m).comp (Preadditive.rightComp _ (diagonalD J m)))
    fun φ => ?_) x
  change cone (m + 1) (freeOp φ) ≫ diagonalD J (m + 1) =
    freeOp φ - cone m (freeOp φ ≫ diagonalD J m)
  simp only [cone, freeOpHom_freeOp, freeOp_comp_diagonalD, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [δ_zero_comp_shift, δ_succ_comp_shift, Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul]

/-- The base point of a family of simplices. -/
private noncomputable def basePoint (p : J → ℕ) : freeTerm p ⟶ freeTerm fun _ => 0 :=
  freeOp fun j => SimplexCategory.const ⦋0⦌ ⦋p j⦌ 0

private lemma cone_comp_diagonalD_zero {p : J → ℕ} (x : freeTerm p ⟶ freeTerm fun _ => 0) :
    cone 0 x ≫ diagonalD J 0 = x - degree x • basePoint p := by
  refine DFunLike.congr_fun (freeTerm_addHom_ext
    (f := (Preadditive.rightComp _ (diagonalD J 0)).comp (cone 0))
    (g := AddMonoidHom.id _ - ((zmultiplesHom _) (basePoint p)).comp degree) fun φ => ?_) x
  change cone 0 (freeOp φ) ≫ diagonalD J 0 = freeOp φ - degree (freeOp φ) • basePoint p
  have h (j) : SimplexCategory.δ 1 ≫ shift (φ j) = SimplexCategory.const ⦋0⦌ ⦋p j⦌ 0 := by
    refine hom_ext_val fun l => ?_
    obtain rfl := Subsingleton.elim (α := Fin 1) l 0
    rfl
  simp only [cone, degree, freeOpHom_freeOp, freeOp_comp_diagonalD]
  refine (Fin.sum_univ_two _).trans ?_
  simp only [h, δ_zero_comp_shift, Fin.val_zero, pow_zero, Fin.val_one, pow_one, one_smul,
    neg_smul, basePoint, sub_eq_add_neg]

end Cone

section Faces

private lemma XIsoOfEq_hom_eq_map {C : Type*} [Category* C] [Preadditive C]
    (Y : SimplicialObject C) {a a' : ℕ} (e : a = a') (φ : ⦋a'⦌ ⟶ ⦋a⦌)
    (h : ∀ l, (φ.toOrderHom l : ℕ) = l) : (K[Y].XIsoOfEq e).hom = Y.map φ.op := by
  subst e
  obtain rfl : φ = 𝟙 _ := hom_ext_val h
  exact (Y.map_id _).symm

private lemma d_eq_sum_map {C : Type*} [Category* C] [Preadditive C]
    (Y : SimplicialObject C) {a a' : ℕ} (e : a' + 1 = a) (φ : Fin (a' + 2) → (⦋a'⦌ ⟶ ⦋a⦌))
    (h : ∀ k l, ((φ k).toOrderHom l : ℕ) = if (l : ℕ) < k then (l : ℕ) else l + 1) :
    K[Y].d a a' = ∑ k : Fin (a' + 2), (-1 : ℤ) ^ (k : ℕ) • Y.map (φ k).op := by
  subst e
  rw [AlternatingFaceMapComplex.obj_d_eq]
  refine Finset.sum_congr rfl fun k _ => congrArg (fun φ => _ • Y.map (Quiver.Hom.op φ)) ?_
  exact hom_ext_val fun l => (δ_val k l).trans (h k l).symm

/-- The face with number `k` in the variable `i` and the identity in the other variables. -/
private def partialFace (p : J → ℕ) (i : J) (hi : p i ≠ 0) (k : ℕ) (j : J) :
    ⦋lowerDegree p i j⦌ ⟶ ⦋p j⦌ :=
  SimplexCategory.mkHom
    { toFun l := ⟨if j = i ∧ k ≤ l then l + 1 else l, by
        have hl := l.isLt
        by_cases hj : j = i
        · subst hj
          simp only [lowerDegree, Function.update_self] at hl
          split_ifs <;> omega
        · simp only [lowerDegree, Function.update_of_ne hj] at hl
          rwa [ite_eq_right fun h => hj h.1]⟩
      monotone' l l' h := Fin.mk_le_mk.2 (by
        have h : (l : ℕ) ≤ l' := h
        split_ifs <;> grind) }

omit [Fintype J] in
private lemma partialFace_val (p : J → ℕ) (i : J) (hi : p i ≠ 0) (k : ℕ) (j : J)
    (l : Fin (lowerDegree p i j + 1)) :
    ((partialFace p i hi k j).toOrderHom l : ℕ) = if j = i ∧ k ≤ l then (l : ℕ) + 1 else l :=
  rfl

private lemma freePi_map_partialDifferential (p : J → ℕ) (i : J) (hi : p i ≠ 0) :
    (freePi fun _ => SimplexCategoryᵒᵖ).map
        (partialDifferential (fun j => K[freeSimplex J j]) p i) =
      ∑ k : Fin (lowerDegree p i i + 2), (-1 : ℤ) ^ (k : ℕ) • freeOp (partialFace p i hi k) := by
  let E := Free.embedding ℤ SimplexCategoryᵒᵖ
  let f : termFamily (fun j => K[freeSimplex J j]) p ⟶
    termFamily (fun j => K[freeSimplex J j]) (lowerDegree p i) := fun j =>
      E.map (partialFace p i hi 0 j).op
  have hf : partialDifferential (fun j => K[freeSimplex J j]) p i =
      Function.update f i (∑ k : Fin (lowerDegree p i i + 2), (-1 : ℤ) ^ (k : ℕ) •
        E.map (partialFace p i hi k i).op) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      refine (dite_eq_left rfl).trans (d_eq_sum_map _ (by simp; omega)
        (fun k => partialFace p j hi k j) fun k l => ?_)
      rw [partialFace_val]
      split_ifs <;> grind
    · rw [Function.update_of_ne hj]
      refine (dite_eq_right hj).trans (XIsoOfEq_hom_eq_map _ _ (partialFace p i hi 0 j) fun l => ?_)
      rw [partialFace_val, ite_eq_right fun h => hj h.1]
  rw [hf, (isMultiAdditive_freePi _).map_update_sum_zsmul]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  refine Eq.trans (congrArg _ (funext fun j => ?_)) (freePi_map_map _)
  by_cases hj : j = i
  · subst hj
    exact Function.update_self _ _ _
  · refine (Function.update_of_ne hj _ _).trans (congrArg (fun φ => E.map (Quiver.Hom.op φ)) ?_)
    refine hom_ext_val fun l => ?_
    simp only [partialFace_val, hj, false_and]

end Faces

section Inverse

/-- The construction `descDifferential` for the universal example. -/
@[expose] noncomputable def freeDescDifferential {m : ℕ} {Z : Free ℤ (J → SimplexCategoryᵒᵖ)}
    (g : ∀ q : J → ℕ, ∑ j, q j = m → (freeTerm q ⟶ Z)) (p : J → ℕ) : freeTerm p ⟶ Z :=
  descDifferential (freePi fun _ => SimplexCategoryᵒᵖ) (fun j => K[freeSimplex J j]) g p

private lemma map_freeDescDifferential {m : ℕ} {Z : J → ℕ} {M : Type*} [AddCommGroup M]
    (f : ∀ {p : J → ℕ}, (freeTerm p ⟶ freeTerm Z) →+ M)
    (g : ∀ q : J → ℕ, ∑ j, q j = m → (freeTerm q ⟶ freeTerm Z)) (p : J → ℕ)
    (hp : ∑ j, p j = m + 1) :
    f (freeDescDifferential g p) = ∑ i, if h : p i ≠ 0 then
      (-1 : ℤ) ^ (∑ j with j < i, p j) • ∑ k : Fin (lowerDegree p i i + 2),
        (-1 : ℤ) ^ (k : ℕ) • f (freeOp (partialFace p i h k) ≫
          g (lowerDegree p i) ((sum_lowerDegree_eq_iff hp i).2 (by omega)))
      else 0 := by
  refine (congrArg f (descDifferential_eq (F := freePi fun _ => SimplexCategoryᵒᵖ)
    (fun j => K[freeSimplex J j]) g p)).trans ((map_sum f _ _).trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := sum_lowerDegree_eq_iff hp i
  by_cases h : p i ≠ 0
  · rw [dite_eq_left h, dite_eq_left (hi.2 (by omega))]
    refine (map_zsmul f _ _).trans (congrArg _ ?_)
    refine (congrArg (fun x => f (x ≫ g _ _)) (freePi_map_partialDifferential p i h)).trans ?_
    refine (congrArg f (Preadditive.sum_comp _ _ _)).trans ((map_sum f _ _).trans ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (congrArg f (Preadditive.zsmul_comp _ _ _)).trans (map_zsmul f _ _)
  · rw [dite_eq_right h, dite_eq_right fun h' => h (by have := hi.1 h'; omega)]
    exact map_zero f

/-- A family of maps from the terms of the total complex of the universal example to the complex of
the diagonal. It is defined by recursion on the degree with the cone operator. -/
noncomputable def freeInverse : ∀ (m : ℕ) (p : J → ℕ), ∑ j, p j = m →
    (freeTerm p ⟶ freeTerm fun _ => m)
  | 0, p, _ => basePoint p
  | m + 1, p, _ => cone m (freeDescDifferential (freeInverse m) p)

/-- In degree `0` the map `freeInverse` is a right inverse of every family of maps of simplices. -/
theorem freeOp_comp_freeInverse_zero (p : J → ℕ) (hp : ∑ j, p j = 0) (φ : ∀ j, ⦋p j⦌ ⟶ ⦋0⦌) :
    freeOp (p := fun _ => 0) φ ≫ freeInverse 0 p hp = 𝟙 _ := by
  rw [freeInverse, basePoint, freeOp_comp]
  refine Eq.trans (congrArg _ (funext fun j => ?_))
    ((Free.embedding ℤ (J → SimplexCategoryᵒᵖ)).map_id _)
  exact hom_ext_val fun _ => congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

/-- The maps `freeInverse` are compatible with the differentials. -/
theorem freeInverse_comp_diagonalD (m : ℕ) (p : J → ℕ) (hp : ∑ j, p j = m + 1) :
    freeInverse (m + 1) p hp ≫ diagonalD J m = freeDescDifferential (freeInverse m) p := by
  induction m generalizing p with
  | zero =>
    rw [freeInverse, cone_comp_diagonalD_zero, sub_eq_self]
    refine smul_eq_zero_of_left ?_ _
    rw [map_freeDescDifferential degree _ p hp]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · have h := (sum_lowerDegree_eq_iff hp i).2 (by omega)
      have hi' : lowerDegree p i i = 0 := Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ i)
      simp only [freeInverse, basePoint, freeOp_comp, degree, freeOpHom_freeOp]
      rw [hi']
      simp
    · rfl
  | succ m ih =>
    rw [freeInverse, cone_comp_diagonalD, sub_eq_self]
    refine (congrArg (cone m) ?_).trans (map_zero _)
    refine (descDifferential_comp _ _ _ p).trans ?_
    refine Eq.trans (congrArg (descDifferential _ _ · p) ?_)
      (descDifferential_descDifferential (isMultiAdditive_freePi _) _ (freeInverse m) p hp)
    exact funext fun q => funext fun hq => ih q hq

/-- An endomorphism of the complex of the diagonal is null-homotopic if it is zero in degree
`0`. -/
theorem nonempty_homotopy_zero (z : K[freeDiagonal J] ⟶ K[freeDiagonal J]) (hz : z.f 0 = 0) :
    Nonempty (Homotopy z 0) := by
  let c (m : ℕ) (x : K[freeDiagonal J].X m ⟶ K[freeDiagonal J].X m) :
    K[freeDiagonal J].X m ⟶ K[freeDiagonal J].X (m + 1) := cone (p := fun _ => m) m x
  have hc (m) (x) (hx : x ≫ K[freeDiagonal J].d (m + 1) m = 0) :
      c (m + 1) x ≫ K[freeDiagonal J].d (m + 2) (m + 1) = x :=
    (cone_comp_diagonalD m x).trans (sub_eq_self.2 ((congrArg (cone m) hx).trans (map_zero _)))
  have h₁ : z.f 1 ≫ K[freeDiagonal J].d 1 0 = 0 := by rw [z.comm, hz, comp_zero]
  refine ⟨Homotopy.mkInductive z 0 (by rw [hz, zero_comp]) (c 1 (z.f 1))
    (by rw [comp_zero, zero_add]; exact (hc 0 _ h₁).symm) fun n ⟨f, f', h⟩ =>
      ⟨c (n + 2) (z.f (n + 2) - K[freeDiagonal J].d (n + 2) (n + 1) ≫ f'), ?_⟩⟩
  refine (add_eq_of_eq_sub' (hc (n + 1) _ ?_)).symm
  change (z.f (n + 2) - K[freeDiagonal J].d (n + 2) (n + 1) ≫ f') ≫ _ = 0
  rw [Preadditive.sub_comp, z.comm, h, Preadditive.comp_add, HomologicalComplex.d_comp_d_assoc,
    zero_comp, zero_add, Category.assoc]
  exact sub_self _

section Coefficient

open SSet.Augmented.StandardSimplex

/-- The maps of simplices whose restriction to every block is the identity. -/
private def IsUnit {m : ℕ} (p : J → ℕ) (φ : ∀ j, ⦋m⦌ ⟶ ⦋p j⦌) : Prop :=
  ∀ (j : J) (l n : ℕ) (h : n < m + 1), l ≤ p j → n = ∑ i with i < j, p i + l →
    ((φ j).toOrderHom ⟨n, h⟩ : ℕ) = l

private lemma isUnit_shift_iff {m : ℕ} {p : J → ℕ} {i : J} (hi : p i ≠ 0) (k : ℕ)
    (ψ : ∀ j, ⦋m⦌ ⟶ ⦋lowerDegree p i j⦌) (hψ : ∀ j, ((ψ j).toOrderHom 0 : ℕ) = 0) :
    IsUnit p (fun j => shift (ψ j ≫ partialFace p i hi k j)) ↔
      ((∀ j < i, p j = 0) ∧ k = 0) ∧ IsUnit (lowerDegree p i) ψ := by
  have h₀ (j) (h : 0 < m + 1 + 1) :
      ((shift (ψ j ≫ partialFace p i hi k j)).toOrderHom ⟨0, h⟩ : ℕ) = 0 := rfl
  have h₁ (j) (l : ℕ) (h : l + 1 < m + 1 + 1) :
      ((shift (ψ j ≫ partialFace p i hi k j)).toOrderHom ⟨l + 1, h⟩ : ℕ) =
        if j = i ∧ k ≤ ((ψ j).toOrderHom ⟨l, Nat.lt_of_succ_lt_succ h⟩ : ℕ)
          then ((ψ j).toOrderHom ⟨l, Nat.lt_of_succ_lt_succ h⟩ : ℕ) + 1
          else (ψ j).toOrderHom ⟨l, Nat.lt_of_succ_lt_succ h⟩ := rfl
  have hs (h : ∀ j < i, p j = 0) {j} (hj : j ≤ i) : ∑ i with i < j, p i = 0 :=
    Finset.sum_eq_zero fun l hl => h l ((Finset.mem_filter.1 hl).2.trans_le hj)
  have hlow (j) : lowerDegree p i j = if j = i then p j - 1 else p j := by
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  constructor
  · intro h
    have hz (j) : j < i → p j = 0 := by
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        intro hj
        have hsum : ∑ i with i < j, p i = 0 := Finset.sum_eq_zero fun l hl =>
          ih l (Finset.mem_filter.1 hl).2 ((Finset.mem_filter.1 hl).2.trans hj)
        by_contra hpj
        have := h j 1 1 (by omega) (by omega) (by omega)
        rw [h₁, ite_eq_right fun h' => hj.ne h'.1] at this
        have := hψ j
        simp_all
    have hk : k = 0 := by
      have := h i 1 1 (by omega) (by omega) (by rw [hs hz le_rfl])
      rw [h₁] at this
      have := hψ i
      simp_all
    refine ⟨⟨hz, hk⟩, fun j l n hn hl hnl => ?_⟩
    rw [hlow] at hl
    rcases lt_trichotomy j i with hj | rfl | hj
    · rw [sum_lt_lowerDegree_of_le p hj.le, hs hz hj.le] at hnl
      rw [ite_eq_right hj.ne, hz j hj] at hl
      obtain rfl : l = 0 := by omega
      obtain rfl : n = 0 := by omega
      exact hψ j
    · rw [sum_lt_lowerDegree_of_le p le_rfl, hs hz le_rfl] at hnl
      rw [ite_eq_left rfl] at hl
      have := h j (l + 1) (n + 1) (by omega) (by omega) (by rw [hs hz le_rfl]; omega)
      rw [h₁, ite_eq_left ⟨rfl, by omega⟩] at this
      omega
    · rw [ite_eq_right hj.ne'] at hl
      have hS := sum_lt_lowerDegree p hj hi
      have := h j l (n + 1) (by omega) hl (by omega)
      rwa [h₁, ite_eq_right fun h' => hj.ne' h'.1] at this
  · rintro ⟨⟨hz, rfl⟩, h⟩ j l n hn hl hnl
    obtain _ | n := n
    · rw [h₀]; omega
    have hlj := hlow j
    rw [h₁]
    rcases lt_trichotomy j i with hj | rfl | hj
    · rw [hs hz hj.le] at hnl
      have := hz j hj
      omega
    · rw [hs hz le_rfl] at hnl
      rw [ite_eq_left rfl] at hlj
      rw [ite_eq_left ⟨rfl, Nat.zero_le _⟩, h j (l - 1) n (by omega) (by omega)
        (by rw [sum_lt_lowerDegree_of_le p le_rfl, hs hz le_rfl]; omega)]
      omega
    · rw [ite_eq_right hj.ne'] at hlj
      have hS := sum_lt_lowerDegree p hj hi
      rw [ite_eq_right fun h' => hj.ne' h'.1]
      exact h j l n (by omega) (by omega) (by omega)

open scoped Classical in
/-- The number of summands of a formal sum whose restriction to every block is the identity. -/
private noncomputable def coefficient {m : ℕ} {p : J → ℕ} :
    (freeTerm p ⟶ freeTerm fun _ => m) →+ ℤ :=
  freeOpHom fun φ => if IsUnit p φ then 1 else 0

private lemma coefficient_cone {m : ℕ} {p : J → ℕ} (hp : ∑ j, p j = m + 1) {i : J}
    (hi : p i ≠ 0) (k : ℕ) (hq : ∑ j, lowerDegree p i j = m) :
    coefficient (cone m (freeOp (partialFace p i hi k) ≫ freeInverse m (lowerDegree p i) hq)) =
      if (∀ j < i, p j = 0) ∧ k = 0 then coefficient (freeInverse m (lowerDegree p i) hq)
      else 0 := by
  classical
  have key (ψ : ∀ j, ⦋m⦌ ⟶ ⦋lowerDegree p i j⦌) (hψ : ∀ j, ((ψ j).toOrderHom 0 : ℕ) = 0) :
      coefficient (cone m (freeOp (partialFace p i hi k) ≫ freeOp ψ)) =
        if (∀ j < i, p j = 0) ∧ k = 0 then coefficient (freeOp ψ) else 0 := by
    rw [freeOp_comp, cone, freeOpHom_freeOp, coefficient, freeOpHom_freeOp, coefficient,
      freeOpHom_freeOp, ← ite_and]
    exact if_congr (isUnit_shift_iff hi k ψ hψ) rfl rfl
  obtain _ | m := m
  · exact key _ fun j => rfl
  · rw [freeInverse]
    generalize freeDescDifferential (freeInverse m) (lowerDegree p i) = x
    let l := Preadditive.leftComp (freeTerm fun _ : J => m + 1) (freeOp (partialFace p i hi k))
    have hc (φ : ∀ j, ⦋m⦌ ⟶ ⦋lowerDegree p i j⦌) :
        cone m (freeOp φ) = freeOp fun j => shift (φ j) := freeOpHom_freeOp _ _
    by_cases hk : (∀ j < i, p j = 0) ∧ k = 0
    · rw [ite_eq_left hk]
      refine DFunLike.congr_fun (freeTerm_addHom_ext
        (f := (coefficient.comp (cone (m + 1))).comp (l.comp (cone m)))
        (g := coefficient.comp (cone m)) fun φ => ?_) x
      change coefficient (cone (m + 1) (freeOp _ ≫ cone m (freeOp φ))) =
        coefficient (cone m (freeOp φ))
      rw [hc]
      exact (key (fun j => shift (φ j)) fun j => rfl).trans (ite_eq_left hk)
    · rw [ite_eq_right hk]
      refine DFunLike.congr_fun (freeTerm_addHom_ext
        (f := (coefficient.comp (cone (m + 1))).comp (l.comp (cone m))) (g := 0) fun φ => ?_) x
      change coefficient (cone (m + 1) (freeOp _ ≫ cone m (freeOp φ))) = 0
      rw [hc]
      exact (key (fun j => shift (φ j)) fun j => rfl).trans (ite_eq_right hk)

private lemma coefficient_freeInverse (m : ℕ) (p : J → ℕ) (hp : ∑ j, p j = m) :
    coefficient (freeInverse m p hp) = 1 := by
  induction m generalizing p with
  | zero =>
    rw [freeInverse, basePoint, coefficient, freeOpHom_freeOp, ite_eq_left]
    intro j l n hn hl hnl
    have := Finset.sum_eq_zero_iff.1 hp j (Finset.mem_univ j)
    obtain rfl : l = 0 := by omega
    rfl
  | succ m ih =>
    refine (map_freeDescDifferential (coefficient.comp (cone m)) (freeInverse m) p hp).trans ?_
    simp only [AddMonoidHom.comp_apply, coefficient_cone hp, ih]
    obtain ⟨i, hi, hmin⟩ : ∃ i, p i ≠ 0 ∧ ∀ j < i, p j = 0 := by
      have : ∃ i, p i ≠ 0 := by
        by_contra! h
        simp [h] at hp
      obtain ⟨i, hi, h⟩ := WellFounded.has_min (wellFounded_lt (α := J)) {i | p i ≠ 0} this
      exact ⟨i, hi, fun j hj => by_contra fun h' => h j h' hj⟩
    rw [Finset.sum_eq_single i]
    · rw [dite_eq_left hi, Finset.sum_eq_zero fun j hj => hmin j (Finset.mem_filter.1 hj).2,
        Finset.sum_eq_single 0]
      · simpa using hmin
      · intro k _ hk
        rw [ite_eq_right fun h => hk (Fin.ext h.2), smul_zero]
      · simp
    · intro j _ hj
      split_ifs with h
      · refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
        rw [ite_eq_right, smul_zero]
        rintro ⟨h', -⟩
        rcases lt_or_gt_of_ne hj with hj | hj
        · exact h (hmin j hj)
        · exact hi (h' i hj)
      · rfl
    · simp

/-- An additive map takes the value `c` on `freeInverse m p hp`, if it takes the value `c` on the
families of maps of simplices whose restriction to every block is the identity, and is zero on the
families that have a restriction to a block that is not injective. -/
theorem map_freeInverse_eq {m : ℕ} {p : J → ℕ} (hp : ∑ j, p j = m) {M : Type*} [AddCommGroup M]
    (f : (freeTerm p ⟶ freeTerm fun _ => m) →+ M) (c : M)
    (h₁ : ∀ φ : ∀ j, ⦋m⦌ ⟶ ⦋p j⦌, (∀ j, blockInclusion p hp j ≫ φ j = 𝟙 _) → f (freeOp φ) = c)
    (h₀ : ∀ φ : ∀ j, ⦋m⦌ ⟶ ⦋p j⦌, (∃ j, ¬ Mono (blockInclusion p hp j ≫ φ j)) →
      f (freeOp φ) = 0) : f (freeInverse m p hp) = c := by
  classical
  have key : f = ((zmultiplesHom M) c).comp coefficient := by
    refine freeTerm_addHom_ext fun φ => ?_
    change _ = coefficient (freeOp φ) • c
    rw [coefficient, freeOpHom_freeOp]
    by_cases h : ∀ j, Mono (blockInclusion p hp j ≫ φ j)
    · have h' (j) : blockInclusion p hp j ≫ φ j = 𝟙 _ := by
        have := h j
        exact SimplexCategory.eq_id_of_mono _
      rw [h₁ φ h', ite_eq_left, one_smul]
      rintro j l n hn hl rfl
      exact congrArg (fun φ => (φ.toOrderHom ⟨l, Nat.lt_succ_of_le hl⟩ : ℕ)) (h' j)
    · push Not at h
      rw [h₀ φ h, ite_eq_right, zero_smul]
      obtain ⟨j, hj⟩ := h
      refine fun h => hj ?_
      have : blockInclusion p hp j ≫ φ j = 𝟙 _ :=
        hom_ext_val fun l => h j l _ _ (Nat.lt_succ_iff.1 l.isLt) rfl
      rw [this]
      infer_instance
  rw [key]
  exact (congrArg (· • c) (coefficient_freeInverse m p hp)).trans (one_smul _ _)

end Coefficient

end Inverse

end HigherAlgebra.DoldKan
