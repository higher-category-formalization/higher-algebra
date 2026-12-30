module

public import HigherAlgebra.DoldKan.EilenbergZilberChains
public import HigherAlgebra.DoldKan.EnrichedFunctor
public import HigherAlgebra.DoldKan.MappingSpaceHomotopy
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import HigherToposTheory.Chapter1.RealizedKanComparison

/-!
# The Dold–Kan functor on mapping spaces is a homotopy equivalence

Let `M` and `N` be chain complexes in degrees `≥ 0` in an additive category. We construct a homotopy
inverse of the map `enrichedMap M N` from the simplicial set of normalized families in the mapping
complex to the mapping space from `Γ₀ M` to `Γ₀ N`.

Let `t` be a normalized family of maps from a simplicial object `X` to a chain complex `L`, indexed
by the simplices of `K`. For an `n`-simplex `k` of `K`, the homomorphism `MapFamily.act t k q s`
evaluates `t` on the chains of degree `s` on the product of `⦋n⦌` and `⦋q⦌`. The first factor acts
on `K` and the second one on `X`. The inverse sends a simplex `k` to the family with the components
`MapFamily.ezTerm`, the values of `t` at the Eilenberg–Zilber chains.

* One composite is the identity (`enrichedMap_enrichedInverse`). In the composite only the
  staircases contribute, by `ProductChains.eval_ezChain`.
* The other composite is given by the chains `ProductChains.cutChain`. The chains
  `ProductChains.diagonalHomotopy` between these and the diagonal simplices give a homotopy to the
  identity (`nonempty_homotopy_enrichedInverse`).

So `enrichedMap M N` is a weak homotopy equivalence (`enrichedMap_mem_weakEquivalences`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite AlgebraicTopology.DoldKan
open HigherAlgebra.Homology HigherAlgebra.MappingComplex
open HigherToposTheory.ChainComplexMappingComposition (front back front_val back_val)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DoldKan

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Families are equal if their components in degrees `≥ 0` are equal. -/
theorem family_ext_nat {M N : (nonnegative A).FullSubcategory} {p : ℕ}
    {f g : Family M.obj N.obj p}
    (h : ∀ (q s : ℕ) (_ : p + q = s) (h : (q : ℤ) + p = s), entry f q s h = entry g q s h) :
    f = g := by
  refine family_ext fun i j hij => ?_
  obtain hi | hi := lt_or_ge i 0
  · exact (M.property i hi).eq_of_src _ _
  · lift i to ℕ using hi
    lift j to ℕ using (by lia)
    exact h i j (by lia) hij

namespace MapFamily

open ProductChains

variable {K : SSet.{v}} {X : SimplicialObject A} {L : ChainComplex A ℕ} (t : MapFamily K X L)
  {n q q' s : ℕ}

/-- A normalized family of maps is evaluated at a simplex of `K` and at a chain on a product of two
simplices. The first component of a simplex of the product acts on `K`, and the second component
acts on `X`. -/
noncomputable def act (k : K _⦋n⦌) (q s : ℕ) : ProductChains n q s →+ (X _⦋q⦌ ⟶ L.X s) :=
  eval fun x => X.map x.2.op ≫ t.val s (K.map x.1.op k)

/-- The value of `act` at a simplex. -/
theorem act_single (k : K _⦋n⦌) (x : ProductSimplex n q s) :
    t.act k q s (Finsupp.single x 1) = X.map x.2.op ≫ t.val s (K.map x.1.op k) :=
  (eval_single _ _ _).trans (one_smul _ _)

/-- The value of `act` at the image of a chain under a map of the first factor. -/
theorem act_map_left {l : ℕ} (β : ⦋l⦌ ⟶ ⦋n⦌) (k : K _⦋n⦌) (z : ProductChains l q s) :
    t.act (K.map β.op k) q s z = t.act k q s (ProductChains.map β (𝟙 _) s z) := by
  refine Eq.trans ?_ (eval_map _ _ _ z).symm
  refine congrArg (fun G => eval G z) (funext fun x => ?_)
  rw [Category.comp_id, op_comp, K.map_comp]
  rfl

/-- The value of `act` at the image of a chain under a map of the second factor. -/
theorem map_act (γ : ⦋q⦌ ⟶ ⦋q'⦌) (k : K _⦋n⦌) (z : ProductChains n q s) :
    X.map γ.op ≫ t.act k q s z = t.act k q' s (ProductChains.map (𝟙 _) γ s z) := by
  refine (apply_eval (Preadditive.leftComp (L.X s) (X.map γ.op)) _ z).trans ?_
  refine Eq.trans ?_ (eval_map _ _ _ z).symm
  refine congrArg (fun G => eval G z) (funext fun x => ?_)
  rw [Category.comp_id, op_comp, X.map_comp, Category.assoc]
  rfl

/-- The value of `act` at a degenerate chain is zero. -/
theorem act_eq_zero (k : K _⦋n⦌) {z : ProductChains n q s} (hz : z ∈ degenerate n q s) :
    t.act k q s z = 0 := by
  cases s with
  | zero => rw [AddSubgroup.mem_bot.1 hz, _root_.map_zero]
  | succ s =>
    refine eval_eq_zero (fun i a b => ?_) hz
    rw [op_comp, op_comp, X.map_comp, K.map_comp, Category.assoc]
    exact (congrArg (_ ≫ ·) (t.σ_val s (K.map a.op k) i)).trans comp_zero

/-- The value of `act` at a boundary. -/
theorem act_d (k : K _⦋n⦌) (z : ProductChains n q (s + 1)) :
    t.act k q (s + 1) z ≫ L.d (s + 1) s = t.act k q s (boundary s z) := by
  refine (apply_eval (Preadditive.rightComp (X _⦋q⦌) (L.d (s + 1) s)) _ z).trans ?_
  refine eval_boundary (fun x => ?_) z
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (t.val_d s _)).trans ?_)
  refine (Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (Preadditive.comp_zsmul _ _ _).trans (congrArg (_ • ·) ?_)
  rw [op_comp, op_comp, X.map_comp, K.map_comp, Category.assoc]
  rfl

private theorem act_diagonalChain (m : ℕ) (k : K _⦋m⦌) :
    t.act k m m (diagonalChain m) = t.val m k := by
  refine (t.act_single k _).trans ?_
  refine Eq.trans (congrArg₂ (· ≫ ·) (X.map_id _) (congrArg (t.val _) ?_)) (Category.id_comp _)
  exact ConcreteCategory.congr_hom (K.map_id _) k

private theorem act_diagonalHomotopy_d (m : ℕ) (k : K _⦋m + 1⦌) :
    t.act k (m + 1) (m + 2) (diagonalHomotopy (m + 1)) ≫ L.d (m + 2) (m + 1) =
      t.act k (m + 1) (m + 1) (cutChain (m + 1)) - t.val (m + 1) k -
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          X.δ i ≫ t.act (K.δ i k) m (m + 1) (diagonalHomotopy m) := by
  rw [act_d, boundary_diagonalHomotopy_succ, _root_.map_sub, _root_.map_sub]
  refine congrArg₂ (· - ·) (congrArg (_ - ·) ?_) ?_
  · exact t.act_diagonalChain _ k
  · rw [diagonalBoundary_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    refine congrArg (_ • ·) (Eq.symm ?_)
    refine (congrArg (_ ≫ ·) (t.act_map_left _ k _)).trans ((t.map_act _ k _).trans ?_)
    rw [map_map, Category.id_comp, Category.comp_id]

/-- A normalized family whose values are given by the chains `cutChain` and `t` is homotopic to
`t`. -/
noncomputable def homotopyOfCutChain (f : MapFamily K X L)
    (hf : ∀ m k, f.val m k = t.act k m m (cutChain m)) : Homotopy f t where
  val m k := -t.act k m (m + 1) (diagonalHomotopy m)
  σ_val m k j := by
    refine (Preadditive.comp_neg _ _).trans (neg_eq_zero.2 ?_)
    refine (congrArg (_ ≫ ·) (t.act_map_left _ k _)).trans ((t.map_act _ k _).trans ?_)
    rw [map_map, Category.id_comp, Category.comp_id]
    exact t.act_eq_zero k (map_σ_diagonalHomotopy_mem m j)
  val_d_zero k := by
    rw [hf, cutChain_zero, act_diagonalChain, sub_self, diagonalHomotopy, _root_.map_zero, neg_zero,
      zero_comp]
  val_d_succ m k := by
    rw [Preadditive.neg_comp, act_diagonalHomotopy_d, hf]
    simp only [Preadditive.comp_neg, smul_neg, Finset.sum_neg_distrib]
    abel

section Term

variable {L₀ : ChainComplex A ℕ} (ν : Normalization X L₀) (k : K _⦋n⦌)

/-- The maps from which the inverse is built: the value of a family at an Eilenberg–Zilber chain,
restricted to the normalized complex of `X`. -/
noncomputable def ezTerm (p q s : ℕ) (x : ⦋p⦌ ⟶ ⦋n⦌) : L₀.X q ⟶ L.X s :=
  ν.i.f q ≫ t.act k q s (ProductChains.map x (𝟙 _) s (ezChain s p q))

variable {p : ℕ}

/-- `ezTerm` vanishes at maps that are not injective. -/
theorem ezTerm_eq_zero (h : p + q = s) (x : ⦋p⦌ ⟶ ⦋n⦌) (hx : ¬ Function.Injective x.toOrderHom) :
    t.ezTerm ν k p q s x = 0 := by
  rw [ezTerm, act_eq_zero t k (map_ezChain_mem_left h x (𝟙 _) hx), comp_zero]

private theorem ezTerm_d (h : p + q = s + 1) (x : ⦋p⦌ ⟶ ⦋n⦌) :
    t.ezTerm ν k p q (s + 1) x ≫ L.d (s + 1) s =
      ν.i.f q ≫ t.act k q s (ProductChains.map x (𝟙 _) s (leftBoundary (ezChain s) p q)) +
        (-1 : ℤ) ^ p • (ν.i.f q ≫
          t.act k q s (ProductChains.map x (𝟙 _) s (rightBoundary (ezChain s) p q))) := by
  rw [ezTerm, Category.assoc, act_d, boundary_map, boundary_ezChain _ h, totalBoundary,
    _root_.map_add, _root_.map_add, map_zsmul, map_zsmul, Preadditive.comp_add,
    Preadditive.comp_zsmul]

private theorem ezTerm_leftBoundary (x : ⦋p + 1⦌ ⟶ ⦋n⦌) :
    ν.i.f q ≫ t.act k q s (ProductChains.map x (𝟙 _) s (leftBoundary (ezChain s) (p + 1) q)) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • t.ezTerm ν k p q s (SimplexCategory.δ i ≫ x) := by
  simp only [leftBoundary, map_sum, map_zsmul, map_map, Preadditive.comp_sum,
    Preadditive.comp_zsmul, ezTerm, Category.comp_id]

private theorem ezTerm_rightBoundary (x : ⦋p⦌ ⟶ ⦋n⦌) :
    ν.i.f (q + 1) ≫
        t.act k (q + 1) s (ProductChains.map x (𝟙 _) s (rightBoundary (ezChain s) p (q + 1))) =
      L₀.d (q + 1) q ≫ t.ezTerm ν k p q s x := by
  rw [ezTerm, ← Category.assoc, ← ν.i.comm, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq, Preadditive.sum_comp]
  simp only [rightBoundary, map_sum, map_zsmul, map_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans (congrArg (_ • ·) ?_) (Preadditive.zsmul_comp _ _ _).symm
  refine Eq.trans ?_ (t.map_act (SimplexCategory.δ i) k _).symm
  rw [map_map, Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]

private theorem ezTerm_map {l : ℕ} (β : ⦋l⦌ ⟶ ⦋n⦌) (x : ⦋p⦌ ⟶ ⦋l⦌) :
    t.ezTerm ν (K.map β.op k) p q s x = t.ezTerm ν k p q s (x ≫ β) := by
  rw [ezTerm, ezTerm, act_map_left, map_map, Category.comp_id]

private theorem r_comp_ezTerm (x : ⦋p⦌ ⟶ ⦋n⦌) (h : p + q = s) :
    ν.r.f q ≫ t.ezTerm ν k p q s x =
      t.act k q s (ProductChains.map x (𝟙 _) s (ezChain s p q)) := by
  rw [ezTerm, ← Category.assoc, ← HomologicalComplex.comp_f, Normalization.r_i]
  cases q with
  | zero => exact Category.id_comp _
  | succ q =>
    refine (PInfty_f_comp_eq_self_iff _).2 fun i => (t.map_act _ k _).trans ?_
    rw [map_map, Category.comp_id, Category.id_comp]
    exact act_eq_zero t k (map_ezChain_mem_right h x _ fun h' =>
      Fin.castSucc_lt_succ.ne (@h' i.castSucc i.succ (by
        change i.predAbove i.castSucc = i.predAbove i.succ
        rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self])))

end Term

section Inverse

variable [HasFiniteCoproducts A] {M N : (nonnegative A).FullSubcategory}
  (t : MapFamily K ((nonnegativeΓ₀ A).obj M) ((restrictNat A).obj N))

/-- The family of morphisms between complexes with the components `ezTerm`. -/
noncomputable def ezFamily (k : K _⦋n⦌) : SimplexFamily (moduleComplex M.obj N.obj) n :=
  fun p x j => match j with
    | Int.ofNat q => t.ezTerm (Normalization.gamma _) k p q (p + q) x ≫
        (N.obj.XIsoOfEq (by simp [add_comm])).hom
    | Int.negSucc _ => 0

/-- The components of `ezFamily` in degrees `≥ 0`. -/
theorem entry_ezFamily {p : ℕ} (k : K _⦋n⦌) (x : ⦋p⦌ ⟶ ⦋n⦌) (h : p + q = s)
    (h' : (q : ℤ) + p = s) :
    entry (t.ezFamily k p x : Family M.obj N.obj p) q s h' =
      t.ezTerm (Normalization.gamma _) k p q s x := by
  subst h
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
  exact (N.obj.XIsoOfEq_hom_comp_XIsoOfEq_hom _ _).trans rfl

private theorem ezTerm_rightBoundary_eq {p : ℕ} (k : K _⦋n⦌) (x : ⦋p⦌ ⟶ ⦋n⦌) (h : p + q = s + 1)
    (h' : (q : ℤ) - 1 + p = s) :
    ((Normalization.gamma ((restrictNat A).obj M)).i.f q ≫
      t.act k q s (ProductChains.map x (𝟙 _) s (rightBoundary (ezChain s) p q)) :
        M.obj.X q ⟶ N.obj.X s) =
      M.obj.d q (q - 1) ≫ entry (t.ezFamily k p x : Family M.obj N.obj p) (q - 1) s h' := by
  cases q with
  | zero =>
    rw [(M.property _ (by simp)).eq_of_tgt (M.obj.d (0 : ℕ) ((0 : ℕ) - 1)) 0, zero_comp]
    refine (congrArg (_ ≫ ·) ?_).trans comp_zero
    exact (congrArg _ (_root_.map_zero _)).trans (_root_.map_zero _)
  | succ q =>
    refine (t.ezTerm_rightBoundary (Normalization.gamma _) k x).trans ?_
    have key (j : ℤ) (hj : j = q) (hj' : j + p = s) :
        M.obj.d (q + 1 : ℕ) q ≫ (t.ezTerm (Normalization.gamma _) k p q s x : _ ⟶ N.obj.X s) =
          M.obj.d (q + 1 : ℕ) j ≫ entry (t.ezFamily k p x : Family M.obj N.obj p) j s hj' := by
      subst hj
      exact congrArg (_ ≫ ·) (t.entry_ezFamily k x (by lia) hj').symm
    exact key _ (by simp) h'

omit [HasFiniteCoproducts A] in
private theorem entry_sum {ι : Type*} (I : Finset ι) {p : ℤ} (c : ι → ℤ)
    (f : ι → Family M.obj N.obj p) (i j : ℤ) (h : i + p = j) :
    entry (∑ a ∈ I, c a • f a) i j h = ∑ a ∈ I, c a • entry (f a) i j h := by
  refine (map_sum (AddMonoidHom.mk' (fun f : Family M.obj N.obj p => entry f i j h)
    fun f g => entry_add f g i j h) _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  exact map_zsmul (AddMonoidHom.mk' (fun f : Family M.obj N.obj p => entry f i j h)
    fun f g => entry_add f g i j h) _ _

/-- The family `ezFamily` is normalized. -/
theorem isNormalized_ezFamily (k : K _⦋n⦌) : (t.ezFamily k).IsNormalized where
  eq_zero {p} x h := family_ext_nat fun q s hs hs' => (t.entry_ezFamily k x hs hs').trans
    ((ezTerm_eq_zero _ _ _ hs x h).trans (entry_zero _ _ _).symm)
  d_succ {p} x := by
    refine (moduleComplex_d_apply (by lia) _).trans (family_ext_nat fun q s hs hs' => ?_)
    refine (entry_differential _ _ _ _ ((s + 1 : ℕ) : ℤ) _ _ (by lia) rfl).trans ?_
    refine Eq.trans ?_ (entry_sum _ _ _ _ _ hs').symm
    rw [sub_eq_iff_eq_add]
    refine (congrArg (· ≫ N.obj.d _ _) (t.entry_ezFamily k x (by lia) (by lia))).trans ?_
    refine (t.ezTerm_d (Normalization.gamma _) k (by lia) x).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine (t.ezTerm_leftBoundary _ k x).trans (Finset.sum_congr rfl fun i _ => ?_)
      exact congrArg (_ • ·) (t.entry_ezFamily k _ hs hs').symm
    · refine (congrArg (_ • ·) (t.ezTerm_rightBoundary_eq k x (by lia) (by lia))).trans ?_
      rw [Units.smul_def, Int.coe_negOnePow_natCast]
      rfl
  d_zero x := by
    refine (moduleComplex_d_apply (by lia) _).trans (family_ext fun i j hij => ?_)
    refine Eq.trans ?_ (entry_zero _ _ _).symm
    obtain hi | hi := lt_or_ge i 0
    · exact (M.property i hi).eq_of_src _ _
    obtain hj | hj := lt_or_ge j 0
    · exact (N.property j hj).eq_of_tgt _ _
    lift i to ℕ using hi
    lift j to ℕ using hj
    refine (entry_differential _ _ _ _ ((j + 1 : ℕ) : ℤ) _ _ (by lia) rfl).trans ?_
    rw [sub_eq_zero]
    refine (congrArg (· ≫ N.obj.d _ _) (t.entry_ezFamily k x (by lia) (by lia))).trans ?_
    refine (t.ezTerm_d (Normalization.gamma _) k (by lia) x).trans ?_
    refine (congrArg₂ (· + ·) (x' := 0) ?_ ?_).trans (zero_add _)
    · refine (congrArg (_ ≫ ·) ?_).trans comp_zero
      exact (congrArg _ (_root_.map_zero _)).trans (_root_.map_zero _)
    · refine (congrArg (_ • ·) (t.ezTerm_rightBoundary_eq k x (by lia) (by lia))).trans ?_
      rw [Units.smul_def, Int.coe_negOnePow_natCast]
      rfl

/-- `ezFamily` is compatible with restrictions. -/
theorem ezFamily_map {l : ℕ} (β : ⦋l⦌ ⟶ ⦋n⦌) (k : K _⦋n⦌) :
    t.ezFamily (K.map β.op k) = (t.ezFamily k).pullback β :=
  funext₂ fun _ x => family_ext_nat fun _ _ hs hs' =>
    (t.entry_ezFamily _ x hs hs').trans
      ((t.ezTerm_map _ k β x).trans (t.entry_ezFamily k (x ≫ β) hs hs').symm)

/-- The map to the simplicial set of normalized families of morphisms of complexes that belongs to a
normalized family of maps from `Γ₀ M` to `N`. -/
noncomputable def toFamilies : K ⟶ normalizedFamilies (moduleComplex M.obj N.obj) where
  app Δ := ↾fun k => ⟨t.ezFamily (n := Δ.unop.len) k, t.isNormalized_ezFamily k⟩
  naturality _ _ β := ConcreteCategory.hom_ext _ _ fun k =>
    Subtype.ext (t.ezFamily_map β.unop k)

/-- `toFamilies` is natural in the simplicial set. -/
theorem toFamilies_map {K' : SSet.{v}} (f : K' ⟶ K) : (t.map f).toFamilies = f ≫ t.toFamilies := by
  refine normalizedFamilies_hom_ext fun n k => funext₂ fun p x =>
    family_ext_nat fun q s hs hs' => ?_
  refine ((t.map f).entry_ezFamily k x hs hs').trans
    (Eq.trans ?_ (t.entry_ezFamily (f.app _ k) x hs hs').symm)
  refine congrArg (_ ≫ ·) (congrArg (fun G => eval G _) (funext fun y => ?_))
  exact congrArg (fun z => _ ≫ t.val _ z) (ConcreteCategory.congr_hom (f.naturality y.1.op) k)

/-- The composite of `toFamilies` with the Dold–Kan functor is given by the chains `cutChain`. -/
theorem enrichedFamily_map_toFamilies (m : ℕ) (k : K _⦋m⦌) :
    ((enrichedFamily M N).map t.toFamilies).val m k = t.act k m m (cutChain m) := by
  change (∑ p : Fin (m + 1), (((nonnegativeΓ₀ A).obj M).map (back p ≫ 𝟙 _).op ≫
    projection M (m - p)) ≫ entry (t.ezFamily k p (front p ≫ 𝟙 _) : Family M.obj N.obj p)
      (m - p : ℕ) m (by lia) : _ ⟶ N.obj.X m) = _
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (map_sum (t.act k m m)
    (fun p : Fin (m + 1) => ProductChains.map (front p) (back p) m (ezChain m p (m - p)))
    Finset.univ).symm
  refine (congrArg (_ ≫ ·) (t.entry_ezFamily k (front p ≫ 𝟙 _) (by lia) (by lia))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (t.r_comp_ezTerm (Normalization.gamma _) k (front p ≫ 𝟙 _) (by lia))).trans
      ((t.map_act _ k _).trans ?_))
  rw [map_map, Category.comp_id, Category.comp_id, Category.id_comp, Category.comp_id]

end Inverse

end MapFamily

section Retraction

open ProductChains

variable [HasFiniteCoproducts A] {M N : (nonnegative A).FullSubcategory}

private theorem not_injective_of_lt {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋b⦌) (h : b < a) :
    ¬ Function.Injective α.toOrderHom := fun h' => by
  have := Fintype.card_le_of_injective _ h'
  simp at this
  lia

private theorem val_of_injective {a b : ℕ} (h : a = b) (α : ⦋a⦌ ⟶ ⦋b⦌)
    (hα : Function.Injective α.toOrderHom) (j : Fin (a + 1)) : (α.toOrderHom j : ℕ) = j := by
  subst h
  have : Mono α := SimplexCategory.mono_iff_injective.2 hα
  rw [SimplexCategory.eq_id_of_mono α]
  rfl

private theorem apply_eq_of_eq {p : ℕ} (c : Family M.obj N.obj p)
    {q q' s : ℕ} (h : q' = q) (β : ⦋q'⦌ ⟶ ⦋q⦌) (hβ : ∀ j, (β.toOrderHom j : ℕ) = j)
    (h₁ : (q : ℤ) + p = s) (h₂ : (q' : ℤ) + p = s) :
    ((Normalization.gamma ((restrictNat A).obj M)).i.f q ≫
      ((nonnegativeΓ₀ A).obj M).map β.op ≫ projection M q' : M.obj.X q ⟶ M.obj.X q') ≫
        entry c q' s h₂ = entry c q s h₁ := by
  subst h
  obtain rfl : β = 𝟙 _ := by
    ext j : 3
    exact Fin.ext (hβ j)
  refine (congrArg (· ≫ entry c q' s h₂) ?_).trans (Category.id_comp _)
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ projection M q')
    (((nonnegativeΓ₀ A).obj M).map_id _)).trans (Category.id_comp _))).trans ?_
  exact HomologicalComplex.congr_hom (Normalization.gamma ((restrictNat A).obj M)).retract q'

private theorem toFamilies_aux {p q s : ℕ}
    (c : SimplexFamily (moduleComplex M.obj N.obj) p) (x : ProductSimplex p q s) :
    ((Normalization.gamma ((restrictNat A).obj M)).i.f q ≫
      ((nonnegativeΓ₀ A).obj M).map x.2.op ≫ (SimplexFamily.prod (objectMapsPairing _ M.obj N.obj)
        (c.pullback x.1) (projectionFamily M s) s (𝟙 _) : _ ⟶ N.obj.X s) :
          M.obj.X q ⟶ N.obj.X s) =
      ∑ j : Fin (s + 1), ((Normalization.gamma ((restrictNat A).obj M)).i.f q ≫
        ((nonnegativeΓ₀ A).obj M).map (back j ≫ x.2).op ≫ projection M (s - j) :
          M.obj.X q ⟶ M.obj.X (s - j : ℕ)) ≫
        entry (c j (front j ≫ x.1) : Family M.obj N.obj j) (s - j : ℕ) s (by lia) := by
  refine (congrArg (_ ≫ ·) (Preadditive.comp_sum _ _ _)).trans ((Preadditive.comp_sum _ _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_))
  change _ ≫ _ ≫ (((nonnegativeΓ₀ A).obj M).map (back j ≫ 𝟙 _).op ≫ projection M _) ≫
    entry (c j ((front j ≫ 𝟙 _) ≫ x.1)) _ _ _ = _
  rw [Category.comp_id, Category.comp_id, op_comp, Functor.map_comp]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _)

private theorem act_enrichedFamily {p q s : ℕ} (h' : (q : ℤ) + p = s)
    (c : SimplexFamily (moduleComplex M.obj N.obj) p) (hc : c.IsNormalized)
    (x : ProductSimplex p q s) :
    (IsStaircase x → ((Normalization.gamma ((restrictNat A).obj M)).i.f q ≫
      ((nonnegativeΓ₀ A).obj M).map x.2.op ≫ (SimplexFamily.prod (objectMapsPairing _ M.obj N.obj)
        (c.pullback x.1) (projectionFamily M s) s (𝟙 _) : _ ⟶ N.obj.X s) :
          M.obj.X q ⟶ N.obj.X s) = entry (c p (𝟙 _) : Family M.obj N.obj p) q s h') ∧
    (¬ IsStaircase x → ((Normalization.gamma ((restrictNat A).obj M)).i.f q ≫
      ((nonnegativeΓ₀ A).obj M).map x.2.op ≫ (SimplexFamily.prod (objectMapsPairing _ M.obj N.obj)
        (c.pullback x.1) (projectionFamily M s) s (𝟙 _) : _ ⟶ N.obj.X s) :
          M.obj.X q ⟶ N.obj.X s) = 0) := by
  rw [toFamilies_aux c x]
  have h₁ (j : Fin (s + 1)) (hj : ¬ Function.Injective (front j ≫ x.1).toOrderHom) :
      (entry (c j (front j ≫ x.1) : Family M.obj N.obj j) (s - j : ℕ) s (by lia) :
        M.obj.X (s - j : ℕ) ⟶ N.obj.X s) = 0 :=
    (congrArg (fun f : Family M.obj N.obj j => entry f (s - j : ℕ) s (by lia))
      (hc.eq_zero _ hj)).trans (entry_zero _ _ _)
  have h₂ (j : Fin (s + 1)) (hj : ¬ Function.Injective (back j ≫ x.2).toOrderHom) :
      ((nonnegativeΓ₀ A).obj M).map (back j ≫ x.2).op ≫ projection M (s - j) = 0 :=
    (isNormalized_projectionFamily M _).eq_zero _ hj
  have h₁' (j : Fin (s + 1)) (hj : ¬ Function.Injective (front j ≫ x.1).toOrderHom) :=
    (congrArg (((Normalization.gamma ((restrictNat A).obj M)).i.f q ≫ ((nonnegativeΓ₀ A).obj M).map
      (back j ≫ x.2).op ≫ projection M (s - j)) ≫ ·) (h₁ j hj)).trans comp_zero
  have h₂' (j : Fin (s + 1)) (hj : ¬ Function.Injective (back j ≫ x.2).toOrderHom) :=
    (congrArg (· ≫ entry (c j (front j ≫ x.1) : Family M.obj N.obj j) (s - j : ℕ) s (by lia))
      ((congrArg ((Normalization.gamma ((restrictNat A).obj M)).i.f q ≫ ·) (h₂ j hj)).trans
        comp_zero)).trans zero_comp
  let j₀ : Fin (s + 1) := ⟨p, by lia⟩
  rw [Finset.sum_eq_single j₀]
  rotate_left
  · intro j _ hj
    have hj' : (j : ℕ) ≠ p := fun e => hj (Fin.ext e)
    obtain hlt | hlt := lt_or_gt_of_ne hj'
    · exact h₂' j (not_injective_of_lt _ (by lia))
    · exact h₁' j (not_injective_of_lt _ hlt)
  · exact fun h => (h (Finset.mem_univ _)).elim
  have hx : IsStaircase x ↔ (∀ j, ((front j₀ ≫ x.1).toOrderHom j : ℕ) = j) ∧
      ∀ j, ((back j₀ ≫ x.2).toOrderHom j : ℕ) = j := by
    have hf (l : ℕ) (hl : l < p + 1) :
        (front j₀).toOrderHom ⟨l, hl⟩ = (⟨l, by lia⟩ : Fin (s + 1)) := Fin.ext (front_val _ _)
    have hb (l : ℕ) (hl : l < s - p + 1) :
        (back j₀).toOrderHom ⟨l, hl⟩ = (⟨p + l, by lia⟩ : Fin (s + 1)) := Fin.ext (back_val _ _)
    refine and_congr ⟨fun H j => ?_, fun H j hj => ?_⟩ ⟨fun H j => ?_, fun H j hj => ?_⟩
    · exact (congrArg (fun l => (x.1.toOrderHom l : ℕ)) (hf j j.isLt)).trans
        (H _ (Nat.lt_succ_iff.1 j.isLt))
    · exact (congrArg (fun l => (x.1.toOrderHom l : ℕ)) (hf j (by lia))).symm.trans
        (H ⟨j, by lia⟩)
    · have h₃ := (congrArg (fun l => (x.2.toOrderHom l : ℕ)) (hb j j.isLt)).trans
        (Nat.eq_sub_of_add_eq (H ⟨p + j, by have := j.isLt; lia⟩ (Nat.le_add_right _ _)))
      exact h₃.trans (Nat.add_sub_cancel_left _ _)
    · have hj' : p + (j - p) = j := by lia
      have h₃ := (congrArg (fun l => (x.2.toOrderHom l : ℕ)) (hb (j - p) (by lia))).symm.trans
        (H ⟨j - p, by lia⟩)
      have h₄ : (⟨p + (j - p), by lia⟩ : Fin (s + 1)) = j := Fin.ext hj'
      rw [h₄] at h₃
      change _ = (j : ℕ) - p at h₃
      lia
  refine ⟨fun H => ?_, fun H => ?_⟩
  · obtain ⟨H₁, H₂⟩ := hx.1 H
    obtain hc : front j₀ ≫ x.1 = 𝟙 _ := by
      ext j : 3
      exact Fin.ext (H₁ j)
    rw [hc]
    exact apply_eq_of_eq (c p (𝟙 _)) (by lia) _ H₂ h' _
  · by_cases H₁ : Function.Injective (front j₀ ≫ x.1).toOrderHom
    · by_cases H₂ : Function.Injective (back j₀ ≫ x.2).toOrderHom
      · exact (H (hx.2 ⟨val_of_injective rfl _ H₁, val_of_injective (by lia) _ H₂⟩)).elim
      · exact h₂' _ H₂
    · exact h₁' _ H₁

/-- The simplicial set of normalized families is a retract of the mapping space. -/
theorem toFamilies_enrichedFamily : (enrichedFamily M N).toFamilies = 𝟙 _ := by
  refine normalizedFamilies_hom_ext fun n k => funext₂ fun p x =>
    family_ext_nat fun q s hs hs' => ?_
  let k' := (normalizedFamilies (moduleComplex M.obj N.obj)).map x.op k
  have h : k'.1 p (𝟙 _) = k.1 p x := congrArg (k.1 p) (Category.id_comp x)
  refine Eq.trans ?_ (congrArg (fun c : Family M.obj N.obj p => entry c q s hs') h)
  refine ((enrichedFamily M N).entry_ezFamily k x hs hs').trans ?_
  have h' := (enrichedFamily M N).ezTerm_map (q := q) (s := s) (Normalization.gamma _) k x (𝟙 _)
  rw [Category.id_comp] at h'
  refine h'.symm.trans ?_
  refine (congrArg (fun z => (Normalization.gamma ((restrictNat A).obj M)).i.f q ≫
    (enrichedFamily M N).act k' q s z) (ProductChains.map_id _)).trans ?_
  refine (apply_eval (Preadditive.leftComp _
    ((Normalization.gamma ((restrictNat A).obj M)).i.f q)) _ _).trans ?_
  exact eval_ezChain hs _ _ (fun y hy => (act_enrichedFamily hs' k'.1 k'.2 y).1 hy)
    fun y hy => (act_enrichedFamily hs' k'.1 k'.2 y).2 hy

end Retraction

section Equivalence

variable [HasFiniteCoproducts A] {M N : (nonnegative A).FullSubcategory}

variable (M N) in
/-- The homotopy inverse of the Dold–Kan functor on mapping spaces. It is given by the
Eilenberg–Zilber chains. -/
noncomputable def enrichedInverse : ((nonnegativeΓ₀ A).obj M ⟶[SSet.{v}] (nonnegativeΓ₀ A).obj N) ⟶
    normalizedFamilies (moduleComplex M.obj N.obj) :=
  (mapFamilyEquiv _ _ _ (𝟙 _)).toFamilies

/-- `enrichedInverse` is a left inverse of the Dold–Kan functor on mapping spaces. -/
theorem enrichedMap_enrichedInverse : enrichedMap M N ≫ enrichedInverse M N = 𝟙 _ := by
  refine (MapFamily.toFamilies_map _ _).symm.trans ?_
  refine (congrArg MapFamily.toFamilies ?_).trans toFamilies_enrichedFamily
  exact (congrArg (mapFamilyEquiv _ _ _) (Category.comp_id (enrichedMap M N))).trans
    (Equiv.apply_symm_apply _ _)

/-- The other composite is homotopic to the identity. -/
theorem nonempty_homotopy_enrichedInverse :
    Nonempty (SSet.Homotopy (enrichedInverse M N ≫ enrichedMap M N) (𝟙 _)) := by
  let t := mapFamilyEquiv ((nonnegativeΓ₀ A).obj M) ((restrictNat A).obj N) _ (𝟙 _)
  have h : mapFamilyEquiv _ _ _ (enrichedInverse M N ≫ enrichedMap M N) =
      (enrichedFamily M N).map t.toFamilies :=
    congrArg (MapFamily.map (enrichedInverse M N)) ((mapFamilyEquiv _ _ _).apply_symm_apply _)
  obtain ⟨F, h₀, h₁⟩ := MapFamily.Homotopy.exists_homotopy
    (f := enrichedInverse M N ≫ enrichedMap M N) (g := 𝟙 _)
    (t.homotopyOfCutChain _ fun m k => by rw [h, t.enrichedFamily_map_toFamilies])
  exact ⟨⟨F, h₀, h₁, by
    ext ⟨n⟩ ⟨x, _⟩
    exact x.property.elim⟩⟩

/-- The Dold–Kan functor is a weak homotopy equivalence on mapping spaces. -/
theorem enrichedMap_mem_weakEquivalences :
    HigherToposTheory.simplicialGeometricWeakEquivalences (enrichedMap M N) :=
  HigherToposTheory.simplicialGeometricWeakEquivalences_of_homotopyInverse
    ⟨enrichedInverse M N, ⟨by rw [enrichedMap_enrichedInverse]; exact .refl _⟩,
      nonempty_homotopy_enrichedInverse⟩

end Equivalence

end HigherAlgebra.DoldKan
