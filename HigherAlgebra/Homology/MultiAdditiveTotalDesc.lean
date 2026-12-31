module

public import HigherAlgebra.Homology.MultiAdditiveTotalLift
public import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Maps out of the total complex of a multi-additive functor

Let `T` be the extension of a multi-additive functor `F` to nonnegatively graded chain complexes. A
map out of the term of degree `m` of `T.obj K` is given by a family of maps `g p` out of the values
of `F` on the terms of degrees `p`. The composite of the differential with this map belongs to
another family, `descDifferential F K g`. It is defined without the functor `T`. So chain maps out
of the total complex are families `g m` with `descDifferential F K (g m) p = g (m + 1) p ≫ d`.

The construction `descDifferential` squares to zero. For this we embed `B` into Mathlib's category
`Mat_ B` of matrices, which has the necessary coproducts, and use the total complex there.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u' w

namespace HigherAlgebra.MultiAdditive

variable {J : Type w} [Fintype J] [LinearOrder J] {A : J → Type u} [∀ j, Category.{v} (A j)]
  [∀ j, Preadditive (A j)] {B : Type u'} [Category.{v'} B] [Preadditive B]
  {F : (∀ j, A j) ⥤ B} {T : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex B ℕ}

/-- If a degree is lowered by one, then the sums over the initial segments that contain it are
lowered by one. -/
theorem sum_lt_lowerDegree (p : J → ℕ) {k l : J} (hkl : k < l) (hk : p k ≠ 0) :
    ∑ j with j < l, lowerDegree p k j + 1 = ∑ j with j < l, p j := by
  have h : k ∈ Finset.univ.filter (· < l) := by simpa using hkl
  rw [lowerDegree, Finset.sum_update_of_mem h, Finset.sum_eq_add_sum_sdiff_singleton_of_mem h p]
  omega

/-- If a degree is lowered by one, then the sums over the other initial segments do not change. -/
theorem sum_lt_lowerDegree_of_le (p : J → ℕ) {k l : J} (hkl : l ≤ k) :
    ∑ j with j < l, lowerDegree p k j = ∑ j with j < l, p j :=
  Finset.sum_congr rfl fun _ hj =>
    Function.update_of_ne ((Finset.mem_filter.1 hj).2.trans_le hkl).ne _ _

variable (F) in
/-- The composite of the differential of the total complex with the map that is given by the
family `g`. -/
noncomputable def descDifferential (K : ∀ j, ChainComplex (A j) ℕ) {m : ℕ} {Z : B}
    (g : ∀ q : J → ℕ, ∑ j, q j = m → (F.obj (termFamily K q) ⟶ Z)) (p : J → ℕ) :
    F.obj (termFamily K p) ⟶ Z :=
  ∑ i, if h : ∑ j, lowerDegree p i j = m then
    (-1 : ℤ) ^ (∑ j with j < i, p j) • F.map (partialDifferential K p i) ≫ g (lowerDegree p i) h
  else 0

/-- The definition of `descDifferential`. -/
theorem descDifferential_eq (K : ∀ j, ChainComplex (A j) ℕ) {m : ℕ} {Z : B}
    (g : ∀ q : J → ℕ, ∑ j, q j = m → (F.obj (termFamily K q) ⟶ Z)) (p : J → ℕ) :
    descDifferential F K g p = ∑ i, if h : ∑ j, lowerDegree p i j = m then
      (-1 : ℤ) ^ (∑ j with j < i, p j) • F.map (partialDifferential K p i) ≫ g (lowerDegree p i) h
    else 0 := by
  rfl

/-- The construction `descDifferential` is compatible with maps out of `Z`. -/
theorem descDifferential_comp (K : ∀ j, ChainComplex (A j) ℕ) {m : ℕ} {Z Z' : B}
    (g : ∀ q : J → ℕ, ∑ j, q j = m → (F.obj (termFamily K q) ⟶ Z)) (f : Z ⟶ Z') (p : J → ℕ) :
    descDifferential F K g p ≫ f = descDifferential F K (fun q hq => g q hq ≫ f) p := by
  simp only [descDifferential, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Preadditive.zsmul_comp, Category.assoc]
  · exact zero_comp

namespace TotalComplexData

variable (t : NatTotalComplexData F T) {K : ∀ j, ChainComplex (A j) ℕ}

/-- The map out of a term of the total complex with given restrictions to the summands. -/
noncomputable def desc {m : ℕ} {Z : B}
    (g : ∀ p : J → ℕ, ∑ j, p j = m → (F.obj (termFamily K p) ⟶ Z)) : (T.obj K).X m ⟶ Z :=
  (t.isColimit K m).desc (Cofan.mk Z fun p => g p.1 p.2)

/-- The restrictions of the map `t.desc g` to the summands. -/
@[reassoc (attr := simp)]
theorem ι_desc {m : ℕ} {Z : B} (g : ∀ p : J → ℕ, ∑ j, p j = m → (F.obj (termFamily K p) ⟶ Z))
    (p : J → ℕ) (hp : ∑ j, p j = m) : t.ι K m p hp ≫ t.desc g = g p hp :=
  (t.isColimit K m).fac (Cofan.mk Z fun p : {p : J → ℕ // ∑ j, p j = m} => g p.1 p.2) ⟨⟨p, hp⟩⟩

/-- The composite of a map to the total complex with a map out of it is a sum over all summands. -/
theorem lift_comp_desc {m : ℕ} {Y Z : B}
    (f : ∀ p : J → ℕ, ∑ j, p j = m → (Y ⟶ F.obj (termFamily K p)))
    (g : ∀ p : J → ℕ, ∑ j, p j = m → (F.obj (termFamily K p) ⟶ Z)) :
    t.lift f ≫ t.desc g = ∑ p ∈ (Finset.univ.piAntidiag m).attach,
      f p.1 (Finset.mem_piAntidiag.1 p.2).1 ≫ g p.1 (Finset.mem_piAntidiag.1 p.2).1 := by
  rw [t.lift_eq_sum_attach f (Finset.univ.piAntidiag m) (by simp), Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun p _ => by rw [Category.assoc, ι_desc]

/-- The composite of the differential with the map that is given by a family `g`. -/
@[reassoc]
theorem d_comp_desc {m : ℕ} {Z : B}
    (g : ∀ p : J → ℕ, ∑ j, p j = m → (F.obj (termFamily K p) ⟶ Z)) :
    (T.obj K).d (m + 1) m ≫ t.desc g = t.desc fun p _ => descDifferential F K g p := by
  refine t.hom_ext fun p hp => ?_
  rw [← Category.assoc, t.ι_d, ι_desc, Preadditive.sum_comp, descDifferential]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Preadditive.zsmul_comp, Category.assoc, ι_desc]
  · exact zero_comp

/-- The chain map out of the total complex that is given by a compatible family of maps. -/
noncomputable def descHom {L : ChainComplex B ℕ}
    (g : ∀ (m : ℕ) (p : J → ℕ), ∑ j, p j = m → (F.obj (termFamily K p) ⟶ L.X m))
    (hg : ∀ m p hp, g (m + 1) p hp ≫ L.d (m + 1) m = descDifferential F K (g m) p) :
    T.obj K ⟶ L where
  f m := t.desc (g m)
  comm' := by
    rintro _ m rfl
    refine Eq.trans (t.hom_ext fun p hp => ?_) (t.d_comp_desc (g m)).symm
    rw [ι_desc_assoc, ι_desc, hg]

/-- The terms of the chain map `t.descHom g`. -/
@[simp]
theorem descHom_f {L : ChainComplex B ℕ}
    (g : ∀ (m : ℕ) (p : J → ℕ), ∑ j, p j = m → (F.obj (termFamily K p) ⟶ L.X m))
    (hg : ∀ m p hp, g (m + 1) p hp ≫ L.d (m + 1) m = descDifferential F K (g m) p) (m : ℕ) :
    (t.descHom g hg).f m = t.desc (g m) := by
  rfl

end TotalComplexData

omit [Fintype J] in
/-- The composite of a multi-additive functor with an additive functor is multi-additive. -/
theorem IsMultiAdditive.comp_additive (hF : IsMultiAdditive F) {C : Type*} [Category* C]
    [Preadditive C] (G : B ⥤ C) [G.Additive] : IsMultiAdditive (F ⋙ G) :=
  fun X Y f i g g' => (congrArg G.map (hF X Y f i g g')).trans G.map_add

/-- The construction `descDifferential` is compatible with additive functors on the target. -/
theorem descDifferential_comp_additive {C : Type*} [Category* C] [Preadditive C] (G : B ⥤ C)
    [G.Additive] (K : ∀ j, ChainComplex (A j) ℕ) {m : ℕ} {Z : B}
    (g : ∀ q : J → ℕ, ∑ j, q j = m → (F.obj (termFamily K q) ⟶ Z)) (p : J → ℕ) :
    descDifferential (F ⋙ G) K (fun q hq => G.map (g q hq)) p =
      G.map (descDifferential F K g p) := by
  simp only [descDifferential, Functor.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Functor.map_zsmul, Functor.map_comp, Functor.comp_map]
  · exact (G.map_zero _ _).symm

/-- Every multi-additive functor has a total complex after the embedding of the target into its
category of matrices. -/
theorem exists_natTotalComplexData_mat (hF : IsMultiAdditive F) :
    ∃ T : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex (Mat_ B) ℕ,
      Nonempty (NatTotalComplexData (F ⋙ Mat_.embedding B) T) := by
  have (m : ℕ) : Finite {p : J → ℕ // ∑ j, p j = m} :=
    Set.finite_coe_iff.2 <| (finite_setOf_nonneg_sum_eq (J := J) m).subset
      (t := {p : J → ℕ | ∑ j, p j = m}) fun _ hp => ⟨fun _ => Nat.zero_le _, hp⟩
  have (m : ℕ) : HasCoproductsOfShape {p : J → ℕ // ∑ j, p j = m}
    (Mat_ B) := inferInstance
  exact ⟨total (hF.comp_additive (Mat_.embedding B)) (pow_one _) (pow_add _), ⟨totalData _ _ _⟩⟩

/-- The construction `descDifferential` squares to zero. -/
theorem descDifferential_descDifferential (hF : IsMultiAdditive F)
    (K : ∀ j, ChainComplex (A j) ℕ) {m : ℕ} {Z : B}
    (g : ∀ q : J → ℕ, ∑ j, q j = m → (F.obj (termFamily K q) ⟶ Z)) (p : J → ℕ)
    (hp : ∑ j, p j = m + 2) :
    descDifferential F K (m := m + 1) (fun q _ => descDifferential F K g q) p = 0 := by
  obtain ⟨T, ⟨t⟩⟩ := exists_natTotalComplexData_mat hF
  have h {m : ℕ} (g : ∀ q : J → ℕ, ∑ j, q j = m → (F.obj (termFamily K q) ⟶ Z)) (p : J → ℕ) :=
    descDifferential_comp_additive (Mat_.embedding B) K g p
  refine (Mat_.embedding B).map_injective ?_
  rw [Functor.map_zero, ← h, ← t.ι_desc (K := K) (fun q _ => descDifferential _ K _ q) p hp,
    ← t.d_comp_desc]
  simp only [← h]
  rw [← t.d_comp_desc, HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]

end HigherAlgebra.MultiAdditive
