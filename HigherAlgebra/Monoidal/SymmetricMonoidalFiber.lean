module

public import HigherAlgebra.Fibrations.FiberInclusion
public import HigherAlgebra.Monoidal.OperationPairing

/-!
# Symmetric monoidal structures from coCartesian maps over finite pointed sets

Let `π : E ⥤ Fin∗` be a functor of ordinary categories with coCartesian lifts such that a map in `E`
to an object over `⟨n⟩` is the same as a family of maps to its `n` components
(`IsSymmetricMonoidalFibration`). We construct a symmetric monoidal structure on the fiber `H` of
`π` over `⟨1⟩` (`IsSymmetricMonoidalFibration.exists_symmetricCategory`). The tensor products and
the unit object can be prescribed by coCartesian maps
(`IsSymmetricMonoidalFibration.exists_symmetricCategory_of_tensorData`), and also the tensor product
functor (`IsSymmetricMonoidalFibration.exists_symmetricCategory_of_functor`).

The construction describes the tensor product by operations. A map `a` from `s` to an object of `H`
over a map `f : ⟨n⟩ ⟶ ⟨1⟩` is an operation whose inputs are the components of `s` with `f = 1`. For
two operations `a : s ⟶ x` and `b : s ⟶ y` with disjoint inputs there is an operation
`s ⟶ x ⊗ y`, and it is natural in all variables. The structure `OperationPairing` lists its
properties. For coCartesian `a` and `b` out of the sum of `x` and `y` the operation is coCartesian.
So all maps and all equations between maps out of a tensor product can be found and checked on
operations. In this way the pentagon, the triangle and the hexagons become equations between
operations with four, two and three inputs.
-/

open CategoryTheory MonoidalCategory
open HigherAlgebra.FinitePointed

universe u v₁ v₂ u₁ u₂

namespace HigherAlgebra

variable {E : Type u₁} [Category.{v₁} E] {H : Type u₂} [Category.{v₂} H]

/-! ### CoCartesian maps -/

section

variable {π : E ⥤ FinitePointed.{u}} {s t w : E} {M N K : FinitePointed.{u}}

/-- The map `k` is coCartesian over its image in the base. -/
private abbrev Cc (π : E ⥤ FinitePointed.{u}) {s t : E} (k : s ⟶ t) : Prop :=
  π.IsStronglyCocartesian (π.map k) k

private theorem cc_iff {f : M ⟶ N} {k : s ⟶ t} (h : π.IsHomLift f k) :
    Cc π k ↔ π.IsStronglyCocartesian f k := by
  obtain rfl := IsHomLift.domain_eq π f k
  obtain rfl := IsHomLift.codomain_eq π f k
  rw [IsHomLift.eq_of_isHomLift π f k]

private theorem lift_unique {f g : M ⟶ N} {k : s ⟶ t} (hf : π.IsHomLift f k)
    (hg : π.IsHomLift g k) : f = g := by
  obtain rfl := IsHomLift.domain_eq π f k
  obtain rfl := IsHomLift.codomain_eq π f k
  rw [IsHomLift.eq_of_isHomLift π f k, IsHomLift.eq_of_isHomLift π g k]

private theorem lift_comp {f : M ⟶ N} {g : N ⟶ K} {k : s ⟶ t} {l : t ⟶ w}
    (hk : π.IsHomLift f k) (hl : π.IsHomLift g l) : π.IsHomLift (f ≫ g) (k ≫ l) :=
  inferInstance

private theorem lift_id {k : s ⟶ t} (h : π.obj t = N) (hk : π.IsHomLift (𝟙 (π.obj t)) k) :
    π.IsHomLift (𝟙 N) k := by
  subst h
  exact hk

private theorem Cc.comp {k : s ⟶ t} {l : t ⟶ w} (hk : Cc π k) (hl : Cc π l) : Cc π (k ≫ l) := by
  rw [Cc, π.map_comp]
  infer_instance

private theorem Cc.of_comp {k : s ⟶ t} {l : t ⟶ w} (hk : Cc π k) (h : Cc π (k ≫ l)) :
    Cc π l := by
  rw [Cc, π.map_comp] at h
  exact Functor.IsStronglyCocartesian.of_comp π (f := π.map k) (φ := k)

private theorem cc_of_isIso (k : s ⟶ t) [IsIso k] : Cc π k :=
  Functor.IsStronglyCocartesian.of_isIso π _ k

/-- Factorization of a map through a coCartesian map. -/
private theorem Cc.fac {f : M ⟶ N} {g : N ⟶ K} {k : s ⟶ t} (hk : Cc π k) (h : π.IsHomLift f k)
    {a : s ⟶ w} (ha : π.IsHomLift (f ≫ g) a) : ∃ b : t ⟶ w, π.IsHomLift g b ∧ k ≫ b = a := by
  have := (cc_iff h).1 hk
  exact ⟨Functor.IsStronglyCocartesian.map π f k rfl a,
    Functor.IsStronglyCocartesian.map_isHomLift π f k rfl a,
    Functor.IsStronglyCocartesian.fac π f k rfl a⟩

end

/-! ### Operations -/

/-- The assumptions and the data of the construction. -/
private structure Setup (π : E ⥤ FinitePointed.{u}) (U : H ⥤ E) (t : H → H → H) (o : H) where
  fib : IsSymmetricMonoidalFibration π
  inc : IsFiberInclusion π (FinitePointed.obj 1) U
  data : TensorData π U t o

namespace Setup

variable {π : E ⥤ FinitePointed.{u}} {U : H ⥤ E} {t : H → H → H} {o : H} (A : Setup π U t o)

include A

/-- Two maps with the same source and disjoint images in the base. -/
private abbrev Dj (_ : Setup π U t o) {s : E} {x y : H} (a : s ⟶ U.obj x)
    (b : s ⟶ U.obj y) : Prop :=
  AreDisjoint (π.map a) (π.map b)

private theorem obj_eq (x : H) : π.obj (U.obj x) = FinitePointed.obj 1 :=
  have := A.inc.isHomLift_map (𝟙 x)
  IsHomLift.domain_eq π (𝟙 (FinitePointed.obj 1)) (U.map (𝟙 x))

/-- Every map to an object of the fiber lies over a map to `⟨1⟩`. -/
private theorem exists_lift {s : E} {x : H} (a : s ⟶ U.obj x) :
    ∃ f : π.obj s ⟶ FinitePointed.obj 1, π.IsHomLift f a :=
  ⟨π.map a ≫ eqToHom (A.obj_eq x), inferInstance⟩

private theorem Dj.comp {s t : E} {x y : H} {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} (h : A.Dj a b)
    (k : t ⟶ s) : A.Dj (k ≫ a) (k ≫ b) := by
  rw [Dj, π.map_comp, π.map_comp]
  exact h.precomp _

private theorem Dj.map {s : E} {x y x' y' : H} {a : s ⟶ U.obj x} {b : s ⟶ U.obj y}
    (h : A.Dj a b) (φ : x ⟶ x') (ψ : y ⟶ y') : A.Dj (a ≫ U.map φ) (b ≫ U.map ψ) := by
  rw [Dj, π.map_comp, π.map_comp]
  exact h.postcomp _ _

private theorem lift_map {s : E} {x x' : H} {N : FinitePointed.{u}} {f : N ⟶ FinitePointed.obj 1}
    {a : s ⟶ U.obj x} (h : π.IsHomLift f a) (φ : x ⟶ x') : π.IsHomLift f (a ≫ U.map φ) := by
  simpa using lift_comp h (A.inc.isHomLift_map φ)

/-- Maps in the fiber out of the target of a coCartesian map. -/
private theorem desc {s : E} {x y : H} {N : FinitePointed.{u}} {f : N ⟶ FinitePointed.obj 1}
    {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} (hc : Cc π a) (ha : π.IsHomLift f a)
    (hb : π.IsHomLift f b) : ∃ φ : x ⟶ y, a ≫ U.map φ = b := by
  obtain ⟨k, hk, h⟩ := hc.fac ha (g := 𝟙 _) (by simpa using hb)
  obtain ⟨φ, rfl, -⟩ := A.inc.existsUnique_map_eq k hk
  exact ⟨φ, h⟩

private theorem cancel {s : E} {x y : H} {a : s ⟶ U.obj x} (hc : Cc π a) {φ ψ : x ⟶ y}
    (h : a ≫ U.map φ = a ≫ U.map ψ) : φ = ψ := by
  obtain ⟨f, hf⟩ := A.exists_lift a
  have := (cc_iff hf).1 hc
  have h₁ := A.inc.isHomLift_map φ
  have h₂ := A.inc.isHomLift_map ψ
  exact (A.inc.existsUnique_map_eq _ h₁).unique rfl
    (Functor.IsStronglyCocartesian.ext π f a (𝟙 (FinitePointed.obj 1)) h).symm

/-! ### Families of operations with disjoint inputs -/

/-- The maps `e i` exhibit `y` as the sum of the objects `z i`. -/
private structure IsSum (_ : Setup π U t o) {n : ℕ} {z : Fin n → H} {y : E}
    (e : ∀ i, y ⟶ U.obj (z i)) : Prop where
  over : π.obj y = FinitePointed.obj n
  cocart (i) : π.IsStronglyCocartesian (ρ (FinitePointed.obj n) ⟨i⟩) (e i)

private theorem exists_isSum {n : ℕ} (z : Fin n → H) :
    ∃ (y : E) (e : ∀ i, y ⟶ U.obj (z i)), A.IsSum e := by
  obtain ⟨y, e, hy, he⟩ := A.fib.exists_family (FinitePointed.obj n) (fun i ↦ U.obj (z i.down))
    fun i ↦ A.obj_eq _
  exact ⟨y, fun i ↦ e ⟨i⟩, hy, fun i ↦ he ⟨i⟩⟩

namespace IsSum

variable {A} {n : ℕ} {z : Fin n → H} {y : E} {e : ∀ i, y ⟶ U.obj (z i)} (h : A.IsSum e)

include h

private theorem lift (i) : π.IsHomLift (ρ (FinitePointed.obj n) ⟨i⟩) (e i) :=
  (h.cocart i).toIsHomLift

private theorem cc (i) : Cc π (e i) :=
  (cc_iff (h.lift i)).2 (h.cocart i)

private theorem disjoint {i j : Fin n} (hij : i ≠ j) : A.Dj (e i) (e j) :=
  (areDisjoint_map_iff (h.lift i) (h.lift j)).2 (areDisjoint_ρ fun h ↦ hij (congrArg ULift.down h))

/-- A map to a sum is determined by its components. -/
private theorem hom_ext {s : E} {k l : s ⟶ y} (H : ∀ i, k ≫ e i = l ≫ e i) : k = l := by
  obtain ⟨f, hf⟩ : ∃ f : π.obj s ⟶ FinitePointed.obj n, π.IsHomLift f k :=
    ⟨π.map k ≫ eqToHom h.over, inferInstance⟩
  obtain ⟨g, hg⟩ : ∃ g : π.obj s ⟶ FinitePointed.obj n, π.IsHomLift g l :=
    ⟨π.map l ≫ eqToHom h.over, inferInstance⟩
  obtain rfl : f = g := hom_ext_ρ fun i ↦ lift_unique (lift_comp hf (h.lift i.down))
    (by rw [H]; exact lift_comp hg (h.lift i.down))
  exact (A.fib.existsUnique_hom (fun i ↦ e i.down) h.over (fun i ↦ h.cocart i.down) f _
    fun i ↦ lift_comp hf (h.lift i.down)).unique ⟨hf, fun _ ↦ rfl⟩ ⟨hg, fun i ↦ (H i.down).symm⟩

/-- A family of maps with disjoint images is a map to the sum. -/
private theorem exists_hom {s : E} (w : ∀ i, s ⟶ U.obj (z i))
    (hw : ∀ i j, i ≠ j → A.Dj (w i) (w j)) : ∃ k : s ⟶ y, ∀ i, k ≫ e i = w i := by
  choose f hf using fun i ↦ A.exists_lift (w i)
  obtain ⟨t, ht⟩ := exists_forall_comp_ρ_eq (fun i : ULift.{u} (Fin n) ↦ f i.down) fun i j hij ↦
    (areDisjoint_map_iff (hf _) (hf _)).1 (hw _ _ fun h ↦ hij (ULift.down_injective h))
  obtain ⟨k, hk, -⟩ := A.fib.existsUnique_hom (fun i ↦ e i.down) h.over (fun i ↦ h.cocart i.down)
    t (fun i ↦ w i.down) fun i ↦ (ht i).symm ▸ hf i.down
  exact ⟨k, fun i ↦ hk.2 ⟨i⟩⟩

/-- A map to a sum is coCartesian if its components are. -/
private theorem cc_of_forall {s : E} (a : s ⟶ y) (ha : ∀ i, Cc π (a ≫ e i)) : Cc π a := by
  obtain ⟨t, c, hc⟩ := A.fib.exists_lift s (π.map a)
  have hc' := (cc_iff hc.toIsHomLift).2 hc
  obtain ⟨k, hk, rfl⟩ := hc'.fac (g := 𝟙 _) hc.toIsHomLift (a := a) (by simp)
  have hk' : A.IsSum fun i ↦ k ≫ e i := by
    have ho : π.obj t = FinitePointed.obj n := (IsHomLift.domain_eq π (𝟙 (π.obj y)) k).trans h.over
    refine ⟨ho, fun i ↦ (cc_iff ?_).1 (hc'.of_comp (by simpa using ha i))⟩
    simpa using lift_comp (lift_id h.over hk) (h.lift i)
  obtain ⟨l, hl⟩ := hk'.exists_hom e fun i j hij ↦ h.disjoint hij
  have : IsIso k := ⟨l, hk'.hom_ext fun i ↦ by rw [Category.assoc, hl, Category.id_comp],
    h.hom_ext fun i ↦ by rw [Category.assoc, hl, Category.id_comp]⟩
  exact hc'.comp (cc_of_isIso k)

end IsSum

/-! ### The pairing -/

/-- The tensor product of two objects of the fiber. -/
private abbrev T (_ : Setup π U t o) (x y : H) : H := t x y

private abbrev P (x y : H) : E := A.data.sum x y

private abbrev p (x y : H) : A.P x y ⟶ U.obj x := A.data.fst x y

private abbrev q (x y : H) : A.P x y ⟶ U.obj y := A.data.snd x y

/-- The coCartesian map from the sum of two objects to the tensor product. -/
private abbrev c (x y : H) : A.P x y ⟶ U.obj (A.T x y) := A.data.mul x y

/-- The two projections as a family. -/
private def e (x y : H) : ∀ i, A.P x y ⟶ U.obj (![x, y] i) :=
  Fin.cons (A.p x y) (Fin.cons (A.q x y) finZeroElim)

private theorem isSum_e (x y : H) : A.IsSum (A.e x y) where
  over := have := A.data.isStronglyCocartesian_fst x y
    IsHomLift.domain_eq π (ρ (FinitePointed.obj 2) ⟨(0 : Fin 2)⟩) (A.p x y)
  cocart := Fin.forall_fin_two.2
    ⟨A.data.isStronglyCocartesian_fst x y, A.data.isStronglyCocartesian_snd x y⟩

private theorem lift_c (x y : H) : π.IsHomLift (allToOne (FinitePointed.obj 2)) (A.c x y) :=
  (A.data.isStronglyCocartesian_mul x y).toIsHomLift

private theorem cc_c (x y : H) : Cc π (A.c x y) :=
  (cc_iff (A.lift_c x y)).2 (A.data.isStronglyCocartesian_mul x y)

variable {A} {s : E} {x y z w : H}

private theorem exists_factor {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} (h : A.Dj a b) :
    ∃ k, k ≫ A.p x y = a ∧ k ≫ A.q x y = b := by
  obtain ⟨k, hk⟩ := (A.isSum_e x y).exists_hom (Fin.cons a (Fin.cons b finZeroElim))
    fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, h, h.symm, (hij rfl).elim]
  exact ⟨k, hk 0, hk 1⟩

/-- The pairing of two maps with disjoint images. -/
private noncomputable def m (a : s ⟶ U.obj x) (b : s ⟶ U.obj y) (h : A.Dj a b) :
    s ⟶ U.obj (A.T x y) :=
  (exists_factor h).choose ≫ A.c x y

private theorem m_eq {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} (h : A.Dj a b) {k : s ⟶ A.P x y}
    (h₁ : k ≫ A.p x y = a) (h₂ : k ≫ A.q x y = b) : m a b h = k ≫ A.c x y := by
  refine congrArg (· ≫ _) ((A.isSum_e x y).hom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  exacts [(exists_factor h).choose_spec.1.trans h₁.symm,
    (exists_factor h).choose_spec.2.trans h₂.symm]

private theorem lift_m {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} (h : A.Dj a b) {N : FinitePointed.{u}}
    {f g : N ⟶ FinitePointed.obj 1} (ha : π.IsHomLift f a) (hb : π.IsHomLift g b) :
    π.IsHomLift (join f g) (m a b h) := by
  obtain rfl := IsHomLift.domain_eq π f a
  obtain ⟨k, h₁, h₂⟩ := exists_factor h
  have hk : π.IsHomLift (π.map k ≫ eqToHom (A.isSum_e x y).over) k := inferInstance
  have e₁ := lift_unique (lift_comp hk ((A.isSum_e x y).lift 0)) (g := f) (h₁ ▸ ha)
  have e₂ := lift_unique (lift_comp hk ((A.isSum_e x y).lift 1)) (g := g) (h₂ ▸ hb)
  rw [m_eq h h₁ h₂, ← e₁, ← e₂, ← comp_allToOne_eq_join]
  exact lift_comp hk (A.lift_c x y)

private theorem cc_m {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} (h : A.Dj a b) (ha : Cc π a)
    (hb : Cc π b) : Cc π (m a b h) := by
  obtain ⟨k, rfl, rfl⟩ := exists_factor h
  rw [m_eq h rfl rfl]
  exact ((A.isSum_e x y).cc_of_forall k (Fin.forall_fin_two.2 ⟨ha, hb⟩)).comp (A.cc_c x y)

private theorem comp_m {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} (h : A.Dj a b) {t : E} (k : t ⟶ s) :
    k ≫ m a b h = m (k ≫ a) (k ≫ b) (h.comp A k) := by
  obtain ⟨l, rfl, rfl⟩ := exists_factor h
  rw [m_eq h rfl rfl, m_eq (h.comp A k) (k := k ≫ l) (Category.assoc _ _ _)
    (Category.assoc _ _ _), Category.assoc]

private theorem Dj.m_left {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} {c : s ⟶ U.obj z} (h : A.Dj a b)
    (h₁ : A.Dj a c) (h₂ : A.Dj b c) : A.Dj (m a b h) c := by
  obtain ⟨f, hf⟩ := A.exists_lift a
  obtain ⟨g, hg⟩ := A.exists_lift b
  obtain ⟨k, hk⟩ := A.exists_lift c
  exact (areDisjoint_map_iff (lift_m h hf hg) hk).2
    (((areDisjoint_map_iff hf hk).1 h₁).join_left ((areDisjoint_map_iff hg hk).1 h₂))

private theorem Dj.m_right {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} {c : s ⟶ U.obj z} (h : A.Dj a b)
    (h₁ : A.Dj a c) (h₂ : A.Dj b c) : A.Dj a (m b c h₂) :=
  (Dj.m_left h₂ h.symm h₁.symm).symm

private theorem Dj.of_m_left {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} {c : s ⟶ U.obj z} (h : A.Dj a b)
    (H : A.Dj (m a b h) c) : A.Dj a c := by
  obtain ⟨f, hf⟩ := A.exists_lift a
  obtain ⟨g, hg⟩ := A.exists_lift b
  obtain ⟨k, hk⟩ := A.exists_lift c
  exact (areDisjoint_map_iff hf hk).2 ((areDisjoint_map_iff (lift_m h hf hg) hk).1 H).of_join_left

/-! ### The unit -/

variable (A) in
/-- The object over `⟨0⟩` is terminal, and all maps to it are coCartesian. -/
private theorem exists_toEmpty (s : E) : ∃ k : s ⟶ A.data.empty, Cc π k ∧ ∀ l, l = k := by
  have := A.data.isStronglyCocartesian_one
  have h : A.IsSum (n := 0) (z := finZeroElim) (y := A.data.empty) finZeroElim :=
    ⟨IsHomLift.domain_eq π (collapse (FinitePointed.obj 0)) A.data.one, finZeroElim⟩
  obtain ⟨k, -⟩ := h.exists_hom (s := s) finZeroElim finZeroElim
  exact ⟨k, h.cc_of_forall k finZeroElim, fun l ↦ h.hom_ext finZeroElim⟩

/-- The unit object. -/
private abbrev O (_ : Setup π U t o) : H := o

variable (A) in
/-- The map to the unit object without inputs. -/
private noncomputable def η (s : E) : s ⟶ U.obj A.O :=
  (A.exists_toEmpty s).choose ≫ A.data.one

variable (A) in
private theorem cc_η (s : E) : Cc π (A.η s) :=
  (A.exists_toEmpty s).choose_spec.1.comp ((cc_iff A.data.isStronglyCocartesian_one.toIsHomLift).2
    A.data.isStronglyCocartesian_one)

variable (A) in
private theorem comp_η {s t : E} (k : t ⟶ s) : k ≫ A.η s = A.η t :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((A.exists_toEmpty t).choose_spec.2 _))

variable (A) in
private theorem lift_η (s : E) : π.IsHomLift (collapse (π.obj s)) (A.η s) := by
  have h := A.data.isStronglyCocartesian_one.toIsHomLift
  have hz := IsHomLift.domain_eq π (collapse (FinitePointed.obj 0)) A.data.one
  exact lift_comp (f := π.map (A.exists_toEmpty s).choose ≫ eqToHom hz) (g := collapse _)
    inferInstance h

private theorem disjoint_η (a : s ⟶ U.obj x) : A.Dj (A.η s) a :=
  (areDisjoint_map_iff (A.lift_η s) (.map a)).2 (areDisjoint_collapse _)

/-! ### The structure maps -/

private theorem exists_map {x' y' : H} (φ : x ⟶ x') (ψ : y ⟶ y') : ∃ θ : A.T x y ⟶ A.T x' y',
    ∀ (s : E) (a : s ⟶ U.obj x) (b : s ⟶ U.obj y) (h : A.Dj a b),
      m a b h ≫ U.map θ = m (a ≫ U.map φ) (b ≫ U.map ψ) (h.map A φ ψ) := by
  have h := A.isSum_e x y
  have d : A.Dj (A.p x y) (A.q x y) := h.disjoint (i := 0) (j := 1) (by decide)
  obtain ⟨θ, hθ⟩ := A.desc (cc_m d (h.cc 0) (h.cc 1)) (lift_m d (h.lift 0) (h.lift 1))
    (lift_m (d.map A φ ψ) (A.lift_map (h.lift 0) φ) (A.lift_map (h.lift 1) ψ))
  refine ⟨θ, fun s a b hab ↦ ?_⟩
  obtain ⟨k, rfl, rfl⟩ := exists_factor hab
  rw [← comp_m d, Category.assoc, hθ, comp_m]
  simp only [Category.assoc]

private theorem exists_braiding (x y : H) : ∃ θ : A.T x y ⟶ A.T y x,
    ∀ (s : E) (a : s ⟶ U.obj x) (b : s ⟶ U.obj y) (h : A.Dj a b),
      m a b h ≫ U.map θ = m b a h.symm := by
  have h := A.isSum_e x y
  have d : A.Dj (A.p x y) (A.q x y) := h.disjoint (i := 0) (j := 1) (by decide)
  obtain ⟨θ, hθ⟩ := A.desc (cc_m d (h.cc 0) (h.cc 1)) (lift_m d (h.lift 0) (h.lift 1))
    (b := m (A := A) _ _ d.symm) (by
      rw [join_comm (areDisjoint_ρ fun h ↦ by simpa using congrArg ULift.down h)]
      exact lift_m (A := A) d.symm (h.lift 1) (h.lift 0))
  refine ⟨θ, fun s a b hab ↦ ?_⟩
  obtain ⟨k, rfl, rfl⟩ := exists_factor hab
  rw [← comp_m d, Category.assoc, hθ, comp_m]

variable (A) in
/-- A universal triple of operations with disjoint inputs. -/
private theorem exists_triple (x y z : H) : ∃ (s : E) (a : s ⟶ U.obj x)
    (b : s ⟶ U.obj y) (c : s ⟶ U.obj z), (Cc π a ∧ Cc π b ∧ Cc π c) ∧
      (A.Dj a b ∧ A.Dj a c ∧ A.Dj b c) ∧ ∀ (s' : E) (a' : s' ⟶ U.obj x) (b' : s' ⟶ U.obj y)
        (c' : s' ⟶ U.obj z), A.Dj a' b' → A.Dj a' c' → A.Dj b' c' →
          ∃ k, k ≫ a = a' ∧ k ≫ b = b' ∧ k ≫ c = c' := by
  obtain ⟨s, e, h⟩ := A.exists_isSum ![x, y, z]
  refine ⟨s, e 0, e 1, e 2, ⟨h.cc 0, h.cc 1, h.cc 2⟩, ⟨h.disjoint (i := 0) (j := 1) (by decide),
    h.disjoint (i := 0) (j := 2) (by decide), h.disjoint (i := 1) (j := 2) (by decide)⟩,
    fun s' a b c d₁ d₂ d₃ ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.exists_hom (Fin.cons a (Fin.cons b (Fin.cons c finZeroElim)))
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, d₁, d₂, d₁.symm, (hij rfl).elim, d₃, d₂.symm, d₃.symm,
        (hij rfl).elim]
  exact ⟨k, hk 0, hk 1, hk 2⟩

private theorem exists_associator (x y z : H) : ∃ (θ : A.T (A.T x y) z ⟶ A.T x (A.T y z))
    (θ' : A.T x (A.T y z) ⟶ A.T (A.T x y) z), ∀ (s : E) (a : s ⟶ U.obj x) (b : s ⟶ U.obj y)
      (c : s ⟶ U.obj z) (h : A.Dj a b) (h₁ : A.Dj a c) (h₂ : A.Dj b c),
      m (m a b h) c (h.m_left h₁ h₂) ≫ U.map θ = m a (m b c h₂) (h.m_right h₁ h₂) ∧
        m a (m b c h₂) (h.m_right h₁ h₂) ≫ U.map θ' = m (m a b h) c (h.m_left h₁ h₂) := by
  obtain ⟨s, a, b, c, ⟨ha, hb, hc⟩, ⟨h₁, h₂, h₃⟩, hu⟩ := A.exists_triple x y z
  obtain ⟨f, hf⟩ := A.exists_lift a
  obtain ⟨g, hg⟩ := A.exists_lift b
  obtain ⟨k, hk⟩ := A.exists_lift c
  have l₁ := lift_m (h₁.m_left h₂ h₃) (lift_m h₁ hf hg) hk
  have l₂ := lift_m (h₁.m_right h₂ h₃) hf (lift_m h₃ hg hk)
  rw [join_assoc] at l₁
  obtain ⟨θ, hθ⟩ := A.desc (cc_m _ (cc_m _ ha hb) hc) l₁ l₂
  obtain ⟨θ', hθ'⟩ := A.desc (cc_m _ ha (cc_m _ hb hc)) l₂ l₁
  refine ⟨θ, θ', fun s' a' b' c' d₁ d₂ d₃ ↦ ?_⟩
  obtain ⟨k, rfl, rfl, rfl⟩ := hu s' a' b' c' d₁ d₂ d₃
  have e₁ := congrArg (k ≫ ·) hθ
  have e₂ := congrArg (k ≫ ·) hθ'
  simp only [← Category.assoc, comp_m] at e₁ e₂
  exact ⟨e₁, e₂⟩

private theorem exists_leftUnitor (x : H) : ∃ (θ : A.T A.O x ⟶ x) (θ' : x ⟶ A.T A.O x),
    ∀ (s : E) (a : s ⟶ U.obj x), m (A.η s) a (disjoint_η a) ≫ U.map θ = a ∧
      a ≫ U.map θ' = m (A.η s) a (disjoint_η a) := by
  obtain ⟨f, hf⟩ := A.exists_lift (𝟙 (U.obj x))
  have l := lift_m (disjoint_η (𝟙 (U.obj x))) (A.lift_η _) hf
  rw [collapse_join] at l
  obtain ⟨θ, h⟩ := A.desc (cc_m _ (A.cc_η _) (cc_of_isIso (𝟙 (U.obj x)))) l hf
  obtain ⟨θ', h'⟩ := A.desc (cc_of_isIso (𝟙 (U.obj x))) hf l
  refine ⟨θ, θ', fun s a ↦ ?_⟩
  have e₁ := congrArg (a ≫ ·) h
  have e₂ := congrArg (a ≫ ·) h'
  simp only [← Category.assoc, comp_m, comp_η, Category.comp_id] at e₁ e₂
  exact ⟨e₁, e₂⟩

private theorem exists_rightUnitor (x : H) : ∃ (θ : A.T x A.O ⟶ x) (θ' : x ⟶ A.T x A.O),
    ∀ (s : E) (a : s ⟶ U.obj x), m a (A.η s) (disjoint_η a).symm ≫ U.map θ = a ∧
      a ≫ U.map θ' = m a (A.η s) (disjoint_η a).symm := by
  obtain ⟨f, hf⟩ := A.exists_lift (𝟙 (U.obj x))
  have l := lift_m (A := A) (disjoint_η (𝟙 (U.obj x))).symm hf (A.lift_η _)
  rw [join_collapse] at l
  obtain ⟨θ, h⟩ := A.desc (cc_m _ (cc_of_isIso (𝟙 (U.obj x))) (A.cc_η _)) l hf
  obtain ⟨θ', h'⟩ := A.desc (cc_of_isIso (𝟙 (U.obj x))) hf l
  refine ⟨θ, θ', fun s a ↦ ?_⟩
  have e₁ := congrArg (a ≫ ·) h
  have e₂ := congrArg (a ≫ ·) h'
  simp only [← Category.assoc, comp_m, comp_η, Category.comp_id] at e₁ e₂
  exact ⟨e₁, e₂⟩

private noncomputable def tm {x' y' : H} (φ : x ⟶ x') (ψ : y ⟶ y') : A.T x y ⟶ A.T x' y' :=
  (exists_map φ ψ).choose

private theorem m_tm {x' y' : H} (φ : x ⟶ x') (ψ : y ⟶ y') {a : s ⟶ U.obj x} {b : s ⟶ U.obj y}
    (h : A.Dj a b) :
    m a b h ≫ U.map (tm φ ψ) = m (a ≫ U.map φ) (b ≫ U.map ψ) (h.map A φ ψ) :=
  (exists_map φ ψ).choose_spec s a b h

variable (A) in
private noncomputable def br (x y : H) : A.T x y ⟶ A.T y x := (exists_braiding x y).choose

private theorem m_br {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} (h : A.Dj a b) :
    m a b h ≫ U.map (A.br x y) = m b a h.symm :=
  (exists_braiding x y).choose_spec s a b h

variable (A) in
private noncomputable def as (x y z : H) : A.T (A.T x y) z ⟶ A.T x (A.T y z) :=
  (exists_associator x y z).choose

variable (A) in
private noncomputable def as' (x y z : H) : A.T x (A.T y z) ⟶ A.T (A.T x y) z :=
  (exists_associator x y z).choose_spec.choose

private theorem m_as {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} {c : s ⟶ U.obj z} (h : A.Dj a b)
    (h₁ : A.Dj a c) (h₂ : A.Dj b c) : m (m a b h) c (h.m_left h₁ h₂) ≫ U.map (A.as x y z) =
      m a (m b c h₂) (h.m_right h₁ h₂) :=
  ((exists_associator x y z).choose_spec.choose_spec s a b c h h₁ h₂).1

private theorem m_as' {a : s ⟶ U.obj x} {b : s ⟶ U.obj y} {c : s ⟶ U.obj z} (h : A.Dj a b)
    (h₁ : A.Dj a c) (h₂ : A.Dj b c) : m a (m b c h₂) (h.m_right h₁ h₂) ≫ U.map (A.as' x y z) =
      m (m a b h) c (h.m_left h₁ h₂) :=
  ((exists_associator x y z).choose_spec.choose_spec s a b c h h₁ h₂).2

variable (A) in
private noncomputable def lu (x : H) : A.T A.O x ⟶ x := (exists_leftUnitor x).choose

variable (A) in
private noncomputable def lu' (x : H) : x ⟶ A.T A.O x :=
  (exists_leftUnitor x).choose_spec.choose

private theorem m_lu (a : s ⟶ U.obj x) (h : A.Dj (A.η s) a) :
    m (A.η s) a h ≫ U.map (A.lu x) = a :=
  ((exists_leftUnitor x).choose_spec.choose_spec s a).1

private theorem m_lu' (a : s ⟶ U.obj x) : a ≫ U.map (A.lu' x) = m (A.η s) a (disjoint_η a) :=
  ((exists_leftUnitor x).choose_spec.choose_spec s a).2

variable (A) in
private noncomputable def ru (x : H) : A.T x A.O ⟶ x := (exists_rightUnitor x).choose

variable (A) in
private noncomputable def ru' (x : H) : x ⟶ A.T x A.O :=
  (exists_rightUnitor x).choose_spec.choose

private theorem m_ru (a : s ⟶ U.obj x) (h : A.Dj a (A.η s)) :
    m a (A.η s) h ≫ U.map (A.ru x) = a :=
  ((exists_rightUnitor x).choose_spec.choose_spec s a).1

private theorem m_ru' (a : s ⟶ U.obj x) :
    a ≫ U.map (A.ru' x) = m a (A.η s) (disjoint_η a).symm :=
  ((exists_rightUnitor x).choose_spec.choose_spec s a).2

/-! ### Equations between maps out of a tensor product -/

variable (A) in
/-- A pair of coCartesian operations with disjoint inputs. -/
private theorem exists_pair (x y : H) : ∃ (s : E) (a : s ⟶ U.obj x) (b : s ⟶ U.obj y),
    Cc π a ∧ Cc π b ∧ A.Dj a b :=
  have h := A.isSum_e x y
  ⟨_, A.p x y, A.q x y, h.cc 0, h.cc 1, h.disjoint (i := 0) (j := 1) (by decide)⟩

private theorem ext_two {v : H} {φ ψ : A.T x y ⟶ v}
    (H : ∀ (s : E) (a : s ⟶ U.obj x) (b : s ⟶ U.obj y) (h : A.Dj a b),
      m a b h ≫ U.map φ = m a b h ≫ U.map ψ) : φ = ψ := by
  obtain ⟨s, a, b, ha, hb, h⟩ := A.exists_pair x y
  exact A.cancel (cc_m h ha hb) (H s a b h)

private theorem ext_three {v : H} {φ ψ : A.T (A.T x y) z ⟶ v}
    (H : ∀ (s : E) (a : s ⟶ U.obj x) (b : s ⟶ U.obj y) (c : s ⟶ U.obj z) (h : A.Dj a b)
      (h₁ : A.Dj a c) (h₂ : A.Dj b c), m (m a b h) c (h.m_left h₁ h₂) ≫ U.map φ =
        m (m a b h) c (h.m_left h₁ h₂) ≫ U.map ψ) : φ = ψ := by
  obtain ⟨s, a, b, c, ⟨ha, hb, hc⟩, ⟨h₁, h₂, h₃⟩, -⟩ := A.exists_triple x y z
  exact A.cancel (cc_m _ (cc_m _ ha hb) hc) (H s a b c h₁ h₂ h₃)

private theorem ext_three' {v : H} {φ ψ : A.T x (A.T y z) ⟶ v}
    (H : ∀ (s : E) (a : s ⟶ U.obj x) (b : s ⟶ U.obj y) (c : s ⟶ U.obj z) (h : A.Dj a b)
      (h₁ : A.Dj a c) (h₂ : A.Dj b c), m a (m b c h₂) (h.m_right h₁ h₂) ≫ U.map φ =
        m a (m b c h₂) (h.m_right h₁ h₂) ≫ U.map ψ) : φ = ψ := by
  obtain ⟨s, a, b, c, ⟨ha, hb, hc⟩, ⟨h₁, h₂, h₃⟩, -⟩ := A.exists_triple x y z
  exact A.cancel (cc_m _ ha (cc_m _ hb hc)) (H s a b c h₁ h₂ h₃)

private theorem ext_four {v : H} {φ ψ : A.T (A.T (A.T x y) z) w ⟶ v}
    (H : ∀ (s : E) (a : s ⟶ U.obj x) (b : s ⟶ U.obj y) (c : s ⟶ U.obj z) (d : s ⟶ U.obj w)
      (h₁ : A.Dj a b) (h₂ : A.Dj a c) (h₃ : A.Dj a d) (h₄ : A.Dj b c) (h₅ : A.Dj b d)
      (h₆ : A.Dj c d),
      m (m (m a b h₁) c (h₁.m_left h₂ h₄)) d ((h₁.m_left h₂ h₄).m_left (h₁.m_left h₃ h₅) h₆) ≫
        U.map φ = m (m (m a b h₁) c (h₁.m_left h₂ h₄)) d
          ((h₁.m_left h₂ h₄).m_left (h₁.m_left h₃ h₅) h₆) ≫ U.map ψ) : φ = ψ := by
  obtain ⟨s, e, h⟩ := A.exists_isSum ![x, y, z, w]
  exact A.cancel (cc_m _ (cc_m _ (cc_m _ (h.cc 0) (h.cc 1)) (h.cc 2)) (h.cc 3))
    (H s (e 0) (e 1) (e 2) (e 3) (h.disjoint (i := 0) (j := 1) (by decide))
      (h.disjoint (i := 0) (j := 2) (by decide)) (h.disjoint (i := 0) (j := 3) (by decide))
      (h.disjoint (i := 1) (j := 2) (by decide)) (h.disjoint (i := 1) (j := 3) (by decide))
      (h.disjoint (i := 2) (j := 3) (by decide)))

/-! ### The symmetric monoidal structure -/

variable (A) in
/-- The monoidal structure on the fiber. -/
@[reducible] private noncomputable def monoidalCategory : MonoidalCategory H where
  tensorObj := A.T
  whiskerLeft x _ _ φ := tm (𝟙 x) φ
  whiskerRight φ x := tm φ (𝟙 x)
  tensorHom := tm
  tensorUnit := A.O
  associator x y z := ⟨A.as x y z, A.as' x y z,
    ext_three fun s a b c h h₁ h₂ ↦ by
      rw [U.map_comp, ← Category.assoc, m_as h h₁ h₂, m_as' h h₁ h₂, U.map_id, Category.comp_id],
    ext_three' fun s a b c h h₁ h₂ ↦ by
      rw [U.map_comp, ← Category.assoc, m_as' h h₁ h₂, m_as h h₁ h₂, U.map_id, Category.comp_id]⟩
  leftUnitor x := ⟨A.lu x, A.lu' x,
    A.cancel (cc_m (disjoint_η (𝟙 (U.obj x))) (A.cc_η _) (cc_of_isIso _)) (by
      rw [U.map_comp, ← Category.assoc, m_lu, m_lu', U.map_id, Category.comp_id]),
    A.cancel (cc_of_isIso (𝟙 (U.obj x))) (by
      rw [U.map_comp, ← Category.assoc, m_lu', m_lu, U.map_id, Category.comp_id])⟩
  rightUnitor x := ⟨A.ru x, A.ru' x,
    A.cancel (cc_m (disjoint_η (𝟙 (U.obj x))).symm (cc_of_isIso _) (A.cc_η _)) (by
      rw [U.map_comp, ← Category.assoc, m_ru, m_ru', U.map_id, Category.comp_id]),
    A.cancel (cc_of_isIso (𝟙 (U.obj x))) (by
      rw [U.map_comp, ← Category.assoc, m_ru', m_ru, U.map_id, Category.comp_id])⟩
  tensorHom_def φ ψ := ext_two fun s a b h ↦ by
    simp only [U.map_comp, ← Category.assoc, m_tm, U.map_id, Category.comp_id]
  id_tensorHom_id x y := ext_two fun s a b h ↦ by
    simp only [m_tm, U.map_id, Category.comp_id]
  tensorHom_comp_tensorHom φ ψ φ' ψ' := ext_two fun s a b h ↦ by
    simp only [U.map_comp, ← Category.assoc, m_tm]
  whiskerLeft_id x y := ext_two fun s a b h ↦ by
    simp only [m_tm, U.map_id, Category.comp_id]
  id_whiskerRight x y := ext_two fun s a b h ↦ by
    simp only [m_tm, U.map_id, Category.comp_id]
  associator_naturality φ ψ χ := ext_three fun s a b c h h₁ h₂ ↦ by
    simp only [U.map_comp, ← Category.assoc, m_tm, m_as h h₁ h₂,
      m_as (h.map A φ ψ) (h₁.map A φ χ) (h₂.map A ψ χ)]
  leftUnitor_naturality {x y} φ := A.cancel
    (cc_m (disjoint_η (𝟙 (U.obj x))) (A.cc_η _) (cc_of_isIso _)) (by
      simp only [U.map_comp, ← Category.assoc, m_tm, U.map_id, Category.comp_id, m_lu])
  rightUnitor_naturality {x y} φ := A.cancel
    (cc_m (disjoint_η (𝟙 (U.obj x))).symm (cc_of_isIso _) (A.cc_η _)) (by
      simp only [U.map_comp, ← Category.assoc, m_tm, U.map_id, Category.comp_id, m_ru])
  pentagon x y z w := ext_four fun s a b c d h₁ h₂ h₃ h₄ h₅ h₆ ↦ by
    simp only [U.map_comp, ← Category.assoc, m_tm, U.map_id, Category.comp_id, m_as h₁ h₂ h₄,
      m_as (h₁.m_right h₂ h₄) h₃ (h₄.m_left h₅ h₆), m_as h₄ h₅ h₆,
      m_as (h₁.m_left h₂ h₄) (h₁.m_left h₃ h₅) h₆, m_as h₁ (h₂.m_right h₃ h₆) (h₄.m_right h₅ h₆)]
  triangle x y := by
    obtain ⟨s, a, b, ha, hb, h⟩ := A.exists_pair x y
    have h₁ : A.Dj a (A.η s) := (disjoint_η a).symm
    have h₂ : A.Dj (A.η s) b := disjoint_η b
    refine A.cancel (cc_m (h₁.m_left h h₂) (cc_m h₁ ha (A.cc_η s)) hb) ?_
    simp only [U.map_comp, ← Category.assoc, m_tm, U.map_id, Category.comp_id, m_as h₁ h h₂,
      m_lu, m_ru]

variable (A) in
/-- The symmetry of the monoidal structure on the fiber. -/
@[reducible] private noncomputable def symmetricCategory :
    @SymmetricCategory H _ A.monoidalCategory :=
  letI := A.monoidalCategory
  { braiding x y := ⟨A.br x y, A.br y x,
      ext_two fun s a b h ↦ by
        rw [U.map_comp, ← Category.assoc, m_br, m_br]
        exact ((congrArg (_ ≫ ·) (U.map_id _)).trans (Category.comp_id _)).symm,
      ext_two fun s a b h ↦ by
        rw [U.map_comp, ← Category.assoc, m_br, m_br]
        exact ((congrArg (_ ≫ ·) (U.map_id _)).trans (Category.comp_id _)).symm⟩
    braiding_naturality_right x y z φ := ext_two fun s a b h ↦ by
      change _ ≫ U.map (tm (𝟙 x) φ ≫ A.br x z) = _ ≫ U.map (A.br x y ≫ tm φ (𝟙 x))
      simp only [U.map_comp, ← Category.assoc, m_tm, m_br]
    braiding_naturality_left {x y} φ z := ext_two fun s a b h ↦ by
      change _ ≫ U.map (tm φ (𝟙 z) ≫ A.br y z) = _ ≫ U.map (A.br x z ≫ tm (𝟙 z) φ)
      simp only [U.map_comp, ← Category.assoc, m_tm, m_br]
    hexagon_forward x y z := ext_three fun s a b c h h₁ h₂ ↦ by
      change _ ≫ U.map (A.as x y z ≫ A.br x (A.T y z) ≫ A.as y z x) =
        _ ≫ U.map (tm (A.br x y) (𝟙 z) ≫ A.as y x z ≫ tm (𝟙 y) (A.br x z))
      simp only [U.map_comp, ← Category.assoc, m_tm, U.map_id, Category.comp_id, m_br,
        m_as h h₁ h₂, m_as h₂ h.symm h₁.symm, m_as h.symm h₂ h₁]
    hexagon_reverse x y z := ext_three' fun s a b c h h₁ h₂ ↦ by
      change _ ≫ U.map (A.as' x y z ≫ A.br (A.T x y) z ≫ A.as' z x y) =
        _ ≫ U.map (tm (𝟙 x) (A.br y z) ≫ A.as' x z y ≫ tm (A.br x z) (𝟙 y))
      simp only [U.map_comp, ← Category.assoc, m_tm, U.map_id, Category.comp_id, m_br,
        m_as' h h₁ h₂, m_as' h₁.symm h₂.symm h, m_as' h₁ h h₂.symm]
    symmetry x y := ext_two fun s a b h ↦ by
      change _ ≫ U.map (A.br x y ≫ A.br y x) = _
      rw [U.map_comp, ← Category.assoc, m_br, m_br]
      exact ((congrArg (_ ≫ ·) (U.map_id _)).trans (Category.comp_id _)).symm }

end Setup

/-- Let `π` be a symmetric monoidal fibration over the category of finite pointed sets, and let the
objects `t x y` and `o` of the fiber over `⟨1⟩` be presented as tensor products and as a unit object
by coCartesian maps. Then the fiber has a symmetric monoidal structure with these tensor products
and this unit object that is described by a pairing of operations. The pairing of the two
projections of a sum and the operation without inputs are the given coCartesian maps. -/
public theorem IsSymmetricMonoidalFibration.exists_symmetricCategory_of_tensorData
    {π : E ⥤ FinitePointed.{u}} (hπ : IsSymmetricMonoidalFibration π) {U : H ⥤ E}
    (hU : IsFiberInclusion π (FinitePointed.obj 1) U) {t : H → H → H} {o : H}
    (D : TensorData π U t o) :
    ∃ (_ : MonoidalCategory H) (_ : SymmetricCategory H) (m : OperationPairing π U),
      (∃ h : 𝟙_ H = o, m.unit D.empty ≫ U.map (eqToHom h) = D.one) ∧
        ∀ x y, ∃ h : x ⊗ y = t x y,
          m.pair (D.fst x y) (D.snd x y) (D.areDisjoint x y) ≫ U.map (eqToHom h) = D.mul x y :=
  let A : Setup π U t o := ⟨hπ, hU, D⟩
  letI := A.monoidalCategory
  letI := A.symmetricCategory
  ⟨A.monoidalCategory, A.symmetricCategory,
    { pair := Setup.m (A := A)
      unit := A.η
      isHomLift_pair h _ _ _ ha hb := Setup.lift_m h ha hb
      isStronglyCocartesian_pair h _ ha hb _ _ := Setup.cc_m h ha hb
      comp_pair k _ _ _ _ h _ := Setup.comp_m h k
      pair_tensorHom φ ψ h _ := Setup.m_tm φ ψ h
      pair_braiding h := Setup.m_br h
      pair_associator hab hbc h _ := Setup.m_as hab (Setup.Dj.of_m_left hab h) hbc
      isHomLift_unit := A.lift_η
      isStronglyCocartesian_unit := A.cc_η
      comp_unit := A.comp_η
      unit_pair_leftUnitor := Setup.m_lu
      pair_unit_rightUnitor := Setup.m_ru },
    ⟨rfl, by
      have h := (A.exists_toEmpty D.empty).choose_spec.2 (𝟙 _)
      rw [eqToHom_refl, U.map_id]
      exact (Category.comp_id _).trans ((congrArg (· ≫ D.one) h.symm).trans (Category.id_comp _))⟩,
    fun x y ↦ ⟨rfl, by
      rw [eqToHom_refl, U.map_id]
      exact (Category.comp_id _).trans ((Setup.m_eq (A := A) (D.areDisjoint x y) (k := 𝟙 _)
        (Category.id_comp _) (Category.id_comp _)).trans (Category.id_comp _))⟩⟩

/-- In the situation of `exists_symmetricCategory_of_tensorData`, suppose that the prescribed tensor
products are the values of a functor `T`, and that the maps to them are natural. Then `T` is the
tensor product functor of the symmetric monoidal structure. -/
public theorem IsSymmetricMonoidalFibration.exists_symmetricCategory_of_functor
    {π : E ⥤ FinitePointed.{u}} (hπ : IsSymmetricMonoidalFibration π) {U : H ⥤ E}
    (hU : IsFiberInclusion π (FinitePointed.obj 1) U) {T : H × H ⥤ H} {o : H}
    (D : TensorData π U (fun x y ↦ T.obj (x, y)) o)
    (hT : ∀ {x y x' y' : H} (φ : x ⟶ x') (ψ : y ⟶ y'), ∃ σ : D.sum x y ⟶ D.sum x' y',
      σ ≫ D.fst x' y' = D.fst x y ≫ U.map φ ∧ σ ≫ D.snd x' y' = D.snd x y ≫ U.map ψ ∧
        σ ≫ D.mul x' y' = D.mul x y ≫ U.map (T.map (Prod.mkHom φ ψ))) :
    ∃ (_ : MonoidalCategory H) (_ : SymmetricCategory H) (m : OperationPairing π U),
      tensor H = T ∧ (∃ h : 𝟙_ H = o, m.unit D.empty ≫ U.map (eqToHom h) = D.one) ∧
        ∀ x y, ∃ h : x ⊗ y = T.obj (x, y),
          m.pair (D.fst x y) (D.snd x y) (D.areDisjoint x y) ≫ U.map (eqToHom h) = D.mul x y := by
  obtain ⟨h₁, h₂, m, hu, hm⟩ := hπ.exists_symmetricCategory_of_tensorData hU D
  refine ⟨h₁, h₂, m, CategoryTheory.Functor.ext (fun a ↦ (hm a.1 a.2).choose) ?_, hu, hm⟩
  rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨φ, ψ⟩
  obtain ⟨h, e⟩ := hm x y
  obtain ⟨h', e'⟩ := hm x' y'
  obtain ⟨σ, hσ₁, hσ₂, hσ⟩ := hT φ ψ
  have h₁' := D.isStronglyCocartesian_fst x y
  have h₂' := D.isStronglyCocartesian_snd x y
  -- Both sides agree after composition with the pairing of the projections.
  refine Setup.cancel ⟨hπ, hU, D⟩ (m.isStronglyCocartesian_pair (D.areDisjoint x y)
    (IsHomLift.domain_eq π (ρ (FinitePointed.obj 2) ⟨(0 : Fin 2)⟩) (D.fst x y))
    ((cc_iff h₁'.toIsHomLift).2 h₁') ((cc_iff h₂'.toIsHomLift).2 h₂')
    h₁'.toIsHomLift h₂'.toIsHomLift) ?_
  obtain ⟨_, e₁⟩ := m.exists_comp_pair_eq σ (D.areDisjoint x' y') hσ₁ hσ₂
  have e₂ : D.mul x' y' ≫ U.map (eqToHom h'.symm) = m.pair _ _ (D.areDisjoint x' y') := by
    rw [← e', Category.assoc, ← U.map_comp, eqToHom_trans, eqToHom_refl, U.map_id,
      Category.comp_id]
  change _ ≫ U.map (φ ⊗ₘ ψ) = _ ≫ U.map (eqToHom h ≫ T.map (Prod.mkHom φ ψ) ≫ eqToHom h'.symm)
  rw [m.pair_tensorHom φ ψ _ ‹_›, ← e₁, U.map_comp, U.map_comp, reassoc_of% e, ← reassoc_of% hσ, e₂]

/-- In a symmetric monoidal fibration over the category of finite pointed sets, any two objects of
the fiber over `⟨1⟩` have a tensor product, and there is a unit object. -/
public theorem IsSymmetricMonoidalFibration.exists_tensorData {π : E ⥤ FinitePointed.{u}}
    (hπ : IsSymmetricMonoidalFibration π) {U : H ⥤ E}
    (hU : IsFiberInclusion π (FinitePointed.obj 1) U) :
    ∃ (t : H → H → H) (o : H), Nonempty (TensorData π U t o) := by
  have hobj (x : H) : π.obj (U.obj x) = FinitePointed.obj 1 :=
    have := hU.isHomLift_map (𝟙 x)
    IsHomLift.domain_eq π (𝟙 (FinitePointed.obj 1)) (U.map (𝟙 x))
  -- A coCartesian map out of an object over `N` with target in the fiber.
  have key {N : FinitePointed.{u}} {y : E} (hy : π.obj y = N) (f : N ⟶ FinitePointed.obj 1) :
      ∃ (t : H) (c : y ⟶ U.obj t), π.IsStronglyCocartesian f c := by
    subst hy
    obtain ⟨t, c, hc⟩ := hπ.exists_lift y f
    obtain ⟨t, rfl⟩ := hU.exists_obj_eq (IsHomLift.codomain_eq π f c)
    exact ⟨t, c, hc⟩
  choose P e hP he using fun x y : H ↦ hπ.exists_family (FinitePointed.obj 2)
    (fun i ↦ U.obj (![x, y] i.down)) fun _ ↦ hobj _
  choose t c hc using fun x y ↦ key (hP x y) (allToOne _)
  obtain ⟨Z, -, hZ, -⟩ := hπ.exists_family (FinitePointed.obj 0) (fun i ↦ i.down.elim0)
    fun i ↦ i.down.elim0
  obtain ⟨o, n, hn⟩ := key hZ (collapse _)
  exact ⟨t, o, ⟨⟨P, fun x y ↦ e x y ⟨(0 : Fin 2)⟩, fun x y ↦ e x y ⟨(1 : Fin 2)⟩, c,
    fun x y ↦ he x y _, fun x y ↦ he x y _, hc, Z, n, hn⟩⟩⟩

/-- Let `π` be a symmetric monoidal fibration over the category of finite pointed sets. Then the
fiber of `π` over `⟨1⟩` has a symmetric monoidal structure that is described by a pairing of
operations. -/
public theorem IsSymmetricMonoidalFibration.exists_symmetricCategory
    {π : E ⥤ FinitePointed.{u}} (hπ : IsSymmetricMonoidalFibration π) {U : H ⥤ E}
    (hU : IsFiberInclusion π (FinitePointed.obj 1) U) :
    ∃ (_ : MonoidalCategory H) (_ : SymmetricCategory H), Nonempty (OperationPairing π U) := by
  obtain ⟨t, o, ⟨D⟩⟩ := hπ.exists_tensorData hU
  obtain ⟨h₁, h₂, m, -⟩ := hπ.exists_symmetricCategory_of_tensorData hU D
  exact ⟨h₁, h₂, ⟨m⟩⟩

end HigherAlgebra
