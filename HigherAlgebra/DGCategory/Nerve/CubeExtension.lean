module

public import HigherAlgebra.DGCategory.Nerve.CubeFamily

/-!
# Extension of cube families

A simplicial functor from the simplicial thickening of `Fin (n + 1)` to a simplicial model of a
differential graded category `D` is given by a family of elements for chains of subsets, see
`CubeFamily.IsFunctorial`. The main result `exists_isFunctorial_extension` constructs such a family
for `n = r + 2`. Suppose that the family is given on all faces of the simplex, and that a coherent
family `F` for the subsets is given which has the correct restrictions to the faces. Then there is a
family on the whole simplex with these faces and with the signed sums `F`.

The given data are a family `c` on the whole simplex with the correct faces except for the one that
omits `o`, and a family `c₁` on this face. In the first step the families are glued. The result is
`c₁` on chains of subsets that omit `o`, and is `c` on the other chains. This family satisfies all
conditions except for the chains from the first to the last element of `Fin (n + 1)` that are
strictly increasing from the set of the two ends to the whole set. In the second step the values at
these chains are changed by the extension theorem for cubes `exists_extension_of_signedFlagSum`.
-/

open CategoryTheory Finset HigherToposTheory.ChainComplexMappingComposition

universe w v u

namespace HigherAlgebra.DGCategory

open DGNerve

section Total

variable {k : Type u} [CommRing k] (K : ChainComplex (ModuleCat.{v} k) ℤ)

/-- The differential on families of elements in all degrees. -/
private def totalD : (∀ z : ℤ, K.X z) →+ ∀ z : ℤ, K.X z where
  toFun f z := K.d (z + 1) z (f (z + 1))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

private theorem totalD_single {z z' : ℤ} (h : z = z' + 1) (x : K.X z) :
    totalD K (Pi.single z x) = Pi.single z' (K.d z z' x) := by
  subst h
  funext y
  by_cases hy : y = z'
  · subst hy
    rw [Pi.single_eq_same]
    exact congrArg _ (Pi.single_eq_same _ _)
  · rw [Pi.single_eq_of_ne hy]
    have h : y + 1 ≠ z' + 1 := by lia
    exact (congrArg (K.d (y + 1) y) (Pi.single_eq_of_ne (M := fun z => K.X z) h x)).trans
      (map_zero (K.d (y + 1) y).hom)

private theorem totalD_totalD (f : ∀ z : ℤ, K.X z) : totalD K (totalD K f) = 0 := by
  funext z
  exact ConcreteCategory.congr_hom (K.d_comp_d (z + 1 + 1) (z + 1) z) (f (z + 1 + 1))

variable {K} {ι : Type*} [DecidableEq ι] {q : ℕ} {A : Finset ι} {e : Fin (q + 1) → ι}

/-- The extension theorem `exists_extension_of_signedFlagSum` for elements of a chain complex. -/
private theorem exists_extension (he : Function.Injective e) (hA : ∀ l, e l ∉ A)
    {c : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → K.X (m : ℤ)}
    (hc : ∀ m x, IsChainBetween A (A ∪ univ.image e) x → ¬ IsFullChain A (A ∪ univ.image e) x →
      K.d (m + 1 : ℕ) m (c (m + 1) x) = faceSum (c m) x)
    (hc' : ∀ x, IsChainBetween A (A ∪ univ.image e) x → K.d (0 : ℕ) (-1) (c 0 x) = 0)
    {f : K.X (q + 1 : ℕ)} (hf : K.d (q + 1 : ℕ) q f = signedFlagSum (faceSum (c q)) A e) :
    ∃ c' : ∀ m : ℕ, (Fin (m + 1) → Finset ι) → K.X (m : ℤ),
      (∀ m x, ¬ IsFullChain A (A ∪ univ.image e) x → c' m x = c m x) ∧
      (∀ m x, IsChainBetween A (A ∪ univ.image e) x →
        K.d (m + 1 : ℕ) m (c' (m + 1) x) = faceSum (c' m) x) ∧
      (∀ x, IsChainBetween A (A ∪ univ.image e) x → K.d (0 : ℕ) (-1) (c' 0 x) = 0) ∧
      signedFlagSum (c' (q + 1)) A e = f := by
  let s (z : ℤ) : K.X z →+ ∀ z : ℤ, K.X z := AddMonoidHom.single (fun z : ℤ => K.X z) z
  let p (z : ℤ) : (∀ z : ℤ, K.X z) →+ K.X z := Pi.evalAddMonoidHom (fun z : ℤ => K.X z) z
  have hps (z : ℤ) (x : K.X z) : p z (s z x) = x := Pi.single_eq_same _ _
  obtain ⟨c', h1, h2, h3⟩ := exists_extension_of_signedFlagSum he hA (d := totalD K)
    (totalD_totalD K) (c := fun m x => s m (c m x)) (f := s (q + 1 : ℕ) f) (fun m x hx hx' => by
      cases m with
      | zero =>
        refine (totalD_single K (z' := -1) (by simp) _).trans ?_
        rw [hc' x hx, Pi.single_zero]
        rfl
      | succ m =>
        refine (totalD_single K (Nat.cast_succ m) _).trans ?_
        rw [hc m x hx hx']
        exact map_faceSum (s m) _ _) (by
      refine (totalD_single K (Nat.cast_succ q) _).trans ?_
      rw [hf]
      refine (map_signedFlagSum (s q) _ _ _).trans (signedFlagSum_congr _ fun σ => ?_)
      exact map_faceSum (s q) _ _)
  refine ⟨fun m x => p m (c' m x), fun m x hx => ?_, fun m x hx => ?_, fun x hx => ?_, ?_⟩
  · exact (congrArg (p m) (h1 m x hx)).trans (hps _ _)
  · exact (congrFun (h2 (m + 1) x hx) m).trans (map_faceSum (p m) _ _)
  · exact congrFun (h2 0 x hx) (-1)
  · rw [← hps (q + 1 : ℕ) f, ← h3, map_signedFlagSum]

end Total

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C}

private theorem exists_extend {ι κ : Type*} {φ : ι → κ} (hφ : Function.Injective φ)
    {P : κ → Type*} [∀ x, Zero (P x)] (f : ∀ i, P (φ i)) : ∃ g : ∀ x, P x, ∀ i, g (φ i) = f i := by
  classical
  refine ⟨fun x => if h : ∃ i, φ i = x then h.choose_spec ▸ f h.choose else 0, fun i => ?_⟩
  have h : ∃ i', φ i' = φ i := ⟨i, rfl⟩
  refine (dite_eq_left h).trans ?_
  have h1 (i' : ι) (e : φ i' = φ i) : e ▸ f i' = f i := by
    obtain rfl := hφ e
    rfl
  exact h1 _ h.choose_spec

private theorem image_comp_injective {l n m : ℕ} {δ : Fin (l + 1) → Fin (n + 1)}
    (hδ : Function.Injective δ) : Function.Injective
      fun (x : Fin (m + 1) → Finset (Fin (l + 1))) (s : Fin (m + 1)) => (x s).image δ :=
  fun _ _ h => funext fun s => image_injective hδ (congrFun h s)

/-- A family `c` for `Fin (n + 1)` and a family `c₁` for the face that omits `o`, which agree on the
other faces of this face. -/
private structure Gluing {r : ℕ} (o : Fin (r + 3)) (δ : Fin (r + 2) →o Fin (r + 3))
    {X : Fin (r + 3) → C} (c : CubeFamily D X) (c₁ : CubeFamily D fun j => X (δ j)) : Prop where
  pos : 0 < o
  lt_last : o < Fin.last (r + 2)
  strictMono : StrictMono δ
  mem_range (j : Fin (r + 3)) : j ∈ Set.range δ ↔ j ≠ o
  left : c.IsFunctorial
  right : c₁.IsFunctorial
  eq {a b : Fin (r + 2)} {m : ℕ} {x : Fin (m + 1) → Finset (Fin (r + 2))} :
    IsPathChain a b x → (∃ j ≠ o, j ∉ (x (Fin.last m)).image δ) →
      c₁ a b m x = c (δ a) (δ b) m fun s => (x s).image δ

/-- The family that is `c₁` on chains of subsets that omit `o`, and is `c` on the other chains. -/
private structure IsGlued {r : ℕ} (o : Fin (r + 3)) (δ : Fin (r + 2) →o Fin (r + 3))
    {X : Fin (r + 3) → C} (c : CubeFamily D X) (c₁ : CubeFamily D fun j => X (δ j))
    (g : CubeFamily D X) : Prop where
  eq_zero {a b : Fin (r + 3)} {m : ℕ} {x : Fin (m + 1) → Finset (Fin (r + 3))} :
    ¬ IsPathChain a b x → g a b m x = 0
  eq_right {a b : Fin (r + 2)} {m : ℕ} {x : Fin (m + 1) → Finset (Fin (r + 2))} :
    IsPathChain a b x → g (δ a) (δ b) m (fun s => (x s).image δ) = c₁ a b m x
  eq_left_of_mem {a b : Fin (r + 3)} {m : ℕ} {x : Fin (m + 1) → Finset (Fin (r + 3))} :
    IsPathChain a b x → o ∈ x (Fin.last m) → g a b m x = c a b m x

namespace Gluing

variable {r : ℕ} {o : Fin (r + 3)} {δ : Fin (r + 2) →o Fin (r + 3)}
  {X : Fin (r + 3) → C} {c : CubeFamily D X} {c₁ : CubeFamily D fun j => X (δ j)}
  (G : Gluing o δ c c₁)

include G

private theorem exists_isGlued : ∃ g : CubeFamily D X, IsGlued o δ c c₁ g := by
  let φ (i : Σ (_ : Fin (r + 2)) (_ : Fin (r + 2)) (m : ℕ), Fin (m + 1) → Finset (Fin (r + 2))) :
      Σ (_ : Fin (r + 3)) (_ : Fin (r + 3)) (m : ℕ), Fin (m + 1) → Finset (Fin (r + 3)) :=
    ⟨δ i.1, δ i.2.1, i.2.2.1, fun s => (i.2.2.2 s).image δ⟩
  have hφ : Function.Injective φ := by
    rintro ⟨a, b, m, x⟩ ⟨a', b', m', x'⟩ h
    obtain ⟨h1, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := G.strictMono.injective h1
    obtain ⟨h1, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    obtain rfl := G.strictMono.injective h1
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    exact congrArg (fun x : Fin (m + 1) → Finset (Fin (r + 2)) =>
      (⟨a, b, m, x⟩ : Σ (_ : Fin (r + 2)) (_ : Fin (r + 2)) (m : ℕ),
        Fin (m + 1) → Finset (Fin (r + 2))))
      (image_comp_injective G.strictMono.injective (eq_of_heq h))
  obtain ⟨K, hK⟩ := exists_extend hφ (P := fun x => (D.Map (X x.1) (X x.2.1)).X (x.2.2.1 : ℤ))
    fun i => c₁ i.1 i.2.1 i.2.2.1 i.2.2.2
  classical
  refine ⟨fun a b m x => if IsPathChain a b x then
    if o ∈ x (Fin.last m) then c a b m x else K ⟨a, b, m, x⟩ else 0,
    fun h => ite_eq_right h, fun {a b m x} h => ?_, fun h h' => ?_⟩
  · refine (ite_eq_left (h.image δ)).trans ((ite_eq_right fun h' => ?_).trans (hK ⟨a, b, m, x⟩))
    obtain ⟨j, -, hj⟩ := mem_image.1 h'
    exact (G.mem_range o).1 ⟨j, hj⟩ rfl
  · exact (ite_eq_left h).trans (ite_eq_left h')

variable {a b i : Fin (r + 3)} {m : ℕ} {x : Fin (m + 1) → Finset (Fin (r + 3))}

/-- Chains of subsets that omit `o` come from the face. -/
private theorem exists_image (hx : IsPathChain a b x) (ho : o ∉ x (Fin.last m)) :
    ∃ (a' b' : Fin (r + 2)) (x' : Fin (m + 1) → Finset (Fin (r + 2))),
      δ a' = a ∧ δ b' = b ∧ IsPathChain a' b' x' ∧ (fun s => (x' s).image δ) = x :=
  hx.exists_image G.strictMono fun j hj => (G.mem_range j).2 fun h => ho (h ▸ hj)

/-- A chain that does not go from the first to the last element omits one of them. -/
private theorem exists_notMem (hx : IsPathChain a b x) (h : ¬ (a = 0 ∧ b = Fin.last (r + 2))) :
    ∃ j ≠ o, j ∉ x (Fin.last m) := by
  by_cases ha : a = 0
  · refine ⟨_, G.lt_last.ne', fun hj => h ⟨ha, ?_⟩⟩
    exact Fin.last_le_iff.1 (mem_Icc.1 (hx.right hj)).2
  · exact ⟨0, G.pos.ne, fun hj => ha (Fin.le_zero_iff.1 (mem_Icc.1 (hx.right hj)).1)⟩

variable {g : CubeFamily D X} (hg : IsGlued o δ c c₁ g)

include hg

private theorem eq_left (hx : IsPathChain a b x) (h : ∃ j ≠ o, j ∉ x (Fin.last m)) :
    g a b m x = c a b m x := by
  by_cases ho : o ∈ x (Fin.last m)
  · exact hg.eq_left_of_mem hx ho
  · obtain ⟨a, b, x, rfl, rfl, hx', rfl⟩ := G.exists_image hx ho
    exact (hg.eq_right hx').trans (G.eq hx' h)

private theorem comp_aux (hai : a < i) (hib : i < b) {x y : Fin (m + 1) → Finset (Fin (r + 3))}
    (hx : IsPathChain a i x) (hy : IsPathChain i b y) :
    c a b m (fun s => x s ∪ y s) =
      ∑ p : Fin (m + 1), D.compose m (g i b p (y ∘ (front p).toOrderHom))
        (g a i (m - p) (x ∘ (back p).toOrderHom)) := by
  rw [G.left.comp hx hy]
  refine sum_congr rfl fun p _ => ?_
  have h1 : IsPathChain i b (y ∘ (front p).toOrderHom) :=
    hy.comp_monotone (front p).toOrderHom.monotone
  have h2 : IsPathChain a i (x ∘ (back p).toOrderHom) :=
    hx.comp_monotone (back p).toOrderHom.monotone
  rw [G.eq_left hg h1 (G.exists_notMem h1 fun h => (hai.trans_le' (Fin.zero_le _)).ne' h.1),
    G.eq_left hg h2 (G.exists_notMem h2 fun h => (hib.trans_le (Fin.le_last _)).ne h.2)]

private theorem eq_left_of_mem_zero (hx : IsPathChain a b x) (hi : i ∈ x 0) (hai : a < i)
    (hib : i < b) : g a b m x = c a b m x := by
  by_cases ho : o ∈ x (Fin.last m)
  · exact hg.eq_left_of_mem hx ho
  · obtain ⟨a, b, x, rfl, rfl, hx', rfl⟩ := G.exists_image hx ho
    obtain ⟨i, hi', rfl⟩ := mem_image.1 hi
    obtain ⟨y, z, hy, hz, rfl⟩ := hx'.exists_union hi'
    rw [hg.eq_right hx']
    refine (G.right.comp hy hz).trans ?_
    have h : (fun s => (y s ∪ z s).image δ) = fun s => (y s).image δ ∪ (z s).image δ :=
      funext fun s => image_union _ _
    rw [h, G.comp_aux hg hai hib (hy.image δ) (hz.image δ)]
    refine sum_congr rfl fun p _ => ?_
    exact (congrArg₂ _ (hg.eq_right (hz.comp_monotone (front p).toOrderHom.monotone))
      (hg.eq_right (hy.comp_monotone (back p).toOrderHom.monotone))).symm

private theorem comp (hai : a < i) (hib : i < b) {x y : Fin (m + 1) → Finset (Fin (r + 3))}
    (hx : IsPathChain a i x) (hy : IsPathChain i b y) :
    g a b m (fun s => x s ∪ y s) =
      ∑ p : Fin (m + 1), D.compose m (g i b p (y ∘ (front p).toOrderHom))
        (g a i (m - p) (x ∘ (back p).toOrderHom)) :=
  (G.eq_left_of_mem_zero hg (hx.union hy)
    (mem_union_left _ (hx.left (mem_insert_of_mem (mem_singleton_self i)))) hai hib).trans
    (G.comp_aux hg hai hib hx hy)

private theorem eq_zero_of_not_injective (h : ¬ Function.Injective x) : g a b m x = 0 := by
  by_cases hx : IsPathChain a b x
  swap
  · exact hg.eq_zero hx
  by_cases ho : o ∈ x (Fin.last m)
  · rw [hg.eq_left_of_mem hx ho, G.left.eq_zero_of_not_injective h]
  · obtain ⟨a, b, x, rfl, rfl, hx', rfl⟩ := G.exists_image hx ho
    rw [hg.eq_right hx', G.right.eq_zero_of_not_injective fun h' => h fun s t hst =>
      h' (image_injective G.strictMono.injective hst)]

private theorem d_zero {x : Fin 1 → Finset (Fin (r + 3))} (hx : IsPathChain a b x) :
    (D.Map (X a) (X b)).d (0 : ℕ) (-1) (g a b 0 x) = 0 := by
  by_cases ho : o ∈ x (Fin.last 0)
  · rw [hg.eq_left_of_mem hx ho, G.left.d_zero hx]
  · obtain ⟨a, b, x, rfl, rfl, hx', rfl⟩ := G.exists_image hx ho
    rw [hg.eq_right hx']
    exact G.right.d_zero hx'

private theorem d_succ {x : Fin (m + 2) → Finset (Fin (r + 3))} (hx : IsPathChain a b x)
    (h : a = 0 → b = Fin.last (r + 2) → ¬ IsFullChain {a, b} (Icc a b) x) :
    (D.Map (X a) (X b)).d (m + 1 : ℕ) m (g a b (m + 1) x) = faceSum (g a b m) x := by
  by_cases ho : o ∈ x (Fin.last (m + 1))
  swap
  · obtain ⟨a, b, x, rfl, rfl, hx', rfl⟩ := G.exists_image hx ho
    rw [hg.eq_right hx']
    refine (G.right.d_succ hx').trans (sum_congr rfl fun t _ => congrArg _ ?_)
    exact (hg.eq_right (hx'.comp_succAbove t)).symm
  rw [hg.eq_left_of_mem hx ho, G.left.d_succ hx]
  refine sum_congr rfl fun t _ => congrArg _ ?_
  have ht := hx.comp_succAbove t
  by_cases ho' : o ∈ (x ∘ t.succAbove) (Fin.last m)
  · exact (hg.eq_left_of_mem ht ho').symm
  by_cases h1 : ∃ j ≠ o, j ∉ (x ∘ t.succAbove) (Fin.last m)
  · exact (G.eq_left hg ht h1).symm
  by_cases h2 : ∃ i ∈ (x ∘ t.succAbove) 0, a < i ∧ i < b
  · obtain ⟨i, hi, h3, h4⟩ := h2
    exact (G.eq_left_of_mem_zero hg ht hi h3 h4).symm
  push Not at h1 h2
  obtain rfl : t = Fin.last (m + 1) := by
    by_contra h3
    exact ho' (by rwa [Function.comp, Fin.succAbove_ne_last_last h3])
  -- otherwise the face has a repetition, since `x` is not full
  suffices h3 : ¬ Function.Injective (x ∘ (Fin.last (m + 1)).succAbove) by
    rw [G.eq_zero_of_not_injective hg h3, G.left.eq_zero_of_not_injective h3]
  have h4 (s : Fin (m + 1)) : (x ∘ (Fin.last (m + 1)).succAbove) s = x s.castSucc := by
    rw [Function.comp, Fin.succAbove_last]
  rw [h4] at ho' h1 h2
  have ha : a = 0 := Fin.le_zero_iff.1 (mem_Icc.1 (hx.right (hx.monotone (Fin.le_last _)
    (h1 0 G.pos.ne)))).1
  have hb : b = Fin.last (r + 2) := Fin.last_le_iff.1 (mem_Icc.1 (hx.right
    (hx.monotone (Fin.le_last _) (h1 _ G.lt_last.ne')))).2
  refine fun hi => h ha hb ⟨Fin.strictMono_iff_lt_succ.2 fun s => ?_, ?_, ?_⟩
  · rcases Fin.eq_castSucc_or_eq_last s with ⟨s, rfl⟩ | rfl
    · have h5 := ht.monotone.strictMono_of_injective hi (Fin.castSucc_lt_succ (i := s))
      rwa [h4, h4, Fin.castSucc_succ] at h5
    · refine (hx.monotone (Fin.castSucc_le_succ _)).lt_of_ne fun h5 => ho' ?_
      rw [h5]
      exact ho
  · refine Subset.antisymm (fun i hi => ?_) hx.left
    obtain ⟨h5, h6⟩ := mem_Icc.1 (hx.right (hx.monotone (Fin.zero_le _) hi))
    have := h2 i hi
    grind
  · refine Subset.antisymm hx.right fun j _ => ?_
    by_cases hj : j = o
    · exact hj ▸ ho
    · exact hx.monotone (Fin.le_last _) (h1 j hj)

end Gluing

/-- Let `c` be a family of elements that comes from a simplicial functor, and let `c₁` be such a
family for the face of the simplex that omits `o`. Suppose that they agree on the other faces of
this face. Let `F` be a coherent family for the subsets, which is given by `c₁` on this face and by
`c` on the other faces. Then there is a family that comes from a simplicial functor, agrees with
`c₁` and `c` on the faces and has the signed sums `F`. -/
public theorem exists_isFunctorial_extension {r : ℕ} {o : Fin (r + 3)}
    {δ : Fin (r + 2) →o Fin (r + 3)} (ho : 0 < o) (ho' : o < Fin.last (r + 2))
    (hδ : StrictMono δ) (hδ' : ∀ j, j ∈ Set.range δ ↔ j ≠ o)
    {X : Fin (r + 3) → C} {c : CubeFamily D X} (hc : c.IsFunctorial)
    {c₁ : CubeFamily D fun j => X (δ j)} (hc₁ : c₁.IsFunctorial)
    (h : ∀ {a b : Fin (r + 2)} {m : ℕ} {x : Fin (m + 1) → Finset (Fin (r + 2))},
      IsPathChain a b x → (∃ j ≠ o, j ∉ (x (Fin.last m)).image δ) →
        c₁ a b m x = c (δ a) (δ b) m fun s => (x s).image δ)
    {F : ∀ (_ : Finset (Fin (r + 3))) (a b : Fin (r + 3)) (z : ℤ), (D.Map (X a) (X b)).X z}
    (hF : ∀ I a b z, HasEnds I a b z → D.diff (F I a b z) = D.boundary X F I a b z)
    (hF₁ : ∀ J a b z, HasEnds J a b z → F (J.image δ) (δ a) (δ b) z = c₁.subsetSum J a b z)
    (hF₂ : ∀ I a b z, HasEnds I a b z → (∃ j ≠ o, j ∉ I) → F I a b z = c.subsetSum I a b z) :
    ∃ c' : CubeFamily D X, c'.IsFunctorial ∧
      (∀ (a b : Fin (r + 3)) (m : ℕ) (x : Fin (m + 1) → Finset (Fin (r + 3))),
        IsPathChain a b x → (∃ j ≠ o, j ∉ x (Fin.last m)) → c' a b m x = c a b m x) ∧
      (∀ (a b : Fin (r + 2)) (m : ℕ) (x : Fin (m + 1) → Finset (Fin (r + 2))),
        IsPathChain a b x → c' (δ a) (δ b) m (fun s => (x s).image δ) = c₁ a b m x) ∧
      ∀ I a b z, HasEnds I a b z → c'.subsetSum I a b z = F I a b z := by
  have G : Gluing o δ c c₁ := ⟨ho, ho', hδ, hδ', hc, hc₁, h⟩
  obtain ⟨g, hg⟩ := G.exists_isGlued
  let p : Fin (r + 3) := 0
  let q : Fin (r + 3) := Fin.last (r + 2)
  have hpq : p < q := Fin.last_pos
  -- the signed sums of `g` for proper subsets
  have hproper I a b z (hI : HasEnds I a b z) (hI' : I ≠ univ) :
      g.subsetSum I a b z = F I a b z := by
    obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
      by_contra hcon
      push Not at hcon
      exact hI' (eq_univ_iff_forall.2 hcon)
    by_cases hjo : j = o
    · subst hjo
      obtain ⟨a, b, J, rfl, rfl, hJ, rfl⟩ := hI.exists_image hδ
        fun i hi => (hδ' i).2 fun h => hj (h ▸ hi)
      rw [hF₁ _ _ _ _ hJ]
      exact CubeFamily.subsetSum_image δ (fun a b m x hx => (hg.eq_right hx).symm) hJ
        hδ.injective.injOn
    · rw [hF₂ I a b z hI ⟨j, hjo, hj⟩]
      exact CubeFamily.subsetSum_congr
        (fun m x hx h1 => G.eq_left hg hx ⟨j, hjo, by rwa [h1]⟩) z
  -- the extension on the cube of all chains from the first to the last element
  have huniv : HasEnds (univ : Finset (Fin (r + 3))) p q (r + 1 : ℕ) :=
    ⟨mem_univ _, mem_univ _, hpq, fun i _ => ⟨Fin.zero_le i, Fin.le_last i⟩, by
      rw [card_univ, Fintype.card_fin]; lia⟩
  obtain ⟨e, he⟩ := huniv.exists_enumerates
  have hB : ({p, q} : Finset _) ∪ univ.image e = Icc p q := by
    rw [← he.eq]
    exact (eq_univ_iff_forall.2 fun i => mem_Icc.2 ⟨Fin.zero_le i, Fin.le_last i⟩).symm
  have hA l : e l ∉ ({p, q} : Finset _) := by
    have := he.between l
    grind
  obtain ⟨g', h1, h2, h3, h4⟩ := exists_extension he.strictAnti.injective hA (c := g p q)
    (f := F univ p q (r + 1 : ℕ)) (fun m x hx hx' => by
      rw [hB] at hx hx'
      exact G.d_succ hg hx fun _ _ => hx') (fun x hx => by
      rw [hB] at hx
      exact G.d_zero hg hx) (by
      refine (CubeFamily.d_eq_signedFlagSum_iff hpq
        (fun i _ _ m x hx => ⟨G.eq_zero_of_not_injective hg hx, G.eq_zero_of_not_injective hg hx⟩)
        (fun i h1 h2 x y hx hy => G.comp hg h1 h2 hx hy) he _).2 ?_
      rw [hF _ _ _ _ huniv]
      exact boundary_congr X _ huniv fun I a b z hI hI' => (hproper I a b z hI' hI.ne).symm)
  rw [hB] at h1 h2 h3
  -- the new family
  classical
  obtain ⟨c', u1, u2⟩ : ∃ c' : CubeFamily D X,
      (∀ m x, c' p q m x = if IsPathChain p q x then g' m x else 0) ∧
      ∀ a b, ¬ (a = p ∧ b = q) → c' a b = g a b := by
    refine ⟨Function.update g p (Function.update (g p) q
      fun m x => if IsPathChain p q x then g' m x else 0), fun m x => ?_, fun a b hab => ?_⟩
    · rw [Function.update_self, Function.update_self]
    · by_cases ha : a = p
      · subst ha
        rw [Function.update_self, Function.update_of_ne fun h => hab ⟨rfl, h⟩]
      · rw [Function.update_of_ne ha]
  have u3 {a b m} {x : Fin (m + 1) → Finset (Fin (r + 3))} (hx : IsPathChain a b x)
      (hx' : ¬ IsFullChain {a, b} (Icc a b) x) : c' a b m x = g a b m x := by
    by_cases hab : a = p ∧ b = q
    · obtain ⟨rfl, rfl⟩ := hab
      rw [u1, ite_eq_left hx, h1 m x hx']
    · rw [u2 a b hab]
  have u4 {a b m} {x : Fin (m + 1) → Finset (Fin (r + 3))} (hx : IsPathChain a b x) {j}
      (hj : j ∉ x (Fin.last m)) : c' a b m x = g a b m x := by
    by_cases hab : a = p ∧ b = q
    · refine u3 hx fun h => hj ?_
      rw [h.2.2, hab.1, hab.2]
      exact mem_Icc.2 ⟨Fin.zero_le j, Fin.le_last j⟩
    · rw [u2 a b hab]
  have hc' : c'.IsFunctorial := by
    refine CubeFamily.IsFunctorial.of_lt (fun {a b m x} hx => ?_) (fun {a b m x} hx => ?_)
      (fun {a b m x} hx => ?_) (fun {a b x} hx => ?_) (fun a => ?_)
      fun {a i b m x y} hai hib hx hy => ?_
    · by_cases hab : a = p ∧ b = q
      · obtain ⟨rfl, rfl⟩ := hab
        rw [u1, ite_eq_right hx]
      · rw [u2 a b hab, hg.eq_zero hx]
    · by_cases hx' : IsPathChain a b x
      · rw [u3 hx' fun h => hx h.1.injective, G.eq_zero_of_not_injective hg hx]
      · by_cases hab : a = p ∧ b = q
        · obtain ⟨rfl, rfl⟩ := hab
          rw [u1, ite_eq_right hx']
        · rw [u2 a b hab, hg.eq_zero hx']
    · by_cases hab : a = p ∧ b = q
      · obtain ⟨rfl, rfl⟩ := hab
        rw [u1, ite_eq_left hx, h2 m x hx]
        refine sum_congr rfl fun t _ => congrArg _ ?_
        rw [u1, ite_eq_left (hx.comp_succAbove t)]
      · rw [u2 a b hab]
        exact G.d_succ hg hx fun ha hb => (hab ⟨ha, hb⟩).elim
    · by_cases hab : a = p ∧ b = q
      · obtain ⟨rfl, rfl⟩ := hab
        rw [u1, ite_eq_left hx, h3 x hx]
      · rw [u2 a b hab, G.d_zero hg hx]
    · have ha : ¬ (a = p ∧ a = q) := fun ⟨h, h'⟩ => hpq.ne (h.symm.trans h')
      have hx : IsPathChain a a fun _ : Fin 1 => ({a} : Finset (Fin (r + 3))) :=
        isPathChain_iff.2 ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩
      rw [u2 a a ha, G.eq_left hg hx (G.exists_notMem hx ha), hc.one]
    · rw [u3 (hx.union hy) fun h => ?_, G.comp hg hai hib hx hy]
      · refine sum_congr rfl fun t _ => ?_
        rw [u2 i b fun h => (hai.trans_le' (Fin.zero_le a)).ne' h.1,
          u2 a i fun h => (hib.trans_le (Fin.le_last b)).ne h.2]
      · have hi : i ∈ (fun s => x s ∪ y s) 0 :=
          mem_union_left _ (hx.left (mem_insert_of_mem (mem_singleton_self i)))
        rw [h.2.1] at hi
        grind
  refine ⟨c', hc', fun a b m x hx ⟨j, hj, hj'⟩ => ?_, fun a b m x hx => ?_, fun I a b z hI => ?_⟩
  · rw [u4 hx hj', G.eq_left hg hx ⟨j, hj, hj'⟩]
  · rw [← hg.eq_right hx]
    refine u4 (hx.image δ) (j := o) fun h' => ?_
    obtain ⟨j, -, hj⟩ := mem_image.1 h'
    exact (hδ' o).1 ⟨j, hj⟩ rfl
  · by_cases hI' : I = univ
    · subst hI'
      obtain rfl : a = p := Fin.le_zero_iff.1 (hI.2.2.2.1 p (mem_univ _)).1
      obtain rfl : b = q := Fin.last_le_iff.1 (hI.2.2.2.1 q (mem_univ _)).2
      obtain rfl : z = (r + 1 : ℕ) := by
        have := hI.2.2.2.2
        have := huniv.2.2.2.2
        lia
      rw [CubeFamily.subsetSum_of_enumerates _ hpq he, ← h4]
      refine signedFlagSum_congr _ fun σ => ?_
      rw [u1, ite_eq_left (isPathChain_flag hpq.le fun l => he.between _)]
    · rw [← hproper I a b z hI hI']
      obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
        by_contra hcon
        push Not at hcon
        exact hI' (eq_univ_iff_forall.2 hcon)
      exact CubeFamily.subsetSum_congr (fun m x hx h1 => u4 hx (j := j) (by rwa [h1])) z

end HigherAlgebra.DGCategory
