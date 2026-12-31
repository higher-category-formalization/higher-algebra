module

public import HigherAlgebra.DGCategory.CycleWhiskering
public import HigherAlgebra.DGCategory.Nerve.Cone
public import HigherAlgebra.DGCategory.Nerve.UnderlyingCategory
public import HigherAlgebra.SimplicialSet.RightMappingSpace

/-!
# Cones on strict chains

Let `D` be a differential graded category with an underlying category `C`. Let `F` be a chain of
morphisms of `C` with last object `X`, and let `Y` be another object. A cone family `f` of the
complex `D.Map X Y` gives a family `T` of `D`. Its restriction to the elements before the last one
is the family of `F`, and its last object is `Y`. The element at a subset with least element `a`
that contains the last vertex is the composite of the element of `f` and the morphism from the
object `a` of the chain to `X`.

We show that `T` is unique and that it is coherent if `f` is coherent. The proof compares `T` with
the cone on the constant chain at `X`, because composition with a morphism of `C` is compatible with
all terms of the boundary. We also describe the restriction of `T` along monotone maps. For a
constant chain, `T` is the cone of `f` in the sense of `IsConeOver`.
-/

@[expose] public section

open CategoryTheory Finset
open HigherAlgebra.DoldKan
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

open DGNerve

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C} [Category.{v} C]
  (U : D.UnderlyingCategory) {n : ℕ} {Y : C}

/-- Composition with a morphism of the underlying category on the right. -/
abbrev UnderlyingCategory.precomp {X X' : C} (g : X ⟶ X') (Y : C) : D.Map X' Y ⟶ D.Map X Y :=
  D.cyclePrecomp (U.equiv g).2 Y

/-- Composition with an identity on the right. -/
theorem UnderlyingCategory.precomp_id_apply (X Y : C) {m : ℤ} (z : (D.Map X Y).X m) :
    (U.precomp (𝟙 X) Y).f m z = z := by
  change D.comp (add_zero m) z (U.equiv (𝟙 X)).1 = z
  rw [U.equiv_id]
  exact D.comp_one z

/-- Composition with a composite on the right. -/
theorem UnderlyingCategory.precomp_comp_apply {X X' X'' : C} (g : X ⟶ X') (g' : X' ⟶ X'') (Y : C)
    {m : ℤ} (z : (D.Map X'' Y).X m) :
    (U.precomp (g ≫ g') Y).f m z = (U.precomp g Y).f m ((U.precomp g' Y).f m z) :=
  (U.comp_comp_right z g g').symm

/-- The family `T` is a cone from the chain `F` to `Y` with the cone family `f`. -/
structure IsStrictCone (F : ComposableArrows C n) (f : ConeFamily (D.Map (F.obj (Fin.last n)) Y) n)
    (T : D.Family (n + 1)) : Prop where
  /-- The restriction to the elements before the last one is the family of the chain. -/
  base : D.pullback ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ T =
    ofComposableArrows U.equiv F
  /-- The other elements are composites of the elements of `f` with morphisms of the chain. -/
  cone_eq (I : Finset (Fin (n + 2))) (a : Fin (n + 1)) (m : ℤ)
    (h : HasEnds I a.castSucc (Fin.last (n + 1)) m) :
    (⟨_, _, T.2 I h⟩ : Σ X Y : C, (D.Map X Y).X m) =
      ⟨F.obj a, Y, (U.precomp (F.map (homOfLE (Fin.le_last a))) Y).f m
        (f I (isCone_of_hasEnds h))⟩

variable {U} {F : ComposableArrows C n} {f : ConeFamily (D.Map (F.obj (Fin.last n)) Y) n}
  {T T' : D.Family (n + 1)}

private theorem exists_image_castSucc {J : Finset (Fin (n + 2))} {a b : Fin (n + 1)} {q : ℤ}
    (h : HasEnds J a.castSucc b.castSucc q) :
    ∃ J' : Finset (Fin (n + 1)), J'.image Fin.castSucc = J ∧ HasEnds J' a b q := by
  obtain ⟨J', rfl⟩ := DoldKan.exists_image_castSucc_eq (J := J) fun hj =>
    absurd (h.2.2.2.1 _ hj).2 (Fin.castSucc_lt_last b).not_ge
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨J', rfl, by simpa using h1, by simpa using h2, h3,
    fun i hi => h4 _ (mem_image_of_mem _ hi), ?_⟩
  rw [← h5, card_image_of_injective J' (Fin.castSucc_injective _)]

/-- The objects of a cone before the last one are the objects of the chain. -/
theorem IsStrictCone.obj_castSucc (h : IsStrictCone U F f T) (i : Fin (n + 1)) :
    T.1 i.castSucc = F.obj i :=
  congrArg (fun G : D.Family n => G.1 i) h.base

/-- The last object of a cone. -/
theorem IsStrictCone.obj_last (h : IsStrictCone U F f T) : T.1 (Fin.last (n + 1)) = Y :=
  congrArg (fun s => s.2.1) (h.cone_eq {(0 : Fin (n + 1)).castSucc, Fin.last (n + 1)} 0 0
    (hasEnds_pair (Fin.castSucc_lt_last _)))

/-- A cone on a chain is determined by its cone family. -/
theorem IsStrictCone.eq (h : IsStrictCone U F f T) (h' : IsStrictCone U F f T') : T = T' := by
  let ι : Fin (n + 1) →o Fin (n + 2) := ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩
  refine family_ext (funext fun i => ?_) fun I a b m hI => ?_
  · induction i using Fin.lastCases with
    | last => exact h.obj_last.trans h'.obj_last.symm
    | cast i => exact (h.obj_castSucc i).trans (h'.obj_castSucc i).symm
  · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hI.2.2.1.trans_le (Fin.le_last _)).ne
    induction b using Fin.lastCases with
    | last =>
      have e := (h.cone_eq _ _ _ hI).trans (h'.cone_eq _ _ _ hI).symm
      have key {X Z X' Z' : C} {x : (D.Map X Z).X m} {x' : (D.Map X' Z').X m}
          (e : (⟨X, Z, x⟩ : Σ X Y : C, (D.Map X Y).X m) = ⟨X', Z', x'⟩) : HEq x x' := by
        cases e; rfl
      exact key e
    | cast b =>
      obtain ⟨J, rfl, hJ⟩ := exists_image_castSucc hI
      have e := heq_snd (h.base.trans h'.base.symm) hJ hJ rfl rfl rfl
      rw [pullback_snd_of_injOn ι T hJ (Fin.castSucc_injective _).injOn,
        pullback_snd_of_injOn ι T' hJ (Fin.castSucc_injective _).injOn] at e
      exact e

section Construction

/-- The objects of a cone, indexed by the elements before the last one and one more element. -/
private def coneObj (F : ComposableArrows C n) (Y : C) : Option (Fin (n + 1)) → C
  | some i => F.obj i
  | none => Y

/-- The position of an element of `Fin (n + 2)`. -/
private def position : Fin (n + 2) → Option (Fin (n + 1)) := Fin.lastCases none some

private theorem position_castSucc (i : Fin (n + 1)) : position i.castSucc = some i :=
  Fin.lastCases_castSucc (motive := fun _ => Option (Fin (n + 1))) i

private theorem position_last : position (Fin.last (n + 1)) = none :=
  Fin.lastCases_last (motive := fun _ => Option (Fin (n + 1)))

variable (U)

/-- The coefficients of a cone. -/
private noncomputable def coneCoeff (F : ComposableArrows C n)
    (f : ConeFamily (D.Map (F.obj (Fin.last n)) Y) n) :
    ∀ (s t : Option (Fin (n + 1))) (_ : Finset (Fin (n + 2))) (m : ℤ),
      (D.Map (coneObj F Y s) (coneObj F Y t)).X m
  | some a, some b, I, m => D.coeff (ofComposableArrows U.equiv F)
      (I.preimage Fin.castSucc (Fin.castSucc_injective _).injOn) a b m
  | some a, none, I, m => (U.precomp (F.map (homOfLE (Fin.le_last a))) Y).f m (f.coeff I m)
  | none, _, _, _ => 0

/-- The cone on a chain with a given cone family. -/
private noncomputable def strictCone (F : ComposableArrows C n)
    (f : ConeFamily (D.Map (F.obj (Fin.last n)) Y) n) : D.Family (n + 1) :=
  ⟨fun i => coneObj F Y (position i), fun I {a b m} _ =>
    coneCoeff U F f (position a) (position b) I m⟩

private theorem isStrictCone_strictCone (F : ComposableArrows C n)
    (f : ConeFamily (D.Map (F.obj (Fin.last n)) Y) n) :
    IsStrictCone U F f (strictCone U F f) where
  base := by
    refine family_ext (funext fun i => ?_) fun J a b m hJ => ?_
    · change coneObj F Y (position i.castSucc) = _
      rw [position_castSucc]; rfl
    · rw [pullback_snd_of_injOn _ _ hJ (Fin.castSucc_injective _).injOn]
      change HEq (coneCoeff U F f (position a.castSucc) (position b.castSucc)
        (J.image Fin.castSucc) m) _
      rw [position_castSucc, position_castSucc]
      change HEq (D.coeff _ ((J.image Fin.castSucc).preimage Fin.castSucc _) a b m) _
      rw [show (J.image Fin.castSucc).preimage Fin.castSucc (Fin.castSucc_injective _).injOn = J by
        ext; simp, coeff_of _ hJ]
  cone_eq I a m h := by
    change (⟨coneObj F Y (position a.castSucc), coneObj F Y (position (Fin.last (n + 1))),
      coneCoeff U F f (position a.castSucc) (position (Fin.last (n + 1))) I m⟩ :
        Σ X Y : C, (D.Map X Y).X m) = _
    rw [position_castSucc, position_last]
    change (⟨F.obj a, Y, (U.precomp _ Y).f m (f.coeff I m)⟩ : Σ X Y : C, (D.Map X Y).X m) = _
    rw [f.coeff_of]

end Construction

/-- Every cone family belongs to a cone on the chain `F`. -/
theorem exists_isStrictCone (U : D.UnderlyingCategory) (F : ComposableArrows C n)
    (f : ConeFamily (D.Map (F.obj (Fin.last n)) Y) n) : ∃ T, IsStrictCone U F f T :=
  ⟨_, isStrictCone_strictCone U F f⟩

/-- A cone on a constant chain is a cone in the sense of `IsConeOver`. -/
theorem IsStrictCone.isConeOver {x : ComposableArrows C 0} {n : ℕ}
    {f : ConeFamily (D.Map (x.obj 0) Y) n} {T : D.Family (n + 1)}
    (h : IsStrictCone U (x.whiskerLeft (OrderHom.const (Fin (n + 1)) 0).monotone.functor) f T) :
    IsConeOver (ofComposableArrows U.equiv x) (ofComposableArrows U.equiv (ComposableArrows.mk₀ Y))
      T := by
  refine ⟨h.base.trans (ofComposableArrows_whiskerLeft U.equiv U.equiv_id _ _), ?_⟩
  refine family_ext (funext fun i => ?_) fun J a b q hJ => ?_
  · exact h.obj_last
  · exact absurd hJ.2.2.1 (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)

/-- The cone family of a cone on a constant chain. -/
theorem IsStrictCone.hasConeFamily {x : ComposableArrows C 0} {n : ℕ}
    {f : ConeFamily (D.Map (x.obj 0) Y) n} {T : D.Family (n + 1)}
    (h : IsStrictCone U (x.whiskerLeft (OrderHom.const (Fin (n + 1)) 0).monotone.functor) f T) :
    HasConeFamily T f := by
  intro I a m hI hI'
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 hI.2.2.1.ne
  refine (h.cone_eq I a m hI).trans ?_
  have e : (x.whiskerLeft (OrderHom.const (Fin (n + 1)) 0).monotone.functor).map
      (homOfLE (Fin.le_last a)) = 𝟙 (x.obj 0) := x.map_id 0
  rw [e]
  exact congrArg (fun z => (⟨x.obj 0, Y, z⟩ : Σ X Y : C, (D.Map X Y).X m))
    (U.precomp_id_apply (x.obj 0) Y (f I hI'))

section Coherent

variable (F f)

/-- The composite of an element of a cone with an element of its chain. -/
private theorem compose_precomp_coeff {a i : Fin (n + 1)} {J : Finset (Fin (n + 1))} {p q r : ℤ}
    (hJ : HasEnds J a i q) (h : p + q = r) (z : (D.Map (F.obj (Fin.last n)) Y).X p) :
    D.compose r ((U.precomp (F.map (homOfLE (Fin.le_last i))) Y).f p z)
        (D.coeff (ofComposableArrows U.equiv F) J a i q) =
      (U.precomp (F.map (homOfLE (Fin.le_last a))) Y).f r
        (if hq : q = 0 then cast (by rw [← h, hq, add_zero]) z else 0) := by
  by_cases hq : q = 0
  · subst hq
    obtain rfl : p = r := (add_zero p).symm.trans h
    rw [coeff_of _ hJ, ofComposableArrows_pair, dite_eq_left rfl]
    refine (compose_of (D := D) h _ _).trans ?_
    refine (U.precomp_comp_apply (F.map (homOfLE hJ.2.2.1.le)) (F.map (homOfLE (Fin.le_last i)))
      Y z).symm.trans ?_
    rw [← F.map_comp]
    rfl
  · rw [coeff_of _ hJ, ofComposableArrows_eq_zero _ _ _ hq, dite_eq_right hq, map_zero]
    exact compose_zero (D := D) _

/-- The coherence of a cone at a subset with ends `a` and the last element. -/
private def IsCoherentAt (U : D.UnderlyingCategory) (F : ComposableArrows C n)
    (f : ConeFamily (D.Map (F.obj (Fin.last n)) Y) n) (I : Finset (Fin (n + 2))) (a : Fin (n + 1))
    (m : ℤ) : Prop :=
  D.diff (coneCoeff U F f (some a) none I m) =
    ∑ i ∈ between I a.castSucc (Fin.last (n + 1)), signAt I i •
      (coneCoeff U F f (some a) none (I.erase i) (m - 1) -
        D.compose (m - 1) (coneCoeff U F f (position i) none (above I i) (#(above I i) - 2))
          (coneCoeff U F f (some a) (position i) (below I i) (#(below I i) - 2)))

private theorem isCoherentAt_iff {I : Finset (Fin (n + 2))} {a : Fin (n + 1)} {m : ℤ}
    (hI : HasEnds I a.castSucc (Fin.last (n + 1)) m) :
    D.diff (D.coeff (strictCone U F f) I a.castSucc (Fin.last (n + 1)) m) =
      D.boundary (strictCone U F f).1 (D.coeff (strictCone U F f)) I a.castSucc (Fin.last (n + 1))
        m ↔ IsCoherentAt U F f I a m := by
  have hb : D.boundary (strictCone U F f).1 (D.coeff (strictCone U F f)) I a.castSucc
      (Fin.last (n + 1)) m = D.boundary (strictCone U F f).1
        (fun I a b m => coneCoeff U F f (position a) (position b) I m) I a.castSucc
          (Fin.last (n + 1)) m :=
    boundary_congr (D := D) _ _ hI fun I' a b m _ h => coeff_of _ h
  rw [hb, coeff_of _ hI]
  change D.diff (coneCoeff U F f (position a.castSucc) (position (Fin.last (n + 1))) I m) =
    ∑ i ∈ between I a.castSucc (Fin.last (n + 1)), signAt I i •
      (coneCoeff U F f (position a.castSucc) (position (Fin.last (n + 1))) (I.erase i) (m - 1) -
        D.compose (m - 1) (coneCoeff U F f (position i) (position (Fin.last (n + 1)))
          (above I i) (#(above I i) - 2))
          (coneCoeff U F f (position a.castSucc) (position i) (below I i) (#(below I i) - 2))) ↔ _
  rw [position_castSucc, position_last]
  rfl

private theorem isCoherentAt_of_const {I : Finset (Fin (n + 2))} {a : Fin (n + 1)} {m : ℤ}
    (hI : HasEnds I a.castSucc (Fin.last (n + 1)) m)
    (h : IsCoherentAt U ((ComposableArrows.mk₀ (F.obj (Fin.last n))).whiskerLeft
      (OrderHom.const (Fin (n + 1)) 0).monotone.functor) f I a m) :
    IsCoherentAt U F f I a m := by
  let F₀ := (ComposableArrows.mk₀ (F.obj (Fin.last n))).whiskerLeft
    (OrderHom.const (Fin (n + 1)) 0).monotone.functor
  let P := U.precomp (F.map (homOfLE (Fin.le_last a))) Y
  have e₀ (j : Fin (n + 1)) (J : Finset (Fin (n + 2))) (q : ℤ) :
      coneCoeff U F₀ f (some j) none J q = f.coeff J q := U.precomp_id_apply _ Y _
  have e (J : Finset (Fin (n + 2))) (q : ℤ) : coneCoeff U F f (some a) none J q =
      P.f q (coneCoeff U F₀ f (some a) none J q) := congrArg (P.f q) (e₀ a J q).symm
  have hd (z : (D.Map (F.obj (Fin.last n)) Y).X m) : D.diff (P.f m z) = P.f (m - 1) (D.diff z) :=
    (ConcreteCategory.congr_hom (P.comm m (m - 1)) z)
  refine ((congrArg D.diff (e I m)).trans (hd _)).trans ?_
  refine (congrArg (P.f (m - 1)) h).trans ((map_sum _ _ _).trans (sum_congr rfl fun i hi => ?_))
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (mem_filter.1 hi).2.2.ne
  have hb := hI.below hi
  refine (map_zsmul _ _ _).trans (congrArg _ ((map_sub _ _ _).trans
    (congrArg₂ _ (e _ _).symm ?_)))
  rw [position_castSucc]
  obtain ⟨J, hJ, hJ'⟩ := exists_image_castSucc hb
  have hpre : (below I i.castSucc).preimage Fin.castSucc (Fin.castSucc_injective _).injOn = J := by
    rw [← hJ]; ext; simp
  change P.f (m - 1) (D.compose (m - 1) ((U.precomp (F₀.map _) Y).f _ (f.coeff _ _))
    (D.coeff (ofComposableArrows U.equiv F₀) (preimage _ _ _) a i _)) =
      D.compose (m - 1) ((U.precomp (F.map _) Y).f _ (f.coeff _ _))
        (D.coeff (ofComposableArrows U.equiv F) (preimage _ _ _) a i _)
  rw [hpre, compose_precomp_coeff F hJ' (hI.degree_add hi)]
  refine congrArg (P.f (m - 1)) ((compose_precomp_coeff F₀ hJ' (hI.degree_add hi) _).trans ?_)
  exact U.precomp_id_apply _ Y _

end Coherent

/-- A cone on a chain is coherent if its cone family is coherent. -/
theorem IsStrictCone.isCoherent (h : IsStrictCone U F f T) (hf : f.IsCoherent) :
    D.IsCoherent T := by
  obtain rfl := h.eq (isStrictCone_strictCone U F f)
  have h₀ := isStrictCone_strictCone U ((ComposableArrows.mk₀ (F.obj (Fin.last n))).whiskerLeft
    (OrderHom.const (Fin (n + 1)) 0).monotone.functor) f
  have hc := (h₀.isConeOver.isCoherent_iff h₀.hasConeFamily).2 hf
  rw [DGCategory.isCoherent_iff] at hc ⊢
  intro I a b m hI
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hI.2.2.1.trans_le (Fin.le_last _)).ne
  induction b using Fin.lastCases with
  | last =>
    exact (isCoherentAt_iff F f hI).2 (isCoherentAt_of_const F f hI
      ((isCoherentAt_iff ((ComposableArrows.mk₀ (F.obj (Fin.last n))).whiskerLeft
        (OrderHom.const (Fin (n + 1)) 0).monotone.functor) f hI).1 (hc _ _ _ _ hI)))
  | cast b =>
    let ι : Fin (n + 1) →o Fin (n + 2) := ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩
    obtain ⟨J, rfl, hJ⟩ := exists_image_castSucc hI
    have hι (J : Finset (Fin (n + 1))) : Set.InjOn ι J := (Fin.castSucc_injective _).injOn
    have h3 : D.IsCoherent (D.pullback ι (strictCone U F f)) :=
      h.base ▸ isCoherent_ofComposableArrows U.equiv (fun _ _ _ => U.equiv_comp) F
    have h4 := (DGCategory.isCoherent_iff _).1 h3 _ _ _ _ hJ
    exact (congrArg D.diff (pullbackCoeff_of_injOn ι _ hJ (hι J))).symm.trans
      (h4.trans (boundary_image _ (D.coeff (strictCone U F f)) ι (pullbackCoeff ι _) hJ (hι J)
        fun I a b q _ hI => pullbackCoeff_of_injOn ι _ hI (hι I)))

open HigherAlgebra.RightMappingSpace in
/-- The restriction of a cone along the extension of a monotone map `α` is a cone on the restricted
chain. Its cone family comes from the restriction of `f` and a morphism of the chain. -/
theorem IsStrictCone.pullback (h : IsStrictCone U F f T) {l : ℕ} (α : ⦋l⦌ ⟶ ⦋n⦌)
    {f' : ConeFamily (D.Map (F.obj (α.toOrderHom (Fin.last l))) Y) l}
    (hf' : f'.toSimplexFamily = (f.toSimplexFamily.pullback α).map
      (U.precomp (F.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last l))))) Y)) :
    IsStrictCone U (F.whiskerLeft α.toOrderHom.monotone.functor) f'
      (D.pullback (extendLast α.toOrderHom) T) where
  base := by
    rw [← pullback_comp]
    refine Eq.trans ?_ (ofComposableArrows_whiskerLeft U.equiv U.equiv_id α.toOrderHom F).symm
    rw [← h.base, ← pullback_comp]
    congr 1
    ext i : 2
    exact extendLast_castSucc α.toOrderHom i
  cone_eq I a m hI := by
    let β := extendLast α.toOrderHom
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hI.nonneg
    have hc := isCone_of_hasEnds hI
    have hβa : β a.castSucc = (α.toOrderHom a).castSucc := extendLast_castSucc _ _
    have hβl : β (Fin.last (l + 1)) = Fin.last (n + 1) := extendLast_last _
    obtain ⟨σ, hσ, rfl⟩ := hc.exists_cone_eq
    let σ' : ⦋m⦌ ⟶ ⦋l⦌ := SimplexCategory.mkHom σ
    let g := F.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last l))))
    have im : (cone σ).image β = cone (σ' ≫ α).toOrderHom := by
      rw [cone, image_insert, hβl, image_image]
      exact congrArg _ (image_congr fun i _ => extendLast_castSucc _ _)
    have hinj : Function.Injective (σ' ≫ α).toOrderHom ↔ Set.InjOn β (cone σ) := by
      rw [← card_image_iff, im, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
        card_image_of_injective univ (f := fun i => (σ i).castSucc)
          fun a b hh => hσ (Fin.castSucc_injective _ hh), add_left_inj, card_image_iff]
      exact ⟨fun h => ((Fin.castSucc_injective _).comp h).injOn,
        fun h a b e => h (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) (congrArg _ e)⟩
    -- The element of `f'` comes from the element of `f` at the image.
    have key : f' (cone σ) hc = (U.precomp g Y).f m (f.coeff ((cone σ).image β) m) := by
      have e := congrFun₂ hf' m σ'
      have e₁ : f'.toSimplexFamily m σ' = coneSign m • f'.coeff (cone σ) m :=
        f'.toSimplexFamily_of_injective hσ
      have e₂ : f.toSimplexFamily m (σ' ≫ α) = coneSign m • f.coeff ((cone σ).image β) m := by
        by_cases hh : Function.Injective (σ' ≫ α).toOrderHom
        · rw [im]; exact f.toSimplexFamily_of_injective hh
        · rw [f.toSimplexFamily_eq_zero hh, f.coeff_eq_zero, smul_zero]
          intro hh'
          exact hh (hinj.2 (card_image_iff.1 (by have := hh'.2.2; have := hc.2.2; lia)))
      have e₃ : coneSign m • f'.coeff (cone σ) m =
          coneSign m • (U.precomp g Y).f m (f.coeff ((cone σ).image β) m) :=
        e₁.symm.trans (e.trans ((congrArg ((U.precomp g Y).f m) e₂).trans (map_zsmul _ _ _)))
      have e₄ := congrArg (coneSign m • ·) e₃
      simp only [smul_smul, coneSign_mul_self, one_smul] at e₄
      exact (f'.coeff_of hc).symm.trans e₄
    have e : (U.precomp (F.map (homOfLE (α.toOrderHom.monotone (Fin.le_last a)))) Y).f m
        (f' (cone σ) hc) = (U.precomp (F.map (homOfLE (Fin.le_last (α.toOrderHom a)))) Y).f m
          (f.coeff ((cone σ).image β) m) := by
      rw [key]
      refine (U.precomp_comp_apply _ g Y _).symm.trans ?_
      rw [← F.map_comp]
    refine Eq.trans ?_ (congrArg (fun z => (⟨F.obj (α.toOrderHom a), Y, z⟩ :
      Σ X Y : C, (D.Map X Y).X (m : ℤ))) e.symm)
    by_cases hi : Set.InjOn β (cone σ)
    · rw [pullback_snd_of_injOn β T hI hi]
      have gen {J : Finset (Fin (n + 2))} {b c : Fin (n + 2)} (hJ : HasEnds J b c m)
          (hb : b = (α.toOrderHom a).castSucc) (hc : c = Fin.last (n + 1)) :
          (⟨_, _, T.2 J hJ⟩ : Σ X Y : C, (D.Map X Y).X (m : ℤ)) = ⟨F.obj (α.toOrderHom a), Y,
            (U.precomp (F.map (homOfLE (Fin.le_last (α.toOrderHom a)))) Y).f m (f.coeff J m)⟩ := by
        subst hb hc
        exact (h.cone_eq J _ m hJ).trans (by rw [f.coeff_of (isCone_of_hasEnds hJ)])
      exact gen (hI.image β hi) hβa hβl
    · have hne : β a.castSucc ≠ β (Fin.last (l + 1)) := by
        rw [hβa, hβl]; exact (Fin.castSucc_lt_last _).ne
      have h0 : (D.pullback β T).2 (cone σ) hI = 0 :=
        (pullback_snd hI).trans (pullbackCoeff_eq_zero β T hi fun hh => hne hh.1)
      rw [h0, f.coeff_eq_zero fun hh => hi (card_image_iff.1 (by
        have := hh.2.2; have := hc.2.2; lia)), map_zero]
      have gen {X Z X' Z' : C} (hX : X = X') (hZ : Z = Z') :
          (⟨X, Z, 0⟩ : Σ X Y : C, (D.Map X Y).X (m : ℤ)) = ⟨X', Z', 0⟩ := by
        subst hX hZ; rfl
      exact gen ((congrArg T.1 hβa).trans (h.obj_castSucc _)) ((congrArg T.1 hβl).trans h.obj_last)

end HigherAlgebra.DGCategory
