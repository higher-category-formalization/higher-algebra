module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.Data.Finset.Sort
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Attaching the fundamental cube

HA 4.1.5.2–7. A subset labels the interior vertices of an ordinal with both endpoints
marked. Off the punctured subcomplex, the images of the tails of a chain recover
these labels uniquely, even when some steps in the chain are identities.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace HigherAlgebra.FundamentalCube

variable {n k : ℕ}

/-- The object indexed by r represents [r + 1] in the category defining T_{n+1}. -/
@[ext] structure Stage (n : ℕ) where
  index : Fin (n + 1)

abbrev Stage.vertices (x : Stage n) := Fin (x.index.val + 2)

/-- The arrows of the bounded injective simplex category. -/
abbrev Hom (x y : Stage n) := x.vertices ↪o y.vertices

instance : SmallCategory (Stage n) where
  Hom := Hom
  id _ := RelEmbedding.refl _
  comp f g := f.trans g

/-- Inclusion into the simplex category. -/
@[expose] def forget (n : ℕ) : Stage n ⥤ _root_.SimplexCategory where
  obj x := ⦋x.index.val + 1⦌
  map {x y} f := SimplexCategory.Hom.mk ⟨fun i ↦ (show Hom x y from f) i,
    (show Hom x y from f).monotone⟩

/-- The label of an interior vertex after adjoining the endpoints. -/
@[expose] def middle (i : Fin n) : Fin (n + 2) := i.castSucc.succ

/-- Insert both endpoints around a subset of the n interior vertices. -/
@[expose] def support (s : Finset (Fin n)) : Finset (Fin (n + 2)) :=
  insert 0 (insert (Fin.last (n + 1)) (s.image middle))

private theorem bounds (s : Finset (Fin n)) :
    1 < (support s).card ∧ (support s).card ≤ n + 2 := by
  refine ⟨Finset.one_lt_card.mpr ⟨0, by simp [support], Fin.last (n + 1),
    by simp [support], by simp⟩, ?_⟩
  simpa using (support s).card_le_univ

/-- The ordinal with one vertex for each selected label and two further endpoints. -/
@[expose] def stage (s : Finset (Fin n)) : Stage n :=
  ⟨⟨(support s).card - 2, by have := bounds s; omega⟩⟩

/-- The domain of the enumeration has precisely the size of the augmented subset. -/
theorem size (s : Finset (Fin n)) :
    (support s).card = (stage s).index.val + 2 := by
  have := bounds s
  simp only [stage]
  omega

/-- Increasing enumeration, including the two endpoints. -/
@[expose] def enumeration (s : Finset (Fin n)) : (stage s).vertices ↪o Fin (n + 2) :=
  (support s).orderEmbOfFin (size s)

/-- Adjoining endpoints preserves inclusions. -/
theorem support_mono {s t : Finset (Fin n)} (h : s ≤ t) : support s ⊆ support t :=
  Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_mono _ h))

/-- Reindex a vertex by the position of its label in the larger support. -/
@[expose] def inclusion {s t : Finset (Fin n)} (h : s ≤ t) : Hom (stage s) (stage t) :=
  ((support s).orderIsoOfFin (size s)).toOrderEmbedding.trans
    ((OrderEmbedding.ofStrictMono (fun i : ↥(support s) ↦
      (⟨i.val, support_mono h i.property⟩ : ↥(support t))) (fun _ _ h ↦ h)).trans
        ((support t).orderIsoOfFin (size t)).symm.toOrderEmbedding)

private theorem inclusion_apply {s t : Finset (Fin n)} (h : s ≤ t) (a : (stage s).vertices) :
    enumeration t (inclusion h a) = enumeration s a :=
  congrArg Subtype.val (((support t).orderIsoOfFin (size t)).apply_symm_apply
    ⟨enumeration s a, support_mono h ((support s).orderEmbOfFin_mem (size s) a)⟩)

/-- HA 4.1.5.2. Inclusions preserve the labels of all vertices. -/
@[expose] def fundamental (n : ℕ) : Finset (Fin n) ⥤ Stage n where
  obj := stage
  map f := inclusion (leOfHom f)
  map_id s := by
    apply RelEmbedding.ext
    intro a
    exact (enumeration s).injective (inclusion_apply (le_refl s) a)
  map_comp {s t u} f g := by
    apply RelEmbedding.ext
    intro a
    apply (enumeration u).injective
    exact (inclusion_apply (leOfHom (f ≫ g)) a).trans ((inclusion_apply (leOfHom g)
      (inclusion (leOfHom f) a)).trans (inclusion_apply _ a)).symm

/-- The nerve of the power set. -/
abbrev cube (n : ℕ) := nerve (Finset (Fin n))

/-- The fundamental cube in the nerve of the injective stage. -/
@[expose] def gamma (n : ℕ) : cube n ⟶ nerve (Stage n) := nerveMap (fundamental n)

/-- View the vertices of a bounded ordinal as an initial segment of the largest ordinal. -/
@[expose] def into (x : Stage n) : x.vertices ↪o Fin (n + 2) :=
  Fin.castLEOrderEmb (by have := x.index.isLt; omega)

/-- The image contains both endpoints of the ambient ordinal. -/
@[expose] def hits {x : Stage n} (e : x.vertices ↪o Fin (n + 2)) : Prop :=
  0 ∈ Set.range e ∧ Fin.last (n + 1) ∈ Set.range e

/-- A restriction from [1] to [n+1] hits both endpoints. Since the maps are increasing,
this restriction is exactly the distinguished edge, also when n = 0. -/
@[expose] def containsEdge (X : Fin (k + 1) ⥤ Stage n) : Prop :=
  ∃ (i j : Fin (k + 1)) (f : i ⟶ j), (X.obj i).index.val = 0 ∧
    (X.obj j).index.val = n ∧ hits ((show Hom _ _ from X.map f).trans (into (X.obj j)))

/-- Chains omitting at least one of the two extreme subsets. -/
@[expose] def boundary (n : ℕ) : (cube n).Subcomplex where
  obj _ := {X | ¬ ((∃ i, X.obj i = ⊥) ∧ (∃ j, X.obj j = ⊤))}
  map {a b} f X h := by
    let F := (SimplexCategory.toCat.map f.unop).toFunctor
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact h ⟨⟨F.obj i, hi⟩, ⟨F.obj j, hj⟩⟩

/-- Avoid the endpoint edge on every restriction, including degenerate restrictions. -/
@[expose] def punctured (n : ℕ) : (nerve (Stage n)).Subcomplex where
  obj _ := {X | ¬ containsEdge X}
  map {a b} f X h := by
    let F := (SimplexCategory.toCat.map f.unop).toFunctor
    rintro ⟨i, j, g, hi, hj, he⟩
    exact h ⟨F.obj i, F.obj j, F.map g, hi, hj, he⟩

private theorem mid_mem (s : Finset (Fin n)) (i : Fin n) :
    middle i ∈ support s ↔ i ∈ s := by
  have h : middle i ≠ Fin.last (n + 1) := by
    intro he
    have hh := congrArg Fin.val he
    simp [middle] at hh
    omega
  have hi : Function.Injective (@middle n) := fun _ _ e ↦
    Fin.ext (Nat.succ.inj (congrArg Fin.val e))
  simp [support, h, hi.eq_iff, show middle i ≠ 0 by simp [middle]]

private theorem extremes (s : Finset (Fin n)) :
    hits (enumeration s) := by
  unfold hits enumeration
  rw [Finset.range_orderEmbOfFin]
  simp [support]

private theorem full {x : Stage n} (h : x.index.val = n)
    (f g : x.vertices ↪o Fin (n + 2)) : f = g := by
  have hc : (Finset.univ : Finset (Fin (n + 2))).card = x.index.val + 2 := by simp [h]
  exact (Finset.orderEmbOfFin_unique' hc (f := f) (fun _ ↦ Finset.mem_univ _)).trans
    (Finset.orderEmbOfFin_unique' hc (f := g) (fun _ ↦ Finset.mem_univ _)).symm

private theorem card_top (s : Finset (Fin n)) : (stage s).index.val = n ↔ s = ⊤ := by
  have := size s
  have hu : support s = Finset.univ ↔ s = ⊤ := by
    constructor
    · intro h
      exact top_unique (fun i _ ↦ (mid_mem s i).mp (by simp [h]))
    · rintro rfl
      ext a
      simp only [Finset.mem_univ, iff_true]
      by_cases ha : a = 0
      · simp [ha, support]
      by_cases hb : a = Fin.last (n + 1)
      · simp [hb, support]
      have ha' : a.val ≠ 0 := fun h ↦ ha (Fin.ext h)
      have hb' : a.val ≠ n + 1 := fun h ↦ hb (Fin.ext h)
      let i : Fin n := ⟨a.val - 1, by omega⟩
      have he : a = middle i := Fin.ext (by simp [i, middle]; omega)
      rw [he, mid_mem]
      exact Finset.mem_univ _
  rw [← hu, ← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  omega

private theorem card_bottom (s : Finset (Fin n)) : (stage s).index.val = 0 ↔ s = ⊥ := by
  have := size s
  constructor
  · intro h
    by_contra he
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hsub : ({0, Fin.last (n + 1), middle i} : Finset _) ⊆ support s := by
      simp [Finset.insert_subset_iff, (mid_mem s i).mpr hi, show 0 ∈ support s by simp [support],
        show Fin.last (n + 1) ∈ support s by simp [support]]
    have hle := Finset.card_le_card hsub
    have hm : Fin.last (n + 1) ≠ middle i := by
      intro e
      have he := congrArg Fin.val e
      simp [middle] at he
      omega
    rw [Finset.card_triple_eq_three_iff.mpr ⟨by simp, by simp [eq_comm, middle], hm⟩] at hle
    omega
  · rintro rfl
    change (support ∅).card = _ at this
    rw [show support (∅ : Finset (Fin n)) = {0, Fin.last (n + 1)} by simp [support],
      Finset.card_pair (by simp)] at this
    omega

/-- Membership in the boundary is detected on the two extreme vertices. -/
theorem mem_boundary_iff (X : Fin (k + 1) ⥤ Finset (Fin n)) :
    X ∈ (boundary n).obj (op ⦋k⦌) ↔ ¬ (X.obj 0 = ⊥ ∧ X.obj (Fin.last k) = ⊤) := by
  constructor
  · exact fun h he ↦ h ⟨⟨0, he.1⟩, ⟨Fin.last k, he.2⟩⟩
  · rintro h ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact h ⟨bot_unique ((leOfHom (X.map (homOfLE (Fin.zero_le i)))).trans_eq hi),
      top_unique (hj ▸ leOfHom (X.map (homOfLE (Fin.le_last j))) : ⊤ ≤ X.obj (Fin.last k))⟩

private theorem outside (X : Fin (k + 1) ⥤ Finset (Fin n)) :
    containsEdge (X ⋙ fundamental n) ↔ X.obj 0 = ⊥ ∧ X.obj (Fin.last k) = ⊤ := by
  constructor
  · rintro ⟨i, j, _, hi, hj, _⟩
    exact not_not.mp (fun h ↦ (mem_boundary_iff X).mpr h
      ⟨⟨i, (card_bottom _).mp hi⟩, ⟨j, (card_top _).mp hj⟩⟩)
  · rintro ⟨h₁, h₂⟩
    let f := homOfLE (Fin.zero_le (Fin.last k))
    have h := (card_top _).mpr h₂
    refine ⟨0, Fin.last k, f, (card_bottom _).mpr h₁, h, ?_⟩
    change hits ((inclusion (leOfHom (X.map f))).trans (into (stage (X.obj (Fin.last k)))))
    rw [full h (into _) (enumeration _)]
    have e : (inclusion (leOfHom (X.map f))).trans (enumeration _) = enumeration (X.obj 0) :=
      RelEmbedding.ext (inclusion_apply _)
    rw [e]
    exact extremes _

/-- HA 4.1.5.6, simplex by simplex. -/
theorem mem_punctured_iff (X : Fin (k + 1) ⥤ Finset (Fin n)) :
    (gamma n).app (op ⦋k⦌) X ∈ (punctured n).obj (op ⦋k⦌) ↔
      X ∈ (boundary n).obj (op ⦋k⦌) :=
  (not_congr (outside X)).trans (mem_boundary_iff X).symm

/-- Restriction of the fundamental cube to its boundary. -/
@[expose] def boundaryMap (n : ℕ) : (boundary n).toSSet ⟶ (punctured n).toSSet :=
  SSet.Subcomplex.lift ((boundary n).ι ≫ gamma n) (by
    rintro ⟨k⟩ _ ⟨⟨X, hX⟩, rfl⟩
    exact (mem_punctured_iff X).mpr hX)

/-- HA 4.1.5.6. The boundary is precisely the inverse image. -/
theorem isPullback (n : ℕ) :
    IsPullback (boundaryMap n) (boundary n).ι (punctured n).ι (gamma n) where
  w := rfl
  isLimit' := ⟨evaluationJointlyReflectsLimits _ fun ⟨k⟩ ↦ by
    induction k using SimplexCategory.rec with | _ k
    refine (isLimitMapConePullbackConeEquiv _ _).2 (IsPullback.isLimit ?_)
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨rfl, fun _ _ h ↦ Subtype.ext h.2, ?_⟩
    rintro ⟨Y, hY⟩ X he
    change Y = (gamma n).app (op ⦋k⦌) X at he
    subst Y
    exact ⟨⟨X, (mem_punctured_iff X).mp hY⟩, rfl, rfl⟩⟩

private abbrev arrow {x y : Stage n} (f : x ⟶ y) : Hom x y := f

private def tail (X : Fin (k + 1) ⥤ Stage n) (i : Fin (k + 1)) :
    (X.obj i).vertices ↪o Fin (n + 2) :=
  (arrow (X.map (homOfLE (Fin.le_last i)))).trans (into (X.obj (Fin.last k)))

private theorem tail_map (X : Fin (k + 1) ⥤ Stage n) {i j : Fin (k + 1)}
    (f : i ⟶ j) (a : (X.obj i).vertices) :
    tail X j (arrow (X.map f) a) = tail X i a := by
  let g := homOfLE (Fin.le_last j)
  change into _ (arrow (X.map f ≫ X.map g) a) = _
  rw [← X.map_comp, show f ≫ g = homOfLE (Fin.le_last i) from Subsingleton.elim _ _]
  rfl

/-- An earlier vertex still has just two points, hence maps onto the source of the edge.
Later vertices retain both endpoints by functoriality. -/
private theorem all_hits {X : Fin (k + 1) ⥤ Stage n} (h : containsEdge X)
    (l : Fin (k + 1)) : hits (tail X l) := by
  obtain ⟨i, j, f, hi, hj, he⟩ := h
  have e : (arrow (X.map f)).trans (into (X.obj j)) = tail X i := by
    rw [full hj (into _) (tail X j)]
    exact RelEmbedding.ext (tail_map X f)
  rw [e] at he
  rcases le_total i l with hil | hli
  · have sub : Set.range (tail X i) ⊆ Set.range (tail X l) := by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, tail_map X (homOfLE hil) a⟩
    exact ⟨sub he.1, sub he.2⟩
  · let g := arrow (X.map (homOfLE hli))
    have hc := Fintype.card_le_of_injective g g.injective
    simp only [Stage.vertices, Fintype.card_fin] at hc
    have hs := ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨g.injective, by simp only [Stage.vertices, Fintype.card_fin]; omega⟩).2
    have sub : Set.range (tail X i) ⊆ Set.range (tail X l) := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := hs a
      exact ⟨b, (tail_map X (homOfLE hli) b).symm⟩
    exact ⟨sub he.1, sub he.2⟩

open scoped Classical in
private def interior {x : Stage n} (e : x.vertices ↪o Fin (n + 2)) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ middle i ∈ Set.range e)

private theorem recover (s : Finset (Fin n)) : interior (enumeration s) = s := by
  ext i
  simp [interior, enumeration, Finset.range_orderEmbOfFin, mid_mem]

private theorem tails_gamma (X : Fin (k + 1) ⥤ Finset (Fin n))
    (h : X.obj (Fin.last k) = ⊤) (i : Fin (k + 1)) :
    tail (X ⋙ fundamental n) i = enumeration (X.obj i) := by
  let f := homOfLE (Fin.le_last i)
  change (inclusion (leOfHom (X.map f))).trans (into (stage (X.obj (Fin.last k)))) = _
  rw [full ((card_top _).mpr h) (into _) (enumeration _)]
  exact RelEmbedding.ext (inclusion_apply _)

private theorem uniqueness (X Y : Fin (k + 1) ⥤ Finset (Fin n))
    (hX : X ∉ (boundary n).obj (op ⦋k⦌)) (hY : Y ∉ (boundary n).obj (op ⦋k⦌))
    (h : X ⋙ fundamental n = Y ⋙ fundamental n) : X = Y := by
  have hx := not_not.mp (mt (mem_boundary_iff X).mpr hX)
  have hy := not_not.mp (mt (mem_boundary_iff Y).mpr hY)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [← recover (X.obj i), ← recover (Y.obj i), ← tails_gamma X hx.2,
    ← tails_gamma Y hy.2]
  exact congrArg (fun Z : Fin (k + 1) ⥤ Stage n ↦ interior (tail Z i)) h

private theorem image_eq {x : Stage n} (e : x.vertices ↪o Fin (n + 2)) (h : hits e) :
    Finset.univ.image e = support (interior e) := by
  ext a
  rw [Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  by_cases ha : a = 0
  · subst a
    exact iff_of_true h.1 (by simp [support])
  by_cases hb : a = Fin.last (n + 1)
  · subst a
    exact iff_of_true h.2 (by simp [support])
  have ha' : a.val ≠ 0 := fun he ↦ ha (Fin.ext he)
  have hb' : a.val ≠ n + 1 := fun he ↦ hb (Fin.ext he)
  let i : Fin n := ⟨a.val - 1, by omega⟩
  rw [show a = middle i from Fin.ext (by simp [middle, i]; omega), mid_mem]
  simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]

private theorem reconstruct {x : Stage n} (e : x.vertices ↪o Fin (n + 2)) (h : hits e) :
    stage (interior e) = x := by
  have hc := size (interior e)
  rw [← image_eq e h, Finset.card_image_of_injective _ e.injective, Finset.card_univ,
    Fintype.card_fin] at hc
  exact Stage.ext (Fin.ext (by omega))

private theorem transport {s : Finset (Fin n)} {x : Stage n} (h : stage s = x)
    (e : x.vertices ↪o Fin (n + 2)) (he : Finset.univ.image e = support s)
    (a : (stage s).vertices) :
    e (arrow (eqToHom h) a) = enumeration s a := by
  subst x
  have eq : e = enumeration s := Finset.orderEmbOfFin_unique' (size s) (by
    intro i
    rw [← he]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [eq]
  rfl

/-- Remove both endpoints from the range of each composite into the last ordinal. -/
private def chain (X : Fin (k + 1) ⥤ Stage n) : Fin (k + 1) ⥤ Finset (Fin n) where
  obj i := interior (tail X i)
  map {i j} f := homOfLE (by
    intro a ha
    simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨x, hx⟩ := ha
    exact ⟨_, (tail_map X f x).trans hx⟩)

/-- Comparison of arrows after transporting their sources and targets.
Postcomposition with the tail makes both sides send a vertex to its original label. -/
private theorem lift_chain (X : Fin (k + 1) ⥤ Stage n) (h : containsEdge X) :
    chain X ⋙ fundamental n = X := by
  have hobj : ∀ i, (chain X ⋙ fundamental n).obj i = X.obj i :=
    fun i ↦ reconstruct (tail X i) (all_hits h i)
  refine CategoryTheory.Functor.ext hobj ?_
  intro i j f
  rw [← Category.assoc, ← cancel_mono (eqToHom (hobj j))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  apply RelEmbedding.ext
  intro a
  apply (tail X j).injective
  change tail X j (arrow (eqToHom (hobj j))
    (inclusion (leOfHom ((chain X).map f)) a)) =
      tail X j (arrow (X.map f) (arrow (eqToHom (hobj i)) a))
  rw [tail_map]
  exact (transport (s := (chain X).obj j) (hobj j) (tail X j) (image_eq _ (all_hits h j))
    (inclusion (leOfHom ((chain X).map f)) a)).trans
      ((inclusion_apply (leOfHom ((chain X).map f)) a).trans
        (transport (s := (chain X).obj i) (hobj i) (tail X i) (image_eq _ (all_hits h i)) a).symm)

/-- HA 4.1.5.7. Attach the entire power-set nerve along its boundary. -/
theorem isPushout (n : ℕ) :
    IsPushout (boundaryMap n) (boundary n).ι (punctured n).ι (gamma n) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ fun ⟨k⟩ ↦ by
    induction k using SimplexCategory.rec with | _ k
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono'
      ((isPullback n).map ((evaluation _ _).obj (op ⦋k⦌))) ?_ ?_
    · ext X
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      by_cases h : containsEdge X
      · exact Or.inr ⟨chain X, lift_chain X h⟩
      · exact Or.inl ⟨⟨X, h⟩, rfl⟩
    · intro X Y hX hY he
      exact uniqueness X Y (fun hx ↦ hX ⟨⟨X, hx⟩, rfl⟩)
        (fun hy ↦ hY ⟨⟨Y, hy⟩, rfl⟩) he⟩

end HigherAlgebra.FundamentalCube
