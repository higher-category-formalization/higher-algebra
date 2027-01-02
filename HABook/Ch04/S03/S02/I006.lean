module

public import HASpec.Ch04.S03.S02.I006
-- The inert and coCartesian edges of `BM⊗` are described by private lemmas in this file.
import all HABook.Ch04.S03.S02.I001
-- The universal property of the left-module simplicial set is private in this file.
import all HABook.Ch04.S03.S02.I005
import HigherAlgebra.Operad.BifunctorEdges
import HigherAlgebra.Operad.LeftModuleOperads.FamilyEvaluation
import HigherAlgebra.Operad.LeftModuleOperads.PullbackInertEdges
import HigherAlgebra.Operad.LeftModuleOperads.TrivialContractions

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HASpec.Bimodules
open HigherAlgebra.FinitePointed (smashFunctor smashPair)
open HigherAlgebra.Operad (IsUniversalAlgebraFamily TrivialContraction trivialOperad)
open HigherToposTheory (nerveEdge trivialKanFibrations)
open scoped Simplicial

universe u

namespace HABook

/-! ### Functors to finite pointed sets -/

/-- Two functors to finite pointed sets are equal if they have the same numbers of elements and the
same values. -/
private theorem functor_ext {C : Type u} [SmallCategory C] {F G : C ⥤ FinitePointed.{u}}
    (h : ∀ X, (F.obj X).arity = (G.obj X).arity)
    (hmap : ∀ {X Y : C} (f : X ⟶ Y) (i : Fin (F.obj X).arity) (j : Fin (F.obj Y).arity)
      (i' : Fin (G.obj X).arity) (j' : Fin (G.obj Y).arity), i.val = i'.val → j.val = j'.val →
      ((F.map f).toFun (some ⟨i⟩) = some ⟨j⟩ ↔ (G.map f).toFun (some ⟨i'⟩) = some ⟨j'⟩)) :
    F = G := by
  refine CategoryTheory.Functor.hext (fun X ↦ congrArg FinitePointed.obj (h X)) fun X Y f ↦ ?_
  refine finitePointed_hom_heq (h X) (h Y) _ _ fun i i' hi ↦ Option.ext fun k ↦ ?_
  constructor
  · intro hk
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hk
    refine Option.map_eq_some_iff.2 ⟨⟨j.down.cast (h Y)⟩, ?_, rfl⟩
    exact (hmap f i j.down i' _ hi rfl).1 hj
  · intro hk
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hk
    refine Option.map_eq_some_iff.2 ⟨⟨j.down.cast (h Y).symm⟩, ?_, rfl⟩
    exact (hmap f i _ i' j.down hi rfl).2 hj

/-! ### The module entries of an object of `LM⊗` -/

/-- The positions of the module entries. -/
private def moduleEntries (X : LMObj.{u}) : List (Fin X.base.arity) :=
  (List.finRange X.base.arity).filter fun i ↦ X.isModule ⟨i⟩

private theorem prElems_assocToRM (X : LMObj.{u}) (Y : AssocObj.{u}) :
    prElems X (assocToRM.obj Y) =
      (moduleEntries X).flatMap fun i ↦ (List.finRange Y.base.arity).map (i, ·) := by
  change ((List.finRange X.base.arity).flatMap fun i ↦ ((List.finRange Y.base.arity).filter
    fun j ↦ X.isModule ⟨i⟩ || false).map (i, ·)) = _
  rw [moduleEntries]
  induction List.finRange X.base.arity with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases h : X.isModule ⟨i⟩ <;> simp

private theorem flatMap_finRange_length {α : Type} (n : ℕ) (l : List α) :
    (l.flatMap fun i ↦ (List.finRange n).map (i, ·)).length = l.length * n := by
  simp

private theorem flatMap_finRange_getElem {α : Type} (n : ℕ) (l : List α) (a : ℕ)
    (ha : a < l.length) (j : Fin n) :
    (l.flatMap fun i ↦ (List.finRange n).map (i, ·))[j.val + n * a]? = some (l[a], j) := by
  induction l generalizing a with
  | nil => cases ha
  | cons i l ih =>
    rw [List.flatMap_cons]
    cases a with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, List.getElem?_append_left (by simp)]
      simp
    | succ a =>
      rw [List.getElem?_append_right (by simp; lia)]
      have := ih a (by simpa using ha)
      simpa [Nat.mul_succ, ← Nat.add_assoc] using this

private theorem prPair_assocToRM (X : LMObj.{u}) (Y : AssocObj.{u})
    (k : Fin (prElems X (assocToRM.obj Y)).length) (a : ℕ) (ha : a < (moduleEntries X).length)
    (j : Fin Y.base.arity) (hk : k.val = j.val + Y.base.arity * a) :
    prPair X (assocToRM.obj Y) ⟨k⟩ = ((moduleEntries X)[a], j) := by
  have h := flatMap_finRange_getElem Y.base.arity (moduleEntries X) a ha j
  rw [← prElems_assocToRM, ← hk] at h
  exact (List.getElem_eq_iff k.isLt).2 h

/-- The functor that sends an object of `LM⊗` to the finite pointed set of its module entries. -/
private def modulePart : LMObj.{u} ⥤ FinitePointed.{u} :=
  CategoryTheory.Functor.prod' (𝟭 _) ((Functor.const _).obj objRM_a) ⋙ prFunctor ⋙ bmForget

/-- The position of a module entry. -/
private def position (X : LMObj.{u}) (a : ULift.{u} (Fin (modulePart.obj X).arity)) :
    ULift.{u} (Fin X.base.arity) :=
  ⟨(prPair X objRM_a a).1⟩

private theorem position_injective (X : LMObj.{u}) : Function.Injective (position X) := by
  intro a b h
  have h' : prPair X objRM_a a = prPair X objRM_a b :=
    Prod.ext (congrArg ULift.down h) (Subsingleton.elim (α := Fin 1) _ _)
  exact ULift.ext (Fin.ext (((nodup_prElems X objRM_a).getElem_inj_iff).1 h'))

private theorem isModule_position (X : LMObj.{u}) (a) : X.isModule (position X a) = true :=
  ((mem_prElems X objRM_a _).1 (prPair_mem X objRM_a a)).resolve_right Bool.false_ne_true

private theorem exists_position (X : LMObj.{u}) {i : ULift.{u} (Fin X.base.arity)}
    (hi : X.isModule i = true) : ∃ a, position X a = i :=
  ⟨prIdx X objRM_a (i.down, 0) ((mem_prElems X objRM_a _).2 (Or.inl hi)),
    congrArg (fun p ↦ ULift.up p.1) (prPair_prIdx X objRM_a _ _)⟩

private theorem position_eq (X : LMObj.{u}) (a : ULift.{u} (Fin (modulePart.obj X).arity))
    (ha : a.down.val < (moduleEntries X).length) :
    position X a = ⟨(moduleEntries X)[a.down.val]⟩ :=
  congrArg (fun p ↦ ULift.up p.1)
    (prPair_assocToRM X objOneA a.down a.down.val ha 0 (by simp))

private theorem modulePart_map_iff {X Y : LMObj.{u}} (f : X ⟶ Y) (a b) :
    (modulePart.map f).toFun (some a) = some b ↔
      (lmForget.map f).toFun (some (position X a)) = some (position Y b) :=
  (prBaseMap_eq_some_iff f (𝟙 objRM_a) a b).trans
    (and_iff_left (congrArg some (Subsingleton.elim (α := ULift (Fin 1)) _ _)))

private theorem isInert_modulePart_map {X Y : LMObj.{u}} (f : X ⟶ Y) :
    FinitePointed.IsInert (modulePart.map f) := by
  intro b
  obtain ⟨es, m, hm, hes, hm'⟩ := f.2.2 _ (isModule_position Y b)
  obtain ⟨a, rfl⟩ := exists_position X hm'
  refine ⟨some a, (modulePart_map_iff f a b).2 ((f.1.2.2 _ _).1 (by simp [hm])), ?_⟩
  rintro (_ | a') ha'
  · exact absurd ((modulePart.map f).map_point.symm.trans ha') (by simp)
  · have h := (f.1.2.2 _ _).2 ((modulePart_map_iff f a' b).1 ha')
    rw [hm, List.mem_append, List.mem_singleton] at h
    refine congrArg some (position_injective X (h.resolve_left fun h ↦ ?_))
    exact Bool.false_ne_true ((hes _ h).symm.trans (isModule_position X a'))

/-- The functor of module entries, with values in the category of inert morphisms. -/
private def moduleInert : LMObj.{u} ⥤ WideSubcategory FinitePointed.inert.{u} where
  obj X := ⟨modulePart.obj X⟩
  map f := ⟨modulePart.map f, isInert_modulePart_map f⟩
  map_id X := WideSubcategory.hom_ext _ (modulePart.map_id X)
  map_comp f g := WideSubcategory.hom_ext _ (modulePart.map_comp f g)

private theorem modulePart_arity (X : LMObj.{u}) :
    (modulePart.obj X).arity = (moduleEntries X).length :=
  ((congrArg List.length (prElems_assocToRM X objOneA)).trans
    (flatMap_finRange_length _ _)).trans (Nat.mul_one _)

/-- On the algebra objects of `RM⊗` the pairing is the smash product with the module entries. -/
private theorem pairing_assocToRM :
    (𝟭 LMObj.{u}).prod assocToRM ⋙ prFunctor ⋙ bmForget =
      modulePart.prod assocForget ⋙ smashFunctor := by
  have h (X : LMObj.{u}) (Y : AssocObj.{u}) :
      (prElems X (assocToRM.obj Y)).length = (moduleEntries X).length * Y.base.arity :=
    (congrArg List.length (prElems_assocToRM X Y)).trans (flatMap_finRange_length _ _)
  have hp (X : LMObj.{u}) (Y : AssocObj.{u}) (a : ULift.{u} (Fin (modulePart.obj X).arity))
      (b : ULift.{u} (Fin Y.base.arity)) (i : Fin (prElems X (assocToRM.obj Y)).length)
      (hi : i.val = (smashPair (a, b)).down.val) :
      (⟨(prPair X (assocToRM.obj Y) ⟨i⟩).1⟩ : ULift.{u} (Fin X.base.arity)) = position X a ∧
        (⟨(prPair X (assocToRM.obj Y) ⟨i⟩).2⟩ : ULift.{u} (Fin Y.base.arity)) = b := by
    have ha : a.down.val < (moduleEntries X).length := modulePart_arity X ▸ a.down.isLt
    have := prPair_assocToRM X Y i a.down.val ha b.down hi
    exact ⟨(congrArg (fun p ↦ ULift.up p.1) this).trans (position_eq X a ha).symm,
      congrArg (fun p ↦ ULift.up p.2) this⟩
  refine functor_ext (fun ⟨X, Y⟩ ↦ (h X Y).trans (congrArg (· * _) (modulePart_arity X).symm)) ?_
  rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩ i j i' j' hi hj
  obtain ⟨⟨a, b⟩, hab⟩ := smashPair.surjective (ULift.up.{u} i')
  obtain ⟨⟨a', b'⟩, hab'⟩ := smashPair.surjective (ULift.up.{u} j')
  obtain ⟨h₂, h₃⟩ := hp X Y a b i (hi.trans (congrArg (·.down.val) hab.symm))
  obtain ⟨h₄, h₅⟩ := hp X' Y' a' b' j (hj.trans (congrArg (·.down.val) hab'.symm))
  refine (prBaseMap_eq_some_iff f (assocToRM.map g) ⟨i⟩ ⟨j⟩).trans ?_
  have h₆ := (Eq.congr (congrArg (fun z ↦ f.1.1.1.toFun (some z)) h₂) (congrArg some h₄)).trans
    (modulePart_map_iff f a a').symm
  have h₇ := Eq.congr (congrArg (fun z ↦ g.1.1.toFun (some z)) h₃) (congrArg some h₅)
  refine (and_congr h₆ h₇).trans (Iff.trans ?_ (Eq.congr (congrArg (fun z ↦ ((modulePart.prod
    assocForget ⋙ smashFunctor).map (CategoryTheory.Prod.mkHom f g)).toFun (some z)) hab)
      (congrArg some hab')))
  change (modulePart.map f).toFun (some a) = some a' ∧ g.1.1.toFun (some b) = some b' ↔
    (smashFunctor.map (CategoryTheory.Prod.mkHom (modulePart.map f) (assocForget.map g))).toFun
      (some (smashPair (a, b))) = some (smashPair (a', b'))
  rw [FinitePointed.smashFunctor_map_pair]
  change _ ↔ (((modulePart.map f).toFun (some a)).bind fun c ↦
    (g.1.1.toFun (some b)).map fun d ↦ smashPair (c, d)) = some (smashPair (a', b'))
  cases (modulePart.map f).toFun (some a) <;> cases g.1.1.toFun (some b)
  all_goals simp
  exact ⟨fun ⟨h, h'⟩ ↦ h ▸ Option.some.inj h' ▸ rfl, fun h ↦ by
    have := Prod.mk.inj (smashPair.injective (Option.some.inj h))
    exact ⟨this.1, congrArg some this.2⟩⟩

/-! ### Morphisms of `LM⊗` with at most one element in each fiber -/

private theorem eq_singleton {A : Type u} {a : A} {l : List A} (hd : l.Nodup)
    (h : ∀ b, b ∈ l ↔ b = a) : l = [a] :=
  completeSingleton a l hd ((h a).2 rfl) fun b hb ↦ (h b).1 hb

/-- Two morphisms of `LM⊗` are equal if they have the same map of finite pointed sets and its
fibers have at most one element. -/
private theorem lmHom_ext {X Y : LMObj.{u}} {f g : X ⟶ Y}
    (hf : ∀ i i' j, (lmForget.map f).toFun (some i) = some j →
      (lmForget.map f).toFun (some i') = some j → i = i')
    (h : lmForget.map f = lmForget.map g) : f = g := by
  refine Subtype.ext (Subtype.ext (Prod.ext h (funext fun j ↦ ?_)))
  have hfg i : i ∈ f.1.1.2 j ↔ i ∈ g.1.1.2 j := by
    rw [f.1.2.2, g.1.2.2]
    exact Eq.congr_left (congrArg (fun p : X.base ⟶ Y.base ↦ p.toFun (some i)) h)
  by_cases hj : ∃ i, i ∈ f.1.1.2 j
  · obtain ⟨i, hi⟩ := hj
    have h₁ i' : i' ∈ f.1.1.2 j ↔ i' = i :=
      ⟨fun h ↦ hf _ _ j ((f.1.2.2 _ _).1 h) ((f.1.2.2 _ _).1 hi), fun h ↦ h ▸ hi⟩
    rw [eq_singleton (f.1.2.1 j) h₁, eq_singleton (g.1.2.1 j) fun i' ↦ (hfg i').symm.trans (h₁ i')]
  · have h₁ : f.1.1.2 j = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi ↦ hj ⟨i, hi⟩
    rw [h₁, List.eq_nil_iff_forall_not_mem.2 fun i hi ↦ hj ⟨i, (hfg i).2 hi⟩]

/-- A map of finite pointed sets whose fibers have at most one element gives a morphism of `LM⊗`
if it sends module entries to module entries or to the base point and hits all module entries. -/
private noncomputable def lmOf {X Y : LMObj.{u}} (p : X.base ⟶ Y.base)
    (h₁ : ∀ i i' j, p.toFun (some i) = some j → p.toFun (some i') = some j → i = i')
    (h₂ : ∀ i j, X.isModule i = true → p.toFun (some i) = some j → Y.isModule j = true)
    (h₃ : ∀ j, Y.isModule j = true → ∃ i, p.toFun (some i) = some j ∧ X.isModule i = true) :
    X ⟶ Y :=
  ⟨⟨(p, fun j ↦ ((List.finRange X.base.arity).map ULift.up).filter
      fun i ↦ decide (p.toFun (some i) = some j)),
    fun _ ↦ ((List.nodup_finRange _).map ULift.up_injective).filter _,
    fun j i ↦ by simp⟩, h₂, fun j hj ↦ by
      obtain ⟨i, hi, hi'⟩ := h₃ j hj
      refine ⟨[], i, ?_, by simp, hi'⟩
      refine eq_singleton (((List.nodup_finRange _).map ULift.up_injective).filter _) fun i' ↦ ?_
      simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun h ↦ h₁ _ _ j h.2 hi, fun h ↦ h ▸ ⟨⟨_, rfl⟩, hi⟩⟩⟩

/-! ### The contraction of `LM⊗` to the trivial ∞-operad -/

/-- The object of `LM⊗` all of whose entries are modules. -/
private noncomputable def allModules : WideSubcategory FinitePointed.inert.{u} ⥤ LMObj.{u} where
  obj N := ⟨N.obj, fun _ ↦ true⟩
  map f := lmOf f.1 (fun i i' j h h' ↦ Option.some.inj ((f.2 j).unique h h'))
    (fun _ _ _ _ ↦ rfl) fun j _ ↦ by
      obtain ⟨i, hi⟩ := inertPreimage f.2 j
      exact ⟨i, hi, rfl⟩
  map_id N := lmHom_ext (fun i i' j h h' ↦ Option.some.inj (h.trans h'.symm)) rfl
  map_comp {M N L} f g := lmHom_ext
    (fun i i' j h h' ↦ Option.some.inj (((f ≫ g).2 j).unique h h')) rfl

/-- The inclusion of the module entries. -/
private noncomputable def fromModules (X : LMObj.{u}) :
    allModules.obj (moduleInert.obj X) ⟶ X :=
  lmOf ⟨Option.map (position X), rfl⟩
    (fun i i' j h h' ↦ position_injective X (Option.some.inj (h.trans h'.symm)))
    (fun i j _ h ↦ Option.some.inj h ▸ isModule_position X i) fun j hj ↦ by
      obtain ⟨a, rfl⟩ := exists_position X hj
      exact ⟨a, rfl, rfl⟩

private theorem isModule_of_mem (X : LMObj.{u}) {i : ULift.{u} (Fin X.base.arity)}
    (h : X.isModule i = true) : (i.down, (0 : Fin 1)) ∈ prElems X objRM_a :=
  (mem_prElems X objRM_a _).2 (Or.inl h)

/-- The projection of the finite pointed set of all entries to the module entries. -/
private noncomputable def toModulesBase (X : LMObj.{u}) : X.base ⟶ modulePart.obj X :=
  ⟨fun x ↦ x.bind fun i ↦ if h : X.isModule i = true then
    some (prIdx X objRM_a (i.down, 0) (isModule_of_mem X h)) else none, rfl⟩

private theorem toModulesBase_iff (X : LMObj.{u}) (i) (a) :
    (toModulesBase X).toFun (some i) = some a ↔ i = position X a := by
  have h₁ (h : X.isModule i = true) :
      position X (prIdx X objRM_a (i.down, 0) (isModule_of_mem X h)) = i :=
    congrArg (fun p ↦ ULift.up p.1) (prPair_prIdx X objRM_a _ _)
  change (if h : X.isModule i = true then
    some (prIdx X objRM_a (i.down, 0) (isModule_of_mem X h)) else none) = some a ↔ _
  constructor
  · intro h
    split_ifs at h with hi
    rw [← Option.some.inj h, h₁ hi]
  · intro h
    have hi : X.isModule i = true := h ▸ isModule_position X a
    rw [dite_eq_left hi]
    exact congrArg some (position_injective X ((h₁ hi).trans h))

/-- The projection to the module entries. -/
private noncomputable def toModules (X : LMObj.{u}) :
    X ⟶ allModules.obj (moduleInert.obj X) :=
  lmOf (toModulesBase X)
    (fun i i' j h h' ↦ ((toModulesBase_iff X i j).1 h).trans ((toModulesBase_iff X i' j).1 h').symm)
    (fun _ _ _ _ ↦ rfl) fun j _ ↦
      ⟨position X j, (toModulesBase_iff X _ j).2 rfl, isModule_position X j⟩

private theorem isInert_toModulesBase (X : LMObj.{u}) :
    FinitePointed.IsInert (toModulesBase X) := by
  intro j
  refine ⟨some (position X j), (toModulesBase_iff X _ j).2 rfl, ?_⟩
  rintro (_ | i) hi
  · exact absurd ((toModulesBase X).map_point.symm.trans hi) (by simp)
  · exact congrArg some ((toModulesBase_iff X i j).1 hi)

/-- If all entries of an object are modules, then the module entries are all entries. -/
private theorem allModules_entries (N : WideSubcategory FinitePointed.inert.{u}) :
    moduleEntries (allModules.obj N) = List.finRange N.obj.arity :=
  List.filter_eq_self.2 fun _ _ ↦ rfl

private theorem arity_allModules (N : WideSubcategory FinitePointed.inert.{u}) :
    (modulePart.obj (allModules.obj N)).arity = N.obj.arity :=
  (modulePart_arity _).trans ((congrArg List.length (allModules_entries N)).trans
    (List.length_finRange))

private theorem position_allModules (N : WideSubcategory FinitePointed.inert.{u}) (a) :
    (position (allModules.obj N) a).down.val = a.down.val := by
  have h := position_eq (allModules.obj N) a ((modulePart_arity _) ▸ a.down.isLt)
  refine (congrArg (·.down.val) h).trans ?_
  have h' {l : List (Fin N.obj.arity)} (hl : l = List.finRange N.obj.arity) {n : ℕ}
      (hn : n < l.length) : l[n].val = n := by
    subst hl
    simp
  exact h' (allModules_entries N) _

private theorem wideFunctor_ext {C D : Type u} [SmallCategory C] [SmallCategory D]
    {P : MorphismProperty D} [P.IsMultiplicative] {F G : C ⥤ WideSubcategory P}
    (h : F ⋙ wideSubcategoryInclusion P = G ⋙ wideSubcategoryInclusion P) : F = G := by
  have h' (X : C) : F.obj X = G.obj X := congrArg WideSubcategory.mk (Functor.congr_obj h X)
  refine CategoryTheory.Functor.ext h' fun X Y f ↦ (wideSubcategoryInclusion P).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

private theorem allModules_comp :
    allModules ⋙ moduleInert = 𝟭 (WideSubcategory FinitePointed.inert.{u}) := by
  have h : allModules ⋙ modulePart = wideSubcategoryInclusion FinitePointed.inert.{u} := by
    refine functor_ext arity_allModules fun {M N} f i j i' j' hi hj ↦ ?_
    refine (modulePart_map_iff (allModules.map f) ⟨i⟩ ⟨j⟩).trans ?_
    have h₁ : position (allModules.obj M) ⟨i⟩ = ⟨i'⟩ :=
      ULift.ext (Fin.ext ((position_allModules M ⟨i⟩).trans hi))
    have h₂ : position (allModules.obj N) ⟨j⟩ = ⟨j'⟩ :=
      ULift.ext (Fin.ext ((position_allModules N ⟨j⟩).trans hj))
    exact Eq.congr (congrArg (fun z ↦ f.1.toFun (some z)) h₁) (congrArg some h₂)
  exact wideFunctor_ext h

private theorem eq_eqToHom {M N : FinitePointed.{u}} (f : M ⟶ N) (h : M = N)
    (hf : ∀ i, ∃ j, f.toFun (some i) = some j ∧ i.down.val = j.down.val) : f = eqToHom h := by
  subst h
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  cases x with
  | none => exact f.map_point
  | some i =>
    obtain ⟨j, hj, hij⟩ := hf i
    exact hj.trans (congrArg some (ULift.ext (Fin.ext hij)).symm)

private theorem wide_eq_eqToHom {M N : WideSubcategory FinitePointed.inert.{u}} (f : M ⟶ N)
    (h : M = N) (hf : ∀ i, ∃ j, f.1.toFun (some i) = some j ∧ i.down.val = j.down.val) :
    f = eqToHom h := by
  subst h
  exact WideSubcategory.hom_ext _ (eq_eqToHom f.1 rfl hf)

/-- The morphisms of `LM⊗` over inert maps. -/
private def lmInert : MorphismProperty LMObj.{u} :=
  fun _ _ f ↦ inert (lmForget.map f)

private instance : lmInert.{u}.ContainsIdentities :=
  ⟨fun _ i ↦ ⟨some i, rfl, fun _ h ↦ h⟩⟩

/-- The contraction of `LM⊗` to the objects all of whose entries are modules. -/
private noncomputable def lmContraction :
    TrivialContraction lmInert moduleInert where
  sec := allModules
  sec_comp := allModules_comp
  sec_mem f := f.2
  toObj :=
    { app := fromModules
      naturality X Y f := by
        have h (i j) : (Option.map (position Y) ((modulePart.map f).toFun (some i))) = some j ↔
            (lmForget.map f).toFun (some (position X i)) = some j := by
          rw [Option.map_eq_some_iff]
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact (modulePart_map_iff f i a).1 ha
          · intro h
            obtain ⟨a, rfl⟩ := exists_position Y (f.2.1 _ _ (isModule_position X i) h)
            exact ⟨a, (modulePart_map_iff f i a).2 h, rfl⟩
        refine lmHom_ext (fun i i' b hi hi' ↦ ?_) (Pointed.Hom.ext (funext fun x ↦ ?_))
        · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hi
          obtain ⟨a', ha', h'⟩ := Option.map_eq_some_iff.1 hi'
          obtain rfl := position_injective Y h'
          exact Option.some.inj ((isInert_modulePart_map f a').unique ha ha')
        · cases x with
          | none => exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
          | some i => exact Option.ext fun j ↦ h i j }
  map_toObj X := by
    refine ⟨congrArg WideSubcategory.mk
      (congrArg FinitePointed.obj (arity_allModules (moduleInert.obj X))), ?_⟩
    refine wide_eq_eqToHom _ _ fun a ↦ ?_
    exact ⟨position (allModules.obj (moduleInert.obj X)) a,
      (modulePart_map_iff (fromModules X) a _).2 rfl, (position_allModules _ a).symm⟩
  fromObj := toModules
  fromObj_mem X := isInert_toModulesBase X
  toObj_fromObj X := by
    have h (i) : (toModulesBase X).toFun (some (position X i)) = some i :=
      (toModulesBase_iff X _ i).2 rfl
    refine lmHom_ext (fun i i' j hi hi' ↦ ?_) (Pointed.Hom.ext (funext fun x ↦ ?_))
    · exact (Option.some.inj ((h i).symm.trans hi)).trans
        (Option.some.inj ((h i').symm.trans hi')).symm
    · cases x with
      | none => rfl
      | some i => exact h i

/-! ### Inert edges of `LM⊗`, `RM⊗` and `Assoc⊗` -/

private theorem color_eq_false {b : Bool} {c : BMColor} (hc : bmMod ≠ c)
    (h : (if b then bmMod else c) = c) : b = false := by
  cases b
  · rfl
  · exact absurd h hc

private theorem color_eq_true {b : Bool} {c : BMColor} (hc : c ≠ bmMod)
    (h : (if b then bmMod else c) = bmMod) : b = true := by
  cases b
  · exact absurd h hc
  · rfl

private theorem color_ne {b : Bool} {c c' : BMColor} (h₁ : bmMod ≠ c') (h₂ : c ≠ c') :
    (if b then bmMod else c) ≠ c' := by
  cases b
  · exact h₂
  · exact h₁

/-- A morphism of `LM⊗` over an inert map is coCartesian. -/
private theorem lmStronglyCocartesian {X Y : LMObj.{u}} (f : X ⟶ Y) (hf : inert (lmForget.map f)) :
    lmForget.IsStronglyCocartesian (lmForget.map f) f := by
  refine reflectStronglyCocartesian lmToBM bmForget (fun X Y ↦ ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩) f
    (bmStronglyCocartesian (lmToBM.map f) hf)
  · exact Subtype.ext (congrArg (fun k : BMHom (lmToBM.obj X) (lmToBM.obj Y) ↦ k.1) h)
  refine ⟨⟨g.1, fun i j hi hij ↦ ?_, fun j hj ↦ ?_⟩, rfl⟩
  · by_contra hj
    have h := color_eq_false (by decide)
      (g.2.1 j (ite_eq_right hj) i ((g.1.2.2 j i).2 hij))
    exact Bool.false_ne_true (h.symm.trans hi)
  · obtain ⟨es, m, rs, h, hes, hm, hrs⟩ := g.2.2.2 j (ite_eq_left hj)
    obtain rfl : rs = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi ↦
      color_ne (by decide) (by decide) (hrs i hi)
    exact ⟨es, m, h.trans (List.append_nil _), fun i hi ↦ color_eq_false (by decide) (hes i hi),
      color_eq_true (by decide) hm⟩

/-- A morphism of `RM⊗` over an inert map is coCartesian. -/
private theorem rmStronglyCocartesian {X Y : RMObj.{u}} (f : X ⟶ Y) (hf : inert (rmForget.map f)) :
    rmForget.IsStronglyCocartesian (rmForget.map f) f := by
  refine reflectStronglyCocartesian rmToBM bmForget (fun X Y ↦ ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩) f
    (bmStronglyCocartesian (rmToBM.map f) hf)
  · exact Subtype.ext (congrArg (fun k : BMHom (rmToBM.obj X) (rmToBM.obj Y) ↦ k.1) h)
  refine ⟨⟨g.1, fun i j hi hij ↦ ?_, fun j hj ↦ ?_⟩, rfl⟩
  · by_contra hj
    have h := color_eq_false (by decide)
      (g.2.2.1 j (ite_eq_right hj) i ((g.1.2.2 j i).2 hij))
    exact Bool.false_ne_true (h.symm.trans hi)
  · obtain ⟨es, m, rs, h, hes, hm, hrs⟩ := g.2.2.2 j (ite_eq_left hj)
    obtain rfl : es = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi ↦
      color_ne (by decide) (by decide) (hes i hi)
    exact ⟨m, rs, h, color_eq_true (by decide) hm,
      fun i hi ↦ color_eq_false (by decide) (hrs i hi)⟩

/-- An edge of the nerve over an inert map is inert if the morphisms over inert maps are
coCartesian. -/
private theorem isInertEdge_of_nerveEdge {E : Type u} [SmallCategory E] {F : E ⥤ FinitePointed.{u}}
    (hF : ∀ {X Y : E} (f : X ⟶ Y), inert (F.map f) → F.IsStronglyCocartesian (F.map f) f)
    {e : (Δ[1] : SSet.{u}) ⟶ nerve E}
    (he : ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ nerveMap.{u, u} F = nerveEdge f ∧ inert f) :
    Operad.IsInertEdge (nerveMap.{u, u} F) e := by
  obtain ⟨X, Y, f, rfl⟩ := exists_nerveEdge e
  have hf : inert (F.map f) := by
    obtain ⟨M, N, g, hg, hg'⟩ := he
    rw [Quasicategory.nerveEdge_comp_nerveMap] at hg
    exact (congrArg (fun G : ComposableArrows FinitePointed.{u} 1 ↦ inert G.hom)
      (SSet.yonedaEquiv.symm.injective hg)).mpr hg'
  have := hF f hf
  exact ⟨he, Quasicategory.isCocartesianEdge_nerveMap F f⟩

/-- An edge of `Assoc⊗` over an inert map is inert. -/
private theorem isInertEdge_assocMap {e : (Δ[1] : SSet.{u}) ⟶ Assoc.{u}}
    (he : ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ assocMap = nerveEdge f ∧ inert f) :
    Operad.IsInertEdge assocMap e :=
  isInertEdge_of_nerveEdge (fun f hf ↦ reflectStronglyCocartesian assocToLM lmForget
    (fun _ _ ↦ ⟨fun _ _ h ↦ congrArg (·.1) h, fun g ↦ ⟨g.1, rfl⟩⟩) f
      (lmStronglyCocartesian (assocToLM.map f) hf)) he

/-- The inclusion of `Assoc⊗` into `RM⊗` is a map of ∞-operads. -/
private theorem isOperadMap_assocPlusInclRM :
    Operad.IsOperadMap assocMap.{u} rmMap.{u} assocPlusInclRM.{u} :=
  ⟨rfl, fun _ he ↦ isInertEdge_of_nerveEdge rmStronglyCocartesian he.1⟩

/-- The inclusion of `Assoc⊗` into `BM⊗` is a map of ∞-operads. -/
private theorem isOperadMap_assocPlusInclBM :
    Operad.IsOperadMap assocMap.{u} bmMap.{u} assocPlusInclBM.{u} :=
  ⟨rfl, fun _ he ↦ isInertEdge_of_nerveEdge bmStronglyCocartesian he.1⟩

/-! ### The theorem -/

private theorem exists_nerveEdge_iff (β : (Δ[1] : SSet.{u}) ⟶ LM.{u}) :
    (∃ (X Y : LMObj.{u}) (f : X ⟶ Y), β = nerveEdge f ∧ lmInert f) ↔
      Operad.IsInertEdge lmMap β := by
  constructor
  · rintro ⟨X, Y, f, rfl, hf⟩
    exact isInertEdge_of_nerveEdge lmStronglyCocartesian
      ⟨_, _, _, Quasicategory.nerveEdge_comp_nerveMap lmForget _, hf⟩
  · intro h
    obtain ⟨X, Y, f, rfl⟩ := exists_nerveEdge β
    exact ⟨X, Y, f, rfl, inert_of_nerveEdge lmForget f h⟩

/-- On the algebra objects of `RM⊗` the pairing is the smash product. -/
private theorem pairing_comp_bmMap :
    (β_ LM.{u} Assoc.{u}).hom ≫ assocPlusInclRM ▷ LM.{u} ≫ ((β_ RM.{u} LM.{u}).hom ≫ prMap) ≫
        bmMap =
      ((nerveMap moduleInert ≫ trivialOperad) ⊗ₘ assocMap) ≫
        Operad.SmashPattern.baseMap smashFunctor := by
  rw [Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
    SymmetricCategory.symmetry_assoc, Operad.SmashPattern.baseMap, ← nerveBifunctor_eq]
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ ↦ ?_
  exact congrArg (fun F ↦ CategoryTheory.Functor.prod' x y ⋙ F) pairing_assocToRM

private theorem comp_lift_const {A K L Q : SSet.{u}} (g : K ⟶ L) (v : Q _⦋0⦌) (F : Q ⊗ L ⟶ A) :
    g ≫ lift (SSet.const v) (𝟙 L) ≫ F = lift g (SSet.const v) ≫ (β_ L Q).hom ≫ F := by
  rw [lift_braiding_hom_assoc, comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- Higher Algebra, Proposition 4.3.2.6 (pp. 542–543). Evaluation at the module object of `LM⊗` is
a trivial Kan fibration over `Assoc⊗` and a map of ∞-operads. -/
theorem leftModuleOperadAlgebraFiber : HASpec.leftModuleOperadAlgebraFiber.{u} := by
  intro O _ q hq
  obtain ⟨-, -, hb, -, hs, hpair⟩ := bimodulePairingConstruction.{u}
  obtain ⟨⟨_, hp⟩, hinert, -⟩ := leftModuleOperadFibration O q hq
  have hE := isUniversalAlgebraFamily_lModTensor q
  have sq := IsPullback.of_hasPullback (lModTensorProj q) assocPlusInclRM
  have sq' := IsPullback.of_hasPullback q assocPlusInclBM
  let v : LM.{u} _⦋0⦌ := nerveEquiv.symm objLM_m
  have hv : lift assocPlusInclRM.{u} (SSet.const v) ≫ (β_ RM.{u} LM.{u}).hom ≫ prMap =
      assocPlusInclBM := by
    rw [← comp_lift_const]
    exact congrArg (assocPlusInclRM ≫ ·) hs
  have he : forgetToCPlus q ≫ pullback.fst q assocPlusInclBM =
      lift (pullback.fst (lModTensorProj q) assocPlusInclRM) (SSet.const v) ≫
        (β_ _ LM).hom ≫ lModTensorEval q :=
    (pullback.lift_fst _ _ _).trans (comp_lift_const _ v _)
  have he₂ : forgetToCPlus q ≫ pullback.snd q assocPlusInclBM =
      pullback.snd (lModTensorProj q) assocPlusInclRM := pullback.lift_snd _ _ _
  refine ⟨?_, ?_, fun e hi ↦ ?_⟩
  · refine hE.trivialKanFibrations_evaluation (C := Operad.classPreoperad lmInert moduleInert)
      (v := v) hb hq.1 hq.2 (fun y β hβ ↦ ?_) exists_nerveEdge_iff (fun Z hZ ↦ ?_)
      assocPlusInclRM assocMap pairing_comp_bmMap sq (x := pullback.fst q assocPlusInclBM)
      (u' := pullback.snd q assocPlusInclBM) ?_ he he₂
    · have h := hpair β (SSet.const y) hβ (Operad.isInertEdge_const rmMap y)
      exact (congrArg (inertEdge bmMap) (lift_braiding_hom_assoc (SSet.const y) β prMap)).mpr h
    · exact lmContraction.simplicialGeometricWeakEquivalences_precomp _ (Iso.refl _) rfl hZ
    · exact hv.symm ▸ sq'
  · rw [← Category.assoc, he₂]
  · have h₁ : Operad.IsInertEdge assocMap (e ≫ pullback.snd _ _) :=
      isInertEdge_assocMap (by simpa only [Category.assoc] using hi.1)
    have h₂ := (Operad.IsOperadFibration.isInertEdge_iff_of_isPullback hp.2 hp.1.1
      isOperadMap_assocPlusInclRM sq h₁).1 hi
    have h₃ := ((hinert _).1 h₂).2 objLM_m rfl
    refine (Operad.IsOperadFibration.isInertEdge_iff_of_isPullback hq.2 hq.1.1
      isOperadMap_assocPlusInclBM sq' ?_).2 ?_
    · rwa [Category.assoc, he₂]
    · rw [Category.assoc, he, comp_lift_assoc, SSet.comp_const, lift_braiding_hom_assoc]
      exact h₃

end HABook
