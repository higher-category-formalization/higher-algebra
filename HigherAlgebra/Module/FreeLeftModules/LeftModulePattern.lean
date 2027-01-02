module

public import HigherAlgebra.BarrBeck.SimplicialMonoidAction
public import HigherAlgebra.Module.FreeLeftModules.Pattern
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct

/-!
# The pattern for free left modules over associative algebras

Let `LM⊗` be the category of operators of left modules over associative algebras. We call a morphism
of `LM⊗` strict if the ordered preimage of every module element has one element, that is, if it does
not use the action. The strict morphisms form a category `StrictLM`. It contains the category of
operators `Assoc⊗` of associative algebras and the color `m` of modules, and every object of
`StrictLM` has a family of projections to an object of `Assoc⊗` and to copies of `m`.

The inclusion of `StrictLM` in `LM⊗` has a right adjoint, which adds one algebra input to every
module element. Its counit at `m` is the action morphism (`existsUnique_strict_comp`). We show that
these categories form a pattern for free left modules (`nonempty_freeModulePattern`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.BarrBeck HigherAlgebra.Quasicategory Opposite SSet
open HigherAlgebra.FinitePointed (IsInert ρ)
open HigherAlgebra.Nerve (WithIsolatedPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

/-! ### Morphisms of `LM⊗` as families of lists -/

/-- The elements of an object of `LM⊗`. -/
private abbrev El (X : LMObj.{u}) : Type u := ULift.{u} (Fin X.base.arity)

/-- The ordered preimage of an element under a morphism of `LM⊗`. -/
private abbrev lists {X Y : LMObj.{u}} (φ : X ⟶ Y) : El Y → List (El X) := φ.1.1.2

private theorem lists_comp {X Y Z : LMObj.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (k : El Z) :
    lists (φ ≫ ψ) k = (lists ψ k).flatMap (lists φ) := rfl

/-- The list at `j` consists of the elements that are sent to `j`. -/
private theorem mem_lists {X Y : LMObj.{u}} (φ : X ⟶ Y) {i : El X} {j : El Y} :
    i ∈ lists φ j ↔ (lmForget.map φ).toFun (some i) = some j := φ.1.2.2 j i

private theorem pointed_ext {M N : FinitePointed.{u}} {f g : M ⟶ N}
    (h : ∀ i j, f.toFun (some i) = some j ↔ g.toFun (some i) = some j) : f = g := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  cases x with
  | none => exact f.map_point.trans g.map_point.symm
  | some i => exact Option.ext fun j ↦ h i j

/-- A morphism of `LM⊗` is determined by its lists. -/
private theorem lm_hom_ext {X Y : LMObj.{u}} {φ ψ : X ⟶ Y} (h : ∀ j, lists φ j = lists ψ j) :
    φ = ψ :=
  Subtype.ext (Subtype.ext (Prod.ext (pointed_ext fun i j ↦ by
    rw [← φ.1.2.2, ← ψ.1.2.2]
    exact iff_of_eq (congrArg (i ∈ ·) (h j))) (funext h)))

/-- A family of disjoint lists without repetitions with the conditions on module elements is a
morphism of `LM⊗`. -/
private theorem exists_lm_hom {X Y : LMObj.{u}} (l : El Y → List (El X)) (hn : ∀ j, (l j).Nodup)
    (hd : ∀ i j j', i ∈ l j → i ∈ l j' → j = j')
    (h₁ : ∀ i j, X.isModule i = true → i ∈ l j → Y.isModule j = true)
    (h₂ : ∀ j, Y.isModule j = true → ∃ es m, l j = es ++ [m] ∧ (∀ i ∈ es, X.isModule i = false) ∧
      X.isModule m = true) : ∃ φ : X ⟶ Y, ∀ j, lists φ j = l j := by
  classical
  let f : X.base ⟶ Y.base :=
    ⟨fun x ↦ x.bind fun i ↦ if h : ∃ j, i ∈ l j then some h.choose else none, rfl⟩
  have hf (i j) : f.toFun (some i) = some j ↔ i ∈ l j := by
    change (if h : ∃ j, i ∈ l j then some h.choose else none) = some j ↔ _
    split_ifs with h
    · rw [Option.some_inj]
      exact ⟨fun e ↦ e ▸ h.choose_spec, fun hj ↦ hd _ _ _ h.choose_spec hj⟩
    · simpa using fun hj ↦ h ⟨j, hj⟩
  exact ⟨⟨⟨(f, l), hn, fun j i ↦ (hf i j).symm⟩, fun i j hi hij ↦ h₁ i j hi ((hf i j).1 hij), h₂⟩,
    fun _ ↦ rfl⟩

private theorem eq_singleton {α : Type u} {l : List α} {a : α} (hn : l.Nodup)
    (h : ∀ b, b ∈ l ↔ b = a) : l = [a] :=
  List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hn (List.nodup_singleton a)).2
    fun b ↦ (h b).trans List.mem_singleton.symm)

private theorem length_eq {α : Type u} {l : List α} {a b : α} (h : l = [a]) :
    l.length = [b].length :=
  (congrArg List.length h).trans rfl

/-- A morphism of `LM⊗` lies over an inert map if and only if the ordered preimages of all elements
have one element. -/
theorem isInert_lmForget_map_iff {X Y : LMObj.{u}} (φ : X ⟶ Y) :
    IsInert (lmForget.map φ) ↔ ∀ j, ∃ i, φ.1.1.2 j = [i] := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h j
    cases x with
    | none => exact absurd ((lmForget.map φ).map_point.symm.trans hx) (Option.some_ne_none j).symm
    | some i => exact ⟨i, eq_singleton (φ.1.2.1 j) fun b ↦ (mem_lists φ).trans
        ⟨fun hb ↦ Option.some.inj (hx' _ hb), fun hb ↦ hb ▸ hx⟩⟩
  · obtain ⟨i, hi⟩ : ∃ i, lists φ j = [i] := h j
    refine ⟨some i, (mem_lists φ).1 (hi ▸ List.mem_singleton_self i), fun x hx ↦ ?_⟩
    cases x with
    | none => exact absurd ((lmForget.map φ).map_point.symm.trans hx) (Option.some_ne_none j).symm
    | some b => exact congrArg some (List.mem_singleton.1 (hi ▸ (mem_lists φ).2 hx))

/-- The single element of a list is a module element if and only if its image is. -/
private theorem isModule_eq {X Y : LMObj.{u}} (φ : X ⟶ Y) {i : El X} {j : El Y}
    (h : lists φ j = [i]) : X.isModule i = Y.isModule j := by
  have hi : φ.1.1.1.toFun (some i) = some j := (mem_lists φ).1 (h ▸ List.mem_singleton_self i)
  cases hj : Y.isModule j with
  | false =>
    cases hi' : X.isModule i with
    | false => rfl
    | true => exact (φ.2.1 i j hi' hi).symm.trans hj
  | true =>
    obtain ⟨es, m, he, -, hm⟩ := φ.2.2 j hj
    have : m ∈ lists φ j := by
      rw [show lists φ j = es ++ [m] from he]
      exact List.mem_append_right es (List.mem_singleton_self m)
    rw [h, List.mem_singleton] at this
    exact this ▸ hm

/-- A morphism factors uniquely through an inert morphism if its lists consist of elements that are
not sent to the basepoint. -/
private theorem existsUnique_comp_eq {X Y Z : LMObj.{u}} (φ : X ⟶ Y)
    (hφ : ∀ j, ∃ i, lists φ j = [i]) (ψ : X ⟶ Z) (h : ∀ k, ∀ i ∈ lists ψ k, ∃ j, i ∈ lists φ j) :
    ∃! χ : Y ⟶ Z, φ ≫ χ = ψ := by
  choose s hs using hφ
  have hinj : Function.Injective s := fun j j' e ↦ by
    have h₁ := (mem_lists φ).1 (hs j ▸ List.mem_singleton_self (s j))
    have h₂ := (mem_lists φ).1 (hs j' ▸ List.mem_singleton_self (s j'))
    exact Option.some.inj (h₁.symm.trans
      ((congrArg (fun i ↦ (lmForget.map φ).toFun (some i)) e).trans h₂))
  have hc (χ : Y ⟶ Z) (k) : lists (φ ≫ χ) k = (lists χ k).map s := by
    rw [lists_comp, show lists φ = fun j ↦ [s j] from funext hs, List.map_eq_flatMap]
  have hex (k) : ∃ l : List (El Y), l.map s = lists ψ k := by
    have h' (i) (hi : i ∈ lists ψ k) : ∃ j, s j = i := by
      obtain ⟨j, hj⟩ := h k i hi
      exact ⟨j, (List.mem_singleton.1 (hs j ▸ hj)).symm⟩
    exact (Set.ext_iff.1 (Set.range_list_map s) (lists ψ k)).2 h'
  choose l hl using hex
  have hm (k j) : j ∈ l k ↔ s j ∈ lists ψ k := by
    rw [← hl, List.mem_map_of_injective hinj]
  obtain ⟨χ, hχ⟩ := exists_lm_hom (X := Y) (Y := Z) l
    (fun k ↦ List.Nodup.of_map s (hl k ▸ ψ.1.2.1 k))
    (fun j k k' hk hk' ↦ Option.some.inj (((mem_lists ψ).1 ((hm k j).1 hk)).symm.trans
      ((mem_lists ψ).1 ((hm k' j).1 hk'))))
    (fun j k hj hk ↦ ψ.2.1 (s j) k ((isModule_eq φ (hs j)).trans hj)
      ((mem_lists ψ).1 ((hm k j).1 hk)))
    (fun k hk ↦ by
      obtain ⟨es, m, he, hes, hm'⟩ := ψ.2.2 k hk
      obtain ⟨es', l', he', rfl, hl'⟩ := List.map_eq_append_iff.1 ((hl k).trans he)
      obtain ⟨m', rfl, rfl⟩ := List.map_eq_singleton_iff.1 hl'
      exact ⟨es', m', he', fun i hi ↦ (isModule_eq φ (hs i)).symm.trans
        (hes _ (List.mem_map_of_mem hi)), (isModule_eq φ (hs m')).symm.trans hm'⟩)
  refine ⟨χ, lm_hom_ext fun k ↦ by rw [hc, hχ, hl], fun χ' h' ↦ lm_hom_ext fun k ↦ ?_⟩
  have h₁ := hc χ' k
  rw [h', ← hl k] at h₁
  rw [hχ]
  exact (List.map_injective_iff.2 hinj h₁).symm

/-- A morphism of `LM⊗` is inert if and only if the ordered preimages of all elements have one
element. -/
theorem isInertArrow_lmForget_iff {X Y : LMObj.{u}} (φ : X ⟶ Y) :
    IsInertArrow lmForget φ ↔ ∀ j, ∃ i, φ.1.1.2 j = [i] := by
  rw [isInertArrow_iff, isInert_lmForget_map_iff]
  refine and_iff_left_of_imp fun h ↦ ?_
  have := isStronglyCocartesian_lm_of_inert φ ((isInert_lmForget_map_iff φ).2 h)
  exact (isCocartesianLift_nerveMap φ (lmForget.map φ)).2

private theorem fin_one_eq (i j : ULift.{u} (Fin 1)) : i = j :=
  ULift.down_injective (Subsingleton.elim i.down j.down)

/-- The projection to an element. -/
private theorem exists_projection (X : LMObj.{u}) (b : El X) :
    ∃ φ : X ⟶ objColor (X.isModule b), (∀ j, lists φ j = [b]) ∧ lmForget.map φ = ρ X.base b :=
  ⟨SimplicialMonoidAction.lmProj X b, fun j ↦ by
    rw [fin_one_eq j ⟨0⟩]; exact SimplicialMonoidAction.lmProj_list X b, rfl⟩

/-- An object of `LM⊗` with a given finite set of elements. -/
private theorem exists_obj (E : Type u) [Finite E] (μ : E → Bool) :
    ∃ (X : LMObj.{u}) (e : El X ≃ E), ∀ k, X.isModule k = μ (e k) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin E
  exact ⟨⟨FinitePointed.obj n, fun k ↦ μ (e.symm k.down)⟩, Equiv.ulift.trans e.symm, fun _ ↦ rfl⟩

private theorem exists_eq_color {X : LMObj.{u}} (h : X.base = FinitePointed.obj 1) :
    ∃ c : Bool, X = ⟨FinitePointed.obj 1, fun _ ↦ c⟩ := by
  obtain ⟨b, μ⟩ := X
  subst h
  exact ⟨μ ⟨0⟩, congrArg (LMObj.mk _) (funext fun i ↦ congrArg μ (fin_one_eq i _))⟩

/-! ### Morphisms without algebra inputs at module elements -/

/-- The morphisms of `LM⊗` for which the ordered preimage of every module element has one element.
-/
def strictMorphisms : MorphismProperty LMObj.{u} := fun _ Y φ ↦
  ∀ j, Y.isModule j = true → ∃ m, φ.1.1.2 j = [m]

instance : strictMorphisms.{u}.IsMultiplicative where
  id_mem _ j _ := ⟨j, rfl⟩
  comp_mem φ ψ hφ hψ k hk := by
    obtain ⟨j, hj⟩ := hψ k hk
    obtain ⟨i, hi⟩ := hφ j ((isModule_eq ψ hj).trans hk)
    exact ⟨i, ((congrArg (List.flatMap (lists φ)) hj).trans (List.flatMap_singleton _ _)).trans hi⟩

/-- The category with the objects of `LM⊗` and the morphisms that do not use the action. -/
abbrev StrictLM : Type u := WideSubcategory strictMorphisms.{u}

/-- The inclusion of the morphisms that do not use the action in `LM⊗`. -/
abbrev strictIncl : StrictLM.{u} ⥤ LMObj.{u} := wideSubcategoryInclusion strictMorphisms

/-- The inclusion of `Assoc⊗` in the category of strict morphisms of `LM⊗`. -/
def assocToStrict : AssocObj.{u} ⥤ StrictLM.{u} where
  obj X := ⟨assocToLM.obj X⟩
  map f := ⟨assocToLM.map f, fun _ h ↦ by cases h⟩

section Colors

variable {C : Type u} [SmallCategory C] (F : C ⥤ AssocObj.{u})

/-- The algebra objects, given by a functor `F` to `Assoc⊗`, and the module object `m`. -/
def strictColors : WithIsolatedPoint C ⥤ StrictLM.{u} :=
  WithIsolatedPoint.desc (F ⋙ assocToStrict) ⟨objM⟩

/-- The functor `strictColors` is faithful. -/
private theorem strictColors_map_injective [F.Faithful] {d d' : WithIsolatedPoint C} {h h' : d ⟶ d'}
    (e : (strictColors F).map h = (strictColors F).map h') : h = h' :=
  match d, d', h, h' with
  | .of _, .of _, _, _ => F.map_injective (congrArg (fun φ ↦ φ.hom.1) e)
  | .isolated, .isolated, _, _ => rfl

private abbrev zero : ULift.{u} (Fin 1) := ⟨0⟩

/-- The functor `strictColors` is full, except for morphisms between algebra objects and `m`. -/
private theorem exists_strictColors_map_eq [F.Full] {d d' : WithIsolatedPoint C} (k : d' ⟶ d)
    (φ : (strictColors F).obj d ⟶ (strictColors F).obj d') :
    ∃ h : d ⟶ d', (strictColors F).map h = φ :=
  match d, d', k with
  | .of _, .of _, _ => ⟨F.preimage φ.hom.1, WideSubcategory.hom_ext _
      (congrArg assocToLM.map (F.map_preimage φ.hom.1))⟩
  | .isolated, .isolated, _ => ⟨𝟙 _, WideSubcategory.hom_ext _ (lm_hom_ext fun j ↦ by
      obtain ⟨m, hm⟩ := φ.property zero rfl
      obtain rfl := fin_one_eq j zero
      exact (congrArg (fun i ↦ [i]) (fin_one_eq zero m)).trans hm.symm)⟩

/-- The projections to the algebra elements and to the single module elements. -/
private theorem exists_family [F.Full] [F.Faithful] (hF : Function.Surjective F.obj)
    (x : StrictLM.{u}) :
    ∃ (J : Type u) (_ : Nonempty J) (c : J → WithIsolatedPoint C)
      (f : ∀ j, x ⟶ (strictColors F).obj (c j)),
      (∀ (d : WithIsolatedPoint C) (g : x ⟶ (strictColors F).obj d),
        ∃! y : Σ j, (c j ⟶ d), f y.1 ≫ (strictColors F).map y.2 = g) ∧
      (∀ j k, ∃ i, lists (f j).hom k = [i]) ∧
      ∃ α : (Σ j, El ((strictColors F).obj (c j)).obj) ≃ El x.obj,
        ∀ s, lists (f s.1).hom s.2 = [α s] := by
  classical
  let M := {i : El x.obj // x.obj.isModule i = true}
  let N := {i : El x.obj // x.obj.isModule i = false}
  obtain ⟨Y, ⟨e⟩⟩ : ∃ Y : C, Nonempty (El (assocToLM.obj (F.obj Y)) ≃ N) := by
    obtain ⟨Y, e, -⟩ := exists_obj N fun _ ↦ false
    obtain ⟨D, hD⟩ := hF ⟨Y.base⟩
    exact ⟨D, ⟨by rw [hD]; exact e⟩⟩
  let c : Option M → WithIsolatedPoint C := fun j ↦ j.elim (.of Y) fun _ ↦ .isolated
  have h₁ : ∃ φ : x.obj ⟶ assocToLM.obj (F.obj Y), ∀ k, lists φ k = [(e k).1] :=
    exists_lm_hom (X := x.obj) (Y := assocToLM.obj (F.obj Y)) (fun k ↦ [(e k).1])
      (fun _ ↦ List.nodup_singleton _)
      (fun i j j' h h' ↦ e.injective (Subtype.ext
        ((List.mem_singleton.1 h).symm.trans (List.mem_singleton.1 h'))))
      (fun i k hi h ↦ by
        rw [List.mem_singleton.1 h, (e k).2] at hi
        cases hi) (fun _ h ↦ by cases h)
  have h₂ (m : M) : ∃ φ : x.obj ⟶ objM, ∀ k, lists φ k = [m.1] :=
    exists_lm_hom (X := x.obj) (Y := objM) (fun _ ↦ [m.1]) (fun _ ↦ List.nodup_singleton _)
      (fun _ _ _ _ _ ↦ fin_one_eq _ _) (fun _ _ _ _ ↦ rfl)
      (fun _ _ ↦ ⟨[], m.1, rfl, (fun _ h ↦ by cases h), m.2⟩)
  obtain ⟨φ, hφ⟩ := h₁
  choose ψ hψ using h₂
  let f : ∀ j : Option M, x ⟶ (strictColors F).obj (c j) := fun j ↦ match j with
    | none => ⟨φ, fun _ h ↦ by cases h⟩
    | some m => ⟨ψ m, fun k _ ↦ ⟨m.1, hψ m k⟩⟩
  refine ⟨Option M, ⟨none⟩, c, f, fun d g ↦ ?_, fun j k ↦ ?_, ?_⟩
  · match d, g with
    | .of D, g =>
      obtain ⟨χ, hχ, hχ'⟩ := existsUnique_comp_eq φ (fun k ↦ ⟨_, hφ k⟩) g.hom fun k i hi ↦ by
        have hi' : x.obj.isModule i = false := by
          cases h : x.obj.isModule i with
          | false => rfl
          | true => exact absurd (g.hom.2.1 i k h ((mem_lists g.hom).1 hi)) Bool.false_ne_true
        refine ⟨e.symm ⟨i, hi'⟩, ?_⟩
        rw [hφ, e.apply_symm_apply]
        exact List.mem_singleton_self i
      refine ⟨⟨none, F.preimage χ.1⟩, WideSubcategory.hom_ext _ ((congrArg (φ ≫ ·)
        (congrArg assocToLM.map (F.map_preimage χ.1))).trans hχ), ?_⟩
      rintro ⟨j, h⟩ hh
      match j, h with
      | none, h =>
        have : assocToLM.map (F.map h) = χ := hχ' _ (congrArg InducedWideCategory.Hom.hom hh)
        exact congrArg (Sigma.mk none) (F.map_injective
          ((congrArg Subtype.val this).trans (F.map_preimage _).symm))
      | some m, h => exact h.elim
    | .isolated, g =>
      obtain ⟨m, hm⟩ := g.property zero rfl
      refine ⟨⟨some ⟨m, isModule_eq g.hom hm⟩, 𝟙 _⟩, WideSubcategory.hom_ext _ ?_, ?_⟩
      · refine lm_hom_ext fun k ↦ ?_
        obtain rfl := fin_one_eq k zero
        exact ((List.flatMap_singleton _ _).trans (hψ _ _)).trans hm.symm
      · rintro ⟨j, h⟩ hh
        match j, h with
        | none, h => exact h.elim
        | some m', h =>
          have h₁ : lists g.hom zero = [m'.1] := by
            rw [← congrArg InducedWideCategory.Hom.hom hh]
            exact (List.flatMap_singleton _ _).trans (hψ _ _)
          obtain rfl : m' = ⟨m, isModule_eq g.hom hm⟩ :=
            Subtype.ext (List.singleton_inj.1 (h₁.symm.trans hm))
          rfl
  · cases j with
    | none => exact ⟨_, hφ k⟩
    | some m => exact ⟨_, hψ m k⟩
  · let a : (Σ j, El ((strictColors F).obj (c j)).obj) → El x.obj := fun s ↦ match s with
      | ⟨none, k⟩ => (e k).1
      | ⟨some m, _⟩ => m.1
    have ha : Function.Bijective a := by
      refine ⟨?_, fun i ↦ ?_⟩
      · rintro ⟨j, k⟩ ⟨j', k'⟩ h
        cases j with
        | none =>
          cases j' with
          | none => exact congrArg (Sigma.mk none) (e.injective (Subtype.ext h))
          | some m =>
            exact absurd ((congrArg x.obj.isModule h).symm.trans (e k).2)
              (fun h' ↦ Bool.false_ne_true (h'.symm.trans m.2))
        | some m =>
          cases j' with
          | none =>
            exact absurd ((congrArg x.obj.isModule h).trans (e k').2)
              (fun h' ↦ Bool.false_ne_true (h'.symm.trans m.2))
          | some m' =>
            obtain rfl : m = m' := Subtype.ext h
            exact congrArg (Sigma.mk (some m)) (fin_one_eq k k')
      · cases h : x.obj.isModule i with
        | false => exact ⟨⟨none, e.symm ⟨i, h⟩⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
        | true => exact ⟨⟨some ⟨i, h⟩, zero⟩, rfl⟩
    refine ⟨Equiv.ofBijective a ha, ?_⟩
    rintro ⟨j, k⟩
    cases j with
    | none => exact hφ k
    | some m => exact hψ m k

/-- The object with one new algebra input for every module element. -/
private theorem exists_cover (x : LMObj.{u}) :
    ∃ (T : StrictLM.{u}) (ε : T.obj ⟶ x),
      (∀ (p : StrictLM.{u}) (g : p.obj ⟶ x), ∃! h : p ⟶ T, h.hom ≫ ε = g) ∧
      (∀ j, x.isModule j = false → ∃ k, lists ε j = [k]) ∧
      (∀ j, x.isModule j = true → ∃ a m, lists ε j = [a, m] ∧ T.obj.isModule m = true) ∧
      ∀ k, ∃ j, k ∈ lists ε j := by
  classical
  let M := {i : El x // x.isModule i = true}
  obtain ⟨Y, e, he⟩ := exists_obj (El x ⊕ M) (Sum.elim x.isModule fun _ ↦ false)
  have hY (k) : Y.isModule (e.symm k) = Sum.elim x.isModule (fun _ ↦ false) k := by
    rw [he, e.apply_symm_apply]
  let l : El x → List (El Y) := fun j ↦ if h : x.isModule j = true then
    [e.symm (.inr ⟨j, h⟩), e.symm (.inl j)] else [e.symm (.inl j)]
  have hl₁ {j} (h : x.isModule j = true) : l j = [e.symm (.inr ⟨j, h⟩), e.symm (.inl j)] :=
    dite_eq_left h
  have hl₀ {j} (h : x.isModule j = false) : l j = [e.symm (.inl j)] :=
    dite_eq_right (by rw [h]; decide)
  have hl (k : El x ⊕ M) (j) : e.symm k ∈ l j ↔ Sum.elim id Subtype.val k = j := by
    cases h : x.isModule j with
    | false =>
      rw [hl₀ h, List.mem_singleton, e.symm.injective.eq_iff]
      cases k with
      | inl i => exact Sum.inl_injective.eq_iff
      | inr m => exact ⟨fun h' ↦ (Sum.inr_ne_inl h').elim,
          fun h' ↦ (Bool.false_ne_true
            (h.symm.trans ((congrArg x.isModule h').symm.trans m.2))).elim⟩
    | true =>
      rw [hl₁ h, List.mem_cons, List.mem_singleton, e.symm.injective.eq_iff,
        e.symm.injective.eq_iff]
      cases k with
      | inl i => simp
      | inr m => simpa using Subtype.ext_iff
  obtain ⟨ε, hε⟩ := exists_lm_hom (X := Y) (Y := x) l (fun j ↦ by
      cases h : x.isModule j with
      | false => exact hl₀ h ▸ List.nodup_singleton _
      | true => simp [hl₁ h])
    (fun i j j' h h' ↦ by
      obtain ⟨k, rfl⟩ := e.symm.surjective i
      exact ((hl k j).1 h).symm.trans ((hl k j').1 h'))
    (fun i j hi h ↦ by
      obtain ⟨k, rfl⟩ := e.symm.surjective i
      rw [hY] at hi
      cases k with
      | inl i => exact (hl _ _).1 h ▸ hi
      | inr m => cases hi)
    (fun j h ↦ ⟨[e.symm (.inr ⟨j, h⟩)], e.symm (.inl j), hl₁ h,
      fun i hi ↦ List.mem_singleton.1 hi ▸ hY _, (hY _).trans h⟩)
  refine ⟨⟨Y⟩, ε, fun p g ↦ ?_, fun j h ↦ ⟨_, (hε j).trans (hl₀ h)⟩,
    fun j h ↦ ⟨_, _, (hε j).trans (hl₁ h), (hY _).trans h⟩, fun k ↦ ?_⟩
  · choose es m hem hes hm using fun j : M ↦ g.2.2 j.1 j.2
    replace hem (j : M) : lists g j.1 = es j ++ [m j] := hem j
    let L : El x ⊕ M → List (El p.obj) := Sum.elim
      (fun j ↦ if h : x.isModule j = true then [m ⟨j, h⟩] else lists g j) es
    have hL₁ (j : M) : L (.inl j.1) = [m j] := dite_eq_left j.2
    have hL₀ {j} (h : x.isModule j = false) : L (.inl j) = lists g j :=
      dite_eq_right (by rw [h]; decide)
    have hLg (k) (i) (hi : i ∈ L k) : i ∈ lists g (Sum.elim id Subtype.val k) := by
      cases k with
      | inr j => exact hem j ▸ List.mem_append_left _ hi
      | inl j =>
        cases h : x.isModule j with
        | false => exact hL₀ h ▸ hi
        | true =>
          rw [hL₁ ⟨j, h⟩] at hi
          exact hem ⟨j, h⟩ ▸ List.mem_append_right _ hi
    have hdisj (j : M) (i) (h₁ : i ∈ L (.inl j.1)) (h₂ : i ∈ es j) : False := by
      rw [hL₁, List.mem_singleton] at h₁
      exact Bool.false_ne_true ((hes j i h₂).symm.trans (h₁ ▸ hm j))
    obtain ⟨h, hh⟩ := exists_lm_hom (X := p.obj) (Y := Y) (fun k ↦ L (e k)) (fun k ↦ by
        cases e k with
        | inr j => exact (hem j ▸ g.1.2.1 j.1 : (es j ++ [m j]).Nodup).of_append_left
        | inl j =>
          cases h : x.isModule j with
          | false => exact hL₀ h ▸ g.1.2.1 j
          | true => exact hL₁ ⟨j, h⟩ ▸ List.nodup_singleton _)
      (fun i k k' hk hk' ↦ e.injective (by
        have hkk := Option.some.inj (((mem_lists g).1 (hLg _ _ hk)).symm.trans
          ((mem_lists g).1 (hLg _ _ hk')))
        revert hk hk' hkk
        cases e k with
        | inl j =>
          cases e k' with
          | inl j' => exact fun _ _ h ↦ congrArg Sum.inl h
          | inr j' =>
            rintro h₁ h₂ rfl
            exact (hdisj j' i h₁ h₂).elim
        | inr j =>
          cases e k' with
          | inl j' =>
            rintro h₁ h₂ rfl
            exact (hdisj j i h₂ h₁).elim
          | inr j' => exact fun _ _ h ↦ congrArg Sum.inr (Subtype.ext h)))
      (fun i k hi hk ↦ by
        rw [he]
        revert hk
        cases e k with
        | inl j => exact fun hk ↦ g.2.1 i j hi ((mem_lists g).1 (hLg _ _ hk))
        | inr j => exact fun hk ↦ absurd ((hes j i hk).symm.trans hi) Bool.false_ne_true)
      (fun k hk ↦ by
        rw [he] at hk
        revert hk
        cases e k with
        | inl j => exact fun hk ↦ ⟨[], m ⟨j, hk⟩, hL₁ ⟨j, hk⟩, (fun _ h ↦ by cases h), hm _⟩
        | inr j => exact fun hk ↦ absurd hk Bool.false_ne_true)
    have hc₀ (φ : p.obj ⟶ Y) {j} (h : x.isModule j = false) :
        lists (φ ≫ ε) j = lists φ (e.symm (.inl j)) :=
      (congrArg (List.flatMap (lists φ)) ((hε j).trans (hl₀ h))).trans (List.flatMap_singleton _ _)
    have hc₁ (φ : p.obj ⟶ Y) (j : M) : lists (φ ≫ ε) j.1 =
        lists φ (e.symm (.inr j)) ++ lists φ (e.symm (.inl j.1)) :=
      (congrArg (List.flatMap (lists φ)) ((hε j.1).trans (hl₁ j.2))).trans (by simp)
    have hh' (k) : lists h (e.symm k) = L k := by rw [hh, e.apply_symm_apply]
    refine ⟨⟨h, fun k hk ↦ ?_⟩, lm_hom_ext fun j ↦ ?_, fun h' hg ↦ WideSubcategory.hom_ext _
      (lm_hom_ext fun k ↦ ?_)⟩
    · obtain ⟨k, rfl⟩ := e.symm.surjective k
      rw [hY] at hk
      cases k with
      | inl j => exact ⟨_, (hh' _).trans (hL₁ ⟨j, hk⟩)⟩
      | inr j => cases hk
    · cases h₀ : x.isModule j with
      | false => rw [hc₀ h h₀, hh', hL₀ h₀]
      | true => rw [hc₁ h ⟨j, h₀⟩, hh', hh', hL₁ ⟨j, h₀⟩, hem ⟨j, h₀⟩]; rfl
    · obtain ⟨k, rfl⟩ := e.symm.surjective k
      have key (j : M) : lists h'.hom (e.symm (.inr j)) = es j ∧
          lists h'.hom (e.symm (.inl j.1)) = [m j] := by
        obtain ⟨m', hm'⟩ := h'.property (e.symm (.inl j.1)) ((hY _).trans j.2)
        have h₁ := (hc₁ h'.hom j).symm.trans ((congrArg (fun φ ↦ lists φ j.1) hg).trans (hem j))
        exact List.append_inj' h₁ (length_eq hm')
      rw [hh']
      cases k with
      | inr j => exact (key j).1
      | inl j =>
        cases h₀ : x.isModule j with
        | false => exact (hc₀ h'.hom h₀).symm.trans ((congrArg (fun φ ↦ lists φ j) hg).trans
            (hL₀ h₀).symm)
        | true => exact (key ⟨j, h₀⟩).2.trans (hL₁ ⟨j, h₀⟩).symm
  · obtain ⟨k, rfl⟩ := e.symm.surjective k
    exact ⟨_, hε _ ▸ (hl k _).2 rfl⟩

/-- The category `LM⊗`, its strict morphisms and the algebra and module objects form a pattern for
free left modules. Here the algebra objects are given by a fully faithful functor `F` from `C` to
`Assoc⊗` that is surjective on objects, for example by an isomorphism of categories. -/
theorem nonempty_freeModulePattern [F.Full] [F.Faithful] (hF : Function.Surjective F.obj) :
    Nonempty (FreeModulePattern lmForget.{u} strictIncl (strictColors F)) := by
  choose J hJ c f hf hfi α hα using exists_family F hF
  choose T ε hε hε₀ hε₁ hεs using exists_cover.{u}
  have hsingle {X Y : LMObj.{u}} {φ : X ⟶ Y} {b : El X}
      (hφ : IsCocartesianLift lmMap (nerve.edgeMk φ) (ρ X.base b)) : ∀ j, ∃ i, lists φ j = [i] :=
    (isInertArrow_lmForget_iff φ).1
      (Operad.isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ _ _, hφ⟩)
  exact ⟨{
    hasInertLifts := isInfinityOperad_lmMap.1
    hasSegalMappingSpaces := isInfinityOperad_lmMap.2.1
    J := J
    nonempty_J := hJ
    c := c
    f := f
    existsUnique_f := hf
    exists_f_eq_id := fun d ↦ by
      obtain ⟨⟨j, h⟩, hh, -⟩ := hf ((strictColors F).obj d) d (𝟙 _)
      replace hh : f ((strictColors F).obj d) j ≫ (strictColors F).map h = 𝟙 _ := hh
      obtain ⟨k, hk⟩ := exists_strictColors_map_eq F h (f ((strictColors F).obj d) j)
      have h₁ : h ≫ k = 𝟙 _ := by
        have := (hf ((strictColors F).obj d) _ (f ((strictColors F).obj d) j)).unique
          (y₁ := ⟨j, h ≫ k⟩) (y₂ := ⟨j, 𝟙 _⟩)
          (((congrArg (f _ j ≫ ·) ((strictColors F).map_comp h k)).trans
            (Category.assoc _ _ _).symm).trans
            ((congrArg (· ≫ (strictColors F).map k) hh).trans ((Category.id_comp _).trans hk)))
          ((congrArg (f _ j ≫ ·) ((strictColors F).map_id _)).trans (Category.comp_id _))
        exact eq_of_heq (Sigma.mk.inj this).2
      refine ⟨j, h, ⟨k, h₁, strictColors_map_injective F ?_⟩, hh⟩
      exact (((strictColors F).map_comp k h).trans (congrArg (· ≫ (strictColors F).map h) hk)).trans
        (hh.trans ((strictColors F).map_id d).symm)
    isInertArrow_f := fun x j ↦ (isInertArrow_lmForget_iff _).2 (hfi x j)
    elements := α
    f_elements := fun x s ↦ (mem_lists (f x s.1).hom).1 (hα x s ▸ List.mem_singleton_self _)
    T := T
    ε := ε
    existsUnique_ε := hε
    exists_component := fun y b ↦ by
      obtain ⟨φ, hφ, hφ'⟩ := exists_projection y.obj b
      have hc : IsCocartesianLift lmMap (nerve.edgeMk φ) (ρ y.obj.base b) := by
        have := isStronglyCocartesian_lm_of_inert φ
          ((isInert_lmForget_map_iff φ).2 fun j ↦ ⟨b, hφ j⟩)
        exact hφ' ▸ isCocartesianLift_nerveMap φ (lmForget.map φ)
      clear hφ'
      generalize y.obj.isModule b = c at φ
      cases c with
      | false =>
        obtain ⟨D, hD⟩ := hF ⟨FinitePointed.obj 1⟩
        have key (A : AssocObj.{u}) (hA : A = ⟨FinitePointed.obj 1⟩) :
            ∃ k : y ⟶ assocToStrict.obj A,
              IsCocartesianLift lmMap (nerve.edgeMk (strictIncl.map k)) (ρ y.obj.base b) := by
          subst hA
          exact ⟨⟨φ, fun _ h ↦ by cases h⟩, hc⟩
        exact ⟨.of D, key _ hD⟩
      | true => exact ⟨.isolated, ⟨φ, fun j _ ↦ ⟨b, hφ j⟩⟩, hc⟩
    isInertArrow_of_ε := fun {x y φ a} hφ g hg ↦ by
      refine (isInertArrow_lmForget_iff _).2 fun k ↦ ?_
      obtain ⟨j, hj⟩ := hεs y k
      obtain ⟨s, hs⟩ := hsingle hφ j
      have hs' := isModule_eq φ hs
      have key : (lists (ε y) j).flatMap (lists g.hom) = lists (ε x) s :=
        (congrArg (fun φ ↦ lists φ j) hg).trans
          ((congrArg (List.flatMap (lists (ε x))) hs).trans (List.flatMap_singleton _ _))
      cases h : y.isModule j with
      | false =>
        obtain ⟨k', hk'⟩ := hε₀ y j h
        obtain ⟨i, hi⟩ := hε₀ x s (hs'.trans h)
        rw [hk'] at hj key
        obtain rfl := List.mem_singleton.1 hj
        exact ⟨i, (List.flatMap_singleton _ _).symm.trans (key.trans hi)⟩
      | true =>
        obtain ⟨a', m', hk', hm'⟩ := hε₁ y j h
        obtain ⟨a'', m'', hi, -⟩ := hε₁ x s (hs'.trans h)
        obtain ⟨t, ht⟩ := g.property m' hm'
        have key' : lists g.hom a' ++ lists g.hom m' = [a''] ++ [m''] := by
          rw [hk', hi] at key
          simpa using key
        have := (List.append_inj' key' (length_eq ht)).1
        rw [hk'] at hj
        obtain rfl | hj := List.mem_cons.1 hj
        · exact ⟨_, this⟩
        · exact List.mem_singleton.1 hj ▸ ⟨_, ht⟩
    exists_eq_obj := fun {x y φ a} hφ ↦ by
      obtain ⟨c, rfl⟩ := exists_eq_color (nerveMap_app_mk₀_eq_iff.1 hφ.1.target)
      cases c with
      | false =>
        obtain ⟨D, hD⟩ := hF ⟨FinitePointed.obj 1⟩
        exact ⟨.of D, (congrArg assocToLM.obj hD).symm⟩
      | true => exact ⟨.isolated, rfl⟩
    isIso_unit := fun d g hg ↦ by
      let k : T (assocToLM.obj (F.obj d)) ⟶ (strictColors F).obj (.of d) :=
        ⟨ε _, fun _ h ↦ by cases h⟩
      refine ⟨k, WideSubcategory.hom_ext _ hg, (hε _ _ (ε _)).unique ?_ (Category.id_comp _)⟩
      exact (Category.assoc _ _ _).trans ((congrArg (ε _ ≫ ·) hg).trans (Category.comp_id _)) }⟩

end Colors

/-- Let `φ` be a morphism to `m` whose source has exactly two elements, an algebra element `a` and a
module element `b`, with the ordered preimage `[a, b]`, for example the action morphism. Then every
morphism to `m` factors uniquely through `φ` by a strict morphism. -/
theorem existsUnique_strict_comp {X : StrictLM.{u}} {a b : ULift.{u} (Fin X.obj.base.arity)}
    (hX : ∀ k, k = a ∨ k = b) (ha : X.obj.isModule a = false) (hb : X.obj.isModule b = true)
    {φ : X.obj ⟶ objM} (hφ : φ.1.1.2 ⟨0⟩ = [a, b]) {p : StrictLM.{u}} (g : p.obj ⟶ objM) :
    ∃! h : p ⟶ X, h.hom ≫ φ = g := by
  classical
  have hba : b ≠ a := fun h ↦ Bool.false_ne_true (ha.symm.trans (h ▸ hb))
  obtain ⟨es, n, hg, hes, hn⟩ := g.2.2 zero rfl
  replace hg : lists g zero = es ++ [n] := hg
  have hnd : (es ++ [n]).Nodup := (congrArg List.Nodup hg).mp (g.1.2.1 zero)
  have hn' : n ∉ es := fun h ↦ Bool.false_ne_true ((hes n h).symm.trans hn)
  have hc (ψ : p.obj ⟶ X.obj) : lists (ψ ≫ φ) zero = lists ψ a ++ lists ψ b :=
    (congrArg (List.flatMap (lists ψ)) hφ).trans
      ((List.flatMap_cons).trans (congrArg (_ ++ ·) (List.flatMap_singleton _ _)))
  let l : El X.obj → List (El p.obj) := fun k ↦ if k = a then es else [n]
  have hla : l a = es := ite_eq_left rfl
  have hlb : l b = [n] := ite_eq_right hba
  obtain ⟨h, hh⟩ := exists_lm_hom (X := p.obj) (Y := X.obj) l
    (fun k ↦ by
      obtain rfl | rfl := hX k
      · exact hla ▸ hnd.of_append_left
      · exact hlb ▸ List.nodup_singleton n)
    (fun i k k' hk hk' ↦ by
      obtain rfl | rfl := hX k <;> obtain rfl | rfl := hX k'
      · rfl
      · rw [hla] at hk
        rw [hlb] at hk'
        exact (hn' (List.mem_singleton.1 hk' ▸ hk)).elim
      · rw [hlb] at hk
        rw [hla] at hk'
        exact (hn' (List.mem_singleton.1 hk ▸ hk')).elim
      · rfl)
    (fun i k hi hk ↦ by
      obtain rfl | rfl := hX k
      · exact absurd ((hes i (hla ▸ hk)).symm.trans hi) Bool.false_ne_true
      · exact hb)
    (fun k hk ↦ by
      obtain rfl | rfl := hX k
      · exact absurd (ha.symm.trans hk) Bool.false_ne_true
      · exact ⟨[], n, hlb, (fun _ h ↦ by cases h), hn⟩)
  refine ⟨⟨h, fun k hk ↦ ?_⟩, lm_hom_ext fun k ↦ ?_, fun h' h'' ↦ WideSubcategory.hom_ext _
    (lm_hom_ext fun k ↦ ?_)⟩
  · obtain rfl | rfl := hX k
    · exact absurd (ha.symm.trans hk) Bool.false_ne_true
    · exact ⟨n, (hh _).trans hlb⟩
  · obtain rfl := fin_one_eq k zero
    exact (hc h).trans ((congrArg₂ (· ++ ·) ((hh _).trans hla) ((hh _).trans hlb)).trans hg.symm)
  · obtain ⟨n', hn''⟩ := h'.property b hb
    have := List.append_inj' ((hc h'.hom).symm.trans
      ((congrArg (fun φ ↦ lists φ zero) h'').trans hg)) (length_eq hn'')
    obtain rfl | rfl := hX k
    · exact this.1.trans ((hh _).trans hla).symm
    · exact this.2.trans ((hh _).trans hlb).symm

end HigherAlgebra.Module
