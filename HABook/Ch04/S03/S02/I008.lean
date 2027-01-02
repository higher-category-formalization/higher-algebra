module

public import HASpec.Ch04.S03.S02.I008
-- for the private lemmas on words in `BM`
import all HABook.Ch04.S03.S02.I001
import HigherAlgebra.Fibrations.CoreflectiveSectionExtensions
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Operad.RelativeCocartesianEdge
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.UnitalAlgebrasUnder
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
-- for the private lemma `restrictionFibration`
import all HigherAlgebra.Quasicategory.MapsOverPrecompositionFibers
import HigherAlgebra.Quasicategory.MapsOverTrivialFibrations
-- for the definition of `overMappingSpaceHomEquiv`, which is not exposed
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter5.PresentableRightLimitSections

public section

open CategoryTheory HigherAlgebra Opposite SSet
open HASpec.Bimodules HABook
open HigherToposTheory HigherAlgebra.Quasicategory HigherAlgebra.Operad
open scoped Simplicial

universe u

namespace HABook.BimodulesOverTrivialAlgebra

/-! ### Ordered maps given by their lists -/

private theorem assocHom_ext {X Y : AssocObj.{u}} {f g : X ⟶ Y} (h : ∀ j, f.1.2 j = g.1.2 j) :
    f = g := by
  refine Subtype.ext (Prod.ext (Pointed.Hom.ext (funext fun x ↦ ?_)) (funext h))
  cases x with
  | none => exact f.1.1.map_point.trans g.1.1.map_point.symm
  | some i =>
    have key (j) : f.1.1.toFun (some i) = some j ↔ g.1.1.toFun (some i) = some j := by
      rw [← f.2.2, ← g.2.2, h]
    change f.1.1.toFun (some i) = g.1.1.toFun (some i)
    cases hf : f.1.1.toFun (some i) with
    | some j => exact ((key j).1 hf).symm
    | none =>
      cases hg : g.1.1.toFun (some i) with
      | none => rfl
      | some j => exact absurd ((key j).2 hg) (by simp [hf])

private theorem exists_assocHom {X Y : AssocObj.{u}}
    (l : ULift.{u} (Fin Y.base.arity) → List (ULift.{u} (Fin X.base.arity)))
    (hd : ∀ j, (l j).Nodup) (hl : ∀ i j j', i ∈ l j → i ∈ l j' → j = j') :
    ∃ f : X ⟶ Y, f.1.2 = l := by
  classical
  let t (x : Option (ULift.{u} (Fin X.base.arity))) : Option (ULift.{u} (Fin Y.base.arity)) :=
    x.bind fun i ↦ if h : ∃ j, i ∈ l j then some h.choose else none
  refine ⟨⟨(⟨t, rfl⟩, l), hd, fun j i ↦ ?_⟩, rfl⟩
  change _ ↔ (if h : ∃ j, i ∈ l j then some h.choose else none) = some j
  constructor
  · intro h
    rw [dite_eq_left ⟨j, h⟩]
    exact congrArg some (hl i _ _ (Exists.choose_spec (⟨j, h⟩ : ∃ j, i ∈ l j)) h)
  · intro h
    split at h
    · next h' => exact Option.some.inj h ▸ h'.choose_spec
    · cases h

/-- A map of finite pointed sets is inert if each of its lists has one element. -/
private theorem inert_iff {X Y : AssocObj.{u}} (f : X ⟶ Y) :
    inert f.1.1 ↔ ∀ j, ∃ i, f.1.2 j = [i] := by
  constructor
  · intro h j
    obtain ⟨i, hi⟩ := inertPreimage h j
    refine ⟨i, completeSingleton i _ (f.2.1 j) ((f.2.2 j i).2 hi) fun i' hi' ↦ ?_⟩
    exact Option.some.inj ((h j).unique ((f.2.2 j i').1 hi') hi)
  · intro h j
    obtain ⟨i, hi⟩ := h j
    refine ⟨some i, (f.2.2 j i).1 (hi ▸ List.mem_cons_self), fun x hx ↦ ?_⟩
    cases x with
    | none => exact absurd (f.1.1.map_point.symm.trans hx) (by simp)
    | some i' =>
      have := (f.2.2 j i').2 hx
      rw [hi, List.mem_singleton] at this
      rw [this]

/-! ### The words without right-hand letters -/

private theorem bmHom_ext {X Y : BMObj.{u}} {f g : X ⟶ Y} (h : ∀ j, f.1.1.2 j = g.1.1.2 j) :
    f = g :=
  Subtype.ext (assocHom_ext (X := ⟨X.base⟩) (Y := ⟨Y.base⟩) h)

private theorem bm_word {X Y : BMObj.{u}} (f : X ⟶ Y) (j) :
    ColorWord X.color (f.1.1.2 j) (Y.color j) :=
  ⟨f.2.1 j, f.2.2.1 j, f.2.2.2 j⟩

private theorem exists_bmHom {X Y : BMObj.{u}}
    (l : ULift.{u} (Fin Y.base.arity) → List (ULift.{u} (Fin X.base.arity)))
    (hd : ∀ j, (l j).Nodup) (hl : ∀ i j j', i ∈ l j → i ∈ l j' → j = j')
    (hc : ∀ j, ColorWord X.color (l j) (Y.color j)) :
    ∃ f : X ⟶ Y, f.1.1.2 = l := by
  obtain ⟨f, rfl⟩ := exists_assocHom (X := ⟨X.base⟩) (Y := ⟨Y.base⟩) l hd hl
  exact ⟨⟨f, fun j ↦ (hc j).1, fun j ↦ (hc j).2.1, fun j ↦ (hc j).2.2⟩, rfl⟩

private theorem list_comp {X Y Z : BMObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k) :
    (f ≫ g).1.1.2 k = (g.1.1.2 k).flatMap f.1.1.2 := rfl

private theorem lm_color (X : LMObj.{u}) (i) : (lmToBM.obj X).color i ≠ bmAPlus := by
  change (if X.isModule i then bmMod else bmAMinus) ≠ bmAPlus
  cases X.isModule i <;> decide

private instance : lmToBM.{u}.Faithful where
  map_injective {X Y _ _} h :=
    Subtype.ext (congrArg (fun k : lmToBM.obj X ⟶ lmToBM.obj Y ↦ k.1) h)

private instance : lmToBM.{u}.Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hf⟩ := (lmPresentation.{u}.realizes (a := X) (b := Y) g.1).1 (bm_word g)
    exact ⟨f, Subtype.ext hf⟩

private theorem lmToBM_injective : Function.Injective lmToBM.{u}.obj := by
  rintro ⟨S, c⟩ ⟨T, d⟩ h
  obtain rfl : S = T := congrArg BMObj.base h
  have h' := eq_of_heq (BMObj.mk.inj h).2
  refine LMObj.ext rfl (heq_of_eq (funext fun i ↦ ?_))
  have := congrFun h' i
  change (if c i then bmMod else bmAMinus) = if d i then bmMod else bmAMinus at this
  change c i = d i
  revert this
  cases c i <;> cases d i <;> decide

/-- The inclusion of the letters other than `a₊`. -/
private structure IsLeftPart {X : LMObj.{u}} {Y : BMObj.{u}} (u : lmToBM.obj X ⟶ Y) : Prop where
  nil (j) : Y.color j = bmAPlus → u.1.1.2 j = []
  single (j) : Y.color j ≠ bmAPlus → ∃ k, u.1.1.2 j = [k]
  surj (k) : ∃ j, u.1.1.2 j = [k]

private theorem list_eq_nil {X : LMObj.{u}} {Y : BMObj.{u}} (g : lmToBM.obj X ⟶ Y) {j}
    (hj : Y.color j = bmAPlus) : g.1.1.2 j = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun i hi ↦ lm_color X i (g.2.2.1 j hj i hi)

private theorem isLeftPart_id (X : LMObj.{u}) : IsLeftPart (𝟙 (lmToBM.obj X)) where
  nil j hj := (lm_color X j hj).elim
  single j _ := ⟨j, rfl⟩
  surj k := ⟨k, rfl⟩

private theorem exists_leftPart (Y : BMObj.{u}) :
    ∃ (X : LMObj.{u}) (u : lmToBM.obj X ⟶ Y), IsLeftPart u := by
  classical
  let C := {j : ULift.{u} (Fin Y.base.arity) // Y.color j ≠ bmAPlus}
  let e : C ≃ ULift.{u} (Fin (Fintype.card C)) := (Fintype.equivFin C).trans Equiv.ulift.symm
  let X : LMObj.{u} := ⟨FinitePointed.obj (Fintype.card C),
    fun k ↦ decide (Y.color (e.symm k).1 = bmMod)⟩
  have hX (c : C) : (lmToBM.obj X).color (e c) = Y.color c.1 := by
    change (if decide (Y.color (e.symm (e c)).1 = bmMod) then bmMod else bmAMinus) = _
    rw [e.symm_apply_apply]
    rcases color_cases (Y.color c.1) with h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · exact (c.2 h).elim
  obtain ⟨u, hu⟩ := exists_bmHom (X := lmToBM.obj X) (Y := Y)
    (fun j ↦ if h : Y.color j ≠ bmAPlus then [e ⟨j, h⟩] else [])
    (fun j ↦ by split; exacts [List.nodup_singleton _, List.nodup_nil])
    (fun i j j' h h' ↦ by
      split at h <;> split at h'
      · exact congrArg Subtype.val
          (e.injective ((List.mem_singleton.1 h).symm.trans (List.mem_singleton.1 h')))
      · cases h'
      · cases h
      · cases h)
    (fun j ↦ by
      split
      · next h =>
        refine ⟨fun hj i hi ↦ ?_, fun hj ↦ (h hj).elim, fun hj ↦ ?_⟩
        · rw [List.mem_singleton.1 hi, hX, hj]
        · exact ⟨[], e ⟨j, h⟩, [], rfl, by simp, (hX _).trans hj, by simp⟩
      · next h =>
        have h := not_not.1 h
        exact ⟨by simp, by simp, fun hj ↦ absurd (h.symm.trans hj) (by decide)⟩)
  refine ⟨X, u, ⟨fun j hj ↦ ?_, fun j hj ↦ ⟨e ⟨j, hj⟩, ?_⟩, fun k ↦ ⟨(e.symm k).1, ?_⟩⟩⟩
  · rw [hu]; exact dite_eq_right (not_not.2 hj)
  · rw [hu]; exact dite_eq_left hj
  · rw [hu]; exact (dite_eq_left (e.symm k).2).trans
      (congrArg (fun i ↦ [i]) (e.apply_symm_apply k))

private theorem IsLeftPart.bijective {X : LMObj.{u}} {Y : BMObj.{u}} {u : lmToBM.obj X ⟶ Y}
    (hu : IsLeftPart u) (Z : LMObj.{u}) :
    Function.Bijective fun g : Z ⟶ X ↦ lmToBM.map g ≫ u := by
  choose j hj using hu.surj
  have hlist (g : lmToBM.obj Z ⟶ lmToBM.obj X) (k) : (g ≫ u).1.1.2 (j k) = g.1.1.2 k := by
    rw [list_comp, hj]; simp
  refine ⟨fun g g' h ↦ lmToBM.map_injective (bmHom_ext fun k ↦ ?_), fun g ↦ ?_⟩
  · rw [← hlist, ← hlist]
    exact congrArg (fun f : lmToBM.obj Z ⟶ Y ↦ f.1.1.2 (j k)) h
  · have hinj {k k'} (h : j k = j k') : k = k' := by
      have := (hj k).symm.trans ((congrArg u.1.1.2 h).trans (hj k'))
      simpa using this
    have hmem {i j j'} (h : i ∈ g.1.1.2 j) (h' : i ∈ g.1.1.2 j') : j = j' :=
      Option.some.inj (((g.1.2.2 j i).1 h).symm.trans ((g.1.2.2 j' i).1 h'))
    obtain ⟨g', hg'⟩ := exists_bmHom (X := lmToBM.obj Z) (Y := lmToBM.obj X)
      (fun k ↦ g.1.1.2 (j k)) (fun k ↦ g.1.2.1 _) (fun i k k' h h' ↦ hinj (hmem h h'))
      (fun k ↦ by
        have h := bm_word u (j k)
        rw [hj] at h
        rw [singletonWord _ _ _ h]
        exact bm_word g (j k))
    obtain ⟨g'', rfl⟩ := lmToBM.map_surjective g'
    refine ⟨g'', bmHom_ext fun i ↦ ?_⟩
    by_cases hi : Y.color i = bmAPlus
    · rw [list_eq_nil _ hi, list_eq_nil _ hi]
    · obtain ⟨k, hk⟩ := hu.single i hi
      obtain rfl : j k = i := Option.some.inj
        (((u.1.2.2 (j k) k).1 (by simp [hj])).symm.trans ((u.1.2.2 i k).1 (by simp [hk])))
      exact (hlist _ k).trans (congrFun hg' k)

/-! ### Inert morphisms and coCartesian edges -/

private abbrev single (c : BMColor) : BMObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ c⟩

private theorem colorWord_singleton {I : Type u} (c : I → BMColor) (i : I) :
    ColorWord c [i] (c i) :=
  ⟨fun h _ hi ↦ List.mem_singleton.1 hi ▸ h, fun h _ hi ↦ List.mem_singleton.1 hi ▸ h,
    fun h ↦ ⟨[], i, [], rfl, by simp, h, by simp⟩⟩

/-- The projection to one letter. -/
private theorem exists_projection (X : BMObj.{u}) (j : ULift.{u} (Fin X.base.arity)) :
    ∃ g : X ⟶ single (X.color j), bmForget.map g = FinitePointed.ρ X.base j ∧
      ∀ k, g.1.1.2 k = [j] := by
  refine ⟨⟨⟨(FinitePointed.ρ X.base j, fun _ ↦ [j]), fun _ ↦ List.nodup_singleton _, ?_⟩,
    fun h ↦ (colorWord_singleton X.color j).1, fun h ↦ (colorWord_singleton X.color j).2.1,
    fun h ↦ (colorWord_singleton X.color j).2.2⟩, rfl, fun _ ↦ rfl⟩
  intro k i
  change _ ↔ (if some i = some j then some (⟨0⟩ : ULift.{u} (Fin 1)) else none) = some k
  rw [List.mem_singleton]
  constructor
  · rintro rfl
    rw [ite_eq_left rfl]
    exact congrArg some (ULift.ext (Subsingleton.elim (α := Fin 1) _ _))
  · intro h
    split at h
    · next h' => exact Option.some.inj h'
    · cases h

section

variable {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ BM.{u}} {D : Type u} [SmallCategory D]
  {F : nerve D ⟶ O} {Φ : D ⥤ BMObj.{u}}

private theorem operadFibration (hq : IsCocartesianFibration q) :
    IsOperadFibration (q ≫ bmMap) bmMap q :=
  HasInertLifts.isOperadFibration_of_isCocartesianFibration (r := bmMap) bm_operad.1 hq

omit [O.Quasicategory] in
private theorem mapEdge {x y : D} (f : x ⟶ y) :
    SSet.yonedaEquiv.symm ((nerve.edgeMk f).map F).edge = nerveEdge f ≫ F :=
  (SSet.yonedaEquiv_symm_comp _ _).symm

omit [O.Quasicategory] in
private theorem comp_iff (hq : IsCocartesianFibration q) {x y z : D} (f : x ⟶ y) (g : y ⟶ z)
    (hf : IsCocartesianEdge q (nerveEdge f ≫ F)) :
    IsCocartesianEdge q (nerveEdge g ≫ F) ↔ IsCocartesianEdge q (nerveEdge (f ≫ g) ≫ F) := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let τ := ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map F
  have h := isCocartesianEdge_iff_of_compStruct (p := q) τ ((mapEdge f).symm ▸ hf)
  rwa [mapEdge, mapEdge] at h

/-- An edge goes to a coCartesian edge if its composites with the projections to the letters do. -/
private theorem isCocartesianEdge_of_projections (hq : IsCocartesianFibration q)
    (hO : isInfinityOperad O (q ≫ bmMap)) (w : F ≫ q = nerveMap.{u, u} Φ) {x y : D} (f : x ⟶ y)
    (h : ∀ j : ULift.{u} (Fin (Φ.obj y).base.arity), ∃ (b : D) (g : y ⟶ b),
      Arrow.mk (bmForget.map (Φ.map g)) = Arrow.mk (FinitePointed.ρ (Φ.obj y).base j) ∧
      IsCocartesianEdge (q ≫ bmMap) (nerveEdge g ≫ F) ∧
      IsCocartesianEdge q (nerveEdge (f ≫ g) ≫ F)) :
    IsCocartesianEdge q (nerveEdge f ≫ F) := by
  choose b g hg hc hd using h
  let e := (nerve.edgeMk f).map F
  obtain ⟨y', a, ha, hac⟩ := exists_cocartesian_edge hq (e.map q) rfl
  have hA : F ≫ q ≫ bmMap = nerveMap.{u, u} (Φ ⋙ bmForget) := by
    rw [← Category.assoc, w]
    rfl
  have key := ((operadFibration hq).isCocartesianEdge_iff_forall_ρ hO.1 hO.2.1 (e := e) hac ha
    (N := (Φ.obj y).base)
    ((congrArg (fun k : nerve D ⟶ _ ↦ k.app (op ⦋0⦌) (ComposableArrows.mk₀ y)) hA).trans
      (nerveMap_app_mk₀ _ y))
    (c := fun j ↦ (nerve.edgeMk (g j)).map F) (fun j ↦ ⟨?_, ?_⟩)
    (d := fun j ↦ (nerve.edgeMk (f ≫ g j)).map F)
    (fun j ↦ ((nerve.nonempty_compStruct_iff f (g j) (f ≫ g j)).2 rfl).some.map F)).2
    (fun j ↦ ?_)
  · exact mapEdge (F := F) f ▸ key
  · refine (symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_
    rw [mapEdge, Category.assoc, hA]
    exact (NerveSimplices.edge_map (Φ ⋙ bmForget) (g j)).trans
      (congrArg NerveSimplices.edgeEquiv (hg j))
  · exact (mapEdge (F := F) (g j)).symm ▸ hc j
  · exact (mapEdge (F := F) (f ≫ g j)).symm ▸ hd j

private theorem isCocartesianEdge_bm {X Y : BMObj.{u}} (f : X ⟶ Y) (hf : inert (bmForget.map f)) :
    IsCocartesianEdge bmMap (nerveEdge f) :=
  @isCocartesianEdge_nerveMap _ _ _ _ bmForget _ _ f (bmStronglyCocartesian f hf)

/-- On a full subcategory of `BM⊗`, a section of `q` is a map of ∞-operads if and only if it sends
inert morphisms to `q`-coCartesian edges. -/
private theorem isOperadMap_iff (hq : IsCocartesianFibration q)
    (hΦ : ∀ x y : D, Function.Bijective (Φ.map (X := x) (Y := y)))
    (w : F ≫ q = nerveMap.{u, u} Φ) :
    isOperadMap (nerveMap.{u, u} Φ ≫ bmMap) (q ≫ bmMap) F ↔
      ∀ (x y : D) (f : x ⟶ y), inert (bmForget.map (Φ.map f)) →
        IsCocartesianEdge q (nerveEdge f ≫ F) := by
  have he {x y : D} (f : x ⟶ y) : (nerveEdge f ≫ F) ≫ q = nerveEdge (Φ.map f) := by
    rw [Category.assoc, w]
    exact nerveEdge_comp_nerveMap Φ f
  have hF := operadFibration hq
  constructor
  · rintro ⟨-, h⟩ x y f hf
    have hs := reflectStronglyCocartesian Φ bmForget.{u} hΦ f (bmStronglyCocartesian (Φ.map f) hf)
    exact ((IsOperadFibration.isInertEdge_iff hF _).1 (h (nerveEdge f) ⟨⟨_, _, _,
      nerveEdge_comp_nerveMap (Φ ⋙ bmForget) f, hf⟩,
        @isCocartesianEdge_nerveMap _ _ _ _ (Φ ⋙ bmForget) _ _ f hs⟩)).1
  · refine fun h ↦ ⟨by rw [← Category.assoc, w], fun e he' ↦ ?_⟩
    obtain ⟨x, y, f, rfl⟩ := exists_nerveEdge e
    have hf : inert (bmForget.map (Φ.map f)) := inert_of_nerveEdge (Φ ⋙ bmForget) f he'
    refine (IsOperadFibration.isInertEdge_iff hF _).2 ⟨h x y f hf, ?_⟩
    rw [he]
    exact ⟨⟨_, _, _, nerveEdge_comp_nerveMap bmForget _, hf⟩, isCocartesianEdge_bm _ hf⟩

end

section

variable {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ BM.{u}}

private abbrev plus : AssocObj.{u} ⥤ BMObj.{u} := assocToRM ⋙ rmToBM

private theorem plus_bijective (x y : AssocObj.{u}) :
    Function.Bijective (plus.map (X := x) (Y := y)) :=
  ⟨fun _ _ h ↦ congrArg (fun k : plus.obj x ⟶ plus.obj y ↦ k.1) h, fun g ↦ ⟨g.1, rfl⟩⟩

private theorem lm_bijective (x y : LMObj.{u}) :
    Function.Bijective (lmToBM.map (X := x) (Y := y)) :=
  ⟨lmToBM.map_injective, lmToBM.map_surjective⟩

/-- A morphism without letters in its source and with target `a₊` is the unit. -/
private theorem unit_eq {c : BMColor} (hc : c = bmAPlus) {E : BMObj.{u}}
    (hE : plus.obj objZeroA.{u} = E) (e : E ⟶ single c) {P : ((Δ[1] : SSet.{u}) ⟶ BM.{u}) → Prop}
    (h : P (nerveEdge (plus.map unitMorAssoc.{u}))) : P (nerveEdge e) := by
  subst hc hE
  have : plus.map unitMorAssoc.{u} = e := bmHom_ext fun j ↦
    (List.eq_nil_iff_forall_not_mem.2 fun i _ ↦ i.down.elim0).trans
      (List.eq_nil_iff_forall_not_mem.2 fun i _ ↦ i.down.elim0).symm
  exact this ▸ h

/-- A bimodule whose right algebra has an invertible unit is a section of `q` that sends the
inclusions of the left parts to coCartesian edges and restricts to a left module. -/
private theorem bimodule_iff (hq : IsCocartesianFibration q) (hO : isInfinityOperad O (q ≫ bmMap))
    {F : BM.{u} ⟶ O} (w : F ≫ q = 𝟙 _) {E : BMObj.{u} → ((Δ[1] : SSet.{u}) ⟶ BM.{u})}
    (hE : ∀ Y, ∃ (X : LMObj.{u}) (u : lmToBM.obj X ⟶ Y), IsLeftPart u ∧ E Y = nerveEdge u) :
    (isOperadMap (𝟙 BM.{u} ≫ bmMap) (q ≫ bmMap) F ∧
        IsCocartesianEdge q (nerveEdge (plus.map unitMorAssoc.{u}) ≫ F)) ↔
      (∀ Y, IsCocartesianEdge q (E Y ≫ F)) ∧
        isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap) (lmIncl ≫ F) := by
  have h₁ := isOperadMap_iff (F := F) (Φ := 𝟭 _) hq (fun _ _ ↦ Function.bijective_id) w
  have h₂ := isOperadMap_iff (F := lmIncl ≫ F) (Φ := lmToBM) hq lm_bijective
    (by rw [Category.assoc, w, Category.comp_id]; rfl)
  have hlm {x y : LMObj.{u}} (f : x ⟶ y) :
      nerveEdge f ≫ lmIncl ≫ F = nerveEdge (lmToBM.map f) ≫ F := by
    rw [← Category.assoc]
    exact congrArg (· ≫ F) (nerveEdge_comp_nerveMap lmToBM f)
  rw [show isOperadMap (𝟙 BM.{u} ≫ bmMap) (q ≫ bmMap) F ↔ _ from h₁,
    show isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap) (lmIncl ≫ F) ↔ _ from h₂]
  have rel (h : ∀ (x y : BMObj.{u}) (f : x ⟶ y), inert (bmForget.map f) →
      IsCocartesianEdge q (nerveEdge f ≫ F)) {x y : BMObj.{u}} (f : x ⟶ y)
      (hf : inert (bmForget.map f)) : IsCocartesianEdge (q ≫ bmMap) (nerveEdge f ≫ F) :=
    ((IsOperadFibration.isInertEdge_iff (operadFibration hq) _).2 ⟨h x y f hf, by
      rw [Category.assoc, w, Category.comp_id]
      exact ⟨⟨_, _, _, nerveEdge_comp_nerveMap bmForget _, hf⟩, isCocartesianEdge_bm _ hf⟩⟩).2
  have inertOf {x y : BMObj.{u}} (f : x ⟶ y) (h : ∀ j, ∃ i, f.1.1.2 j = [i]) :
      inert (bmForget.map f) := (inert_iff (X := ⟨x.base⟩) (Y := ⟨y.base⟩) f.1).2 h
  constructor
  · rintro ⟨h, hu⟩
    refine ⟨fun Y ↦ ?_, fun x y f hf ↦ hlm f ▸ h _ _ _ hf⟩
    obtain ⟨X, u, hl, he⟩ := hE Y
    rw [he]
    refine isCocartesianEdge_of_projections (Φ := 𝟭 _) hq hO w u fun j ↦ ?_
    obtain ⟨g, hg, hgl⟩ := exists_projection Y j
    have hgi : inert (bmForget.map g) := inertOf g fun k ↦ ⟨j, hgl k⟩
    refine ⟨_, g, congrArg Arrow.mk hg, rel h g hgi, ?_⟩
    have hl' (k) : (u ≫ g).1.1.2 k = u.1.1.2 j := by
      rw [list_comp, hgl]; simp
    by_cases hj : Y.color j = bmAPlus
    · -- The composite is an inert morphism followed by the unit.
      obtain ⟨a, -⟩ := exists_bmHom (X := lmToBM.obj X) (Y := plus.obj objZeroA.{u})
        (fun j ↦ j.down.elim0) (fun j ↦ j.down.elim0) (fun _ j ↦ j.down.elim0)
        (fun j ↦ j.down.elim0)
      obtain ⟨b, hb⟩ := exists_bmHom (X := plus.obj objZeroA.{u}) (Y := single (Y.color j))
        (fun _ ↦ []) (fun _ ↦ List.nodup_nil) (by simp) (fun _ ↦ by
          change ColorWord _ [] (Y.color j)
          rw [hj]
          exact ⟨by simp, by simp, fun h ↦ absurd h (by decide)⟩)
      have hab : u ≫ g = a ≫ b := bmHom_ext fun k ↦ by
        rw [hl', hl.nil j hj, list_comp, hb]; rfl
      rw [hab]
      exact (comp_iff hq a b (h _ _ a (inertOf a fun j ↦ j.down.elim0))).1
        (unit_eq hj rfl b (P := fun e ↦ IsCocartesianEdge q (e ≫ F)) hu)
    · obtain ⟨k, hk⟩ := hl.single j hj
      exact h _ _ _ (inertOf _ fun i ↦ ⟨k, (hl' i).trans hk⟩)
  · rintro ⟨hc, h⟩
    have h' {x y : LMObj.{u}} (f : x ⟶ y) (hf : inert (bmForget.map (lmToBM.map f))) :
        IsCocartesianEdge q (nerveEdge (lmToBM.map f) ≫ F) := hlm f ▸ h _ _ f hf
    refine ⟨fun X Y f hf ↦ ?_, ?_⟩
    · obtain ⟨X', u, hu, hu'⟩ := hE X
      obtain ⟨Y', v, hv, hv'⟩ := hE Y
      obtain ⟨g, hg⟩ := (hv.bijective X').2 (u ≫ f)
      change lmToBM.map g ≫ v = u ≫ f at hg
      refine (comp_iff hq u f (hu' ▸ hc X)).2 ?_
      rw [← hg]
      refine (comp_iff hq (lmToBM.map g) v (h' g (inertOf _ fun k ↦ ?_))).1 (hv' ▸ hc Y)
      obtain ⟨j, hj⟩ := hv.surj k
      obtain ⟨i, hi⟩ := (inert_iff (X := ⟨X.base⟩) (Y := ⟨Y.base⟩) f.1).1 hf j
      have hcol : X.color i = Y.color j := singletonWord _ _ _ (hi ▸ bm_word f j)
      have hjc : Y.color j ≠ bmAPlus := fun h ↦ by simpa [hj] using hv.nil j h
      obtain ⟨l, hl⟩ := hu.single i (hcol ▸ hjc)
      have e := congrArg (fun m : lmToBM.obj X' ⟶ Y ↦ m.1.1.2 j) hg
      change (lmToBM.map g ≫ v).1.1.2 j = (u ≫ f).1.1.2 j at e
      rw [list_comp, list_comp, hj, hi] at e
      exact ⟨l, by simpa [hl] using e⟩
    · obtain ⟨Z, u, hu, hu'⟩ := hE (plus.obj objOneA.{u})
      have hz (k : ULift.{u} (Fin Z.base.arity)) : False := by
        obtain ⟨j, hj⟩ := hu.surj k
        exact List.cons_ne_nil _ _ (hj.symm.trans (hu.nil j rfl))
      have key {E : BMObj.{u}} (hE : ∃ Z', lmToBM.obj Z' = E) (e : E ⟶ plus.obj objOneA.{u}) :
          IsCocartesianEdge q (nerveEdge e ≫ F) := by
        obtain ⟨Z', rfl⟩ := hE
        obtain ⟨g, hg⟩ := (hu.bijective Z').2 e
        change lmToBM.map g ≫ u = e at hg
        rw [← hg]
        exact (comp_iff hq _ u (h' g (inertOf _ fun k ↦ (hz k).elim))).1 (hu' ▸ hc _)
      have h₀ : lmToBM.obj ⟨FinitePointed.obj 0, fun _ ↦ false⟩ = plus.obj objZeroA.{u} := by
        refine BMObj.ext rfl (heq_of_eq (funext fun i ↦ ?_))
        exact (Fin.elim0 (ULift.down i : Fin 0))
      exact key (E := plus.obj objZeroA.{u}) ⟨_, h₀⟩ (plus.map unitMorAssoc.{u})

end

/-! ### The left modules and the right algebras in `BM⊗` -/

section

private abbrev plusIncl : Assoc.{u} ⟶ BM.{u} := nerveMap plus

private abbrev emptyLM : LMObj.{u} := ⟨FinitePointed.obj 0, fun _ ↦ false⟩

private theorem lmToBM_empty : lmToBM.obj emptyLM.{u} = plus.obj objZeroA.{u} := by
  refine BMObj.ext rfl (heq_of_eq (funext fun i ↦ ?_))
  exact (Fin.elim0 (ULift.down i : Fin 0))

private theorem bmObj_eq {X Y : BMObj.{u}} (hX : X.base.arity = 0) (hY : Y.base.arity = 0) :
    X = Y := by
  obtain ⟨⟨n⟩, c⟩ := X
  obtain ⟨⟨m⟩, d⟩ := Y
  obtain rfl : n = 0 := hX
  obtain rfl : m = 0 := hY
  exact BMObj.ext rfl (heq_of_eq (funext fun i ↦ i.down.elim0))

private theorem bmHom_heq {X Y X' Y' : BMObj.{u}} (f : X ⟶ Y) (g : X' ⟶ Y') (hX : X = X')
    (hY : Y = Y') (h : Y.base.arity = 0) : HEq f g := by
  subst hX hY
  exact heq_of_eq (bmHom_ext fun j ↦ (Fin.elim0 (h ▸ j.down)))

/-- A simplex all of whose vertices are words without letters is constant. -/
private theorem eq_const {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ BM.{u}) (Z : BMObj.{u})
    (hZ : Z.base.arity = 0)
    (h : ∀ i, ((SSet.yonedaEquiv x : ComposableArrows BMObj.{u} n).obj i).base.arity = 0) :
    x = SSet.const (nerveEquiv.symm Z) := by
  apply SSet.yonedaEquiv.injective
  refine CategoryTheory.Functor.hext (fun i ↦ bmObj_eq (h i) hZ) fun i j f ↦ ?_
  exact bmHom_heq _ _ (bmObj_eq (h i) hZ) (bmObj_eq (h j) hZ) (h j)

private instance : Mono lmIncl.{u} :=
  ReedyStage.mono_nerveMap_of_obj_injective lmToBM lmToBM_injective

private instance : plus.{u}.Faithful where
  map_injective {x y _ _} h := (plus_bijective x y).1 h

private instance : plus.{u}.Full where
  map_surjective {x y} := (plus_bijective x y).2

private instance : Mono plusIncl.{u} :=
  ReedyStage.mono_nerveMap_of_obj_injective plus fun X Y h ↦ by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    exact congrArg AssocObj.mk (congrArg BMObj.base h)

private theorem const_nerveMap {K : SSet.{u}} {C D : Type u} [SmallCategory C] [SmallCategory D]
    (G : C ⥤ D) (c : C) : (SSet.const (nerveEquiv.symm c) : K ⟶ nerve C) ≫ nerveMap G =
      SSet.const (nerveEquiv.symm (G.obj c)) := by
  exact (SSet.const_comp (X := K) (nerveEquiv.symm c : (nerve C) _⦋0⦌) (nerveMap G)).trans
    (congrArg SSet.const (nerveMap_app_mk₀ G c))

/-- The left modules and the right algebras meet only in the word without letters. -/
private theorem eq_const_of_eq {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ LM.{u}) (y : Δ[n] ⟶ Assoc.{u})
    (h : x ≫ lmIncl = y ≫ plusIncl) : x = SSet.const (nerveEquiv.symm emptyLM.{u}) ∧
      y = SSet.const (nerveEquiv.symm objZeroA.{u}) := by
  have hz (i) : ((SSet.yonedaEquiv (x ≫ lmIncl) :
      ComposableArrows BMObj.{u} n).obj i).base.arity = 0 := by
    let Y : ComposableArrows AssocObj.{u} n := SSet.yonedaEquiv y
    have e : ∃ X : LMObj.{u}, lmToBM.obj X = plus.obj (Y.obj i) :=
      ⟨(SSet.yonedaEquiv x : ComposableArrows LMObj.{u} n).obj i,
        congrArg (fun k : (Δ[n] : SSet.{u}) ⟶ BM.{u} ↦
          (SSet.yonedaEquiv k : ComposableArrows BMObj.{u} n).obj i) h⟩
    rw [h]
    change (plus.obj (Y.obj i)).base.arity = 0
    obtain ⟨X, hX⟩ := e
    by_contra hne
    have := lm_color X
    rw [hX] at this
    exact this ⟨0, Nat.pos_of_ne_zero hne⟩ rfl
  have hc := eq_const (x ≫ lmIncl) (lmToBM.obj emptyLM.{u}) rfl hz
  constructor
  · rw [← cancel_mono lmIncl, hc]
    exact (const_nerveMap lmToBM _).symm
  · rw [← cancel_mono plusIncl, ← h, hc, lmToBM_empty]
    exact (const_nerveMap plus _).symm

end

/-! ### Extending left modules to bimodules -/

section

open Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory

variable {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ BM.{u}}

/-- An algebra whose unit is an equivalence sends all morphisms from `⟨0⟩` to coCartesian edges. -/
private theorem isCocartesianEdge_algebra (hq : IsCocartesianFibration q)
    (hO : isInfinityOperad O (q ≫ bmMap)) {t : Assoc.{u} ⟶ O} (ht : t ≫ q = plusIncl)
    (ht' : isOperadMap (plusIncl ≫ bmMap) (q ≫ bmMap) t)
    (hu : IsCocartesianEdge q (nerveEdge unitMorAssoc.{u} ≫ t)) {b : AssocObj.{u}}
    (f : objZeroA.{u} ⟶ b) : IsCocartesianEdge q (nerveEdge f ≫ t) := by
  refine isCocartesianEdge_of_projections (Φ := plus) hq hO ht f fun j ↦ ?_
  obtain ⟨g, hg, hgl⟩ := exists_projection (plus.obj b) j
  have hgi : inert (bmForget.map g) :=
    (inert_iff (X := b) (Y := objOneA.{u}) g.1).2 fun k ↦ ⟨j, hgl k⟩
  refine ⟨objOneA.{u}, g.1, congrArg Arrow.mk hg, ?_, ?_⟩
  · exact (ht'.2 _ ⟨⟨_, _, _, nerveEdge_comp_nerveMap (plus ⋙ bmForget) _, hgi⟩,
      @isCocartesianEdge_nerveMap _ _ _ _ (plus ⋙ bmForget) _ _ g.1
        (reflectStronglyCocartesian plus bmForget.{u} plus_bijective _
          (bmStronglyCocartesian (plus.map g.1) hgi))⟩).2
  · have : f ≫ g.1 = unitMorAssoc.{u} := assocHom_ext fun k ↦
      (List.eq_nil_iff_forall_not_mem.2 fun i _ ↦ i.down.elim0).trans
        (List.eq_nil_iff_forall_not_mem.2 fun i _ ↦ i.down.elim0).symm
    rw [this]
    exact hu

/-- The word without letters is the only left part of a word with letters `a₊`. -/
private theorem IsLeftPart.eq_empty {X : LMObj.{u}} {b : AssocObj.{u}}
    {u : lmToBM.obj X ⟶ plus.obj b} (hu : IsLeftPart u) : X.base.arity = 0 := by
  by_contra h
  obtain ⟨j, hj⟩ := hu.surj ⟨0, Nat.pos_of_ne_zero h⟩
  exact List.cons_ne_nil _ _ (hj.symm.trans (hu.nil j rfl))

/-- The homotopy from the left part of a word to the word. It preserves the words with letters
`a₊`, and starts there at the word without letters. -/
private theorem exists_homotopy : ∃ (ρ : BM.{u} ⟶ LM.{u}) (h : BM.{u} ⊗ Δ[1] ⟶ BM.{u})
    (k : Assoc.{u} ⊗ Δ[1] ⟶ Assoc.{u}), ι₀ ≫ h = ρ ≫ lmIncl ∧ ι₁ ≫ h = 𝟙 _ ∧
      h ≫ ρ = fst _ _ ≫ ρ ∧ lmIncl ▷ _ ≫ h = fst _ _ ≫ lmIncl ∧ k ≫ plusIncl = plusIncl ▷ _ ≫ h ∧
      (∀ Y : BMObj.{u}, ∃ (X : LMObj.{u}) (u : lmToBM.obj X ⟶ Y), IsLeftPart u ∧
        lift (SSet.const (nerveEquiv.symm Y)) (𝟙 _) ≫ h = nerveEdge u) ∧
      ∀ b : AssocObj.{u}, ∃ f : objZeroA.{u} ⟶ b,
        lift (SSet.const (nerveEquiv.symm b)) (𝟙 _) ≫ k = nerveEdge f := by
  obtain ⟨ρ, h, -, h₀, h₁, hA, hρ, hE⟩ := Fibrations.exists_coreflection
    (i := lmToBM.{u}) lmToBM_injective (fun u ↦ IsLeftPart u) exists_leftPart isLeftPart_id
    fun _ hu ↦ hu.bijective
  have hplus (b : AssocObj.{u}) : ∃ f : objZeroA.{u} ⟶ b,
      lift (SSet.const (nerveEquiv.symm (plus.obj b))) (𝟙 _) ≫ h = nerveEdge (plus.map f) := by
    obtain ⟨X, u, hu, he⟩ := hE (plus.obj b)
    have hX : plus.obj objZeroA.{u} = lmToBM.obj X := bmObj_eq rfl hu.eq_empty
    refine ⟨(eqToHom hX ≫ u).1, he.trans ?_⟩
    have aux {E E' Y : BMObj.{u}} (h : E = E') (u : E' ⟶ Y) :
        nerveEdge u = nerveEdge (eqToHom h ≫ u) := by
      subst h
      rw [eqToHom_refl, Category.id_comp]
    exact aux hX u
  have hR : Subcomplex.range (plusIncl.{u} ▷ Δ[1] ≫ h) ≤ Subcomplex.range plusIncl.{u} := by
    -- The homotopy starts at the word without letters on the words with letters `a₊`.
    have h0 (b : AssocObj.{u}) (s : (Δ[1] : SSet.{u}) _⦋0⦌) :
        (h.app (op ⦋0⦌) (nerveEquiv.symm (plus.obj b), s)).obj 0 ∈ Set.range plus.{u}.obj := by
      obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      fin_cases s
      · obtain ⟨f, hf⟩ := hplus b
        refine ⟨objZeroA, ?_⟩
        exact congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ BM.{u} ↦
          (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0) hf.symm
      · exact ⟨b, (congrArg (fun g : BM.{u} ⟶ BM.{u} ↦
          (g.app (op ⦋0⦌) (nerveEquiv.symm (plus.obj b))).obj 0) h₁).symm⟩
    rintro ⟨⟨n⟩⟩ _ ⟨⟨b, s⟩, rfl⟩
    refine (ReedyStage.range_nerveMap_iff plus _ _).2 fun i ↦ ?_
    let v : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ i
    let z : (BM.{u} ⊗ Δ[1]).obj (op ⦋n⦌) := (plusIncl.app _ b, s)
    have e : h.app _ ((BM.{u} ⊗ Δ[1]).map v.op z) = BM.{u}.map v.op (h.app _ z) :=
      ConcreteCategory.congr_hom (h.naturality v.op) z
    have e' : (BM.{u} ⊗ Δ[1]).map v.op z = ((nerveEquiv.symm (plus.obj
        ((b : ComposableArrows AssocObj.{u} n).obj i)) : BM.{u} _⦋0⦌),
        (Δ[1] : SSet.{u}).map v.op s) :=
      Prod.ext (ComposableArrows.ext₀ rfl) rfl
    have := h0 ((b : ComposableArrows AssocObj.{u} n).obj i) ((Δ[1] : SSet.{u}).map v.op s)
    exact (congrArg (fun y : BM.{u} _⦋0⦌ ↦ y.obj 0 ∈ Set.range plus.{u}.obj)
      ((congrArg (h.app _) e').symm.trans e)).mp this
  have hk : (Subcomplex.lift _ hR ≫ inv (Subcomplex.toRange plusIncl.{u})) ≫ plusIncl =
      plusIncl ▷ _ ≫ h := by
    rw [Category.assoc, (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι plusIncl.{u}).symm,
      Subcomplex.lift_ι]
  refine ⟨ρ, h, _, h₀, h₁, hρ, hA, hk, hE, fun b ↦ ?_⟩
  obtain ⟨f, hf⟩ := hplus b
  refine ⟨f, ?_⟩
  rw [← cancel_mono plusIncl, Category.assoc, hk, lift_whiskerRight_assoc]
  exact ((congrArg (fun x ↦ lift x (𝟙 _) ≫ h) (const_nerveMap plus b)).trans hf).trans
    (nerveEdge_comp_nerveMap plus f).symm

/-- The characterization of bimodules in the form of the extension theorem. -/
private theorem bimodule_iff' (hq : IsCocartesianFibration q) (hO : isInfinityOperad O (q ≫ bmMap))
    {t : Assoc.{u} ⟶ O} (hu : IsCocartesianEdge q (nerveEdge unitMorAssoc.{u} ≫ t))
    {h : BM.{u} ⊗ Δ[1] ⟶ BM.{u}} (hE : ∀ Y : BMObj.{u}, ∃ (X : LMObj.{u}) (u : lmToBM.obj X ⟶ Y),
      IsLeftPart u ∧ lift (SSet.const (nerveEquiv.symm Y)) (𝟙 _) ≫ h = nerveEdge u)
    (F : BM.{u} ⟶ O) (w : F ≫ q = 𝟙 _) (hF : plusIncl ≫ F = t) :
    isOperadMap (𝟙 BM.{u} ≫ bmMap) (q ≫ bmMap) F ↔
      (∀ x : BM.{u} _⦋0⦌, IsCocartesianEdge q ((lift (SSet.const x) (𝟙 _) ≫ h) ≫ F)) ∧
        isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap) (lmIncl ≫ F) := by
  have hu' : IsCocartesianEdge q (nerveEdge (plus.map unitMorAssoc.{u}) ≫ F) := by
    rw [← nerveEdge_comp_nerveMap plus, Category.assoc]
    exact hF.symm ▸ hu
  have key := bimodule_iff hq hO w hE
  rw [and_iff_left hu'] at key
  refine key.trans (and_congr_left' ⟨fun H x ↦ ?_, fun H Y ↦ H (nerveEquiv.symm Y)⟩)
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective x
  exact H Y

end

/-! ### The value at the word without letters -/

section

open Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)

variable {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ BM.{u}}

private abbrev emptyBM : BM.{u} _⦋0⦌ := nerveEquiv.symm (lmToBM.obj emptyLM.{u})

/-- The fiber of `BM⊗` over `⟨0⟩` is a point. -/
private theorem eq_const_of_comp {T : SSet.{u}} (x : T ⟶ BM.{u})
    (h : x ≫ bmMap = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))) :
    x = SSet.const emptyBM := by
  refine SSet.hom_ext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  let σ : (Δ[n] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm s
  have e := eq_const (σ ≫ x) (lmToBM.obj emptyLM) rfl fun i ↦ by
    have := congrArg (fun k : T ⟶ FinitePointed.nerve.{u} ↦
      ((SSet.yonedaEquiv (σ ≫ k) : ComposableArrows FinitePointed.{u} n).obj i).arity) h
    exact this
  have := congrArg SSet.yonedaEquiv e
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  exact this.trans rfl

/-- The values over the word without letters. -/
private noncomputable abbrev Values (q : O ⟶ BM.{u}) : SSet.{u} :=
  mapsOverSubcomplex (SSet.const emptyBM : (Δ[0] : SSet.{u}) ⟶ BM.{u}) q fun _ ↦ True

/-- The simplicial set of values over the word without letters is contractible. -/
private theorem values_contractible (hO : isInfinityOperad O (q ≫ bmMap)) :
    categoricalEquivalences (stdSimplex.isTerminalObj₀.from (Values q)) := by
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let c : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
    SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))
  let N : SSet.{u} := pullback (q ≫ bmMap) c
  have hN : categoricalEquivalences (stdSimplex.isTerminalObj₀.from N) :=
    IsInfinityOperad.categoricalEquivalences_nerveFiber_zero hO
  let m := mapsOverInclusion (SSet.const emptyBM : (Δ[0] : SSet.{u}) ⟶ BM.{u}) q fun _ ↦ True
  have hm := ((exists_comp_mapsOverInclusion_iff (uncurry m)).1
    ⟨𝟙 _, by rw [Category.id_comp, curry_uncurry]⟩).1
  let f : Values q ⟶ N := pullback.lift (lift (SSet.const o) (𝟙 _) ≫ uncurry m)
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, reassoc_of% hm, lift_fst_assoc]
      exact (congrArg (· ≫ bmMap) (SSet.comp_const (SSet.const o : Values q ⟶ Δ[0]) emptyBM)).trans
        ((const_nerveMap bmForget _).trans (SSet.comp_const _ _).symm))
  have hN' : (pullback.fst (q ≫ bmMap) c) ≫ q = SSet.const emptyBM := by
    refine eq_const_of_comp _ ?_
    exact (Category.assoc _ _ _).trans (pullback.condition.trans (SSet.comp_const _ _))
  obtain ⟨g, hg⟩ := (exists_comp_mapsOverInclusion_iff (Q := fun _ ↦ True) (p := q)
    (a := (SSet.const emptyBM : (Δ[0] : SSet.{u}) ⟶ BM.{u}))
    (snd (Δ[0] : SSet.{u}) N ≫ pullback.fst _ _)).2
      ⟨by rw [Category.assoc, hN', SSet.comp_const, SSet.comp_const], fun _ ↦ trivial⟩
  have hso (T : SSet.{u}) : snd (Δ[0] : SSet.{u}) T ≫ lift (SSet.const o) (𝟙 _) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
      rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
  have hfg : f ≫ g = 𝟙 _ := by
    rw [← cancel_mono m, Category.assoc, hg, Category.id_comp, ← curry_natural_left,
      whiskerLeft_snd_assoc, pullback.lift_fst, reassoc_of% (hso (Values q)), curry_uncurry]
  have hgf : g ≫ f = 𝟙 _ := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, comp_lift_assoc, SSet.comp_const, Category.comp_id,
      Category.id_comp]
    have : lift (SSet.const o) g = lift (SSet.const o) (𝟙 _) ≫ (Δ[0] : SSet.{u}) ◁ g := by
      rw [lift_whiskerLeft, Category.id_comp]
    rw [this, Category.assoc, ← uncurry_natural_left, hg, uncurry_curry, lift_snd_assoc,
      Category.id_comp]
  let e : Values q ≅ N := ⟨f, g, hfg, hgf⟩
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (e.hom ≫ stdSimplex.isTerminalObj₀.from _)]
  have : IsIso e.hom := e.isIso_hom
  exact categoricalEquivalences.comp_mem _ _
    (MorphismProperty.of_isIso categoricalEquivalences _) hN

/-- Prescribing the value of a left module at the word without letters does not change the
∞-category of left modules. -/
private theorem fst_categoricalEquivalences (hq : IsCocartesianFibration q)
    (hO : isInfinityOperad O (q ≫ bmMap))
    {r : (mapsOverSubcomplex lmIncl.{u} q (isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap)) : SSet.{u}) ⟶
      Values q}
    (hr : r ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫
      (pre (SSet.const (nerveEquiv.symm emptyLM.{u}))).app O) (x : (Δ[0] : SSet.{u}) ⟶ Values q) :
    categoricalEquivalences (pullback.fst r x) := by
  have hp : categoricalFibrations q := hq.categoricalFibrations_of_arbitrary_base
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have : ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk lmIncl.{u}) (Over.mk q)).HomotopyCategory ↦
        isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap)
          (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left := by
    have : InnerFibration (Over.mk q).hom := ‹InnerFibration q›
    have : (overMappingSpace (Over.mk lmIncl.{u}) (Over.mk q)).Quasicategory :=
      HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
    have : ObjectProperty.IsClosedUnderIsomorphisms
        fun F : (overMappingSpace (Over.mk (lmIncl.{u} ≫ bmMap))
          (Over.mk (q ≫ bmMap))).HomotopyCategory ↦ isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap)
            (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left :=
      isClosedUnderIsomorphisms_operadMapProperty
    have h := isClosedUnderIsomorphisms_mapsOver_comp (a := lmIncl.{u}) (p := q) (g := 𝟙 O)
      (c := bmMap) rfl (Category.id_comp _) (Q := isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap))
    exact ⟨fun {F G} e hF ↦ (congrArg (isOperadMap _ _) (Category.comp_id _)).mp
      (h.of_iso e ((congrArg (isOperadMap _ _) (Category.comp_id _)).mpr hF))⟩
  have hi : (SSet.const (nerveEquiv.symm emptyLM.{u}) : (Δ[0] : SSet.{u}) ⟶ LM.{u}) ≫ lmIncl =
      SSet.const emptyBM := const_nerveMap lmToBM _
  have : Mono (SSet.const (nerveEquiv.symm emptyLM.{u}) : (Δ[0] : SSet.{u}) ⟶ LM.{u}) :=
    stdSimplex.isTerminalObj₀.mono_from _
  have hf := restrictionFibration hp _ hi hr
  have := quasicategory_mapsOverSubcomplex lmIncl.{u} q (isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap))
  have : (Values q).Quasicategory := quasicategory_mapsOverSubcomplex _ _ _
  have ew : categoricalEquivalences x := by
    refine categoricalEquivalences.of_postcomp x (stdSimplex.isTerminalObj₀.from _)
      (values_contractible hO) ?_
    rw [stdSimplex.isTerminalObj₀.hom_ext (x ≫ _) (𝟙 _)]
    exact categoricalEquivalences.id_mem _
  have sq := IsPullback.of_hasPullback r x
  have sq' : IsPullback r (𝟙 _) (𝟙 _) r := IsPullback.of_vert_isIso ⟨by simp⟩
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact HigherToposTheory.categoricalEquivalences_of_pullbackMap sq.flip sq' hf hf
    (r := x) (p := 𝟙 _) (q := 𝟙 _) rfl
    (by rw [Category.comp_id, Category.id_comp]) ew (categoricalEquivalences.id_mem _)
    (categoricalEquivalences.id_mem _) sq.w rfl

end

/-! ### The strict fibers in the statement -/

section

open Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)

private theorem overMap_eq {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (FunOver a p) _⦋0⦌) :
    overMap F = (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left := by
  have h := overMappingSpaceVertexEquiv_symm_apply (Over.mk a) (Over.mk p)
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F)
  rw [Equiv.symm_apply_apply] at h
  change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p a Δ[0]
    (SSet.yonedaEquiv.symm F)).val = fst P Δ[0] ≫ _ at h
  delta overMap
  rw [h, lift_fst_assoc, Category.id_comp]

private theorem algOver_eq {P X : SSet.{u}} (a : P ⟶ BM.{u}) (q : X ⟶ BM.{u}) :
    AlgOver bmMap a q = mapsOverSubcomplex a q (isOperadMap (a ≫ bmMap) (q ≫ bmMap)) := by
  delta AlgOver mapsOverSubcomplex
  apply congrArg (fullSubcategory (FunOver a q))
  funext F
  rw [overMap_eq]

/-- A vertex of the simplicial set of maps over `S`, as a map from the point. -/
private theorem const_fst {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (FunOver a p) _⦋0⦌) :
    (SSet.const F : (Δ[0] : SSet.{u}) ⟶ FunOver a p) ≫
      pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a) =
        functionSpaceDiagramPoint (overMap F) := by
  apply SSet.yonedaEquiv.injective
  rw [overMap_eq, overMappingSpaceVertexEquiv_left, SSet.const_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact (SSet.yonedaEquiv_symm_zero _).symm ▸ Equiv.apply_symm_apply _ _

/-- The algebras over `a`, as maps. -/
private noncomputable abbrev algIncl {P O : SSet.{u}} (a : P ⟶ BM.{u}) (q : O ⟶ BM.{u}) :
    (AlgOver bmMap a q : SSet.{u}) ⟶ (ihom P).obj O :=
  (AlgOver bmMap a q).ι ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint a)

private theorem restrictAlgOver_fst {P Q O : SSet.{u}} (a : P ⟶ BM.{u}) (b : Q ⟶ BM.{u})
    (q : O ⟶ BM.{u}) (α : Q ⟶ P) (hb : α ≫ a = b) :
    restrictAlgOver a b q α hb ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint b) =
      algIncl a q ≫ (pre α).app O := by
  apply uncurry_injective
  rw [uncurry_pre_app]
  exact congrArg Subtype.val (Equiv.apply_symm_apply
    (overMappingSpaceHomEquiv (Over.mk b) (Over.mk q) (AlgOver bmMap a q : SSet.{u})) _)

private instance mono_algIncl {P O : SSet.{u}} (a : P ⟶ BM.{u}) (q : O ⟶ BM.{u}) :
    Mono (algIncl a q) :=
  have := mono_overMappingSpace_fst a q
  mono_comp _ _

private theorem algIncl_iff {P O T : SSet.{u}} {a : P ⟶ BM.{u}} {q : O ⟶ BM.{u}}
    (h : P ⊗ T ⟶ O) : (∃ g, g ≫ algIncl a q = curry h) ↔ h ≫ q = fst _ _ ≫ a ∧
      ∀ v : T _⦋0⦌, isOperadMap (a ≫ bmMap) (q ≫ bmMap) (lift (𝟙 _) (SSet.const v) ≫ h) := by
  rw [← exists_comp_mapsOverInclusion_iff]
  delta mapsOverInclusion
  rw [← algOver_eq]

/-- Families in a strict fiber of a restriction map. -/
private theorem pullback_iff {A B X Y Z T : SSet.{u}} {r : Y ⟶ Z} {x : (Δ[0] : SSet.{u}) ⟶ Z}
    {n : Y ⟶ (ihom B).obj X} {m : Z ⟶ (ihom A).obj X} [Mono m] {i : A ⟶ B} {t : A ⟶ X}
    (hr : r ≫ m = n ≫ (pre i).app X) (hx : x ≫ m = functionSpaceDiagramPoint t) (h : B ⊗ T ⟶ X) :
    (∃ g, g ≫ pullback.fst r x ≫ n = curry h) ↔
      (∃ g, g ≫ n = curry h) ∧ i ▷ T ≫ h = fst _ _ ≫ t := by
  have ht : curry (i ▷ T ≫ h) = stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint t ↔
      i ▷ T ≫ h = fst _ _ ≫ t := by
    simpa using curry_comp_ihom_map_eq_iff (p := 𝟙 X) (a := t) (i ▷ T ≫ h)
  rw [← ht]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨⟨g ≫ pullback.fst _ _, by rw [Category.assoc, hg]⟩, ?_⟩
    rw [← curry_pre_app, ← hg, Category.assoc, Category.assoc, ← hr, pullback.condition_assoc, hx,
      ← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rintro ⟨⟨g, hg⟩, h'⟩
    refine ⟨pullback.lift g (stdSimplex.isTerminalObj₀.from _) ?_, by
      rw [pullback.lift_fst_assoc, hg]⟩
    rw [← cancel_mono m, Category.assoc, hr, ← Category.assoc, hg, curry_pre_app, h',
      Category.assoc, hx]

private instance mono_pullback_fst {A X Y Z : SSet.{u}} (r : Y ⟶ Z) (x : (Δ[0] : SSet.{u}) ⟶ Z)
    (n : Y ⟶ (ihom A).obj X) [Mono n] : Mono (pullback.fst r x ≫ n) :=
  have : Mono x := stdSimplex.isTerminalObj₀.mono_from _
  mono_comp _ _

variable {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ BM.{u}}

/-- The restriction of bimodules to left modules. -/
private theorem exists_restriction (hq : IsCocartesianFibration q) :
    ∃ θ : (BMod q : SSet.{u}) ⟶ (LModBM q : SSet.{u}), θ ≫ (LModBM q).ι = bmodToLModFun q := by
  let h := uncurry (algIncl (𝟙 BM.{u}) q)
  obtain ⟨h₁, h₂⟩ := (algIncl_iff h).1 ⟨𝟙 _, by rw [Category.id_comp, curry_uncurry]⟩
  have key (v) : isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap)
      (lift (𝟙 _) (SSet.const v) ≫ lmIncl ▷ _ ≫ h) := by
    have h₂' : lift (𝟙 LM.{u}) (SSet.const v) ≫ lmIncl ▷ _ ≫ h =
      lmIncl ≫ lift (𝟙 BM.{u}) (SSet.const v) ≫ h := rfl
    have w : (lift (𝟙 BM.{u}) (SSet.const v) ≫ h) ≫ q = 𝟙 _ := by
      rw [Category.assoc, h₁, lift_fst_assoc, Category.comp_id]
    rw [h₂']
    refine (isOperadMap_iff (Φ := lmToBM) hq lm_bijective
      (by rw [Category.assoc, w, Category.comp_id]; rfl)).2 fun x y f hf ↦ ?_
    have := (isOperadMap_iff (Φ := 𝟭 _) hq (fun _ _ ↦ Function.bijective_id) w).1 (h₂ v) _ _
      (lmToBM.map f) hf
    rw [← Category.assoc]
    exact (nerveEdge_comp_nerveMap lmToBM f).symm ▸ this
  obtain ⟨θ, hθ⟩ := (algIncl_iff (a := lmIncl.{u}) (q := q) (lmIncl ▷ _ ≫ h)).2
    ⟨by rw [Category.assoc, h₁, whiskerRight_fst_assoc, Category.comp_id], key⟩
  refine ⟨θ, ?_⟩
  have := mono_overMappingSpace_fst lmIncl.{u} q
  rw [← cancel_mono (pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint lmIncl.{u})),
    Category.assoc, hθ, ← curry_pre_app, curry_uncurry]
  exact (restrictAlgOver_fst _ _ q lmIncl _).symm

/-- The strict fiber of the left modules over their value at the word without letters. -/
private theorem exists_valueFiber (hq : IsCocartesianFibration q)
    (hO : isInfinityOperad O (q ≫ bmMap)) (z : O _⦋0⦌) (hz : q.app _ z = emptyBM) :
    ∃ (M : SSet.{u}) (j : M ⟶ (LModBM q : SSet.{u})), Mono j ∧ categoricalEquivalences j ∧
      ∀ {T : SSet.{u}} (h : LM.{u} ⊗ T ⟶ O), (∃ g, g ≫ j ≫ algIncl lmIncl q = curry h) ↔
        (∃ g, g ≫ algIncl lmIncl q = curry h) ∧
          lift (SSet.const (nerveEquiv.symm emptyLM.{u})) (𝟙 T) ≫ h = SSet.const z := by
  have key : ∀ K : (FunOver lmIncl.{u} q).Subcomplex,
      K = mapsOverSubcomplex lmIncl.{u} q (isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap)) →
      ∃ (M : SSet.{u}) (j : M ⟶ (K : SSet.{u})), Mono j ∧ categoricalEquivalences j ∧
        ∀ {T : SSet.{u}} (h : LM.{u} ⊗ T ⟶ O), (∃ g, g ≫ j ≫ K.ι ≫ pullback.fst _ _ = curry h) ↔
          (∃ g, g ≫ K.ι ≫ pullback.fst _ _ = curry h) ∧
            lift (SSet.const (nerveEquiv.symm emptyLM.{u})) (𝟙 T) ≫ h = SSet.const z := by
    rintro _ rfl
    obtain ⟨r, hr⟩ := exists_mapsOverSubcomplex_precomp (p := q)
      (SSet.const (nerveEquiv.symm emptyLM.{u}) : (Δ[0] : SSet.{u}) ⟶ LM.{u})
      (a := SSet.const emptyBM) (b := lmIncl) (const_nerveMap lmToBM _)
      (Q := isOperadMap (lmIncl ≫ bmMap) (q ≫ bmMap)) (Q' := fun _ ↦ True) fun _ _ _ ↦ trivial
    obtain ⟨v, hv, -⟩ := exists_mapsOverInclusion_app_eq (p := q) (Q := fun _ ↦ True)
      (a := SSet.const emptyBM) (SSet.const z : (Δ[0] : SSet.{u}) ⟶ O)
      (by rw [SSet.const_comp, hz]) trivial
    let x := SSet.yonedaEquiv.symm v
    have hx : x ≫ mapsOverInclusion _ q (fun _ ↦ True) =
        functionSpaceDiagramPoint (SSet.const z) := by
      rw [SSet.yonedaEquiv_symm_comp, hv]
    have : Mono x := stdSimplex.isTerminalObj₀.mono_from _
    refine ⟨_, pullback.fst r x, inferInstance, fst_categoricalEquivalences hq hO hr x,
      fun {T} h ↦ (pullback_iff hr hx h).trans (and_congr_right fun _ ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩)⟩
    · have := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ ·) e
      simp only [lift_whiskerRight_assoc, SSet.comp_const] at this
      exact this
    · have : (SSet.const (nerveEquiv.symm emptyLM.{u}) : (Δ[0] : SSet.{u}) ⟶ LM.{u}) ▷ T =
          snd _ _ ≫ lift (SSet.const (nerveEquiv.symm emptyLM.{u})) (𝟙 T) := rfl
      rw [this, Category.assoc, e, SSet.comp_const, SSet.comp_const]
  exact key _ (algOver_eq _ _)

private abbrev emptyAssoc : Assoc.{u} _⦋0⦌ := nerveEquiv.symm objZeroA.{u}

private theorem lmIncl_empty :
    lmIncl.{u}.app (op ⦋0⦌) (nerveEquiv.symm emptyLM.{u}) = emptyBM :=
  nerveMap_app_mk₀ lmToBM _

private theorem plusIncl_empty : plusIncl.{u}.app (op ⦋0⦌) emptyAssoc = emptyBM :=
  (nerveMap_app_mk₀ plus _).trans (congrArg (fun X ↦ nerveEquiv.symm X) lmToBM_empty).symm

private theorem minusIncl_empty :
    assocMinusInclLM.{u}.app (op ⦋0⦌) emptyAssoc = nerveEquiv.symm emptyLM.{u} := by
  refine (nerveMap_app_mk₀ assocToLM _).trans (congrArg (fun X ↦ nerveEquiv.symm X) ?_)
  exact lmToBM_injective (bmObj_eq rfl rfl)

omit [O.Quasicategory] in
/-- The value at a vertex of a family with a prescribed restriction. -/
private theorem value_eq {T A K : SSet.{u}} {h : K ⊗ T ⟶ O} {i : A ⟶ K} {t : A ⟶ O}
    (e : i ▷ T ≫ h = fst _ _ ≫ t) {a : A _⦋0⦌} {x : K _⦋0⦌} (hx : i.app _ a = x) :
    lift (SSet.const x) (𝟙 T) ≫ h = SSet.const (t.app _ a) := by
  have := congrArg (lift (SSet.const a) (𝟙 T) ≫ ·) e
  rwa [lift_whiskerRight_assoc, lift_fst_assoc, SSet.const_comp, SSet.const_comp, hx] at this

omit [O.Quasicategory] in
private theorem value_eq' {T : SSet.{u}} {h : BM.{u} ⊗ T ⟶ O} {t : Assoc.{u} ⟶ O}
    (e : plusIncl ▷ T ≫ h = fst _ _ ≫ t) :
    lift (SSet.const (nerveEquiv.symm emptyLM.{u})) (𝟙 T) ≫ lmIncl ▷ T ≫ h =
      SSet.const (t.app _ emptyAssoc) := by
  rw [lift_whiskerRight_assoc]
  exact (congrArg (fun x ↦ lift x (𝟙 T) ≫ h) ((SSet.const_comp _ _).trans
    (congrArg SSet.const lmIncl_empty))).trans (value_eq e plusIncl_empty)

end

end HABook.BimodulesOverTrivialAlgebra

open HASpec.Bimodules HABook.BimodulesOverTrivialAlgebra Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory in
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint) in
/-- Higher Algebra, Corollary 4.3.2.8. -/
theorem HABook.bimodulesOverTrivialRightAlgebra :
    HASpec.bimodulesOverTrivialRightAlgebra.{u} := by
  rintro O _ q ⟨hq, hO⟩ B hB BModRight
  obtain ⟨θ, hθ⟩ := exists_restriction hq
  let t : Assoc.{u} ⟶ O := overMap ((AlgCPlus q).ι.app (op ⦋0⦌) B)
  have ht : t ≫ q = plusIncl := overMap_over _
  have ht' : isOperadMap (plusIncl ≫ bmMap) (q ≫ bmMap) t :=
    (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 B.2
  have m₁ := mono_overMappingSpace_fst assocPlusInclBM.{u} q
  have m₂ := mono_overMappingSpace_fst assocMinusInclBM.{u} q
  have hθ' : θ ≫ algIncl lmIncl q = algIncl (𝟙 _) q ≫ (pre lmIncl).app O := by
    rw [← Category.assoc, hθ]
    exact restrictAlgOver_fst _ _ _ _ _
  have mod {T : SSet.{u}} {h : BM.{u} ⊗ T ⟶ O} (hh : ∃ g, g ≫ algIncl (𝟙 _) q = curry h) :
      ∃ g, g ≫ algIncl lmIncl q = curry (lmIncl ▷ T ≫ h) := by
    obtain ⟨g, hg⟩ := hh
    exact ⟨g ≫ θ, by rw [Category.assoc, hθ', ← Category.assoc, hg, curry_pre_app]⟩
  -- Bimodules with the right algebra `B`.
  let ι : BModRight ⟶ (ihom BM.{u}).obj O := pullback.fst _ _ ≫ algIncl (𝟙 _) q
  have hι {T : SSet.{u}} (h : BM.{u} ⊗ T ⟶ O) : (∃ g, g ≫ ι = curry h) ↔
      (∃ g, g ≫ algIncl (𝟙 _) q = curry h) ∧ plusIncl ▷ T ≫ h = fst _ _ ≫ t :=
    pullback_iff (restrictAlgOver_fst _ _ q assocPlusInclBM _) (const_fst _) h
  -- The homotopy from the left parts of the words.
  obtain ⟨ρ, h, k, h₀, h₁, hρ, hA', hk, hE, hkf⟩ := exists_homotopy.{u}
  have hkt (y : Assoc.{u} _⦋0⦌) :
      IsCocartesianEdge q ((lift (SSet.const y) (𝟙 _) ≫ k) ≫ t) := by
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f, hf⟩ := hkf b
    exact (congrArg (fun e ↦ IsCocartesianEdge q (e ≫ t)) hf).mpr
      (isCocartesianEdge_algebra hq hO ht ht' hB f)
  refine ⟨?_, fun A hA ↦ ?_⟩
  · have hz : q.app _ (t.app _ emptyAssoc) = emptyBM :=
      (congrArg (fun k : Assoc.{u} ⟶ BM.{u} ↦ k.app _ emptyAssoc) ht).trans plusIncl_empty
    obtain ⟨M, j, hj, ej, hM⟩ := exists_valueFiber hq hO _ hz
    obtain ⟨e₁, e₂⟩ := (hι (uncurry ι)).1 ⟨𝟙 _, by rw [Category.id_comp, curry_uncurry]⟩
    obtain ⟨g, hg⟩ := (hM (lmIncl ▷ _ ≫ uncurry ι)).2 ⟨mod e₁, value_eq' e₂⟩
    have hg' : (g ≫ j) ≫ algIncl lmIncl q = ι ≫ (pre lmIncl).app O := by
      rw [Category.assoc, hg, ← curry_pre_app, curry_uncurry]
    have tg : trivialKanFibrations g :=
      HigherAlgebra.Fibrations.trivialKanFibrations_of_coreflection hq
        (fun _ x y ↦ eq_const_of_eq x y) h₀ h₁ hρ hA' hk ht hkt (bimodule_iff' hq hO hB hE)
        (ι := ι) (κ := j ≫ algIncl lmIncl q)
        (fun h ↦ by
          rw [hι, hM, algIncl_iff]
          exact ⟨fun e ↦ ⟨e.1, e.2, mod ((algIncl_iff h).2 e.1), value_eq' e.2⟩,
            fun e ↦ ⟨e.1, e.2.1⟩⟩)
        (fun h e ↦ ((hM h).1 e).imp_left (algIncl_iff h).1)
        (by rw [← Category.assoc, hg'])
    have hψ : (g ≫ j) ≫ (LModBM q).ι = pullback.fst _ _ ≫ bmodToLModFun q := by
      rw [← hθ, ← Category.assoc]
      refine congrArg (· ≫ (LModBM q).ι) ((cancel_mono (algIncl lmIncl q)).1 ?_)
      exact hg'.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hθ'.symm).trans
        (Category.assoc _ _ _).symm))
    refine ⟨g ≫ j,
      fun ψ' ↦ ⟨fun h ↦ (cancel_mono (LModBM q).ι).1 (h.trans hψ.symm), fun h ↦ h ▸ hψ⟩,
      HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ ?_⟩
    exact categoricalEquivalences.comp_mem _ _
      (HigherToposTheory.categoricalEquivalences_of_trivialKanFibrations' tg) ej
  · intro BModAB LModA
    let s : Assoc.{u} ⟶ O := overMap ((AlgCMinus q).ι.app (op ⦋0⦌) A)
    have hL {T : SSet.{u}} (h : LM.{u} ⊗ T ⟶ O) :
        (∃ g : T ⟶ LModA, g ≫ pullback.fst _ _ ≫ algIncl lmIncl q = curry h) ↔
          (∃ g, g ≫ algIncl lmIncl q = curry h) ∧ assocMinusInclLM ▷ T ≫ h = fst _ _ ≫ s :=
      pullback_iff (restrictAlgOver_fst _ _ q assocMinusInclLM _) (const_fst _) h
    have hB {T : SSet.{u}} (h : BM.{u} ⊗ T ⟶ O) :
        (∃ g : T ⟶ BModAB, g ≫ pullback.fst _ _ ≫ ι = curry h) ↔
          (∃ g, g ≫ ι = curry h) ∧ assocMinusInclBM ▷ T ≫ h = fst _ _ ≫ s :=
      pullback_iff (by
        rw [Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (restrictAlgOver_fst _ _ q assocMinusInclBM _)) (const_fst _) h
    have hθm : θ ≫ lmodBMToAlgMinusFun q = bmodToAlgMinusFun q := by
      refine (cancel_mono (pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint
        assocMinusInclBM.{u}))).1 ?_
      refine Eq.trans ?_ (restrictAlgOver_fst _ _ q assocMinusInclBM _).symm
      refine (Category.assoc _ _ _).trans ((congrArg (θ ≫ ·)
        (restrictAlgOver_fst _ _ q assocMinusInclLM _)).trans ?_)
      rw [← Category.assoc, hθ', Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      rw [← NatTrans.comp_app, ← pre_map]
      rfl
    let ψA : BModAB ⟶ LModA := pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _ ≫ θ)
      (pullback.snd _ _) (by
        rw [← pullback.condition, Category.assoc, Category.assoc, hθm])
    have hψ : ψA ≫ pullback.fst _ _ ≫ (LModBM q).ι =
        pullback.fst _ _ ≫ pullback.fst _ _ ≫ bmodToLModFun q := by
      rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, hθ]
    have tψ : trivialKanFibrations ψA :=
      HigherAlgebra.Fibrations.trivialKanFibrations_of_coreflection hq
        (fun _ x y ↦ eq_const_of_eq x y) h₀ h₁ hρ hA' hk ht hkt (bimodule_iff' hq hO ‹_› hE)
        (ι := pullback.fst _ _ ≫ ι) (κ := pullback.fst _ _ ≫ algIncl lmIncl q)
        (fun h ↦ by
          rw [hB, hι, hL, algIncl_iff]
          exact ⟨fun e ↦ ⟨e.1.1, e.1.2, mod ((algIncl_iff h).2 e.1.1), e.2⟩,
            fun e ↦ ⟨⟨e.1, e.2.1⟩, e.2.2.2⟩⟩)
        (fun h e ↦ ⟨(algIncl_iff h).1 ((hL h).1 e).1,
          (value_eq ((hL h).1 e).2 minusIncl_empty).trans (congrArg SSet.const hA)⟩)
        (by
          rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, hθ']
          simp only [ι, Category.assoc])
    have mL : Mono (pullback.fst _ _ ≫ (LModBM q).ι : LModA ⟶ _) := by
      have : Mono (SSet.const ((AlgCMinus q).ι.app (op ⦋0⦌) A) :
        (Δ[0] : SSet.{u}) ⟶ FunOver assocMinusInclBM.{u} q) := stdSimplex.isTerminalObj₀.mono_from _
      exact mono_comp _ _
    exact ⟨ψA, fun ψ' ↦ ⟨fun h ↦ (cancel_mono _).1 (h.trans hψ.symm), fun h ↦ h ▸ hψ⟩,
      HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (HigherToposTheory.categoricalEquivalences_of_trivialKanFibrations' tψ)⟩
