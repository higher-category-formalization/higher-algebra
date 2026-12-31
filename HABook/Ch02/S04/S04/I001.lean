module

public import HASpec.Ch02.S04.S04.I001
import HigherAlgebra.Operad.CoproductDiagrams
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# The wreath-product construction

Finite sequences in an ordinary category form a category whose morphisms consist of a
pointed map and a component morphism for each surviving input.
-/

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherAlgebra.FinitePointed (ChosenInput)
open HigherToposTheory (nerveEdge)
open HigherToposTheory.CocartesianSliceExponentials
open scoped Simplicial BigOperators

universe u

namespace HABook

private abbrev Input (M : FinitePointed.{u}) := ULift.{u} (Fin M.arity)
private abbrev Sequence (J : Type u) := Σ M : FinitePointed.{u}, Input M → J

private abbrev SequenceHom {J : Type u} [SmallCategory J] (A D : Sequence J) :=
  Σ α : A.1 ⟶ D.1, ∀ (i : Input A.1) (j : Input D.1),
    α.toFun (some i) = some j → (A.2 i ⟶ D.2 j)

private theorem survives_comp {A D E : FinitePointed.{u}} (f : A ⟶ D) (g : D ⟶ E)
    {i : Input A} {j : Input D} {k : Input E}
    (hf : f.toFun (some i) = some j) (hg : g.toFun (some j) = some k) :
    (f ≫ g).toFun (some i) = some k := by
  change g.toFun (f.toFun (some i)) = some k
  rw [hf, hg]

private theorem pointed_none {A D : FinitePointed.{u}} (f : A ⟶ D) :
    f.toFun none = none :=
  f.map_point

private def sequenceId {J : Type u} [SmallCategory J] (A : Sequence J) :
    SequenceHom A A :=
  ⟨𝟙 _, fun i j h ↦ (Option.some.inj h : i = j) ▸ 𝟙 (A.2 i)⟩

private def componentComp {J : Type u} [SmallCategory J] {A D E : Sequence J}
    (f : SequenceHom A D) (g : SequenceHom D E) (i : Input A.1) (k : Input E.1) :
    (v : Option (Input D.1)) → f.1.toFun (some i) = v →
      g.1.toFun v = some k → (A.2 i ⟶ E.2 k) := fun v ↦
    match v with
    | none => fun _ h ↦ by
        rw [pointed_none] at h
        contradiction
    | some j => fun hf hg ↦ f.2 i j hf ≫ g.2 j k hg

private def sequenceComp {J : Type u} [SmallCategory J] {A D E : Sequence J}
    (f : SequenceHom A D) (g : SequenceHom D E) : SequenceHom A E :=
  ⟨f.1 ≫ g.1, fun i k h ↦ componentComp f g i k (f.1.toFun (some i)) rfl h⟩

private theorem sequenceComp_component {J : Type u} [SmallCategory J] {A D E : Sequence J}
    (f : SequenceHom A D) (g : SequenceHom D E)
    {i : Input A.1} {j : Input D.1} {k : Input E.1}
    (hf : f.1.toFun (some i) = some j) (hg : g.1.toFun (some j) = some k) :
    (sequenceComp f g).2 i k (survives_comp f.1 g.1 hf hg) = f.2 i j hf ≫ g.2 j k hg := by
  have eval (v : Option (Input D.1)) (hv : v = some j)
      (h₁ : f.1.toFun (some i) = v) (h₂ : g.1.toFun v = some k) :
      componentComp f g i k v h₁ h₂ = f.2 i j hf ≫ g.2 j k hg := by
    subst v
    rfl
  exact eval _ hf _ _

private theorem sequenceHom_ext {J : Type u} [SmallCategory J] {A D : Sequence J}
    {f g : SequenceHom A D} (h : f.1 = g.1)
    (component : ∀ i j (hf : f.1.toFun (some i) = some j)
      (hg : g.1.toFun (some i) = some j), f.2 i j hf = g.2 i j hg) : f = g := by
  cases f with
  | mk α f =>
    cases g with
    | mk β g =>
      dsimp at h
      subst β
      congr
      funext i j hi
      exact component i j hi hi

private theorem intermediateInput {A D E : FinitePointed.{u}} (f : A ⟶ D) (g : D ⟶ E)
    {i : Input A} {k : Input E} (h : (f ≫ g).toFun (some i) = some k) :
    ∃ j : Input D, f.toFun (some i) = some j ∧ g.toFun (some j) = some k := by
  change g.toFun (f.toFun (some i)) = some k at h
  cases hi : f.toFun (some i) with
  | none => rw [hi, pointed_none] at h; contradiction
  | some j => exact ⟨j, rfl, hi ▸ h⟩

private instance sequenceCategory {J : Type u} [SmallCategory J] : SmallCategory (Sequence J) where
  Hom := SequenceHom
  id := sequenceId
  comp := sequenceComp
  id_comp f := by
    apply sequenceHom_ext (f := sequenceComp (sequenceId _) f) (Category.id_comp f.1)
    intro i j _ h
    rw [sequenceComp_component (sequenceId _) f (i := i) (j := i) (k := j) rfl h]
    exact Category.id_comp _
  comp_id f := by
    apply sequenceHom_ext (f := sequenceComp f (sequenceId _)) (Category.comp_id f.1)
    intro i j _ h
    rw [sequenceComp_component f (sequenceId _) (i := i) (j := j) (k := j) h rfl]
    exact Category.comp_id _
  assoc f g h := by
    apply sequenceHom_ext (Category.assoc f.1 g.1 h.1)
    intro i l hl _
    change ((f.1 ≫ g.1) ≫ h.1).toFun (some i) = some l at hl
    obtain ⟨k, hk, hl⟩ := intermediateInput (f.1 ≫ g.1) h.1 hl
    obtain ⟨j, hj, hk⟩ := intermediateInput f.1 g.1 hk
    rw [sequenceComp_component (sequenceComp f g) h
      (survives_comp f.1 g.1 hj hk) hl, sequenceComp_component f g hj hk,
      sequenceComp_component f (sequenceComp g h) hj (survives_comp g.1 h.1 hk hl),
      sequenceComp_component g h hk hl, Category.assoc]

private def sequenceProjection {J : Type u} [SmallCategory J] :
    Sequence J ⥤ FinitePointed.{u} where
  obj A := A.1
  map f := f.1

private abbrev total (A : Sequence FinitePointed.{u}) : FinitePointed.{u} :=
  FinitePointed.obj (∑ i : Input A.1, (A.2 i).arity)

private abbrev position (A : Sequence FinitePointed.{u}) (i : Input A.1) (x : Input (A.2 i)) :=
  (∑ j : Input A.1, if j.down < i.down then (A.2 j).arity else 0) + x.down.val

private theorem input_arity_sum (A : Sequence FinitePointed.{u}) :
    (∑ j : Fin A.1.arity, (A.2 ⟨j⟩).arity) = ∑ i : Input A.1, (A.2 i).arity :=
  (Equiv.ulift.{u, 0}.symm.sum_comp fun i : Input A.1 ↦ (A.2 i).arity)

private def inputPosition (A : Sequence FinitePointed.{u}) :
    (Σ i : Input A.1, Input (A.2 i)) ≃ Input (total A) :=
  (Equiv.sigmaCongr Equiv.ulift (fun _ ↦ Equiv.ulift)).trans
    (finSigmaFinEquiv.trans ((finCongr (input_arity_sum A)).trans Equiv.ulift.symm))

private theorem arity_prefix_sum (A : Sequence FinitePointed.{u}) (i : Input A.1) :
    (∑ j : Fin i.down.val, (A.2 ⟨Fin.castLE i.down.isLt.le j⟩).arity) =
      ∑ j : Input A.1, if j.down < i.down then (A.2 j).arity else 0 := by
  rw [← Equiv.ulift.{u, 0}.symm.sum_comp
    (fun j : Input A.1 ↦ if j.down < i.down then (A.2 j).arity else 0), ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ Fin.castLE i.down.isLt.le j) ?_ ?_ ?_ ?_
  · exact fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩
  · exact fun a _ b _ h ↦ Fin.ext (congrArg (fun x : Fin A.1.arity ↦ x.val) h)
  · intro b hb
    exact ⟨⟨b.val, (Finset.mem_filter.1 hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · exact fun _ _ ↦ rfl

private theorem inputPosition_val (A : Sequence FinitePointed.{u})
    (i : Input A.1) (x : Input (A.2 i)) :
    (inputPosition A ⟨i, x⟩).down.val = position A i x := by
  change ((finSigmaFinEquiv ⟨i.down, x.down⟩ : Fin (∑ j : Fin A.1.arity,
    (A.2 ⟨j⟩).arity)) : ℕ) = _
  rw [finSigmaFinEquiv_apply, arity_prefix_sum]

private def flattenAt {A D : Sequence FinitePointed.{u}} (f : SequenceHom A D)
    (i : Input A.1) (a : Input (A.2 i)) :
    (v : Option (Input D.1)) → f.1.toFun (some i) = v → Option (Input (total D)) :=
  fun v ↦ match v with
  | none => fun _ ↦ none
  | some j => fun h ↦ ((f.2 i j h).toFun (some a)).map (fun b ↦ inputPosition D ⟨j, b⟩)

private def flattenMap {A D : Sequence FinitePointed.{u}} (f : SequenceHom A D) :
    total A ⟶ total D :=
  ⟨fun x ↦ match x with
    | none => none
    | some x =>
      let a := (inputPosition A).symm x
      flattenAt f a.1 a.2 (f.1.toFun (some a.1)) rfl,
    rfl⟩

private theorem flatten_on_input {A D : Sequence FinitePointed.{u}} (f : SequenceHom A D)
    (i : Input A.1) (a : Input (A.2 i)) {v : Option (Input D.1)}
    (h : f.1.toFun (some i) = v) :
    (flattenMap f).toFun (some (inputPosition A ⟨i, a⟩)) = flattenAt f i a v h := by
  change (let p := (inputPosition A).symm (inputPosition A ⟨i, a⟩)
          flattenAt f p.1 p.2 (f.1.toFun (some p.1)) rfl) = _
  rw [Equiv.symm_apply_apply]
  have compare (v' : Option (Input D.1)) (e : v' = v) (h' : f.1.toFun (some i) = v') :
      flattenAt f i a v' h' = flattenAt f i a v h := by
    subst v'
    rfl
  exact compare _ h rfl

private theorem flatten_some_iff {A D : Sequence FinitePointed.{u}} (f : SequenceHom A D)
    (x : Input (total A)) (y : Input (total D)) :
    (flattenMap f).toFun (some x) = some y ↔
      ∃ (i : Input A.1) (j : Input D.1) (h : f.1.toFun (some i) = some j)
        (a : Input (A.2 i)) (b : Input (D.2 j)), (f.2 i j h).toFun (some a) = some b ∧
        inputPosition A ⟨i, a⟩ = x ∧ inputPosition D ⟨j, b⟩ = y := by
  constructor
  · obtain ⟨⟨i, a⟩, rfl⟩ := (inputPosition A).surjective x
    cases h : f.1.toFun (some i) with
    | none =>
      rw [flatten_on_input f i a h]
      change none = some y → _
      intro e
      contradiction
    | some j =>
      rw [flatten_on_input f i a h]
      change Option.map (fun b ↦ inputPosition D ⟨j, b⟩) _ = some y → _
      intro e
      obtain ⟨b, hb, hy⟩ := Option.map_eq_some_iff.1 e
      exact ⟨i, j, h, a, b, hb, rfl, hy⟩
  · rintro ⟨i, j, h, a, b, hb, rfl, rfl⟩
    rw [flatten_on_input f i a h]
    change Option.map _ ((f.2 i j h).toFun (some a)) = _
    rw [hb]
    rfl

private theorem flatten_surviving_input {A D : Sequence FinitePointed.{u}} (f : SequenceHom A D)
    (x : Input (total A)) (y : Input (total D)) :
    (flattenMap f).toFun (some x) = some y ↔
      ∃ (i : Input A.1) (j : Input D.1) (h : f.1.toFun (some i) = some j)
        (a : Input (A.2 i)) (b : Input (D.2 j)), (f.2 i j h).toFun (some a) = some b ∧
        position A i a = x.down.val ∧ position D j b = y.down.val := by
  rw [flatten_some_iff]
  simp only [← inputPosition_val, Fin.val_inj, ULift.down_inj]

private theorem flattenMap_id (A : Sequence FinitePointed.{u}) :
    flattenMap (sequenceId A) = 𝟙 (total A) := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => rfl
  | some x =>
    obtain ⟨⟨i, a⟩, rfl⟩ := (inputPosition A).surjective x
    rw [flatten_on_input (sequenceId A) i a (v := some i) rfl]
    rfl

private theorem flattenMap_comp {A D E : Sequence FinitePointed.{u}}
    (f : SequenceHom A D) (g : SequenceHom D E) :
    flattenMap (sequenceComp f g) = flattenMap f ≫ flattenMap g := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => rfl
  | some x =>
    obtain ⟨⟨i, a⟩, rfl⟩ := (inputPosition A).surjective x
    change (flattenMap (sequenceComp f g)).toFun _ =
      (flattenMap g).toFun ((flattenMap f).toFun _)
    cases hf : f.1.toFun (some i) with
    | none =>
      have hfg : (sequenceComp f g).1.toFun (some i) = none := by
        change g.1.toFun (f.1.toFun (some i)) = none
        rw [hf, pointed_none]
      rw [flatten_on_input (sequenceComp f g) i a hfg, flatten_on_input f i a hf]
      rfl
    | some j =>
      rw [flatten_on_input f i a hf]
      change (flattenMap (sequenceComp f g)).toFun _ =
        (flattenMap g).toFun (Option.map _ ((f.2 i j hf).toFun (some a)))
      cases hg : g.1.toFun (some j) with
      | none =>
        have hfg : (sequenceComp f g).1.toFun (some i) = none := by
          change g.1.toFun (f.1.toFun (some i)) = none
          rw [hf, hg]
        rw [flatten_on_input (sequenceComp f g) i a hfg]
        cases (f.2 i j hf).toFun (some a) with
        | none => rfl
        | some b =>
          change flattenAt (sequenceComp f g) i a none hfg =
            (flattenMap g).toFun (some (inputPosition D ⟨j, b⟩))
          rw [flatten_on_input g j b hg]
          rfl
      | some k =>
        rw [flatten_on_input (sequenceComp f g) i a (survives_comp f.1 g.1 hf hg)]
        change Option.map _ (((sequenceComp f g).2 i k _).toFun (some a)) = _
        rw [sequenceComp_component f g hf hg]
        change Option.map _ ((g.2 j k hg).toFun ((f.2 i j hf).toFun (some a))) = _
        cases (f.2 i j hf).toFun (some a) with
        | none =>
          rw [pointed_none]
          rfl
        | some b =>
          change Option.map _ ((g.2 j k hg).toFun (some b)) =
            (flattenMap g).toFun (some (inputPosition D ⟨j, b⟩))
          rw [flatten_on_input g j b hg]
          rfl

private def flattenFunctor : Sequence FinitePointed.{u} ⥤ FinitePointed.{u} where
  obj := total
  map := flattenMap
  map_id := flattenMap_id
  map_comp := flattenMap_comp

/-! The pullback of the chosen-input projection along an ordinary functor. -/

private def InputOver {K : Type u} [SmallCategory K] (F : K ⥤ FinitePointed.{u}) :=
  Σ x : K, Input (F.obj x)

private instance inputOverCategory {K : Type u} [SmallCategory K]
    (F : K ⥤ FinitePointed.{u}) : SmallCategory (InputOver F) where
  Hom x y := {f : x.1 ⟶ y.1 // (F.map f).toFun (some x.2) = some y.2}
  id x := ⟨𝟙 x.1, by rw [F.map_id]; rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    rw [F.map_comp]
    exact survives_comp _ _ f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

private def inputParam {K : Type u} [SmallCategory K] (F : K ⥤ FinitePointed.{u}) :
    InputOver F ⥤ K where
  obj x := x.1
  map f := f.1

private def inputPick {K : Type u} [SmallCategory K] (F : K ⥤ FinitePointed.{u}) :
    InputOver F ⥤ ChosenInput.{u} where
  obj x := ⟨F.obj x.1, x.2⟩
  map f := ⟨F.map f.1, f.2⟩
  map_id x := Subtype.ext (F.map_id x.1)
  map_comp f g := Subtype.ext (F.map_comp f.1 g.1)

private theorem cast_survives {M N M' N' : FinitePointed.{u}}
    (p : M = M') (q : N = N') (f : M ⟶ N) (g : M' ⟶ N')
    (h : f = eqToHom p ≫ g ≫ eqToHom q.symm) (i : Input M) (j : Input N)
    (s : f.toFun (some i) = some j) :
    g.toFun (some (p ▸ i)) = some (q ▸ j) := by
  subst M'
  subst N'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst g
  exact s

private def inputLift {K L : Type u} [SmallCategory K] [SmallCategory L]
    (F : K ⥤ FinitePointed.{u}) (a : L ⥤ ChosenInput.{u}) (b : L ⥤ K)
    (h : a ⋙ ChosenInput.projection = b ⋙ F) : L ⥤ InputOver F where
  obj x := ⟨b.obj x, Functor.congr_obj h x ▸ (a.obj x).2⟩
  map f := ⟨b.map f, cast_survives _ _ _ _ (Functor.congr_hom h f) _ _ (a.map f).2⟩
  map_id x := Subtype.ext (b.map_id x)
  map_comp f g := Subtype.ext (b.map_comp f g)

private theorem inputLift_pick {K L : Type u} [SmallCategory K] [SmallCategory L]
    (F : K ⥤ FinitePointed.{u}) (a : L ⥤ ChosenInput.{u}) (b : L ⥤ K)
    (h : a ⋙ ChosenInput.projection = b ⋙ F) :
    inputLift F a b h ⋙ inputPick F = a := by
  apply Functor.hext
  · intro x
    have check {A : ChosenInput.{u}} (M : FinitePointed.{u}) (p : A.1 = M) :
        (⟨M, p ▸ A.2⟩ : ChosenInput.{u}) = A := by
      subst M
      rfl
    exact check _ (Functor.congr_obj h x)
  · intro x y f
    have check {A B : ChosenInput.{u}} (M N : FinitePointed.{u}) (p : A.1 = M)
        (q : B.1 = N) (g : M ⟶ N) (a' : A ⟶ B)
        (e : a'.1 = eqToHom p ≫ g ≫ eqToHom q.symm)
        (s : g.toFun (some (p ▸ A.2)) = some (q ▸ B.2)) :
        (⟨g, s⟩ : @Quiver.Hom ChosenInput.{u} inferInstance ⟨M, p ▸ A.2⟩ ⟨N, q ▸ B.2⟩) ≍ a' := by
      subst M
      subst N
      apply heq_of_eq
      exact Subtype.ext (by simpa using e.symm)
    exact check _ _ (Functor.congr_obj h x) (Functor.congr_obj h y) _ _
      (Functor.congr_hom h f) _

private theorem inputFunctor_ext {K L : Type u} [SmallCategory K] [SmallCategory L]
    (F : K ⥤ FinitePointed.{u}) {a b : L ⥤ InputOver F}
    (hpick : a ⋙ inputPick F = b ⋙ inputPick F) (hparam : a ⋙ inputParam F = b ⋙ inputParam F) :
    a = b := by
  have hob (x : L) : a.obj x = b.obj x := by
    have h₁ := Functor.congr_obj hparam x
    have h₂ := Sigma.mk.inj_iff.mp (Functor.congr_obj hpick x)
    exact Sigma.ext h₁ h₂.2
  refine CategoryTheory.Functor.ext hob fun x y f ↦ Subtype.ext ?_
  change (a.map f).1 = (eqToHom (hob x) ≫ b.map f ≫ eqToHom (hob y).symm).1
  change (inputParam F).map (a.map f) =
    (inputParam F).map (eqToHom (hob x) ≫ b.map f ≫ eqToHom (hob y).symm)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom hparam f

private theorem inputCatPullback {K : Type u} [SmallCategory K] (F : K ⥤ FinitePointed.{u}) :
    IsPullback (inputPick F).toCatHom (inputParam F).toCatHom
      ChosenInput.projection.toCatHom F.toCatHom := by
  have comm : (inputPick F).toCatHom ≫ ChosenInput.projection.toCatHom =
      (inputParam F).toCatHom ≫ F.toCatHom := rfl
  apply IsPullback.mk' comm
  · intro W a b hpick hparam
    exact congrArg Functor.toCatHom (inputFunctor_ext F
      (congrArg Cat.Hom.toFunctor hpick) (congrArg Cat.Hom.toFunctor hparam))
  · intro W a b h
    let h' : a.toFunctor ⋙ ChosenInput.projection = b.toFunctor ⋙ F :=
      congrArg Cat.Hom.toFunctor h
    refine ⟨(inputLift F a.toFunctor b.toFunctor h').toCatHom, ?_, ?_⟩
    · exact congrArg Functor.toCatHom (inputLift_pick F _ _ h')
    · apply congrArg Functor.toCatHom
      exact Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

private theorem inputNervePullback {K : Type u} [SmallCategory K]
    (F : K ⥤ FinitePointed.{u}) :
    IsPullback (nerveMap (inputPick F)) (nerveMap (inputParam F))
      (nerveMap ChosenInput.projection) (nerveMap F) := by
  let := nerveAdjunction.{u}.rightAdjoint_preservesLimits
  exact (inputCatPullback F).map nerveFunctor

private def mapInputs {K L : Type u} [SmallCategory K] [SmallCategory L]
    (G : K ⥤ L) (F : L ⥤ FinitePointed.{u}) : InputOver (G ⋙ F) ⥤ InputOver F where
  obj x := ⟨G.obj x.1, x.2⟩
  map f := ⟨G.map f.1, f.2⟩
  map_id x := Subtype.ext (G.map_id x.1)
  map_comp f g := Subtype.ext (G.map_comp f.1 g.1)

private def sequenceEvaluation {J : Type u} [SmallCategory J] :
    InputOver (sequenceProjection (J := J)) ⥤ J where
  obj x := x.1.2 x.2
  map {x y} f := f.1.2 x.2 y.2 f.2
  map_id _ := rfl
  map_comp f g := sequenceComp_component f.1 g.1 f.2 g.2

private abbrev curryObj {K J : Type u} [SmallCategory K] [SmallCategory J]
    (F : K ⥤ FinitePointed.{u}) (V : InputOver F ⥤ J) (x : K) : Sequence J :=
  ⟨F.obj x, fun i ↦ V.obj ⟨x, i⟩⟩

private def curryMap {K J : Type u} [SmallCategory K] [SmallCategory J]
    (F : K ⥤ FinitePointed.{u}) (V : InputOver F ⥤ J) {x y : K} (f : x ⟶ y) :
    SequenceHom (curryObj F V x) (curryObj F V y) :=
  ⟨F.map f, fun _ _ h ↦ V.map ⟨f, h⟩⟩

private def sequenceCurry {K J : Type u} [SmallCategory K] [SmallCategory J]
    (F : K ⥤ FinitePointed.{u}) (V : InputOver F ⥤ J) : K ⥤ Sequence J where
  obj := curryObj F V
  map := curryMap F V
  map_id x := by
    change curryMap F V (𝟙 x) = sequenceId (curryObj F V x)
    apply sequenceHom_ext (f := curryMap F V (𝟙 x))
      (g := sequenceId (curryObj F V x)) (F.map_id x)
    intro i j _ h
    have hij : i = j := Option.some.inj h
    subst j
    exact V.map_id ⟨x, i⟩
  map_comp {x y z} f g := by
    change curryMap F V (f ≫ g) = sequenceComp (curryMap F V f) (curryMap F V g)
    apply sequenceHom_ext (f := curryMap F V (f ≫ g))
      (g := sequenceComp (curryMap F V f) (curryMap F V g)) (F.map_comp f g)
    intro i k _ h
    obtain ⟨j, hj, hk⟩ := intermediateInput (F.map f) (F.map g) h
    rw [sequenceComp_component _ _ hj hk]
    exact V.map_comp
      (⟨f, hj⟩ : @Quiver.Hom (InputOver F) inferInstance ⟨x, i⟩ ⟨y, j⟩)
      (⟨g, hk⟩ : @Quiver.Hom (InputOver F) inferInstance ⟨y, j⟩ ⟨z, k⟩)

private theorem sequenceCurry_evaluation {K J : Type u} [SmallCategory K] [SmallCategory J]
    (G : K ⥤ Sequence J) :
    sequenceCurry (G ⋙ sequenceProjection) (mapInputs G sequenceProjection ⋙ sequenceEvaluation) =
      G := by
  exact Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

private theorem sequenceEvaluation_curry {K J : Type u} [SmallCategory K] [SmallCategory J]
    (F : K ⥤ FinitePointed.{u}) (V : InputOver F ⥤ J) :
    mapInputs (sequenceCurry F V) sequenceProjection ⋙ sequenceEvaluation = V := by
  exact Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

private abbrev inputNerveMap := nerveMap (ChosenInput.projection.{u})

private noncomputable abbrev inputNerveIso {K : Type u} [SmallCategory K]
    (F : K ⥤ FinitePointed.{u}) : nerve (InputOver F) ≅ pullback inputNerveMap.{u} (nerveMap F) :=
  (inputNervePullback F).isoPullback

private def nerveOver {K L : Type u} [SmallCategory K] [SmallCategory L]
    (G : K ⥤ L) (F : L ⥤ FinitePointed.{u}) :
    Over.mk (nerveMap (G ⋙ F)) ⟶ Over.mk (nerveMap F) :=
  Over.homMk (nerveMap G) rfl

private noncomputable def sequenceComparison {J : Type u} [SmallCategory J] :
    Over.mk (nerveMap (sequenceProjection (J := J))) ⟶ exponential inputNerveMap.{u} (nerve J) :=
  (transposeEquiv _ _ _).symm ((inputNerveIso sequenceProjection).inv ≫ nerveMap sequenceEvaluation)

attribute [local instance] Over.cartesianMonoidalCategory

private theorem transpose_sequenceComparison {K J : Type u} [SmallCategory K] [SmallCategory J]
    (G : K ⥤ Sequence J) :
    (inputNerveIso (G ⋙ sequenceProjection)).hom ≫
      transposeEquiv inputNerveMap.{u} _ (nerve J)
        (nerveOver G sequenceProjection ≫ sequenceComparison) =
        nerveMap (mapInputs G sequenceProjection ⋙ sequenceEvaluation) := by
  rw [transposeEquiv_precompose, sequenceComparison, Equiv.apply_symm_apply]
  have h :
      (inputNerveIso (G ⋙ sequenceProjection)).hom ≫
        ((Over.mk inputNerveMap.{u}) ◁ nerveOver G sequenceProjection).left =
        nerveMap (mapInputs G sequenceProjection) ≫ (inputNerveIso sequenceProjection).hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Over.whiskerLeft_left_fst]
      change (inputNerveIso (G ⋙ sequenceProjection)).hom ≫
        pullback.fst inputNerveMap.{u} (nerveMap (G ⋙ sequenceProjection)) =
        nerveMap (mapInputs G sequenceProjection) ≫ (inputNerveIso sequenceProjection).hom ≫
          pullback.fst inputNerveMap.{u} (nerveMap (sequenceProjection (J := J)))
      rw [(inputNervePullback _).isoPullback_hom_fst, (inputNervePullback _).isoPullback_hom_fst]
      rfl
    · simp only [Category.assoc, Over.whiskerLeft_left_snd]
      change (inputNerveIso (G ⋙ sequenceProjection)).hom ≫
          pullback.snd inputNerveMap.{u} (nerveMap (G ⋙ sequenceProjection)) ≫ nerveMap G =
        nerveMap (mapInputs G sequenceProjection) ≫ (inputNerveIso sequenceProjection).hom ≫
          pullback.snd inputNerveMap.{u} (nerveMap (sequenceProjection (J := J)))
      rw [← Category.assoc, (inputNervePullback _).isoPullback_hom_snd,
        (inputNervePullback _).isoPullback_hom_snd]
      rfl
  rw [← Category.assoc, ← Category.assoc, h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

private noncomputable def nervePreimage {K L : Type u} [SmallCategory K] [SmallCategory L]
    (f : nerve K ⟶ nerve L) : K ⥤ L :=
  (nerveFunctor.fullyfaithful.preimage f : Cat.of K ⟶ Cat.of L).toFunctor

private theorem nerveMap_preimage {K L : Type u} [SmallCategory K] [SmallCategory L]
    (f : nerve K ⟶ nerve L) : nerveMap (nervePreimage f) = f :=
  nerveFunctor.fullyfaithful.map_preimage (X := Cat.of K) (Y := Cat.of L) f

private theorem nervePreimage_map {K L : Type u} [SmallCategory K] [SmallCategory L]
    (F : K ⥤ L) : nervePreimage (nerveMap F) = F :=
  congrArg Cat.Hom.toFunctor
    (nerveFunctor.fullyfaithful.preimage_map F.toCatHom)

private noncomputable def decodeOver {K J : Type u} [SmallCategory K] [SmallCategory J]
    (F : K ⥤ FinitePointed.{u})
    (b : Over.mk (nerveMap F) ⟶ exponential inputNerveMap.{u} (nerve J)) : K ⥤ Sequence J :=
  sequenceCurry F (nervePreimage ((inputNerveIso F).hom ≫ transposeEquiv _ _ _ b))

private noncomputable def decodeComparison {K J : Type u} [SmallCategory K] [SmallCategory J]
    (e : nerve K ⟶ (exponential inputNerveMap.{u} (nerve J)).left) : K ⥤ Sequence J :=
  decodeOver (nervePreimage (e ≫ (exponential inputNerveMap.{u} (nerve J)).hom))
    (Over.homMk e (nerveMap_preimage _).symm)

private theorem decodeComparison_over {K J : Type u} [SmallCategory K] [SmallCategory J]
    (F : K ⥤ FinitePointed.{u})
    (b : Over.mk (nerveMap F) ⟶ exponential inputNerveMap.{u} (nerve J)) :
    decodeComparison b.left = decodeOver F b := by
  have hb : b.left ≫ (exponential inputNerveMap.{u} (nerve J)).hom = nerveMap F := Over.w b
  have hF : nervePreimage (b.left ≫ (exponential inputNerveMap.{u} (nerve J)).hom) = F :=
    (congrArg nervePreimage hb).trans (nervePreimage_map F)
  have compare (F' : K ⥤ FinitePointed.{u}) (h : F' = F)
      (c : Over.mk (nerveMap F') ⟶ exponential inputNerveMap.{u} (nerve J))
      (hc : c.left = b.left) : decodeOver F' c = decodeOver F b := by
    subst F'
    exact congrArg (decodeOver F) (Over.OverMorphism.ext hc)
  exact compare _ hF _ rfl

private theorem decodeComparison_comp {K J : Type u} [SmallCategory K] [SmallCategory J]
    (G : K ⥤ Sequence J) :
    decodeComparison (nerveMap G ≫ (sequenceComparison (J := J)).left) = G := by
  let b : Over.mk (nerveMap (G ⋙ sequenceProjection)) ⟶
      exponential inputNerveMap.{u} (nerve J) := nerveOver G sequenceProjection ≫ sequenceComparison
  change decodeComparison b.left = G
  rw [decodeComparison_over (G ⋙ sequenceProjection) b, decodeOver,
    transpose_sequenceComparison, nervePreimage_map,
    sequenceCurry_evaluation]

private theorem comp_decodeComparison {K J : Type u} [SmallCategory K] [SmallCategory J]
    (e : nerve K ⟶ (exponential inputNerveMap.{u} (nerve J)).left) :
    nerveMap (decodeComparison e) ≫ (sequenceComparison (J := J)).left = e := by
  let F := nervePreimage (e ≫ (exponential inputNerveMap.{u} (nerve J)).hom)
  let b : Over.mk (nerveMap F) ⟶ exponential inputNerveMap.{u} (nerve J) :=
    Over.homMk e (nerveMap_preimage _).symm
  let G := decodeOver F b
  change nerveMap (decodeComparison b.left) ≫ _ = b.left
  rw [decodeComparison_over F b]
  change nerveMap G ≫ _ = b.left
  let c : Over.mk (nerveMap (G ⋙ sequenceProjection)) ⟶
      exponential inputNerveMap.{u} (nerve J) := nerveOver G sequenceProjection ≫ sequenceComparison
  change c.left = b.left
  have hv :
      (inputNerveIso F).hom ≫ transposeEquiv inputNerveMap.{u} (nerveMap F) (nerve J) c =
      (inputNerveIso F).hom ≫ transposeEquiv inputNerveMap.{u} (nerveMap F) (nerve J) b := by
    change (inputNerveIso (G ⋙ sequenceProjection)).hom ≫
      transposeEquiv inputNerveMap.{u} _ _ (nerveOver G sequenceProjection ≫ sequenceComparison) = _
    rw [transpose_sequenceComparison]
    let V : InputOver F ⥤ J :=
      nervePreimage ((inputNerveIso F).hom ≫ transposeEquiv inputNerveMap.{u} (nerveMap F) (nerve J) b)
    exact (congrArg (fun W : InputOver F ⥤ J ↦ nerveMap W)
      (sequenceEvaluation_curry F V)).trans (nerveMap_preimage _)
  exact congrArg (fun x : Over.mk (nerveMap F) ⟶ _ ↦ x.left)
    ((transposeEquiv inputNerveMap.{u} (nerveMap F) (nerve J)).injective
      ((cancel_epi (inputNerveIso F).hom).mp hv))

private theorem sequenceComparison_bijective {K J : Type u} [SmallCategory K] [SmallCategory J] :
    Function.Bijective (fun f : nerve K ⟶ nerve (Sequence J) ↦
      f ≫ (sequenceComparison (J := J)).left) := by
  constructor
  · intro f g h
    have h' := congrArg (fun e ↦ nerveMap (decodeComparison e)) h
    rw [← nerveMap_preimage f, ← nerveMap_preimage g] at h' ⊢
    rw [decodeComparison_comp, decodeComparison_comp] at h'
    exact h'
  · exact fun e ↦ ⟨nerveMap (decodeComparison e), comp_decodeComparison e⟩

private theorem sequenceComparison_isIso {J : Type u} [SmallCategory J] :
    IsIso (sequenceComparison (J := J)).left := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  let E := (SSet.yonedaEquiv (X := nerve (Sequence J)) (n := ⦋n⦌)).symm
  let D := SSet.yonedaEquiv (X := (exponential inputNerveMap.{u} (nerve J)).left) (n := ⦋n⦌)
  let i := stdSimplex.isoNerve.{u} n
  let T := (sequenceComparison (J := J)).left
  have h : Function.Bijective (fun f : (Δ[n] : SSet.{u}) ⟶ nerve (Sequence J) ↦ f ≫ T) := by
    constructor
    · intro f g hfg
      apply (cancel_epi i.inv).mp
      apply sequenceComparison_bijective.injective
      simpa only [Category.assoc] using congrArg (i.inv ≫ ·) hfg
    · intro f
      obtain ⟨g, hg⟩ := sequenceComparison_bijective.surjective (i.inv ≫ f)
      change g ≫ T = i.inv ≫ f at hg
      refine ⟨i.hom ≫ g, ?_⟩
      change (i.hom ≫ g) ≫ T = f
      rw [Category.assoc, hg, Iso.hom_inv_id_assoc]
  let m : (nerve (Sequence J)) _⦋n⦌ → (exponential inputNerveMap.{u} (nerve J)).left _⦋n⦌ :=
    T.app (op ⦋n⦌)
  change Function.Bijective m
  have eq : m = D ∘ (fun f ↦ f ≫ T) ∘ E := by
    funext x
    change T.app (op ⦋n⦌) x = SSet.yonedaEquiv (E x ≫ T)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [eq]
  exact D.bijective.comp (h.comp E.bijective)

private noncomputable def sequenceNerveIso (J : Type u) [SmallCategory J] :
    nerve (Sequence J) ≅ (exponential inputNerveMap.{u} (nerve J)).left :=
  letI := sequenceComparison_isIso (J := J)
  asIso (sequenceComparison (J := J)).left

end HABook
