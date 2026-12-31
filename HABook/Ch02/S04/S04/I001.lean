module

public import HASpec.Ch02.S04.S04.I001
import HigherAlgebra.Operad.CoproductDiagramEdges
import HigherAlgebra.Operad.InfinityOperad
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# The wreath-product construction

Finite sequences in an ordinary category form a category whose morphisms consist of a
pointed map and a component morphism for each surviving input. The slice classifier
identifies the nerve of this category with the coproduct-diagram family. The
lexicographic sum of the blocks defines the projection of the wreath product.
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

private noncomputable abbrev family (C : SSet.{u}) := exponential inputNerveMap.{u} C

private abbrev vertexOf {J : Type u} [SmallCategory J] (x : J) :
    (Δ[0] : SSet.{u}) ⟶ nerve J :=
  SSet.const (ComposableArrows.mk₀ x)

private theorem vertexOf_map {K J : Type u} [SmallCategory K] [SmallCategory J]
    (F : K ⥤ J) (x : K) : vertexOf x ≫ nerveMap F = vertexOf (F.obj x) := by
  exact (SSet.const_comp (X := (Δ[0] : SSet.{u}))
    (Y := nerve K) (Z := nerve J) (ComposableArrows.mk₀ x) (nerveMap F)).trans
    (congrArg (SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve J))
      (ComposableArrows.ext₀ rfl))

private theorem nerveEdge_map {K J : Type u} [SmallCategory K] [SmallCategory J]
    (F : K ⥤ J) {x y : K} (f : x ⟶ y) :
    nerveEdge f ≫ nerveMap F = nerveEdge (F.map f) := by
  exact (SSet.yonedaEquiv_symm_comp (X := nerve K) (Y := nerve J)
    (n := ⦋1⦌) (ComposableArrows.mk₁ f) (nerveMap F)).trans
    (congrArg (SSet.yonedaEquiv (X := nerve J) (n := ⦋1⦌)).symm (nerveMap_app_mk₁ F f))

private theorem vertexOf_injective {J : Type u} [SmallCategory J] :
    Function.Injective (vertexOf (J := J)) := by
  intro x y h
  have hw : ComposableArrows.mk₀ x = ComposableArrows.mk₀ y :=
    (SSet.yonedaEquiv_const (X := nerve J) (ComposableArrows.mk₀ x)).symm.trans
      ((congrArg (SSet.yonedaEquiv (X := nerve J) (n := ⦋0⦌)) h).trans
        (SSet.yonedaEquiv_const (X := nerve J) (ComposableArrows.mk₀ y)))
  exact congrArg (fun v : ComposableArrows J 0 ↦ v.obj 0) hw

private theorem nerveEdge_eq_arrow {J : Type u} [SmallCategory J] {A D A' D' : J}
    {f : A ⟶ D} {g : A' ⟶ D'} (h : nerveEdge f = nerveEdge g) : Arrow.mk f = Arrow.mk g := by
  have he : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g :=
    (SSet.yonedaEquiv (X := nerve J) (n := ⦋1⦌)).symm.injective h
  exact ComposableArrows.arrowEquiv.symm.injective he

private theorem nerveEdge_injective {J : Type u} [SmallCategory J] {A D : J} :
    Function.Injective (fun f : A ⟶ D ↦ nerveEdge f) := by
  intro f g h
  exact (Arrow.mk_inj _ _).mp (nerveEdge_eq_arrow h)

private theorem nerveEdge_src {J : Type u} [SmallCategory J] {A D : J} (f : A ⟶ D) :
    stdSimplex.δ 1 ≫ nerveEdge f = vertexOf A := by
  exact (Edge.δ_one_yonedaEquiv_symm (CategoryTheory.nerve.edgeMk f)).trans
    (SSet.yonedaEquiv_symm_zero (X := nerve J) (ComposableArrows.mk₀ A))

private theorem nerveEdge_tgt {J : Type u} [SmallCategory J] {A D : J} (f : A ⟶ D) :
    stdSimplex.δ 0 ≫ nerveEdge f = vertexOf D := by
  exact (Edge.δ_zero_yonedaEquiv_symm (CategoryTheory.nerve.edgeMk f)).trans
    (SSet.yonedaEquiv_symm_zero (X := nerve J) (ComposableArrows.mk₀ D))

private theorem comparison_evaluates {J : Type u} [SmallCategory J] {K : SSet.{u}}
    (a : K ⟶ nerve (Sequence J))
    (d : K ⟶ nerve (InputOver (sequenceProjection (J := J))))
    (hd : d ≫ nerveMap (inputParam _) = a)
    (z : K ⟶ pullback inputNerveMap.{u} ((a ≫ (sequenceNerveIso J).hom) ≫ (family (nerve J)).hom))
    (hz₁ : z ≫ pullback.fst _ _ = d ≫ nerveMap (inputPick _))
    (hz₂ : z ≫ pullback.snd _ _ = 𝟙 _) :
    z ≫ simplexTranspose inputNerveMap.{u} (a ≫ (sequenceNerveIso J).hom) =
      d ≫ nerveMap sequenceEvaluation := by
  let F := sequenceProjection (J := J)
  let l := a ≫ nerveMap F
  let b : Over.mk l ⟶ Over.mk (nerveMap F) := Over.homMk a rfl
  let c := b ≫ (sequenceComparison (J := J))
  have comm : (d ≫ nerveMap (inputPick F)) ≫ inputNerveMap.{u} = 𝟙 K ≫ l := by
    rw [Category.assoc, (inputNervePullback F).w, ← Category.assoc, hd, Category.id_comp]
  let s := pullback.lift _ _ comm
  have hs : z ≫ simplexTranspose inputNerveMap.{u} c.left = s ≫ transposeEquiv _ _ _ c := by
    apply simplexTranspose_comp_eq c z s
    · exact hz₁.trans (pullback.lift_fst _ _ comm).symm
    · exact hz₂.trans (pullback.lift_snd _ _ comm).symm
  change z ≫ simplexTranspose inputNerveMap.{u} c.left = _
  rw [hs]
  change s ≫ transposeEquiv _ _ _ (b ≫ sequenceComparison) = _
  rw [transposeEquiv_precompose, sequenceComparison, Equiv.apply_symm_apply]
  have hr : s ≫ ((Over.mk inputNerveMap.{u}) ◁ b).left = d ≫ (inputNerveIso F).hom := by
    change s ≫ pullbackRestriction inputNerveMap.{u} a (nerveMap F) = _
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackRestriction_fst, Category.assoc,
        (inputNervePullback F).isoPullback_hom_fst]
      exact pullback.lift_fst _ _ comm
    · rw [Category.assoc, pullbackRestriction_snd, Category.assoc,
        (inputNervePullback F).isoPullback_hom_snd]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ a) (pullback.lift_snd _ _ comm)).trans ((Category.id_comp _).trans hd.symm))
  rw [← Category.assoc, ← Category.assoc, hr]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private def SequenceVertex {J : Type u} [SmallCategory J] (A : Sequence J)
    (x : (Δ[0] : SSet.{u}) ⟶ (family (nerve J)).left) : Prop :=
  x ≫ (family (nerve J)).hom = vertexOf A.1 ∧
    ∀ (i : Input A.1) (z : (Δ[0] : SSet.{u}) ⟶ pullback inputNerveMap.{u} (x ≫ (family (nerve J)).hom)),
      z ≫ pullback.fst _ _ = vertexOf (J := ChosenInput.{u}) ⟨A.1, i⟩ →
      z ≫ simplexTranspose inputNerveMap.{u} x = vertexOf (A.2 i)

private def SequenceArrow {J : Type u} [SmallCategory J] {A D : Sequence J} (f : SequenceHom A D)
    (e : (Δ[1] : SSet.{u}) ⟶ (family (nerve J)).left) : Prop :=
  e ≫ (family (nerve J)).hom = nerveEdge f.1 ∧
    SequenceVertex A (stdSimplex.δ 1 ≫ e) ∧ SequenceVertex D (stdSimplex.δ 0 ≫ e) ∧
    ∀ (i : Input A.1) (j : Input D.1) (h : f.1.toFun (some i) = some j)
      (z : (Δ[1] : SSet.{u}) ⟶ pullback inputNerveMap.{u} (e ≫ (family (nerve J)).hom)),
      z ≫ pullback.snd _ _ = 𝟙 _ →
      z ≫ pullback.fst _ _ =
        nerveEdge (⟨f.1, h⟩ : @Quiver.Hom ChosenInput.{u} inferInstance ⟨A.1, i⟩ ⟨D.1, j⟩) →
      z ≫ simplexTranspose inputNerveMap.{u} e = nerveEdge (f.2 i j h)

private theorem comparison_vertex {J : Type u} [SmallCategory J] (A : Sequence J) :
    SequenceVertex A (vertexOf A ≫ (sequenceNerveIso J).hom) := by
  change SequenceVertex A (vertexOf A ≫ (sequenceComparison (J := J)).left)
  constructor
  · rw [Category.assoc, Over.w]
    exact vertexOf_map (sequenceProjection (J := J)) A
  · intro i z hz
    let F := sequenceProjection (J := J)
    let d := vertexOf (J := InputOver F) ⟨A, i⟩
    have hd : d ≫ nerveMap (inputParam F) = vertexOf A := vertexOf_map (inputParam F) ⟨A, i⟩
    have hz' : z ≫ pullback.fst _ _ = d ≫ nerveMap (inputPick F) :=
      hz.trans (vertexOf_map (inputPick F) ⟨A, i⟩).symm
    have ht : z ≫ pullback.snd _ _ = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    exact (comparison_evaluates (vertexOf A) d hd z hz' ht).trans
      (vertexOf_map (sequenceEvaluation (J := J)) ⟨A, i⟩)

private theorem comparison_arrow {J : Type u} [SmallCategory J] {A D : Sequence J} (f : A ⟶ D) :
    SequenceArrow f (nerveEdge f ≫ (sequenceNerveIso J).hom) := by
  constructor
  · change (nerveEdge f ≫ (sequenceComparison (J := J)).left) ≫ _ = _
    rw [Category.assoc, Over.w]
    exact nerveEdge_map (sequenceProjection (J := J)) f
  · refine ⟨?_, ?_, ?_⟩
    · rw [← Category.assoc, nerveEdge_src]
      exact comparison_vertex A
    · rw [← Category.assoc, nerveEdge_tgt]
      exact comparison_vertex D
    · intro i j h z ht hz
      let w : @Quiver.Hom (InputOver (sequenceProjection (J := J))) inferInstance
          ⟨A, i⟩ ⟨D, j⟩ := ⟨f, h⟩
      let d := nerveEdge w
      let F := sequenceProjection (J := J)
      have hd : d ≫ nerveMap (inputParam F) = nerveEdge f := nerveEdge_map (inputParam F) w
      have hz' : z ≫ pullback.fst _ _ = d ≫ nerveMap (inputPick F) :=
        hz.trans (nerveEdge_map (inputPick F) w).symm
      rw [comparison_evaluates (nerveEdge f) d hd z hz' ht]
      exact nerveEdge_map (sequenceEvaluation (J := J)) w

private theorem vertexOf_surjective {J : Type u} [SmallCategory J] :
    Function.Surjective (vertexOf (J := J)) := by
  intro x
  refine ⟨(SSet.yonedaEquiv x).obj 0, SSet.yonedaEquiv.injective ?_⟩
  exact (SSet.yonedaEquiv_const (X := nerve J) _).trans (ComposableArrows.ext₀ rfl)

private theorem exists_nerveEdge_eq {J : Type u} [SmallCategory J]
    (e : (Δ[1] : SSet.{u}) ⟶ nerve J) : ∃ (A D : J) (f : A ⟶ D), nerveEdge f = e := by
  let a := ComposableArrows.arrowEquiv (SSet.yonedaEquiv e)
  refine ⟨a.left, a.right, a.hom, SSet.yonedaEquiv.injective ?_⟩
  change ComposableArrows.arrowEquiv.symm a = SSet.yonedaEquiv e
  exact ComposableArrows.arrowEquiv.symm_apply_apply _

private theorem sequenceVertex_unique {J : Type u} [SmallCategory J]
    {A D : Sequence J} {x : (Δ[0] : SSet.{u}) ⟶ (family (nerve J)).left}
    (hA : SequenceVertex A x) (hD : SequenceVertex D x) : A = D := by
  obtain ⟨M, a⟩ := A
  obtain ⟨N, b⟩ := D
  have h : M = N := vertexOf_injective (hA.1.symm.trans hD.1)
  subst N
  congr
  funext i
  have comm : vertexOf (J := ChosenInput.{u}) ⟨M, i⟩ ≫ inputNerveMap =
      𝟙 _ ≫ (x ≫ (family (nerve J)).hom) := by
    rw [Category.id_comp, hA.1]
    exact vertexOf_map ChosenInput.projection ⟨M, i⟩
  let z := pullback.lift _ _ comm
  exact vertexOf_injective ((hA.2 i z (pullback.lift_fst _ _ comm)).symm.trans
    (hD.2 i z (pullback.lift_fst _ _ comm)))

private theorem sequenceArrow_unique {J : Type u} [SmallCategory J]
    {A D : Sequence J} {f g : SequenceHom A D}
    {e : (Δ[1] : SSet.{u}) ⟶ (family (nerve J)).left}
    (hf : SequenceArrow f e) (hg : SequenceArrow g e) : f = g := by
  apply sequenceHom_ext (nerveEdge_injective (hf.1.symm.trans hg.1))
  intro i j hi hj
  let w : @Quiver.Hom ChosenInput.{u} inferInstance ⟨A.1, i⟩ ⟨D.1, j⟩ := ⟨f.1, hi⟩
  have hw : nerveEdge w =
      nerveEdge (⟨g.1, hj⟩ : @Quiver.Hom ChosenInput.{u} inferInstance ⟨A.1, i⟩ ⟨D.1, j⟩) := by
    congr 1
    exact Subtype.ext (nerveEdge_injective (hf.1.symm.trans hg.1))
  have comm : nerveEdge w ≫ inputNerveMap = 𝟙 _ ≫ (e ≫ (family (nerve J)).hom) := by
    rw [Category.id_comp, hf.1]
    exact nerveEdge_map ChosenInput.projection w
  let z := pullback.lift _ _ comm
  have hz := pullback.lift_fst _ _ comm
  have ht := pullback.lift_snd _ _ comm
  exact nerveEdge_injective ((hf.2.2.2 i j hi z ht hz).symm.trans
    (hg.2.2.2 i j hj z ht (hz.trans hw)))

private theorem sequenceComparison_vertex_eq {J : Type u} [SmallCategory J]
    {A : Sequence J} {x : (Δ[0] : SSet.{u}) ⟶ (family (nerve J)).left}
    (h : SequenceVertex A x) : x = vertexOf A ≫ (sequenceNerveIso J).hom := by
  obtain ⟨B, hB⟩ := vertexOf_surjective (x ≫ (sequenceNerveIso J).inv)
  have hx : vertexOf B ≫ (sequenceNerveIso J).hom = x := by
    rw [hB, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hab : A = B := sequenceVertex_unique h (hx ▸ comparison_vertex B)
  rw [hab, hx]

private theorem sequenceComparison_arrow_eq {J : Type u} [SmallCategory J]
    {A D : Sequence J} {f : SequenceHom A D} {e : (Δ[1] : SSet.{u}) ⟶ (family (nerve J)).left}
    (h : SequenceArrow f e) : e = nerveEdge (show A ⟶ D from f) ≫ (sequenceNerveIso J).hom := by
  obtain ⟨B, E, g, hg⟩ := exists_nerveEdge_eq (e ≫ (sequenceNerveIso J).inv)
  have he : nerveEdge g ≫ (sequenceNerveIso J).hom = e := by
    rw [hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h' : SequenceArrow g e := he ▸ comparison_arrow g
  have hA := sequenceVertex_unique h.2.1 h'.2.1
  have hD := sequenceVertex_unique h.2.2.1 h'.2.2.1
  subst B
  subst E
  have hfg := sequenceArrow_unique h h'
  subst f
  exact he.symm

private noncomputable def flatten : (family FinitePointed.nerve.{u}).left ⟶
    FinitePointed.nerve.{u} :=
  (sequenceNerveIso FinitePointed.{u}).inv ≫ nerveMap flattenFunctor

private theorem flatten_vertex (A : Sequence FinitePointed.{u})
    (x : (Δ[0] : SSet.{u}) ⟶ (family FinitePointed.nerve.{u}).left)
    (h : SequenceVertex A x) : x ≫ flatten = vertexOf (total A) := by
  rw [sequenceComparison_vertex_eq h, flatten, Category.assoc, Iso.hom_inv_id_assoc, vertexOf_map]
  rfl

private theorem flatten_arrow {A D : Sequence FinitePointed.{u}} (f : SequenceHom A D)
    (e : (Δ[1] : SSet.{u}) ⟶ (family FinitePointed.nerve.{u}).left)
    (h : SequenceArrow f e) : e ≫ flatten = nerveEdge (flattenMap f) := by
  rw [sequenceComparison_arrow_eq h, flatten, Category.assoc, Iso.hom_inv_id_assoc, nerveEdge_map]
  rfl

private abbrev FlattenRule (Φ : (family FinitePointed.nerve.{u}).left ⟶ FinitePointed.nerve.{u}) :
    Prop :=
  (∀ (A : Sequence FinitePointed.{u}) x, SequenceVertex A x →
    x ≫ Φ = vertexOf (total A)) ∧
  ∀ (A D : Sequence FinitePointed.{u}) (f : SequenceHom A D) e, SequenceArrow f e →
    ∃ g : total A ⟶ total D, e ≫ Φ = nerveEdge g ∧
      ∀ (x : Input (total A)) (y : Input (total D)), g.toFun (some x) = some y ↔
        ∃ (i : Input A.1) (j : Input D.1) (h : f.1.toFun (some i) = some j)
          (a : Input (A.2 i)) (b : Input (D.2 j)), (f.2 i j h).toFun (some a) = some b ∧
          position A i a = x.down.val ∧ position D j b = y.down.val

private theorem flatten_rule : FlattenRule flatten :=
  ⟨flatten_vertex, fun _ _ f e h ↦ ⟨flattenMap f, flatten_arrow f e h, flatten_surviving_input f⟩⟩

private theorem inert_of_nerveEdge_eq {A D A' D' : FinitePointed.{u}}
    {f : A ⟶ D} {g : A' ⟶ D'} (h : nerveEdge f = nerveEdge g)
    (hf : FinitePointed.IsInert f) : FinitePointed.IsInert g := by
  have h' := nerveEdge_eq_arrow h
  have hA := congrArg Arrow.left h'
  have hD := congrArg Arrow.right h'
  dsimp at hA hD
  subst A'
  subst D'
  exact (Arrow.mk_injective _ _ h') ▸ hf

private theorem inert_flatten {A D : Sequence FinitePointed.{u}} (f : SequenceHom A D)
    (g : total A ⟶ total D) (hf : FinitePointed.IsInert f.1)
    (hc : ∀ i j h, FinitePointed.IsInert (f.2 i j h))
    (hrule : ∀ (x : Input (total A)) (y : Input (total D)), g.toFun (some x) = some y ↔
      ∃ (i : Input A.1) (j : Input D.1) (h : f.1.toFun (some i) = some j)
        (a : Input (A.2 i)) (b : Input (D.2 j)), (f.2 i j h).toFun (some a) = some b ∧
        position A i a = x.down.val ∧ position D j b = y.down.val) :
    FinitePointed.IsInert g := by
  have rule (x : Input (total A)) (y : Input (total D)) : g.toFun (some x) = some y ↔
      ∃ (i : Input A.1) (j : Input D.1) (h : f.1.toFun (some i) = some j)
        (a : Input (A.2 i)) (b : Input (D.2 j)), (f.2 i j h).toFun (some a) = some b ∧
        inputPosition A ⟨i, a⟩ = x ∧ inputPosition D ⟨j, b⟩ = y := by
    simpa only [← inputPosition_val, Fin.val_inj, ULift.down_inj] using hrule x y
  intro y
  obtain ⟨⟨j, b⟩, rfl⟩ := (inputPosition D).surjective y
  obtain ⟨_ | i, hi, hi_unique⟩ := hf j
  · rw [pointed_none] at hi
    contradiction
  obtain ⟨_ | a, ha, ha_unique⟩ := hc i j hi b
  · rw [pointed_none] at ha
    contradiction
  refine ⟨some (inputPosition A ⟨i, a⟩), (rule _ _).2 ⟨i, j, hi, a, b, ha, rfl, rfl⟩, ?_⟩
  intro x hx
  cases x with
  | none =>
    rw [pointed_none] at hx
    contradiction
  | some x =>
    obtain ⟨i', j', h', a', b', ha', rfl, hb'⟩ := (rule _ _).1 hx
    have hpair := (inputPosition D).injective hb'
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp hpair
    have he' := eq_of_heq he
    subst b'
    have hi' := Option.some.inj (hi_unique _ h')
    subst i'
    have ha'' := Option.some.inj (ha_unique _ ha')
    subst a'
    rfl

private noncomputable abbrev wreath {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (Y : SSet.{u}) := pullback p (family Y).hom

private def InertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ FinitePointed.IsInert f) ∧
    HigherToposTheory.IsCocartesianEdge p e

private def WreathMarked {X Y : SSet.{u}}
    (p : X ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ wreath p Y) : Prop :=
  InertEdge p (e ≫ pullback.fst _ _) ∧
    let g := e ≫ pullback.snd p (family Y).hom
    ∀ t : (Δ[1] : SSet.{u}) ⟶ pullback inputNerveMap.{u} (g ≫ (family Y).hom),
      t ≫ pullback.snd _ _ = 𝟙 _ → InertEdge q (t ≫ simplexTranspose inputNerveMap.{u} g)

private theorem wreath_quasicategory {X Y : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) (h : (family Y).left.Quasicategory) :
    (wreath p Y).Quasicategory := by
  have : InnerFibration (family Y).hom := (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 h
  have : InnerFibration (pullback.fst p (family Y).hom) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback p (family Y).hom).flip
      (mem_innerFibrations _))
  exact quasicategory_of_innerFibration (pullback.fst p (family Y).hom)

private theorem wreath_marking {X Y : SSet.{u}}
    (p : X ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u})
    (Φ : (family FinitePointed.nerve.{u}).left ⟶ FinitePointed.nerve.{u}) (hΦ : FlattenRule Φ)
    (e : (Δ[1] : SSet.{u}) ⟶ wreath p Y) (he : WreathMarked p q e) :
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ pullback.snd p (family Y).hom ≫ postcompose inputNerveMap.{u} q ≫ Φ = nerveEdge f ∧
        FinitePointed.IsInert f := by
  let g := e ≫ pullback.snd p (family Y).hom
  let g' := g ≫ postcompose inputNerveMap.{u} q
  have hbase : g' ≫ (family FinitePointed.nerve.{u}).hom = g ≫ (family Y).hom := by
    rw [Category.assoc, postcompose_hom]
  obtain ⟨A, D, f, hf⟩ := exists_nerveEdge_eq
    (g' ≫ (sequenceNerveIso FinitePointed.{u}).inv)
  have he' : nerveEdge f ≫ (sequenceNerveIso FinitePointed.{u}).hom = g' := by
    rw [hf, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hArrow : SequenceArrow f g' := he' ▸ comparison_arrow f
  have hinert : FinitePointed.IsInert f.1 := by
    obtain ⟨M, N, α, hα, hα'⟩ := he.1.1
    apply inert_of_nerveEdge_eq _ hα'
    calc
      nerveEdge α = (e ≫ pullback.fst p (family Y).hom) ≫ p := hα.symm
      _ = g ≫ (family Y).hom := by
        rw [Category.assoc, pullback.condition]
        rfl
      _ = g' ≫ (family FinitePointed.nerve.{u}).hom := hbase.symm
      _ = nerveEdge f.1 := hArrow.1
  have hcomp : ∀ i j h, FinitePointed.IsInert (f.2 i j h) := by
    intro i j h
    let w : @Quiver.Hom ChosenInput.{u} inferInstance ⟨A.1, i⟩ ⟨D.1, j⟩ := ⟨f.1, h⟩
    have comm : nerveEdge w ≫ inputNerveMap.{u} = 𝟙 _ ≫ (g ≫ (family Y).hom) := by
      rw [Category.id_comp, ← hbase, hArrow.1]
      exact nerveEdge_map ChosenInput.projection w
    have comm' : nerveEdge w ≫ inputNerveMap.{u} = 𝟙 _ ≫ (g' ≫ (family FinitePointed.nerve.{u}).hom) := by
      rw [hbase]
      exact comm
    let t := pullback.lift _ _ comm
    let t' := pullback.lift _ _ comm'
    have ht' := hArrow.2.2.2 i j h t' (pullback.lift_snd _ _ comm') (pullback.lift_fst _ _ comm')
    let b : Over.mk (g ≫ (family Y).hom) ⟶ family Y := Over.homMk g rfl
    let c := b ≫ postcomposeOver inputNerveMap.{u} q
    have htranspose :
        t' ≫ simplexTranspose inputNerveMap.{u} g' =
          t ≫ (simplexTranspose inputNerveMap.{u} g ≫ q) := by
      exact (simplexTranspose_comp_eq c t' t
        ((pullback.lift_fst _ _ comm').trans (pullback.lift_fst _ _ comm).symm)
        ((pullback.lift_snd _ _ comm').trans (pullback.lift_snd _ _ comm).symm)).trans
        (congrArg (t ≫ ·) (transposeEquiv_postcompose inputNerveMap.{u} _ b q))
    obtain ⟨M, N, β, hβ, hβ'⟩ := (he.2 t (pullback.lift_snd _ _ comm)).1
    apply inert_of_nerveEdge_eq _ hβ'
    rw [← hβ, Category.assoc, ← htranspose, ht']
  obtain ⟨l, hl, hl'⟩ := hΦ.2 A D f g' hArrow
  refine ⟨total A, total D, l, ?_, inert_flatten f l hinert hcomp hl'⟩
  simpa only [g', g, Category.assoc] using hl

private theorem wreathProductConstruction_of_family
    (hfamily : ∀ (Y : SSet.{u}) [Y.Quasicategory], (family Y).left.Quasicategory) :
    HASpec.wreathProductConstruction.{u} := by
  unfold HASpec.wreathProductConstruction
  constructor
  · intro J _
    exact ⟨sequenceCategory, fun _ _ ↦ Equiv.refl _, sequenceNerveIso J,
      comparison_vertex, fun _ _ f ↦ comparison_arrow f⟩
  constructor
  · exact ⟨flatten, flatten_rule⟩
  · intro Φ hΦ X Y _ _ p q _ _
    exact ⟨wreath_quasicategory p (hfamily Y), wreath_marking p q Φ hΦ⟩

/-- Higher Algebra, Construction 2.4.4.1. The nerve comparison, lexicographic projection,
and preservation of the inert marking for the wreath product. -/
public theorem wreathProductConstruction : HASpec.wreathProductConstruction.{u} :=
  wreathProductConstruction_of_family fun _ _ ↦
    HigherAlgebra.Operad.CoproductDiagrams.quasicategory_family

end HABook
