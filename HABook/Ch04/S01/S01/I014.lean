module

public import HASpec.Ch04.S01.S01.I014
import HigherAlgebra.Operad.Associative
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.OperadFibration
import HigherAlgebra.Quasicategory.EdgeTransport
import LeanFormalizations.Quasicategories.CocartesianComposition
import Mathlib.CategoryTheory.IsoCat

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianFibration innerFibration_nerve_iff_quasicategory
  isCocartesianFibration_iff_exists_isCocartesianEdge isCocartesianFibration_iff_shared
  isCocartesianEdge_iff_hasLift_firstOuterHorn isCocartesianFibration_of_isPullback)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (firstOuterHornInitialEdge firstOuterHornInitialEdge_ι
  cocartesianFibrations_of_isIso)
open scoped Simplicial

universe u

namespace HABook

/-- CoCartesian lifts descend across a base map that lifts edges and
simplices with a prescribed first edge. -/
private theorem cocartesianFibration_of_orderedLifts {A S C : SSet.{u}}
    {q : A ⟶ S} {p : C ⟶ S} [InnerFibration p]
    (edges : Function.Surjective (fun (e : (Δ[1] : SSet.{u}) ⟶ A) ↦ e ≫ q))
    (simplices : ∀ (n : ℕ) (c : (Δ[0 + n + 2] : SSet.{u}) ⟶ S)
      (g : (Δ[1] : SSet.{u}) ⟶ A),
      g ≫ q = firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫ c →
      ∃ b : (Δ[0 + n + 2] : SSet.{u}) ⟶ A, b ≫ q = c ∧
        firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫ b = g)
    (hp : IsCocartesianFibration (pullback.fst q p)) : IsCocartesianFibration p := by
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge p).2 ⟨inferInstance, ?_⟩
  intro f x hx
  obtain ⟨g, rfl⟩ := edges f
  let source := stdSimplex.δ (1 : Fin 2) ≫ g
  have hsource : source ≫ q = x ≫ p := (Category.assoc _ _ _).trans hx.symm
  let x' := pullback.lift source x hsource
  obtain ⟨e', he₀, heq, he'⟩ :=
    (isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp |>.2 g x'
      (pullback.lift_fst _ _ _)
  let e := e' ≫ pullback.snd q p
  have he : e ≫ p = g ≫ q := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, heq]
  refine ⟨e, by rw [← Category.assoc, he₀, pullback.lift_snd], he, ?_⟩
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn p e).2
  intro n d c sq hed
  let ι := (horn (0 + n + 2) 0).ι
  obtain ⟨b, hb, hb₀⟩ := simplices n c g (by
    rw [← he, ← sq.w, ← Category.assoc, hed, Category.assoc])
  let d' := pullback.lift (ι ≫ b) d (by rw [Category.assoc, hb, sq.w])
  have sq' : CommSq d' ι (pullback.fst q p) b := ⟨pullback.lift_fst _ _ _⟩
  have hd' : firstOuterHornInitialEdge n ≫ d' = e' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, heq]
      exact hb₀
    · rw [Category.assoc, pullback.lift_snd, hed]
  obtain ⟨lift⟩ :=
    ((isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 he' n sq' hd').exists_lift
  refine CommSq.HasLift.mk' ⟨lift.l ≫ pullback.snd q p, ?_, ?_⟩
  · rw [← Category.assoc, lift.fac_left, pullback.lift_snd]
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, lift.fac_right, hb]

section NerveLifts

variable {E B : Type u} [SmallCategory E] [SmallCategory B] (F : E ⥤ B)

/-- A choice of lifts for the consecutive arrows gives a lift of the nerve simplex. -/
private theorem liftNerveChain {n : ℕ} (σ : ComposableArrows B n)
    (obj : Fin (n + 1) → E) (hobj : ∀ i, F.obj (obj i) = σ.obj i)
    (arrows : ∀ i : Fin n, obj i.castSucc ⟶ obj i.succ)
    (harrows : ∀ i : Fin n, F.map (arrows i) =
      eqToHom (hobj i.castSucc) ≫ σ.map' i.val (i.val + 1) ≫ eqToHom (hobj i.succ).symm) :
    ComposableArrows.mkOfObjOfMapSucc obj arrows ⋙ F = σ := by
  refine ComposableArrows.ext hobj fun i hi ↦ ?_
  change F.map ((ComposableArrows.mkOfObjOfMapSucc obj arrows).map' i (i + 1)) = _
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ obj arrows i hi]
  exact harrows ⟨i, hi⟩

/-- The restriction of a chain to its first consecutive arrow. -/
private theorem firstEdge_nerve {n : ℕ} (σ : ComposableArrows E (0 + n + 2)) :
    SSet.yonedaEquiv
      (firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫
        (SSet.yonedaEquiv.symm σ : Δ[0 + n + 2] ⟶ nerve E)) =
      σ.arrow 0 (by omega) := by
  rw [← Category.assoc, firstOuterHornInitialEdge_ι, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  refine (SSet.yonedaEquiv_symm_app_objEquiv_symm (X := nerve E) σ _).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (Category.id_comp _).symm.trans
    (congrArg (fun k ↦ _ ≫ k) (Category.comp_id _).symm)

private theorem exists_nerveMap_lift_edge (hobj : Function.Surjective F.obj)
    (hmap : ∀ X Y : E, Function.Surjective (F.map : (X ⟶ Y) → _))
    (f : (Δ[1] : SSet.{u}) ⟶ nerve B) : ∃ g : (Δ[1] : SSet.{u}) ⟶ nerve E, g ≫ nerveMap F = f := by
  obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  obtain ⟨X, Y, h, rfl⟩ := ComposableArrows.mk₁_surjective σ
  obtain ⟨X', rfl⟩ := hobj X
  obtain ⟨Y', rfl⟩ := hobj Y
  obtain ⟨g, rfl⟩ := hmap X' Y' h
  exact ⟨SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g), by
    exact (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₁ g : (nerve E) _⦋1⦌)
      (nerveMap F)).trans (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ F g))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Lift the first arrow as prescribed and choose lifts of all later arrows. -/
private theorem exists_nerveMap_lift_first (hobj : Function.Bijective F.obj)
    (hmap : ∀ X Y : E, Function.Surjective (F.map : (X ⟶ Y) → _)) (n : ℕ)
    (c : (Δ[0 + n + 2] : SSet.{u}) ⟶ nerve B) (g : (Δ[1] : SSet.{u}) ⟶ nerve E)
    (hg : g ≫ nerveMap F = firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫ c) :
    ∃ b : (Δ[0 + n + 2] : SSet.{u}) ⟶ nerve E, b ≫ nerveMap F = c ∧
      firstOuterHornInitialEdge n ≫ (horn (0 + n + 2) 0).ι ≫ b = g := by
  classical
  obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.symm.surjective c
  obtain ⟨τ, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective τ
  change ComposableArrows B (0 + n + 2) at σ
  have hfirst : ComposableArrows.mk₁ (F.map f) = σ.arrow 0 (by omega) := by
    have w := (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₁ f : (nerve E) _⦋1⦌)
      (nerveMap F)).trans (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ F f))
    exact SSet.yonedaEquiv.symm.injective
      (w.symm.trans (hg.trans (SSet.yonedaEquiv.symm_apply_eq.mpr (firstEdge_nerve σ).symm).symm))
  let obj (i : Fin (0 + n + 2 + 1)) := (hobj.2 (σ.obj i)).choose
  have h (i) : F.obj (obj i) = σ.obj i := (hobj.2 (σ.obj i)).choose_spec
  have hX : obj 0 = X := hobj.1 ((h 0).trans (Functor.congr_obj hfirst 0).symm)
  have hY : obj 1 = Y := hobj.1 ((h 1).trans (Functor.congr_obj hfirst 1).symm)
  let first : obj (0 : Fin (0 + n + 2)).castSucc ⟶ obj (0 : Fin (0 + n + 2)).succ :=
    eqToHom hX ≫ f ≫ eqToHom hY.symm
  let baseArrow (i : Fin (0 + n + 2)) : F.obj (obj i.castSucc) ⟶ F.obj (obj i.succ) :=
    eqToHom (h i.castSucc) ≫ σ.map' i.val (i.val + 1) ≫ eqToHom (h i.succ).symm
  have hFirst : F.map first = baseArrow 0 := by
    have w := Functor.congr_hom hfirst.symm (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    change σ.map' 0 1 = eqToHom _ ≫ F.map f ≫ eqToHom _ at w
    change F.map first = eqToHom (h 0) ≫ σ.map' 0 1 ≫ eqToHom (h 1).symm
    rw [w]
    simp [first, Functor.map_comp, eqToHom_map, Category.assoc]
  let arrows := Function.update (fun i ↦ (hmap _ _ (baseArrow i)).choose) 0 first
  have harrows (i) : F.map (arrows i) = baseArrow i := by
    by_cases hi : i = 0
    · subst i
      simpa [arrows] using hFirst
    · simpa [arrows, Function.update_of_ne hi] using (hmap _ _ (baseArrow i)).choose_spec
  let b := ComposableArrows.mkOfObjOfMapSucc obj arrows
  refine ⟨SSet.yonedaEquiv.symm b, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_symm_comp (b : (nerve E) _⦋0 + n + 2⦌) (nerveMap F)).trans
      (congrArg SSet.yonedaEquiv.symm (liftNerveChain F σ obj h arrows harrows))
  · apply SSet.yonedaEquiv.injective
    refine (firstEdge_nerve b).trans ?_
    refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    change (ComposableArrows.mkOfObjOfMapSucc obj arrows).arrow 0 (by omega) =
      ComposableArrows.mk₁ f
    rw [ComposableArrows.mkOfObjOfMapSucc_arrow obj arrows 0 (by omega)]
    apply ComposableArrows.ext₁ hX hY
    change arrows 0 = eqToHom hX ≫ f ≫ eqToHom hY.symm
    exact Function.update_self ..

end NerveLifts

/-- Changing the source by an isomorphism preserves the infinity-operad conditions:
the isomorphism is coCartesian and all its strict fibers are terminal. -/
private theorem infinityOperad_comp_iso {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    (i : X ⟶ O) [IsIso i] {r : O ⟶ FinitePointed.nerve.{u}} (hr : Operad.IsInfinityOperad r) :
    Operad.IsInfinityOperad (i ≫ r) := by
  have hi := (isCocartesianFibration_iff_shared i).2 (cocartesianFibrations_of_isIso i)
  have fiberTerminal (v : O _⦋0⦌) : IsTerminal (strictFiber i v) :=
    stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd i (SSet.const v))).symm
  refine hr.comp_of_categoricalEquivalences hi fun N y hy ↦ ?_
  obtain ⟨z, g, -, hg⟩ := hr.1.exists_isDirectSum hy
  choose F H h using fun j ↦ Quasicategory.exists_isEdgeTransport hi (g j)
  refine ⟨z, g, F, hg, fun j ↦ ⟨H j, h j⟩, ?_⟩
  have productTerminal : IsTerminal (∏ᶜ fun j ↦ strictFiber i (z j)) :=
    IsTerminal.ofUniqueHom (fun T ↦ Pi.lift fun j ↦ (fiberTerminal (z j)).from T)
      fun _ f ↦ Pi.hom_ext _ _ fun j ↦ (fiberTerminal (z j)).hom_ext _ _
  let _ : IsIso (Pi.lift F) := isIso_of_isTerminal (fiberTerminal y) productTerminal _
  exact MorphismProperty.of_isIso categoricalEquivalences _

private theorem isIso_nerveMap_of_isIso {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) [F.IsIso] : IsIso (nerveMap F) := by
  let i := F.asIsomorphism
  refine ⟨nerveMap i.inverse, ?_, ?_⟩
  · change nerveMap (i.functor ⋙ i.inverse) = _
    rw [← i.unit_eq]
    rfl
  · change nerveMap (i.inverse ⋙ i.functor) = _
    rw [i.counit_eq]
    rfl

set_option maxHeartbeats 800000 in
/-- HA 4.1.1.14. The associative pullback detects whether the given infinity-operad
is symmetric monoidal. -/
public theorem symmetricMonoidalOfPullbackToAssoc :
    HASpec.symmetricMonoidalOfPullbackToAssoc.{u} := by
  classical
  unfold HASpec.symmetricMonoidalOfPullbackToAssoc
  intro IsLinOrd LinOrd fiber compRel hasLift compLinOrd AssocObj toFP assocCat assocProj AssocNerve
    assocMap inert ρ isInfinityOperad isOperadCocartesianFibration C instC p hp P p'
  let ofFP (S : FinitePointed.{u}) : AssocObj := ⟨S.arity⟩
  have projObjects : Function.Bijective assocProj.obj :=
    ⟨fun a b h ↦ ULift.down_injective (congrArg FinitePointed.arity h), fun S ↦ ⟨ofFP S, by cases S; rfl⟩⟩
  have projArrows (S T : AssocObj) : Function.Surjective (assocProj.map : (S ⟶ T) → _) := by
    intro f
    exact ⟨⟨f, fun j ↦ ⟨fun a b ↦ a.1.down ≤ b.1.down, fun _ ↦ le_rfl,
      fun _ _ _ ↦ le_trans, fun a b h h' ↦ Subtype.ext (ULift.down_injective (le_antisymm h h')),
      fun a b ↦ le_total a.1.down b.1.down⟩⟩, rfl⟩
  let extend {S T : AssocObj} (f : S ⟶ T) (a b : ULift.{u} (Fin (toFP S).arity)) : Prop :=
    ∃ (j : ULift.{u} (Fin (toFP T).arity)) (ha : f.1.toFun (some a) = some j)
      (hb : f.1.toFun (some b) = some j), (f.2 j).1 ⟨a, ha⟩ ⟨b, hb⟩
  have extend_iff {S T : AssocObj} (f : S ⟶ T) {j : ULift.{u} (Fin (toFP T).arity)}
      (a b : fiber f.1 j) : extend f a.1 b.1 ↔ (f.2 j).1 a b := by
    constructor
    · rintro ⟨k, ha, hb, h⟩
      obtain rfl : k = j := Option.some.inj (ha.symm.trans a.2)
      exact h
    · exact fun h ↦ ⟨j, a.2, b.2, h⟩
  have extend_order {S T : AssocObj} (f : S ⟶ T) :
      FinitePointed.IsFiberwiseOrder f.1 (extend f) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro a b ⟨j, ha, hb, _⟩
      exact ⟨j, ha, hb⟩
    · intro a j ha
      exact ⟨j, ha, ha, (f.2 j).2.1 _⟩
    · rintro a b c ⟨j, ha, hb, h⟩ ⟨k, hb', hc, h'⟩
      have hk : k = j := Option.some.inj (hb'.symm.trans hb)
      subst k
      exact ⟨j, ha, hc, (f.2 j).2.2.1 _ _ _ h h'⟩
    · rintro a b ⟨j, ha, hb, h⟩ ⟨k, hb', ha', h'⟩
      have hk : k = j := Option.some.inj (hb'.symm.trans hb)
      subst k
      exact congrArg Subtype.val ((f.2 j).2.2.2.1 _ _ h h')
    · intro a b j ha hb
      exact ((f.2 j).2.2.2.2 ⟨a, ha⟩ ⟨b, hb⟩).imp
        (fun h ↦ ⟨j, ha, hb, h⟩) (fun h ↦ ⟨j, hb, ha, h⟩)
  let toLib {S T : AssocObj} (f : S ⟶ T) :
      AssociativeOperators.of (toFP S) ⟶ AssociativeOperators.of (toFP T) :=
    ⟨(f.1, extend f), extend_order f⟩
  have libExt {S T : AssocObj}
      {f g : AssociativeOperators.of (toFP S) ⟶ AssociativeOperators.of (toFP T)}
      (h : f.1.1 = g.1.1) (rel : ∀ a b, f.1.2 a b ↔ g.1.2 a b) : f = g :=
    Subtype.ext (Prod.ext h (funext fun a ↦ funext fun b ↦ propext (rel a b)))
  let F : AssocObj ⥤ AssociativeOperators.{u} :=
    { obj S := AssociativeOperators.of (toFP S)
      map f := toLib f
      map_id S := by
        refine libExt (f := toLib (𝟙 S)) (g := 𝟙 _) rfl fun a b ↦ ?_
        change extend (𝟙 S) a b ↔ a = b
        constructor
        · rintro ⟨j, ha, hb, _⟩
          exact Option.some.inj (ha.trans hb.symm)
        · intro hab
          subst b
          exact ⟨a, rfl, rfl, trivial⟩
      map_comp {S T U} f g := by
        refine libExt (f := toLib (f ≫ g)) (g := toLib f ≫ toLib g) rfl fun a b ↦ ?_
        change extend (f ≫ g) a b ↔ ∃ i j, f.1.toFun (some a) = some i ∧
          f.1.toFun (some b) = some j ∧ extend g i j ∧ (i = j → extend f a b)
        constructor
        · rintro ⟨k, ha, hb, h⟩
          obtain ⟨i, hi⟩ := hasLift f.1 g.1 ⟨a, ha⟩
          obtain ⟨j, hj⟩ := hasLift f.1 g.1 ⟨b, hb⟩
          obtain ⟨ho, hinner⟩ := h i j hi hj
          refine ⟨i.1, j.1, hi, hj, ⟨k, i.2, j.2, ho⟩, fun hij ↦ ?_⟩
          have hEq : j = i := Subtype.ext hij.symm
          subst j
          exact ⟨i.1, hi, hj, hinner rfl⟩
        · rintro ⟨i, j, hi, hj, ⟨k, hki, hkj, ho⟩, hinner⟩
          refine ⟨k, (congrArg g.1.toFun hi).trans hki,
            (congrArg g.1.toFun hj).trans hkj, fun i' j' hi' hj' ↦ ?_⟩
          obtain rfl : i' = (⟨i, hki⟩ : fiber g.1 k) :=
            Subtype.ext (Option.some.inj (hi'.symm.trans hi))
          obtain rfl : j' = (⟨j, hkj⟩ : fiber g.1 k) :=
            Subtype.ext (Option.some.inj (hj'.symm.trans hj))
          refine ⟨ho, fun hij ↦ ?_⟩
          obtain rfl : i = j := congrArg Subtype.val hij
          exact (extend_iff f ⟨a, hi⟩ ⟨b, hj⟩).1 (hinner rfl) }
  have Fobj : Function.Bijective F.obj := by
    refine ⟨fun _ _ h ↦ projObjects.1 (congrArg Sigma.fst h), ?_⟩
    rintro ⟨⟨n⟩, color⟩
    exact ⟨⟨n⟩, Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))⟩
  have FmapInjective (S T : AssocObj) :
      Function.Injective (F.map : (S ⟶ T) → _) := by
    intro x y h
    change (Σ f : toFP S ⟶ toFP T, ∀ j, LinOrd (fiber f j)) at x y
    rcases x with ⟨f, r⟩
    rcases y with ⟨g, s⟩
    have hfg : f = g := congrArg (fun k ↦ k.1.1) h
    subst g
    refine congrArg (Sigma.mk f) (funext fun j ↦ Subtype.ext ?_)
    funext a b
    apply propext
    have hrel : extend (⟨f, r⟩ : S ⟶ T) a.1 b.1 ↔ extend (⟨f, s⟩ : S ⟶ T) a.1 b.1 :=
      Iff.of_eq (congrArg (fun k ↦ k.1.2 a.1 b.1) h)
    exact (extend_iff (⟨f, r⟩ : S ⟶ T) a b).symm.trans
      (hrel.trans (extend_iff (⟨f, s⟩ : S ⟶ T) a b))
  have FmapSurjective (S T : AssocObj) :
      Function.Surjective (F.map : (S ⟶ T) → _) := by
    intro g
    let f : S ⟶ T := ⟨g.1.1, fun j ↦ ⟨fun a b ↦ g.1.2 a.1 b.1,
      fun a ↦ g.2.2.1 _ _ a.2, fun a b c ↦ g.2.2.2.1 a.1 b.1 c.1,
      fun a b h h' ↦ Subtype.ext (g.2.2.2.2.1 _ _ h h'),
      fun a b ↦ g.2.2.2.2.2 a.1 b.1 j a.2 b.2⟩⟩
    refine ⟨f, libExt (f := toLib f) (g := g) rfl fun a b ↦ ?_⟩
    change extend f a b ↔ g.1.2 a b
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, _, h⟩
      exact h
    · intro h
      obtain ⟨j, ha, hb⟩ := g.2.1 a b h
      exact ⟨j, ha, hb, h⟩
  have hproj : nerveMap F ≫ nerveMap AssociativeOperators.projection = assocMap := by
    change nerveMap (F ⋙ AssociativeOperators.projection) = nerveMap assocProj
    rfl
  let _ : F.IsIso := ⟨⟨fun h ↦ FmapInjective _ _ h⟩, ⟨FmapSurjective _ _⟩, Fobj⟩
  let _ : IsIso (nerveMap F) := isIso_nerveMap_of_isIso F
  have hAssoc : Operad.IsInfinityOperad assocMap :=
    hproj ▸ infinityOperad_comp_iso (nerveMap F) Operad.isInfinityOperad_associative
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 instC
  have sq : IsPullback (pullback.snd assocMap p) p' p assocMap :=
    (IsPullback.of_hasPullback assocMap p).flip
  have : InnerFibration p' := (innerFibration_iff p').2
    (innerFibrations.of_isPullback sq (mem_innerFibrations p))
  let hP : P.Quasicategory := quasicategory_of_innerFibration p'
  refine ⟨hP, ?_⟩
  change (IsCocartesianFibration p ∧ Operad.IsInfinityOperad (p ≫ 𝟙 _)) ↔
    (IsCocartesianFibration p' ∧ Operad.IsInfinityOperad (p' ≫ assocMap))
  refine ⟨fun h ↦ ⟨isCocartesianFibration_of_isPullback sq h.1, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · exact Operad.IsInfinityOperad.of_isPullback sq hAssoc Operad.isInfinityOperad_id
      (Operad.isOperadMap_structureMap assocMap) h.1 h.2
  · exact cocartesianFibration_of_orderedLifts
      (exists_nerveMap_lift_edge assocProj projObjects.2 projArrows)
      (exists_nerveMap_lift_first assocProj projObjects projArrows) h.1
  · exact (Category.comp_id p).symm ▸ hp

end HABook
