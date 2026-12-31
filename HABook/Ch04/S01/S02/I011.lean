module

public import HASpec.Ch04.S01.S02.I011
import HASpec.Ch04.S08.S04.I010
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Operad.InfinityOperad
import HigherToposTheory.Chapter2.NerveSimplices
import LeanFormalizations.Quasicategories.HomotopyPullbackComparison
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import HigherToposTheory.Chapter3.OrdinaryIsofibration
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

open CategoryTheory HigherAlgebra HigherToposTheory Opposite SSet
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HABook

section Replacement

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)

/-- Replete replacement of the functor, with arrows determined by their simplex component. -/
private structure Replacement where
  source : C
  target : D
  label : F.obj source ≅ target

private instance : SmallCategory (Replacement F) where
  Hom a b := a.source ⟶ b.source
  id a := 𝟙 a.source
  comp f g := CategoryStruct.comp (obj := C) f g
  id_comp f := Category.id_comp (obj := C) f
  comp_id f := Category.comp_id (obj := C) f
  assoc f g h := Category.assoc (obj := C) f g h

private def replacementInclusion : C ⥤ Replacement F where
  obj x := ⟨x, F.obj x, Iso.refl _⟩
  map f := f

private def replacementProjection : Replacement F ⥤ D where
  obj x := x.target
  map {x y} f := x.label.inv ≫ F.map f ≫ y.label.hom
  map_id x := by
    change x.label.inv ≫ F.map (𝟙 x.source) ≫ x.label.hom = _
    simp
  map_comp {x y z} f g := by
    change x.label.inv ≫ F.map (CategoryStruct.comp (obj := C) f g) ≫ z.label.hom =
      (x.label.inv ≫ F.map f ≫ y.label.hom) ≫ (y.label.inv ≫ F.map g ≫ z.label.hom)
    simp

private theorem replacementInclusion_comp_projection :
    replacementInclusion F ⋙ replacementProjection F = F := by
  refine CategoryTheory.Functor.ext (F := replacementInclusion F ⋙ replacementProjection F)
    (G := F) (fun _ ↦ rfl) ?_
  intro x y f
  change (𝟙 (F.obj x) ≫ F.map f ≫ 𝟙 (F.obj y)) =
    (𝟙 (F.obj x) ≫ F.map f ≫ 𝟙 (F.obj y))
  rfl

private def replacementForget : Replacement F ⥤ C where
  obj x := x.source
  map f := f

private def replacementEquivalence : C ≌ Replacement F where
  functor := replacementInclusion F
  inverse := replacementForget F
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun x ↦
    { hom := 𝟙 x.source
      inv := 𝟙 x.source
      hom_inv_id := Category.id_comp _
      inv_hom_id := Category.id_comp _ }) (by
    intro x y f
    change f ≫ 𝟙 y.source = 𝟙 x.source ≫ f
    exact (Category.comp_id (obj := C) f).trans (Category.id_comp (obj := C) f).symm)
  functor_unitIso_comp x := Category.id_comp (𝟙 x)

private theorem replacementInclusion_nerveEquivalence :
    IsCategoricalEquivalence (nerveMap (replacementInclusion F)) := by
  let : (replacementInclusion F).IsEquivalence := (replacementEquivalence F).isEquivalence_functor
  exact IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_nerveMap (replacementInclusion F))

private def replacementIso (x : Replacement F) {y : D} (e : x.target ≅ y) :
    x ≅ (⟨x.source, y, x.label ≪≫ e⟩ : Replacement F) where
  hom := 𝟙 x.source
  inv := 𝟙 x.source
  hom_inv_id := Category.id_comp _
  inv_hom_id := Category.id_comp _

private theorem replacementProjection_iso : OrdinaryCat.IsIsofibration (replacementProjection F) := by
  intro x y e
  change x.target ≅ y at e
  refine ⟨⟨x.source, y, x.label ≪≫ e⟩, rfl, replacementIso F x e, ?_⟩
  change (x.label.inv ≫ F.map (𝟙 x.source) ≫ x.label.hom ≫ e.hom) ≫ 𝟙 y = e.hom
  simp

private theorem nerveEdge_invStruct_iff {E : Type u} [SmallCategory E] {x y : E}
    (f : x ⟶ y) : Nonempty (nerve.edgeMk f).InvStruct ↔ IsIso f := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨g, hg⟩ := nerve.edgeMk_surjective i.inv
    have h₁ : Nonempty ((nerve.edgeMk f).CompStruct (nerve.edgeMk g) (nerve.edgeMk (𝟙 x))) := by
      rw [hg, nerve.edgeMk_id]
      exact ⟨i.homInvId⟩
    have h₂ : Nonempty ((nerve.edgeMk g).CompStruct (nerve.edgeMk f) (nerve.edgeMk (𝟙 y))) := by
      rw [hg, nerve.edgeMk_id]
      exact ⟨i.invHomId⟩
    exact ⟨g, (nerve.nonempty_compStruct_iff _ _ _).1 h₁,
      (nerve.nonempty_compStruct_iff _ _ _).1 h₂⟩
  · intro hf
    exact ⟨{ inv := nerve.edgeMk (inv f)
             homInvId := by
               rw [← nerve.edgeMk_id]
               exact ((nerve.nonempty_compStruct_iff _ _ _).2 (by simp)).some
             invHomId := by
               rw [← nerve.edgeMk_id]
               exact ((nerve.nonempty_compStruct_iff _ _ _).2 (by simp)).some }⟩

private theorem replacementProjection_nerveFibration :
    IsCategoricalFibration (nerveMap (replacementProjection F)) := by
  apply IsCategoricalFibration.of_categoricalFibrations
  apply (categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).2
  refine ⟨innerFibration_nerveMap _, ?_⟩
  intro a e ha he
  obtain ⟨x, rfl⟩ := NerveSimplices.point_surjective a
  obtain ⟨v, w, f, rfl⟩ := NerveSimplices.edge_exists e
  rw [NerveSimplices.edge_source, NerveSimplices.point_map] at ha
  have hv := NerveSimplices.point_injective ha
  subst v
  have he' : Nonempty (nerve.edgeMk f).InvStruct := by
    obtain ⟨i⟩ := he
    exact ⟨i.ofEq (Equiv.apply_symm_apply _ _)⟩
  let : IsIso f := (nerveEdge_invStruct_iff f).1 he'
  obtain ⟨y, hy, i, hi⟩ := replacementProjection_iso F x w (asIso f)
  subst w
  simp only [eqToHom_refl, Category.comp_id] at hi
  refine ⟨NerveSimplices.edge i.hom, NerveSimplices.edge_source _, ?_, ?_⟩
  · rw [NerveSimplices.edge_map, hi]
    rfl
  · obtain ⟨j⟩ := (nerveEdge_invStruct_iff i.hom).2 inferInstance
    exact ⟨j.ofEq (Equiv.apply_symm_apply _ _).symm⟩

end Replacement

section Local

open Limits NerveSimplices

/-- In the pullback of an ordinary nerve over an edge, a singleton target fiber and
a unique arrow over the given edge give the locally coCartesian universal property. -/
private theorem nerveLocallyCocartesian_of_unique
    {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    {a b : C} (f : a ⟶ b)
    (hObj : ∀ x, F.obj x = F.obj b → x = b)
    (hEnd : ∀ k : b ⟶ b, F.map k = 𝟙 _ → k = 𝟙 b)
    (hHom : ∀ g : a ⟶ b, F.map g = F.map f → g = f) :
    IsLocallyCocartesianEdge (nerveMap F) (edge f) := by
  let e := edge f
  let J := stdSimplex.isoNerve.{u} 1
  let G : ULift.{u} (Fin 2) ⥤ D :=
    ULift.orderIso.monotone.functor ⋙ ComposableArrows.mk₁ (F.map f)
  let Q := pullback F.toCatHom G.toCatHom
  let L : Q ⥤ C := (pullback.fst F.toCatHom G.toCatHom).toFunctor
  let R : Q ⥤ ULift.{u} (Fin 2) := (pullback.snd F.toCatHom G.toCatHom).toFunctor
  have Qpb := IsPullback.of_hasPullback F.toCatHom G.toCatHom
  have NPb : IsPullback (nerveMap L) (nerveMap R) (nerveMap F) (nerveMap G) :=
    Qpb.map nerveFunctor
  have hG : J.hom ≫ nerveMap G = e ≫ nerveMap F := by
    rw [edge_map F f]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    change ((yonedaEquiv J.hom : ComposableArrows (ULift.{u} (Fin 2)) 1) ⋙ G) =
      yonedaEquiv (edge (F.map f))
    rw [show yonedaEquiv (edge (F.map f)) = ComposableArrows.mk₁ (F.map f) by
      exact Equiv.apply_symm_apply _ _]
    apply ComposableArrows.ext₁ rfl rfl
    change F.map f = 𝟙 _ ≫ F.map f ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  have P : IsPullback (nerveMap L) (nerveMap R ≫ J.inv) (nerveMap F) (e ≫ nerveMap F) := by
    refine NPb.of_iso (Iso.refl _) (Iso.refl _) J.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · rw [← hG]
      simp
  let I := P.isoPullback
  let t := locallyCartesianEdgeLift (nerveMap F) e ≫ I.inv
  have hL : t ≫ nerveMap L = e := by
    change (locallyCartesianEdgeLift (nerveMap F) e ≫ I.inv) ≫ nerveMap L = e
    rw [Category.assoc, ← P.isoPullback_hom_fst, Iso.inv_hom_id_assoc, pullback.lift_fst]
  have hR : t ≫ nerveMap R = J.hom := by
    apply (cancel_mono J.inv).1
    change ((locallyCartesianEdgeLift (nerveMap F) e ≫ I.inv) ≫ nerveMap R) ≫ J.inv = _
    rw [Category.assoc, Category.assoc, ← P.isoPullback_hom_snd,
      Iso.inv_hom_id_assoc, pullback.lift_snd, Iso.hom_inv_id]
  have transport : IsPullback I.inv (pullback.snd (nerveMap F) (e ≫ nerveMap F))
      (nerveMap R) J.hom := by
    apply IsPullback.of_horiz_isIso
    constructor
    apply (cancel_mono J.inv).1
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← P.isoPullback_hom_snd, Iso.inv_hom_id_assoc]
  apply isCocartesianEdge_of_isPullback transport
  change IsCocartesianEdge (nerveMap R) t
  obtain ⟨x, y, φ, ht⟩ := edge_exists t
  rw [← ht] at hL hR ⊢
  have hφ : Arrow.mk (L.map φ) = Arrow.mk f :=
    arrow_eq_of_edge_eq ((edge_map L φ).symm.trans hL)
  have hy : L.obj y = b := congrArg Arrow.right hφ
  have homUnique {a' b' : C} (g₁ g₂ : a' ⟶ b')
      (hg₁ : Arrow.mk g₁ = Arrow.mk f)
      (hg₂ : F.map g₂ = F.map g₁) : g₂ = g₁ := by
    have ha' : a' = a := congrArg Arrow.left hg₁
    have hb' : b' = b := congrArg Arrow.right hg₁
    subst a'
    subst b'
    rw [(Arrow.mk_inj _ _).1 hg₁] at hg₂ ⊢
    exact hHom _ hg₂
  have endUnique {b' : C} (hb' : b' = b) (g : b' ⟶ b')
      (hg : F.map g = 𝟙 _) : g = 𝟙 b' := by
    subst b'
    exact hEnd _ hg
  have hy' : (R.obj y).down = 1 := by
    have he := (edge_map R φ).symm.trans hR
    have hv := congrArg
      (fun k : (Δ[1] : SSet.{u}) ⟶ nerve (ULift.{u} (Fin 2)) ↦
        ((yonedaEquiv k).obj 1).down) he
    have he' : yonedaEquiv (edge (R.map φ)) = ComposableArrows.mk₁ (R.map φ) :=
      Equiv.apply_symm_apply _ _
    rw [he'] at hv
    exact hv
  have hw : L ⋙ F = R ⋙ G := congrArg Cat.Hom.toFunctor Qpb.w
  have hStrong : R.IsStronglyCocartesian (R.map φ) φ := by
    constructor
    intro z g ψ hψ
    have hzR : R.obj z = R.obj y := by
      apply ULift.ext
      have h : (R.obj y).down ≤ (R.obj z).down :=
        show R.obj y ≤ R.obj z from leOfHom g
      rw [hy'] at h ⊢
      exact Fin.le_antisymm (Fin.le_last _) h
    have hzL : L.obj z = L.obj y :=
      (hObj _ ((CategoryTheory.Functor.congr_obj hw z).trans
        ((congrArg G.obj hzR).trans ((CategoryTheory.Functor.congr_obj hw y).symm.trans
          (congrArg F.obj hy))))).trans hy.symm
    have hz : z = y := Types.ext_of_isPullback (Qpb.map Cat.objects) hzL hzR
    subst z
    have hg : g = 𝟙 _ := Subsingleton.elim _ _
    subst g
    have hRψ : R.map ψ = R.map φ := by
      simpa using (IsHomLift.eq_of_isHomLift R (R.map φ ≫ 𝟙 _) ψ).symm
    have hFψ : F.map (L.map ψ) = F.map (L.map φ) := by
      exact (CategoryTheory.Functor.congr_hom hw ψ).trans
        ((congrArg (fun k ↦ eqToHom _ ≫ G.map k ≫ eqToHom _) hRψ).trans
          (CategoryTheory.Functor.congr_hom hw φ).symm)
    have hψφ : ψ = φ :=
      LeanFormalizations.Quasicategories.hom_ext_of_isPullback_cat Qpb
        (homUnique _ _ hφ hFψ) hRψ
    refine ⟨𝟙 y, ⟨?_, ?_⟩, fun k hk ↦ ?_⟩
    · infer_instance
    · exact (Category.comp_id _).trans hψφ.symm
    · apply LeanFormalizations.Quasicategories.hom_ext_of_isPullback_cat Qpb
      · have hkR : R.map k = 𝟙 _ := Subsingleton.elim _ _
        have hkF : F.map (L.map k) = 𝟙 _ := by
          have hki : R.map k = R.map (𝟙 y) := hkR.trans (R.map_id y).symm
          exact (CategoryTheory.Functor.congr_hom hw k).trans
            ((congrArg (fun j ↦ eqToHom _ ≫ G.map j ≫ eqToHom _) hki).trans
              ((CategoryTheory.Functor.congr_hom hw (𝟙 y)).symm.trans ((L ⋙ F).map_id y)))
        exact (endUnique hy _ hkF).trans (L.map_id _).symm
      · exact Subsingleton.elim (α := R.obj y ⟶ R.obj y) _ _
  exact HigherAlgebra.Quasicategory.isCocartesianEdge_nerveMap R φ

end Local

section Cut

open Ch04S08S04I001Helpers (AssocOperators isInertFin)
open Ch04S08S04I010Helpers (DeltaOp cutFunctor cutMapFun cutMapFun_eq_some cutInGap deltaObj deltaHom)
open Ch04S08S04I002Helpers (ρFin)

private abbrev standardSimplex (n : ℕ) : DeltaOp.{u} := AsSmall.up.obj (op ⦋n⦌)

private theorem standardSimplex_eq (a : DeltaOp.{u}) :
    standardSimplex (deltaObj a).len = a := by
  cases a with
  | up a =>
    cases a with
    | op a =>
      cases a
      rfl

private noncomputable abbrev labeledProjection : Replacement cutFunctor.{u} ⥤ FinitePointed.{u} :=
  replacementProjection cutFunctor ⋙ AssocOperators.projection

private noncomputable abbrev oneCut : Replacement cutFunctor.{u} :=
  (replacementInclusion cutFunctor).obj (standardSimplex 1)

private def pointedIsoAsEquiv {A B : FinitePointed.{u}} (e : A ≅ B) :
    Option (ULift.{u} (Fin A.arity)) ≃ Option (ULift.{u} (Fin B.arity)) where
  toFun := e.hom.toFun
  invFun := e.inv.toFun
  left_inv x := congrArg (fun f : A ⟶ A ↦ f.toFun x) e.hom_inv_id
  right_inv y := congrArg (fun f : B ⟶ B ↦ f.toFun y) e.inv_hom_id

private theorem pointedIso_arity {A B : FinitePointed.{u}} (e : A ≅ B) :
    A.arity = B.arity := by
  have h := Fintype.card_congr (pointedIsoAsEquiv e)
  simpa using h

private theorem assocIso_one (e : AssocOperators.of (FinitePointed.obj 1 : FinitePointed.{u}) ≅
    AssocOperators.of (FinitePointed.obj 1)) : e = Iso.refl _ := by
  have h : AssocOperators.projection.map e.hom = 𝟙 (FinitePointed.obj 1) := by
    let d := AssocOperators.projection.mapIso e
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => exact d.hom.map_point
    | some t =>
      change ULift.{u} (Fin 1) at t
      change d.hom.toFun (some t) = some t
      cases h : d.hom.toFun (some t) with
      | none =>
        exact (Option.some_ne_none t
          (((FinitePointed.active_iso _ _ d).subset (show some t ∈ d.hom.toFun ⁻¹' {none} from h)))).elim
      | some s =>
        exact congrArg some (Subsingleton.elim (α := ULift.{u} (Fin 1)) s t)
  apply Iso.ext
  apply AssocOperators.hom_ext h
  intro x y
  have hxy : x = y := Subsingleton.elim _ _
  subst y
  refine ⟨fun _ ↦ rfl, fun _ ↦ e.hom.2.2.1 x x ?_⟩
  exact congrArg (fun f : FinitePointed.obj 1 ⟶ FinitePointed.obj 1 ↦ f.toFun (some x)) h

private theorem labeledProjection_one (a : Replacement cutFunctor.{u})
    (h : labeledProjection.obj a = FinitePointed.obj 1) : a = oneCut := by
  rcases a with ⟨s, ⟨M⟩, l⟩
  change M = FinitePointed.obj 1 at h
  subst M
  have hs : (deltaObj s).len = 1 := pointedIso_arity (AssocOperators.projection.mapIso l)
  have hs' : s = standardSimplex 1 := (standardSimplex_eq s).symm.trans (congrArg standardSimplex hs)
  subst s
  have hl := assocIso_one l
  cases hl
  rfl

/-- The copy of `[1]` in `[n]` with endpoints `j` and `j+1`. -/
private def adjacent {n : ℕ} (j : Fin n) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun k ↦ ⟨j.val + k.val, by
    change j.val + k.val < n + 1
    have hk : k.val < 2 := k.isLt
    omega⟩,
    fun a b hab ↦ Nat.add_le_add_left hab _⟩

private theorem cutAdjacent {n : ℕ} (j : Fin n) :
    cutMapFun (adjacent j) = ρFin (FinitePointed.obj n : FinitePointed.{u}) ⟨j⟩ := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => rfl
  | some i =>
    have h (k : ULift.{u} (Fin 1)) :
        (cutMapFun (adjacent j)).toFun (some i) = some k ↔ i = ⟨j⟩ := by
      rw [cutMapFun_eq_some]
      have hk : k = ⟨0⟩ := Subsingleton.elim _ _
      subst k
      change (j.val ≤ i.down.val ∧ i.down.val < j.val + 1) ↔ i = ⟨j⟩
      constructor
      · intro h
        apply ULift.ext
        apply Fin.ext
        change i.down.val = j.val
        omega
      · rintro rfl
        exact ⟨le_rfl, Nat.lt_succ_self _⟩
    change (cutMapFun (adjacent j)).toFun (some i) = (if some i = some ⟨j⟩ then some ⟨0⟩ else none)
    split
    · rename_i hi
      exact (h _).2 (Option.some.inj hi)
    · rename_i hi
      cases g : (cutMapFun (adjacent j)).toFun (some i) with
      | none => rfl
      | some k => exact (hi (congrArg some ((h k).1 g))).elim

/-- A simplex map with the nonempty singleton fiber selected by `ρFin` is the adjacent interval. -/
private theorem eq_adjacent_of_cut_eq {n : ℕ} (j : Fin n) (f : ⦋1⦌ ⟶ ⦋n⦌)
    (h : cutMapFun f = ρFin (FinitePointed.obj n : FinitePointed.{u}) ⟨j⟩) : f = adjacent j := by
  have hgap (i : Fin n) : cutInGap f i.val (0 : Fin 1) ↔ i = j := by
    rw [← cutMapFun_eq_some f ⟨i⟩ ⟨0⟩, h]
    simp [ρFin]
  have hj := (hgap j).2 rfl
  change (f.toOrderHom 0).val ≤ j.val ∧ j.val < (f.toOrderHom 1).val at hj
  have hh₀ : (f.toOrderHom 0).val = j.val := by
    let i : Fin n := ⟨(f.toOrderHom 0).val, by omega⟩
    have hi : cutInGap f i.val (0 : Fin 1) := ⟨le_rfl, Nat.lt_of_le_of_lt hj.1 hj.2⟩
    exact congrArg Fin.val ((hgap i).1 hi)
  have hh₁ : (f.toOrderHom 1).val = j.val + 1 := by
    have hle : (f.toOrderHom 1).val < n + 1 := (f.toOrderHom 1).isLt
    let i : Fin n := ⟨(f.toOrderHom 1).val - 1, by omega⟩
    have hi : cutInGap f i.val (0 : Fin 1) := by
      change (f.toOrderHom 0).val ≤ i.val ∧ i.val < (f.toOrderHom 1).val
      dsimp [i]
      omega
    have he := congrArg Fin.val ((hgap i).1 hi)
    change (f.toOrderHom 1).val - 1 = j.val at he
    omega
  apply SimplexCategory.Hom.ext
  ext k
  change Fin 2 at k
  fin_cases k
  · exact hh₀.trans (Nat.add_zero _).symm
  · exact hh₁

private theorem labeledProjection_map_to_one {a : Replacement cutFunctor.{u}}
    (f : a ⟶ oneCut) :
    labeledProjection.map f =
      (AssocOperators.projection.mapIso a.label).inv ≫
        cutMapFun (deltaHom (show a.source ⟶ standardSimplex 1 from f)) := by
  change (AssocOperators.projection.mapIso a.label).inv ≫ cutMapFun _ ≫ 𝟙 _ = _
  exact congrArg ((AssocOperators.projection.mapIso a.label).inv ≫ ·) (Category.comp_id _)

private theorem unique_labeledAdjacent (a : Replacement cutFunctor.{u})
    (i : ULift.{u} (Fin (labeledProjection.obj a).arity)) :
    ∃! f : a ⟶ oneCut, labeledProjection.map f = ρFin (labeledProjection.obj a) i := by
  rcases a with ⟨v, A, l⟩
  obtain ⟨n, rfl⟩ : ∃ n, standardSimplex n = v := ⟨_, standardSimplex_eq v⟩
  let p : FinitePointed.obj n ≅ A.base := AssocOperators.projection.mapIso l
  change ULift.{u} (Fin A.base.arity) at i
  obtain ⟨j, hj⟩ := (FinitePointed.active_iff_exists _ _ p.inv).1
    (FinitePointed.active_iso _ _ p.symm)
  let j' : ULift.{u} (Fin n) := j i
  have hρ : p.inv ≫ ρFin (FinitePointed.obj n) j' = ρFin A.base i := by
    apply Pointed.Hom.ext
    funext x
    change Option (ULift.{u} (Fin A.base.arity)) at x
    have hx : p.inv.toFun x = some j' ↔ x = some i := by
      have hi : p.inv.toFun (some i) = some j' := hj i
      exact ⟨fun h ↦ (pointedIsoAsEquiv p).symm.injective (h.trans hi.symm),
        fun h ↦ h.symm ▸ hi⟩
    change (ρFin (FinitePointed.obj n) j').toFun (p.inv.toFun x) = (ρFin A.base i).toFun x
    simp only [ρFin]
    split <;> split <;> simp_all
  let f : (⟨standardSimplex n, A, l⟩ : Replacement cutFunctor) ⟶ oneCut :=
    AsSmall.up.map (adjacent j'.down).op
  refine ⟨f, ?_, fun g hg ↦ ?_⟩
  · exact (labeledProjection_map_to_one f).trans
      ((congrArg (p.inv ≫ ·) (cutAdjacent j'.down)).trans hρ)
  · have hg' : p.inv ≫ cutMapFun (deltaHom g) = ρFin A.base i :=
      (labeledProjection_map_to_one g).symm.trans hg
    have h : cutMapFun (deltaHom g) = ρFin (FinitePointed.obj n) j' :=
      (cancel_epi p.inv).1 (hg'.trans hρ.symm)
    have hδ := eq_adjacent_of_cut_eq j'.down (deltaHom g) h
    exact congrArg (fun δ : ⦋1⦌ ⟶ ⦋n⦌ ↦ AsSmall.up.map δ.op) hδ

private theorem rhoOne :
    ρFin (FinitePointed.obj 1 : FinitePointed.{u}) ⟨0⟩ = 𝟙 _ := by
  apply Pointed.Hom.ext
  funext t
  cases t with
  | none => rfl
  | some j =>
    have hj : j = ⟨0⟩ := Subsingleton.elim (α := ULift.{u} (Fin 1)) _ _
    subst j
    rfl

private theorem labeledInertLift (a : Replacement cutFunctor.{u})
    (i : ULift.{u} (Fin (labeledProjection.obj a).arity)) :
    ∃ f : a ⟶ oneCut, labeledProjection.map f = ρFin (labeledProjection.obj a) i ∧
      IsLocallyCocartesianEdge (nerveMap labeledProjection) (NerveSimplices.edge.{u, u} f) ∧
      IsCocartesianEdge (nerveMap AssocOperators.projection)
        (NerveSimplices.edge.{u, u} ((replacementProjection cutFunctor).map f)) := by
  obtain ⟨f, hf, hfUnique⟩ := unique_labeledAdjacent a i
  refine ⟨f, hf, ?_, ?_⟩
  · refine nerveLocallyCocartesian_of_unique.{u} (C := Replacement cutFunctor.{u})
      (D := FinitePointed.{u}) labeledProjection f labeledProjection_one ?_ ?_
    · intro g hg
      obtain ⟨q, hq, hqUnique⟩ := unique_labeledAdjacent oneCut (⟨0⟩ : ULift.{u} (Fin 1))
      exact (hqUnique g (hg.trans rhoOne.symm)).trans
        (hqUnique (𝟙 _) ((labeledProjection.map_id _).trans rhoOne.symm)).symm
    · intro g hg
      exact hfUnique g (hg.trans hf)
  · let h : AssocOperators.projection.IsStronglyCocartesian
        (AssocOperators.projection.map ((replacementProjection cutFunctor).map f))
        ((replacementProjection cutFunctor).map f) :=
      AssocOperators.isStronglyCocartesian_of_isInert _ (hf.symm ▸ FinitePointed.isInert_ρ _ i)
    exact @HigherAlgebra.Quasicategory.isCocartesianEdge_nerveMap _
      _ _ _ AssocOperators.projection _ _ ((replacementProjection cutFunctor).map f) h

private def cumulative {m n : ℕ} (a : Fin m →o Fin n) (k : Fin (n + 1)) : Fin (m + 1) :=
  ⟨(Finset.univ.filter (fun i ↦ (a i).val < k.val)).card,
    Nat.lt_succ_of_le (Finset.card_filter_le .. |>.trans_eq (by simp))⟩

private theorem cumulative_mono {m n : ℕ} (a : Fin m →o Fin n) : Monotone (cumulative a) := by
  intro k l h
  change (Finset.univ.filter (fun i ↦ (a i).val < k.val)).card ≤
    (Finset.univ.filter (fun i ↦ (a i).val < l.val)).card
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans_le h⟩

/-- A boundary falls before a particular input exactly when the input belongs to a later block. -/
private theorem cumulative_le_iff {m n : ℕ} (a : Fin m →o Fin n) (i : Fin m) (k : Fin (n + 1)) :
    (cumulative a k).val ≤ i.val ↔ k.val ≤ (a i).val := by
  constructor
  · intro h
    by_contra! hi
    have hs : Finset.Iic i ⊆ Finset.univ.filter (fun j ↦ (a j).val < k.val) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_le_of_lt (a.monotone (Finset.mem_Iic.mp hj)) hi⟩
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iic] at hc
    exact Nat.not_succ_le_self _ (hc.trans h)
  · intro h
    have hs : Finset.univ.filter (fun j ↦ (a j).val < k.val) ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! hji
      exact Nat.not_lt_of_ge (h.trans (a.monotone hji)) (Finset.mem_filter.mp hj).2
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iio] at hc
    exact hc

private def blockMap {m n : ℕ} (a : Fin m →o Fin n) : ⦋n⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk ⟨cumulative a, cumulative_mono a⟩

private theorem blockMap_zero {m n : ℕ} (a : Fin m →o Fin n) :
    (blockMap a).toOrderHom 0 = 0 := by
  apply Fin.ext
  change (Finset.univ.filter (fun i ↦ (a i).val < 0)).card = 0
  simp

private theorem blockMap_last {m n : ℕ} (a : Fin m →o Fin n) :
    (blockMap a).toOrderHom (Fin.last n) = Fin.last m := by
  apply Fin.ext
  change (Finset.univ.filter (fun i ↦ (a i).val < n)).card = m
  have h (i : Fin m) : (a i).val < n := (a i).isLt
  simp [h]

private theorem cutBlockMap {m n : ℕ} (a : Fin m →o Fin n) (i : Fin m) :
    (cutMapFun.{u} (blockMap a)).toFun (some ⟨i⟩) = some ⟨a i⟩ := by
  apply (cutMapFun_eq_some _ _ _).2
  change (cumulative a (a i).castSucc).val ≤ i.val ∧ i.val < (cumulative a (a i).succ).val
  exact ⟨(cumulative_le_iff a i _).2 le_rfl,
    Nat.lt_of_not_ge fun h ↦ Nat.not_succ_le_self _ ((cumulative_le_iff a i _).1 h)⟩

private def assocIsoOfEquiv {A B : AssocOperators.{u}}
    (e : ULift.{u} (Fin A.base.arity) ≃ ULift.{u} (Fin B.base.arity)) : A ≅ B := by
  let e' := typeToPointed.mapIso e.toIso
  let asOperator {X Y : AssocOperators.{u}}
      (v : ULift.{u} (Fin X.base.arity) ≃ ULift.{u} (Fin Y.base.arity)) : X ⟶ Y :=
    ⟨((typeToPointed.mapIso v.toIso).hom, fun x y ↦ x = y),
     fun _ _ h ↦ ⟨_, rfl, h ▸ rfl⟩,
     fun _ _ _ ↦ rfl,
     fun _ _ _ h₁ h₂ ↦ h₁.trans h₂,
     fun _ _ h _ ↦ h,
     fun _ _ _ hx hy ↦ Or.inl (v.injective (Option.some.inj (hx.trans hy.symm)))⟩
  refine ⟨asOperator e, asOperator e.symm, ?_, ?_⟩
  · refine AssocOperators.hom_ext (f := asOperator e ≫ asOperator e.symm) (g := 𝟙 A) ?_ ?_
    · exact e'.hom_inv_id
    · intro x y
      change (∃ i j, some (e x) = some i ∧ some (e y) = some j ∧ i = j ∧ (i = j → x = y)) ↔ x = y
      exact ⟨fun ⟨_, _, _, _, h, h'⟩ ↦ h' h, fun h ↦ ⟨_, _, rfl, rfl, h ▸ rfl, fun _ ↦ h⟩⟩
  · refine AssocOperators.hom_ext (f := asOperator e.symm ≫ asOperator e) (g := 𝟙 B) ?_ ?_
    · exact e'.inv_hom_id
    · intro x y
      change (∃ i j, some (e.symm x) = some i ∧ some (e.symm y) = some j ∧ i = j ∧ (i = j → x = y)) ↔ x = y
      exact ⟨fun ⟨_, _, _, _, h, h'⟩ ↦ h' h, fun h ↦ ⟨_, _, rfl, rfl, h ▸ rfl, fun _ ↦ h⟩⟩

private abbrev ordinalOperators (n : ℕ) : AssocOperators.{u} :=
  AssocOperators.of (FinitePointed.obj n)

private noncomputable abbrev cutOperator {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ordinalOperators.{u} n ⟶ ordinalOperators.{u} m :=
  Ch04S08S04I010Helpers.cutFunctor.map (AsSmall.up.map f.op)

private structure FiberInput (m : ℕ) : Type u where
  val : ULift.{u} (Fin m)

private def inputEquiv (m : ℕ) : FiberInput.{u} m ≃ ULift.{u} (Fin m) where
  toFun := FiberInput.val
  invFun := FiberInput.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
private noncomputable def fiberOrder {X Y : AssocOperators.{u}} (β : X ⟶ Y)
    (a : ULift.{u} (Fin X.base.arity) → ULift.{u} (Fin Y.base.arity))
    (ha : ∀ i, β.1.1.toFun (some i) = some (a i)) :
    LinearOrder (FiberInput.{u} X.base.arity) := by
  classical
  refine
    { le := fun x y ↦ (a x.val).down < (a y.val).down ∨ (a x.val = a y.val ∧ β.1.2 x.val y.val)
      le_refl := fun x ↦ Or.inr ⟨rfl, β.2.2.1 x.val (a x.val) (ha x.val)⟩
      le_trans := ?_
      le_antisymm := ?_
      le_total := ?_
      toDecidableLE := fun _ _ ↦ Classical.propDecidable _ }
  · intro x y z h h'
    rcases h with h | ⟨h, hr⟩ <;> rcases h' with h' | ⟨h', hs⟩
    · exact Or.inl (h.trans h')
    · exact Or.inl (h' ▸ h)
    · exact Or.inl (h.symm ▸ h')
    · exact Or.inr ⟨h.trans h', β.2.2.2.1 _ _ _ hr hs⟩
  · intro x y h h'
    rcases h with h | ⟨h, hr⟩ <;> rcases h' with h' | ⟨h', hs⟩
    · exact (lt_asymm h h').elim
    · exact (lt_irrefl _ (h' ▸ h)).elim
    · exact (lt_irrefl _ (h ▸ h')).elim
    · exact (inputEquiv _).injective (β.2.2.2.2.1 _ _ hr hs)
  · intro x y
    rcases lt_trichotomy (a x.val).down (a y.val).down with h | h | h
    · exact Or.inl (Or.inl h)
    · have he := ULift.ext h
      rcases β.2.2.2.2.2 x.val y.val (a y.val) (he ▸ ha x.val) (ha y.val) with h | h
      · exact Or.inl (Or.inr ⟨he, h⟩)
      · exact Or.inr (Or.inr ⟨he.symm, h⟩)
    · exact Or.inr (Or.inl h)

/-- Relabel the source of an active morphism by its ordered consecutive fibers. -/
private theorem orderedActive {X : AssocOperators.{u}} {n : ℕ}
    (β : X ⟶ ordinalOperators.{u} n) (hβ : β.1.1.toFun ⁻¹' {none} = {none}) :
    ∃ (f : ⦋n⦌ ⟶ ⦋X.base.arity⦌)
      (l : ordinalOperators.{u} X.base.arity ≅ X),
      l.hom ≫ β = cutOperator f ∧
      f.toOrderHom 0 = 0 ∧ f.toOrderHom (Fin.last n) = Fin.last X.base.arity := by
  obtain ⟨a, ha⟩ := (FinitePointed.active_iff_exists _ _ β.1.1).1 hβ
  change ULift.{u} (Fin X.base.arity) → ULift.{u} (Fin n) at a
  let : LinearOrder (FiberInput.{u} X.base.arity) := fiberOrder β a ha
  let : Fintype (FiberInput.{u} X.base.arity) := Fintype.ofEquiv _ (inputEquiv _).symm
  have card := Fintype.card_congr (inputEquiv.{u} X.base.arity)
  let sorted := Fintype.orderIsoFinOfCardEq (FiberInput.{u} X.base.arity) (by simpa using card)
  let e : ULift.{u} (Fin X.base.arity) ≃ ULift.{u} (Fin X.base.arity) :=
    Equiv.ulift.trans (sorted.toEquiv.trans (inputEquiv _))
  have horder (i j : ULift.{u} (Fin X.base.arity)) :
      i.down ≤ j.down ↔
        (a (e i)).down < (a (e j)).down ∨ (a (e i) = a (e j) ∧ β.1.2 (e i) (e j)) :=
    sorted.le_iff_le.symm
  let a' : Fin X.base.arity →o Fin n := ⟨fun i ↦ (a (e ⟨i⟩)).down, by
    intro i j hij
    rcases (horder ⟨i⟩ ⟨j⟩).1 hij with h | ⟨h, _⟩
    · exact h.le
    · exact (congrArg ULift.down h).le⟩
  let f := blockMap a'
  let l : ordinalOperators.{u} X.base.arity ≅ X := assocIsoOfEquiv e
  have hf (x : ULift.{u} (Fin X.base.arity)) :
      (cutMapFun f).toFun (some x) = some (a (e x)) := cutBlockMap a' x.down
  refine ⟨f, l, AssocOperators.hom_ext ?_ ?_, blockMap_zero _, blockMap_last _⟩
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => exact ((l.hom ≫ β).1.1.map_point).trans (cutOperator f).1.1.map_point.symm
    | some x =>
      change β.1.1.toFun (some (e x)) = (cutMapFun f).toFun (some x)
      exact (ha _).trans (hf x).symm
  · intro x y
    change (∃ i j, some (e x) = some i ∧ some (e y) = some j ∧
        β.1.2 i j ∧ (i = j → x = y)) ↔
      (∃ j, (cutMapFun f).toFun (some x) = some j ∧ (cutMapFun f).toFun (some y) = some j) ∧ x.down ≤ y.down
    constructor
    · rintro ⟨i, j, hi, hj, hr, _⟩
      obtain rfl := Option.some.inj hi.symm
      obtain rfl := Option.some.inj hj.symm
      obtain ⟨k, hx, hy⟩ := β.2.1 _ _ hr
      have h := Option.some.inj ((ha _).symm.trans (hx.trans (hy.symm.trans (ha _))))
      exact ⟨⟨_, hf x, (hf y).trans (congrArg some h.symm)⟩, (horder x y).2 (Or.inr ⟨h, hr⟩)⟩
    · rintro ⟨⟨k, hx, hy⟩, hxy⟩
      have he := Option.some.inj ((hf x).symm.trans (hx.trans (hy.symm.trans (hf y))))
      have hr : β.1.2 (e x) (e y) := by
        rcases (horder x y).1 hxy with h | ⟨_, h⟩
        · exact (lt_irrefl _ (he ▸ h)).elim
        · exact h
      exact ⟨_, _, rfl, rfl, hr, fun h ↦ e.injective h⟩

private theorem cutSupport {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin n) :
    (∃ j : ULift.{u} (Fin m), (cutMapFun f).toFun (some ⟨i⟩) = some j) ↔
      (f.toOrderHom 0).val ≤ i.val ∧ i.val < (f.toOrderHom (Fin.last m)).val := by
  constructor
  · rintro ⟨j, hj⟩
    have h := (cutMapFun_eq_some _ _ _).1 hj
    exact ⟨Nat.le_trans (f.toOrderHom.monotone (Fin.zero_le j.down.castSucc)) h.1,
      Nat.lt_of_lt_of_le h.2 (f.toOrderHom.monotone (Fin.le_last j.down.succ))⟩
  · rintro ⟨h₀, h₁⟩
    let P (k : ℕ) := ∃ hk : k < m + 1, i.val < (f.toOrderHom ⟨k, hk⟩).val
    have hex : ∃ k, P k := ⟨m, Nat.lt_succ_self m, h₁⟩
    classical
    obtain ⟨hk, hgt⟩ := Nat.find_spec hex
    have hk₀ : 0 < Nat.find hex := by
      by_contra! hn
      have hzero : Nat.find hex = 0 := Nat.eq_zero_of_le_zero hn
      have hh : (⟨Nat.find hex, hk⟩ : Fin (m + 1)) = 0 := Fin.ext hzero
      rw [hh] at hgt
      exact Nat.not_lt_of_ge h₀ hgt
    let j : Fin m := ⟨Nat.find hex - 1, by omega⟩
    have hj : j.val < Nat.find hex := by dsimp [j]; omega
    have hlo : (f.toOrderHom j.castSucc).val ≤ i.val :=
      Nat.le_of_not_gt (fun hn ↦ (Nat.find_min hex hj) ⟨j.castSucc.isLt, hn⟩)
    have hhi : i.val < (f.toOrderHom j.succ).val := by
      have he : j.succ = (⟨Nat.find hex, hk⟩ : Fin (m+1)) := Fin.ext (by dsimp [j]; omega)
      exact he.symm ▸ hgt
    exact ⟨⟨j⟩, (cutMapFun_eq_some _ _ _).2 ⟨hlo, hhi⟩⟩

private theorem cutIndices_mono {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    {i i' : Fin n} {j j' : ULift.{u} (Fin m)} (hii : i ≤ i')
    (hi : (cutMapFun f).toFun (some ⟨i⟩) = some j)
    (hi' : (cutMapFun f).toFun (some ⟨i'⟩) = some j') : j.down ≤ j'.down := by
  have h := (cutMapFun_eq_some _ _ _).1 hi
  have h' := (cutMapFun_eq_some _ _ _).1 hi'
  by_contra! hn
  have hj : j'.down.succ ≤ j.down.castSucc := hn
  have hh := f.toOrderHom.monotone hj
  change (f.toOrderHom j.down.castSucc).val ≤ i.val ∧
    i.val < (f.toOrderHom j.down.succ).val at h
  change (f.toOrderHom j'.down.castSucc).val ≤ i'.val ∧
    i'.val < (f.toOrderHom j'.down.succ).val at h'
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans hh h.1) hii) h'.2

private theorem sameCut_start_inj {m n : ℕ} (f g : ⦋m⦌ ⟶ ⦋n⦌)
    (h : cutMapFun.{u} f = cutMapFun.{u} g) (h0 : f.toOrderHom 0 = g.toOrderHom 0) :
    f = g := by
  have leNext (p q : ⦋m⦌ ⟶ ⦋n⦌) (hpq : cutMapFun.{u} p = cutMapFun.{u} q)
      (j : Fin m) (hj : p.toOrderHom j.castSucc = q.toOrderHom j.castSucc) :
      p.toOrderHom j.succ ≤ q.toOrderHom j.succ := by
    by_contra! hn
    have hp : (p.toOrderHom j.succ).val < n + 1 := (p.toOrderHom j.succ).isLt
    have hn' : (q.toOrderHom j.succ).val < (p.toOrderHom j.succ).val := hn
    let i : Fin n := ⟨(q.toOrderHom j.succ).val, by omega⟩
    have hi : (cutMapFun.{u} p).toFun (some ⟨i⟩) = some ⟨j⟩ := by
      apply (cutMapFun_eq_some _ _ _).2
      exact ⟨(congrArg Fin.val hj).le.trans (q.toOrderHom.monotone (Fin.castSucc_le_succ _)), hn'⟩
    have hh := (cutMapFun_eq_some q ⟨i⟩ ⟨j⟩).1 (hpq ▸ hi)
    exact Nat.lt_irrefl _ hh.2
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  induction k using Fin.induction with
  | zero => exact h0
  | succ j ih => exact le_antisymm (leNext f g h j ih) (leNext g f h.symm j ih.symm)

private noncomputable def prefixBoundary {l : ℕ} (P : Fin l → Prop) : Fin (l + 1) := by
  classical
  exact ⟨(Finset.univ.filter P).card, Nat.lt_succ_of_le (Finset.card_filter_le .. |>.trans_eq (by simp))⟩

private theorem prefixBoundary_le {l : ℕ} {P Q : Fin l → Prop} (h : ∀ i, P i → Q i) :
    prefixBoundary P ≤ prefixBoundary Q := by
  classical
  change (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card
  exact Finset.card_le_card (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩)

private theorem lt_prefixBoundary_iff {l : ℕ} (P : Fin l → Prop)
    (hP : ∀ {i j : Fin l}, i ≤ j → P j → P i) (i : Fin l) :
    i.val < (prefixBoundary P).val ↔ P i := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hi
    have hs : Finset.univ.filter P ⊆ Finset.Iio i := fun j hj ↦ Finset.mem_Iio.mpr
      (lt_of_not_ge fun hij ↦ hi (hP hij (Finset.mem_filter.mp hj).2))
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iio] at hc
    exact Nat.not_lt_of_ge hc h
  · have hs : Finset.Iic i ⊆ Finset.univ.filter P := fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hP (Finset.mem_Iic.mp hj) h⟩
    have hc := Finset.card_le_card hs
    rwa [Fin.card_Iic] at hc

private theorem boundary_ext {l : ℕ} (b c : Fin (l + 1))
    (h : ∀ i : Fin l, i.val < b.val ↔ i.val < c.val) : b = c := by
  have hle (b c : Fin (l + 1)) (hb : ∀ i : Fin l, i.val < b.val → i.val < c.val) : b ≤ c := by
    by_contra! hn
    have hbnd := b.isLt
    have hn' : c.val < b.val := hn
    let i : Fin l := ⟨c.val, by omega⟩
    exact Nat.lt_irrefl c.val (hb i hn')
  exact le_antisymm (hle b c fun i ↦ (h i).1) (hle c b fun i ↦ (h i).2)

private theorem cutOperator_comp {m n l : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋n⦌ ⟶ ⦋l⦌) :
    cutOperator.{u} (a ≫ b) = cutOperator b ≫ cutOperator a :=
  Ch04S08S04I010Helpers.cutFunctor.map_comp (AsSmall.up.map b.op) (AsSmall.up.map a.op)

private theorem composedFiberOrder {X Y Z : AssocOperators.{u}} (g : X ⟶ Y) (f : Y ⟶ Z)
    {i i' : ULift.{u} (Fin X.base.arity)} {j j' : ULift.{u} (Fin Y.base.arity)}
    (hi : g.1.1.toFun (some i) = some j) (hi' : g.1.1.toFun (some i') = some j') :
    (g ≫ f).1.2 i i' ↔ f.1.2 j j' ∧ (j = j' → g.1.2 i i') := by
  constructor
  · rintro ⟨k, k', hk, hk', hs, ht⟩
    have he := Option.some.inj (hk.symm.trans hi)
    have he' := Option.some.inj (hk'.symm.trans hi')
    subst k
    subst k'
    exact ⟨hs, ht⟩
  · rintro ⟨hs, ht⟩
    exact ⟨j, j', hi, hi', hs, ht⟩

/-- A factor through consecutive active blocks is determined by the initial endpoint and the
ordered sub-blocks of the given composite. -/
private theorem factorThroughActiveCut {n m l : ℕ}
    (a : ⦋n⦌ ⟶ ⦋m⦌) (h : ⦋n⦌ ⟶ ⦋l⦌)
    (a₀ : a.toOrderHom 0 = 0) (a₁ : a.toOrderHom (Fin.last n) = Fin.last m)
    (g : ordinalOperators.{u} l ⟶ ordinalOperators.{u} m)
    (hg : g ≫ cutOperator a = cutOperator h) :
    ∃! b : ⦋m⦌ ⟶ ⦋l⦌, a ≫ b = h ∧ cutOperator b = g := by
  have aLifts (j : ULift.{u} (Fin m)) :
      ∃ k : ULift.{u} (Fin n), (cutMapFun a).toFun (some j) = some k := by
    apply (cutSupport.{u} a j.down).2
    rw [a₀, a₁]
    exact ⟨Nat.zero_le _, j.down.isLt⟩
  have hProjected (i : Fin l) :
      (cutMapFun h).toFun (some ⟨i⟩) =
        (cutMapFun a).toFun (g.1.1.toFun (some ⟨i⟩)) :=
    congrArg (fun f : ordinalOperators l ⟶ ordinalOperators n ↦ f.1.1.toFun (some ⟨i⟩)) hg.symm
  have gSupport (i : Fin l) :
      (∃ j : ULift.{u} (Fin m), g.1.1.toFun (some ⟨i⟩) = some j) ↔
        (h.toOrderHom 0).val ≤ i.val ∧ i.val < (h.toOrderHom (Fin.last n)).val := by
    rw [← cutSupport.{u} h]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := aLifts j
      exact ⟨k, (hProjected i).trans (hj.symm ▸ hk)⟩
    · rintro ⟨k, hk⟩
      cases hh : g.1.1.toFun (some ⟨i⟩) with
      | none =>
        have hc := (hProjected i).symm.trans hk
        rw [hh, (cutMapFun a).map_point] at hc
        exact (Option.some_ne_none _ hc.symm).elim
      | some j => exact ⟨j, rfl⟩
  have gMono {i i' : Fin l} {j j' : ULift.{u} (Fin m)}
      (hii : i ≤ i') (hi : g.1.1.toFun (some ⟨i⟩) = some j)
      (hi' : g.1.1.toFun (some ⟨i'⟩) = some j') : j.down ≤ j'.down := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := aLifts j
    obtain ⟨k', hk'⟩ := aLifts j'
    have hki := (hProjected i).trans (hi.symm ▸ hk)
    have hki' := (hProjected i').trans (hi'.symm ▸ hk')
    have he : k = k' := ULift.ext (le_antisymm (cutIndices_mono h hii hki hki')
      (cutIndices_mono a hlt.le hk' hk))
    have hRel : (g ≫ cutOperator a).1.2 ⟨i⟩ ⟨i'⟩ := by
      rw [hg]
      exact ⟨⟨k, hki, he.symm ▸ hki'⟩, hii⟩
    have hh := (composedFiberOrder g (cutOperator a) hi hi').1 hRel
    exact (not_le_of_gt hlt) hh.1.2
  let P (k : Fin (m + 1)) (i : Fin l) : Prop :=
    i.val < (h.toOrderHom 0).val ∨
      ∃ j : ULift.{u} (Fin m), g.1.1.toFun (some ⟨i⟩) = some j ∧ j.down.val < k.val
  have Pinit (k : Fin (m+1)) {i i' : Fin l} (hii : i ≤ i') (hi' : P k i') : P k i := by
    rcases hi' with hfirst | ⟨j', hj', hj'lt⟩
    · exact Or.inl (Nat.lt_of_le_of_lt hii hfirst)
    by_cases hfirst : i.val < (h.toOrderHom 0).val
    · exact Or.inl hfirst
    have hr := (gSupport i').1 ⟨j', hj'⟩
    obtain ⟨j, hj⟩ := (gSupport i).2 ⟨Nat.le_of_not_gt hfirst, Nat.lt_of_le_of_lt hii hr.2⟩
    exact Or.inr ⟨j, hj, Nat.lt_of_le_of_lt (gMono hii hj hj') hj'lt⟩
  let b : ⦋m⦌ ⟶ ⦋l⦌ := SimplexCategory.Hom.mk ⟨fun k ↦ prefixBoundary (P k), by
    intro k k' hkk
    apply prefixBoundary_le
    rintro i (hfirst | ⟨j, hj, hjlt⟩)
    · exact Or.inl hfirst
    · exact Or.inr ⟨j, hj, Nat.lt_of_lt_of_le hjlt hkk⟩⟩
  have b₀ : b.toOrderHom 0 = h.toOrderHom 0 := by
    apply boundary_ext
    intro i
    rw [show b.toOrderHom 0 = prefixBoundary (P 0) from rfl, lt_prefixBoundary_iff _ (Pinit 0)]
    constructor
    · rintro (hf | ⟨j, _, hj⟩)
      · exact hf
      · exact (Nat.not_lt_zero _ hj).elim
    · exact Or.inl
  have fiberB (i : Fin l) (j : ULift.{u} (Fin m)) :
      (cutMapFun b).toFun (some ⟨i⟩) = some j ↔ g.1.1.toFun (some ⟨i⟩) = some j := by
    rw [cutMapFun_eq_some]
    change (prefixBoundary (P j.down.castSucc)).val ≤ i.val ∧
      i.val < (prefixBoundary (P j.down.succ)).val ↔ _
    rw [← not_lt, lt_prefixBoundary_iff _ (Pinit _), lt_prefixBoundary_iff _ (Pinit _)]
    constructor
    · rintro ⟨hnot, hyes⟩
      rcases hyes with hfirst | ⟨j', hj', hjlt⟩
      · exact (hnot (Or.inl hfirst)).elim
      · have hle : j'.down.val ≤ j.down.val := Nat.le_of_lt_succ hjlt
        have hge : j.down.val ≤ j'.down.val :=
          Nat.le_of_not_gt (fun hn ↦ hnot (Or.inr ⟨j', hj', hn⟩))
        have he : j' = j := ULift.ext (Fin.ext (Nat.le_antisymm hle hge))
        exact he ▸ hj'
    · intro hj
      refine ⟨?_, Or.inr ⟨j, hj, Nat.lt_succ_self _⟩⟩
      rintro (hfirst | ⟨j', hj', hjlt⟩)
      · exact Nat.not_lt_of_ge ((gSupport i).1 ⟨j, hj⟩).1 hfirst
      · exact Nat.lt_irrefl _ ((Option.some.inj (hj'.symm.trans hj)) ▸ hjlt)
  have hB : cutOperator b = g := by
    apply AssocOperators.hom_ext
    · apply Pointed.Hom.ext
      funext x
      cases x with
      | none => exact (cutMapFun b).map_point.trans g.1.1.map_point.symm
      | some x =>
        cases hx : g.1.1.toFun (some x) with
        | none =>
          cases hb : (cutMapFun b).toFun (some x) with
          | none => exact hb
          | some j => exact (Option.some_ne_none _ (((fiberB x.down j).1 hb).symm.trans hx)).elim
        | some j => exact (fiberB x.down j).2 hx
    · intro i i'
      constructor
      · rintro ⟨⟨j, hi, hi'⟩, hii⟩
        have hgi := (fiberB i.down j).1 hi
        have hgi' := (fiberB i'.down j).1 hi'
        obtain ⟨k, hk⟩ := aLifts j
        have hRel : (g ≫ cutOperator a).1.2 i i' := by
          rw [hg]
          exact ⟨⟨k, (hProjected i.down).trans (hgi.symm ▸ hk),
            (hProjected i'.down).trans (hgi'.symm ▸ hk)⟩, hii⟩
        exact ((composedFiberOrder g (cutOperator a) hgi hgi').1 hRel).2 rfl
      · intro hor
        obtain ⟨j, hi, hi'⟩ := g.2.1 _ _ hor
        obtain ⟨k, hk⟩ := aLifts j
        have hRel := (composedFiberOrder g (cutOperator a) hi hi').2
          ⟨⟨⟨k, hk, hk⟩, le_rfl⟩, fun _ ↦ hor⟩
        rw [hg] at hRel
        exact ⟨⟨j, (fiberB i.down j).2 hi, (fiberB i'.down j).2 hi'⟩, hRel.2⟩
  have hb : a ≫ b = h := by
    apply sameCut_start_inj.{u}
    · exact congrArg (fun f : ordinalOperators l ⟶ ordinalOperators n ↦ f.1.1)
        ((cutOperator_comp a b).trans ((congrArg (· ≫ cutOperator a) hB).trans hg))
    · change b.toOrderHom (a.toOrderHom 0) = h.toOrderHom 0
      rw [a₀, b₀]
  refine ⟨b, ⟨hb, hB⟩, fun b' ⟨hb', hB'⟩ ↦ ?_⟩
  apply sameCut_start_inj.{u}
  · exact congrArg (fun f : ordinalOperators l ⟶ ordinalOperators m ↦ f.1.1) (hB'.trans hB.symm)
  · have hstart := congrArg (fun f : ⦋n⦌ ⟶ ⦋l⦌ ↦ f.toOrderHom (0 : Fin (n+1))) hb'
    change b'.toOrderHom (a.toOrderHom 0) = h.toOrderHom 0 at hstart
    rw [a₀] at hstart
    exact hstart.trans b₀.symm

private noncomputable abbrev assocProjection :=
  replacementProjection Ch04S08S04I010Helpers.cutFunctor.{u}

/-- The replete ordinary model has strongly Cartesian lifts of all active operators. -/
private theorem labeledActiveLift {X : AssocOperators.{u}}
    (c : Replacement Ch04S08S04I010Helpers.cutFunctor.{u}) (β : X ⟶ c.target)
    (hβ : β.1.1.toFun ⁻¹' {none} = {none}) :
    ∃ (b : Replacement Ch04S08S04I010Helpers.cutFunctor.{u}) (hx : b.target = X) (e : b ⟶ c),
      assocProjection.map e = eqToHom hx ≫ β ∧
      assocProjection.IsStronglyCartesian (assocProjection.map e) e := by
  rcases c with ⟨c, Y, lc⟩
  obtain ⟨n, rfl⟩ : ∃ n, standardSimplex n = c := ⟨_, standardSimplex_eq c⟩
  change X ⟶ Y at β
  change ordinalOperators.{u} n ≅ Y at lc
  let γ : X ⟶ ordinalOperators.{u} n := β ≫ lc.inv
  have hγ : γ.1.1.toFun ⁻¹' {none} = {none} :=
    FinitePointed.active_comp _ _ _ β.1.1 lc.inv.1.1 hβ
      (FinitePointed.active_iso _ _ (AssocOperators.projection.mapIso lc.symm))
  obtain ⟨a, la, ha, a₀, a₁⟩ := orderedActive γ hγ
  let b : Replacement cutFunctor.{u} := ⟨standardSimplex X.base.arity, X, la⟩
  let e : b ⟶ (⟨standardSimplex n, Y, lc⟩ : Replacement cutFunctor.{u}) := AsSmall.up.map a.op
  have he : assocProjection.map e = β := by
    change la.inv ≫ cutOperator a ≫ lc.hom = β
    rw [← ha]
    simp [γ]
  refine ⟨b, rfl, e, he.trans (Category.id_comp _).symm, ⟨?_⟩⟩
  intro z g ψ hψ
  rcases z with ⟨z, Z, lz⟩
  obtain ⟨k, rfl⟩ : ∃ k, standardSimplex k = z := ⟨_, standardSimplex_eq z⟩
  change Z ⟶ X at g
  change ordinalOperators.{u} k ≅ Z at lz
  let c' : Replacement cutFunctor.{u} := ⟨standardSimplex k, Z, lz⟩
  let h : ⦋n⦌ ⟶ ⦋k⦌ := deltaHom (show c'.source ⟶ standardSimplex n from ψ)
  let g' : ordinalOperators.{u} k ⟶ ordinalOperators.{u} X.base.arity := lz.hom ≫ g ≫ la.inv
  have hψ' : g ≫ assocProjection.map e = assocProjection.map ψ :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ assocProjection c' _ _ ψ hψ
  have hmapψ : assocProjection.map ψ = lz.inv ≫ cutOperator h ≫ lc.hom := rfl
  have hmapE : assocProjection.map e = la.inv ≫ cutOperator a ≫ lc.hom := rfl
  have hg' : g' ≫ cutOperator a = cutOperator h := by
    have w := congrArg (fun t : Z ⟶ Y ↦ lz.hom ≫ t ≫ lc.inv) hψ'
    rw [hmapE, hmapψ] at w
    change lz.hom ≫ (g ≫ la.inv ≫ cutOperator a ≫ lc.hom) ≫ lc.inv =
      lz.hom ≫ (lz.inv ≫ cutOperator h ≫ lc.hom) ≫ lc.inv at w
    simpa only [g', Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id] using w
  obtain ⟨d, ⟨hd, hD⟩, huniq⟩ := factorThroughActiveCut a h a₀ a₁ g' hg'
  let k' : c' ⟶ b := AsSmall.up.map d.op
  have hk' : assocProjection.map k' = g := by
    change lz.inv ≫ cutOperator d ≫ la.hom = g
    calc
      lz.inv ≫ cutOperator d ≫ la.hom = lz.inv ≫ g' ≫ la.hom :=
        congrArg (fun q : ordinalOperators k ⟶ ordinalOperators X.base.arity ↦ lz.inv ≫ q ≫ la.hom) hD
      _ = g := by simp [g']
  refine ⟨k', ⟨hk'.symm ▸ IsHomLift.map (p := assocProjection) k', ?_⟩, ?_⟩
  · exact congrArg (fun t : ⦋n⦌ ⟶ ⦋k⦌ ↦ AsSmall.up.map t.op) hd
  · intro χ hχ
    let d' : ⦋X.base.arity⦌ ⟶ ⦋k⦌ := deltaHom (show c'.source ⟶ standardSimplex X.base.arity from χ)
    have hχ₁ : a ≫ d' = h := congrArg (fun f : c' ⟶ _ ↦ deltaHom f) hχ.2
    have hχ₂ : cutOperator d' = g' := by
      have hw : lz.inv ≫ cutOperator d' ≫ la.hom = g :=
        (@IsHomLift.eq_of_isHomLift _ _ _ _ assocProjection c' b g χ hχ.1).symm
      have hh := congrArg (fun t : Z ⟶ X ↦ lz.hom ≫ t ≫ la.inv) hw
      simpa [g'] using hh
    exact congrArg (fun t : ⦋X.base.arity⦌ ⟶ ⦋k⦌ ↦ AsSmall.up.map t.op) (huniq d' ⟨hχ₁, hχ₂⟩)

end Cut

section Nerves

open Limits NerveSimplices

private theorem nerveComposition {C D E : Type u} [SmallCategory C] [SmallCategory D]
    [SmallCategory E] (F : C ⥤ D) (G : D ⥤ E) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) :=
  (nerveFunctor.map_comp F.toCatHom G.toCatHom).symm

private def nerveIsoOfInverse {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    (G : D ⥤ C) (h₁ : F ⋙ G = 𝟭 C) (h₂ : G ⋙ F = 𝟭 D) : nerve C ≅ nerve D where
  hom := nerveMap F
  inv := nerveMap G
  hom_inv_id := (nerveComposition F G).trans ((congrArg nerveMap h₁).trans
    (nerveFunctor.map_id (Cat.of C)))
  inv_hom_id := (nerveComposition G F).trans ((congrArg nerveMap h₂).trans
    (nerveFunctor.map_id (Cat.of D)))

private theorem active_of_same_nerve_edge {A B M N : FinitePointed.{u}} (f : A ⟶ B)
    (g : M ⟶ N) (h : NerveSimplices.edge.{u, u} f = NerveSimplices.edge.{u, u} g)
    (hg : g.toFun ⁻¹' {none} = {none}) : f.toFun ⁻¹' {none} = {none} := by
  have he := arrow_eq_of_edge_eq h
  have hM : A = M := congrArg Arrow.left he
  have hN : B = N := congrArg Arrow.right he
  subst M
  subst N
  exact ((Arrow.mk_inj _ _).1 he).symm ▸ hg

private abbrev domainCategory {A B : Type u} (a : SmallCategory A) (b : SmallCategory B)
    (_ : @CategoryTheory.Functor A a B b) : SmallCategory A := a

open Ch04S08S04I001Helpers (AssocOperators)
open Ch04S08S04I010Helpers (DeltaOp cutFunctor cutMapFun_eq_some)
open Ch04S08S04I002Helpers (ρFin)

/-- Higher Algebra, Proposition 4.1.2.11, pp. 463–464. -/
public theorem cutIsApproximation : HASpec.cutIsApproximation.{u} := by
  unfold HASpec.cutIsApproximation
  intro inert active rho inertEdge activeEdge approxFib approx AssocObj mkObj AssocHom compRel
    idCompRel compIdRel assocRel pAssoc deltaOp obj isCutFunctor
  let : SmallCategory AssocObj := domainCategory _ _ pAssoc
  let K : AssocOperators.{u} ⥤ AssocObj :=
    { obj := fun a ↦ ⟨PUnit.unit, a.base⟩
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let U : AssocObj ⥤ AssocOperators.{u} :=
    { obj := fun a ↦ AssocOperators.of a.2
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  have hKU : K ⋙ U = 𝟭 _ := rfl
  have hUK : U ⋙ K = 𝟭 _ := by
    have ho (a : AssocObj) : (U ⋙ K).obj a = a := by
      rcases a with ⟨⟨⟩, M⟩
      rfl
    refine CategoryTheory.Functor.ext ho ?_
    rintro ⟨⟨⟩, X⟩ ⟨⟨⟩, Y⟩ f
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hK : K ⋙ pAssoc = AssocOperators.projection := rfl
  have hU : U ⋙ AssocOperators.projection = pAssoc := rfl
  let I := nerveIsoOfInverse K U hKU hUK
  let : IsIso (nerveMap K) := I.isIso_hom
  let Δequiv : (AsSmall.{u} SimplexCategory)ᵒᵖ ≌ DeltaOp.{u} :=
    (AsSmall.equiv (C := SimplexCategory)).symm.op.trans (AsSmall.equiv (C := SimplexCategoryᵒᵖ))
  let Δto := Δequiv.functor
  let Cut := Δto ⋙ cutFunctor ⋙ K
  have hobj : ∀ n, Cut.obj (obj n) = mkObj (FinitePointed.obj n) := fun _ ↦ rfl
  refine ⟨Cut, ⟨hobj, ?_⟩, ?_⟩
  · intro n m α
    have hh : eqToHom (hobj m).symm ≫ Cut.map (AsSmall.up.map α).op ≫ eqToHom (hobj n) =
        Cut.map (AsSmall.up.map α).op := by
      change 𝟙 _ ≫ Cut.map (AsSmall.up.map α).op ≫ 𝟙 _ = _
      exact (Category.id_comp _).trans (Category.comp_id _)
    dsimp only
    rw [hh]
    exact ⟨fun i j ↦ cutMapFun_eq_some α i j, fun _ _ ↦ Iff.rfl⟩
  let inclusion := Δto ⋙ replacementInclusion cutFunctor
  let projection := assocProjection ⋙ K
  have hProjection : nerveMap projection = nerveMap assocProjection ≫ nerveMap K :=
    (nerveComposition assocProjection K).symm
  have hBase : nerveMap projection ≫ nerveMap pAssoc = nerveMap labeledProjection := by
    rw [hProjection, Category.assoc, nerveComposition, hK, nerveComposition]
  have hCompare : IsPullback I.inv (nerveMap pAssoc) (nerveMap AssocOperators.projection)
      (𝟙 FinitePointed.nerve.{u}) :=
    IsPullback.of_horiz_isIso ⟨(nerveComposition U _).trans
      ((congrArg nerveMap hU).trans (Category.comp_id _).symm)⟩
  refine ⟨nerve (Replacement cutFunctor.{u}), inferInstance, nerveMap inclusion,
    nerveMap projection, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nerveComposition]
    have hi : inclusion ⋙ projection = Cut := by
      dsimp only [inclusion, projection, Cut, assocProjection]
      rw [CategoryTheory.Functor.assoc, ← CategoryTheory.Functor.assoc (replacementInclusion _) _ _,
        replacementInclusion_comp_projection]
    exact congrArg nerveMap hi
  · let : Δto.IsEquivalence := Δequiv.isEquivalence_functor
    have hΔ := IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_nerveMap Δto)
    exact (nerveComposition Δto (replacementInclusion cutFunctor)) ▸
      hΔ.comp (replacementInclusion_nerveEquivalence cutFunctor)
  · rw [hProjection]
    apply IsCategoricalFibration.of_categoricalFibrations
    exact categoricalFibrations.comp_mem _ _
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
        (replacementProjection_nerveFibration cutFunctor))
      (categoricalFibrations.of_isIso _)
  · intro c N hN i
    obtain ⟨a, rfl⟩ := (nerveEquiv (C := Replacement cutFunctor.{u})).symm.surjective c
    change (nerveMap projection ≫ nerveMap pAssoc).app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      ComposableArrows.mk₀ N at hN
    rw [hBase, nerveMap_app_mk₀] at hN
    have hN' : labeledProjection.obj a = N :=
      congrArg (fun k : ComposableArrows FinitePointed 0 ↦ k.obj 0) hN
    subst N
    obtain ⟨f, hf, hl, hc⟩ := labeledInertLift a i
    refine ⟨nerveEquiv.symm oneCut, nerve.edgeMk f, ?_, ?_, ?_⟩
    · change (nerveMap projection ≫ nerveMap pAssoc).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₁ (ρFin _ i)
      rw [hBase, nerveMap_app_mk₁, hf]; rfl
    · change IsLocallyCocartesianEdge (nerveMap projection ≫ nerveMap pAssoc)
        (NerveSimplices.edge f)
      rwa [hBase]
    · change (∃ M N g, (NerveSimplices.edge f ≫ nerveMap projection) ≫ nerveMap pAssoc =
          NerveSimplices.edge g ∧ inert g) ∧
        IsCocartesianEdge (nerveMap pAssoc) (NerveSimplices.edge f ≫ nerveMap projection)
      refine ⟨⟨_, _, ρFin _ i, ?_, FinitePointed.isInert_ρ _ i⟩, ?_⟩
      · rw [Category.assoc, hBase, edge_map, hf]; rfl
      · apply isCocartesianEdge_of_isPullback hCompare
        rw [hProjection, ← Category.assoc, Category.assoc (NerveSimplices.edge f ≫ _) _ _]
        change IsCocartesianEdge _ ((NerveSimplices.edge f ≫ nerveMap assocProjection) ≫
          I.hom ≫ I.inv)
        rw [Iso.hom_inv_id, Category.comp_id, edge_map]
        exact hc
  · intro c x α hα
    obtain ⟨a, rfl⟩ := (nerveEquiv (C := Replacement cutFunctor.{u})).symm.surjective c
    obtain ⟨A, rfl⟩ := (nerveEquiv (C := AssocObj)).symm.surjective x
    rcases A with ⟨⟨⟩, M⟩
    have hvertex :
        (nerveMap projection).app (op ⦋0⦌) (nerveEquiv.symm a) =
          nerveEquiv.symm (projection.obj a) := nerveMap_app_mk₀ projection a
    let α₀ : (nerve AssocObj).Edge (nerveEquiv.symm ⟨PUnit.unit, M⟩)
        (nerveEquiv.symm (projection.obj a)) := Edge.mk α.edge α.src_eq (α.tgt_eq.trans hvertex)
    let fTag := nerve.homEquiv α₀
    let f : AssocOperators.of M ⟶ a.target := fTag
    have hα₀ : ComposableArrows.mk₁ fTag = α.edge :=
      ((nerve.mk₁_homEquiv_apply α₀).trans (ComposableArrows.mk₁_hom _))
    have hα' : f.1.1.toFun ⁻¹' {none} = {none} := by
      obtain ⟨B, C, g, hg, hAg⟩ := hα
      have ee : NerveSimplices.edge fTag = yonedaEquiv.symm α.edge := congrArg SSet.yonedaEquiv.symm hα₀
      have hf : NerveSimplices.edge (pAssoc.map fTag) = NerveSimplices.edge g :=
        ((edge_map pAssoc fTag).symm.trans (congrArg (· ≫ nerveMap pAssoc) ee)).trans hg
      exact active_of_same_nerve_edge _ _ hf hAg
    obtain ⟨b, hb, e, he, hs⟩ := labeledActiveLift a f hα'
    have hp : projection.map e = eqToHom (congrArg K.obj hb) ≫ fTag := by
      exact (congrArg (fun χ : b.target ⟶ a.target ↦ K.map χ) he).trans
        ((K.map_comp _ _).trans (congrArg (· ≫ K.map f) (eqToHom_map K hb)))
    refine ⟨nerveEquiv.symm b, nerve.edgeMk e, ?_, ?_⟩
    · change (nerveMap projection).app (op ⦋1⦌) (ComposableArrows.mk₁ e) = α.edge
      rw [nerveMap_app_mk₁, hp]
      exact (ComposableArrows.mk₁_eqToHom_comp _ _).trans hα₀
    · change IsCartesianEdge (nerveMap projection) (NerveSimplices.edge e)
      rw [hProjection]
      have hc := (isCartesianEdge_nerveMap_iff_isStronglyCartesian assocProjection e).2 hs
      exact isCartesianEdge_comp _ _ _ hc (isCartesianEdge_of_isIso _ _)

end Nerves

end HABook
