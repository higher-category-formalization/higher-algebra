module

public import HASpec.Ch04.S01.S02.I011
import HASpec.Ch04.S08.S04.I010
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Operad.InfinityOperad
import HigherToposTheory.Chapter2.NerveSimplices
import LeanFormalizations.Quasicategories.HomotopyPullbackComparison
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

end Cut

end HABook
