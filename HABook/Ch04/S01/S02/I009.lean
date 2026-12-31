module

public import HASpec.Ch04.S01.S02.I009
import HASpec.Ch04.S08.S04.I010
import Mathlib.Data.Finset.Max

open CategoryTheory HigherAlgebra Opposite
open scoped Simplicial

universe u

namespace HABook

open Ch04S08S04I010Helpers (cutMapFun cutMapFun_eq_some)

private abbrev cutTargetCategory {C D : Type u} (c : SmallCategory C) (d : SmallCategory D)
    (_ : @CategoryTheory.Functor C c D d → Prop) : SmallCategory D := d

private abbrev IsConvexCut {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop) : Prop :=
  Equivalence r ∧
    (∀ a b c, a ≤ b → b ≤ c → r a c → r a b) ∧
    (∀ a b c, r a b ∨ r a c ∨ r b c)

private def boundaryCut (n : ℕ) (x : Option (ULift.{u} (Fin n)))
    (a b : Fin (n + 1)) : Prop :=
  match x with
  | none => True
  | some i => a ≤ i.down.castSucc ↔ b ≤ i.down.castSucc

private theorem boundaryCut_separates {n : ℕ} (x : Option (ULift.{u} (Fin n)))
    (j : ULift.{u} (Fin n)) :
    (¬ boundaryCut n x j.down.castSucc j.down.succ) ↔ x = some j := by
  cases x with
  | none => simp [boundaryCut]
  | some i =>
    change (¬ ((j.down.val ≤ i.down.val) ↔ (j.down.val + 1 ≤ i.down.val))) ↔
      some i = some j
    rw [Option.some.injEq]
    constructor
    · intro h
      exact ULift.ext (Fin.ext (by omega))
    · rintro rfl
      omega

/-- The class of zero is an initial segment. Its last element determines the cut. -/
private theorem boundaryCut_surjective (n : ℕ)
    (r : Fin (n + 1) → Fin (n + 1) → Prop) (hr : IsConvexCut r) :
    ∃ x : Option (ULift.{u} (Fin n)), boundaryCut n x = r := by
  classical
  obtain ⟨heq, hconvex, htwo⟩ := hr
  let lower := Finset.univ.filter (r 0)
  have hnonempty : lower.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.refl _⟩⟩
  let k := lower.max' hnonempty
  have hk : r 0 k := (Finset.mem_filter.mp (Finset.max'_mem _ _)).2
  have hlower (a : Fin (n + 1)) : r 0 a ↔ a ≤ k :=
    ⟨fun ha ↦ lower.le_max' a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩),
      fun ha ↦ hconvex 0 a k (Fin.zero_le _) ha hk⟩
  have hclass (a b : Fin (n + 1)) : r a b ↔ (r 0 a ↔ r 0 b) := by
    refine ⟨fun hab ↦ ⟨fun ha ↦ heq.trans ha hab, fun hb ↦ heq.trans hb (heq.symm hab)⟩, ?_⟩
    intro hab
    rcases htwo 0 a b with ha | hb | h
    · exact heq.trans (heq.symm ha) (hab.mp ha)
    · exact heq.trans (heq.symm (hab.mpr hb)) hb
    · exact h
  by_cases hlast : k = Fin.last n
  · refine ⟨none, ?_⟩
    funext a b
    exact propext ⟨fun _ ↦ heq.trans (heq.symm ((hlower a).mpr (hlast ▸ Fin.le_last a)))
      ((hlower b).mpr (hlast ▸ Fin.le_last b)), fun _ ↦ trivial⟩
  · have hlt := lt_of_le_of_ne (Fin.le_last k) hlast
    let j : Fin n := ⟨k.val, hlt⟩
    refine ⟨some ⟨j⟩, ?_⟩
    funext a b
    change (a ≤ k ↔ b ≤ k) = r a b
    rw [← hlower a, ← hlower b, hclass a b]

private theorem boundaryCut_injective (n : ℕ) :
    Function.Injective (boundaryCut.{u} n) := by
  intro x y h
  apply Option.ext
  intro j
  rw [← boundaryCut_separates, ← boundaryCut_separates, h]

/-- Pullback preserves convexity, and its adjacent break is exactly the interval test. -/
private theorem boundaryCut_pullback {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌)
    (x : Option (ULift.{u} (Fin m))) :
    (fun a b : Fin (n + 1) ↦ boundaryCut m x (α.toOrderHom a) (α.toOrderHom b)) =
      boundaryCut n ((cutMapFun α).toFun x) := by
  cases x with
  | none => rw [(cutMapFun α).map_point]; rfl
  | some i =>
    let r (a b : Fin (n + 1)) :=
      α.toOrderHom a ≤ i.down.castSucc ↔ α.toOrderHom b ≤ i.down.castSucc
    have hr : IsConvexCut r := by
      refine ⟨⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩, ?_, ?_⟩
      · intro a b c hab hbc hac
        exact ⟨fun ha ↦ (α.toOrderHom.monotone hbc).trans (hac.mp ha),
          fun hb ↦ (α.toOrderHom.monotone hab).trans hb⟩
      · intro a b c
        by_cases ha : α.toOrderHom a ≤ i.down.castSucc <;>
          by_cases hb : α.toOrderHom b ≤ i.down.castSucc <;>
          by_cases hc : α.toOrderHom c ≤ i.down.castSucc <;> simp [r, ha, hb, hc]
    obtain ⟨y, hy⟩ := boundaryCut_surjective n r hr
    change r = boundaryCut n ((cutMapFun α).toFun (some i))
    rw [← hy]
    congr 1
    apply Option.ext
    intro j
    rw [← boundaryCut_separates, hy, cutMapFun_eq_some]
    dsimp only [r, Ch04S08S04I010Helpers.cutInGap]
    have hab := α.toOrderHom.monotone (Fin.castSucc_le_succ (i := j.down))
    change (¬ ((α.toOrderHom j.down.castSucc).val ≤ i.down.val ↔
      (α.toOrderHom j.down.succ).val ≤ i.down.val)) ↔ _
    omega

open Ch04S08S04I001Helpers (AssocOperators)
open Ch04S08S04I010Helpers (DeltaOp)

/-- Higher Algebra, Construction 4.1.2.9, pp. 462–463. -/
public theorem cutFunctor : HASpec.cutFunctor.{u} := by
  unfold HASpec.cutFunctor
  intro AssocObj mkObj AssocHom compRel idCompRel compIdRel assocRel deltaOp obj IsCut cutRel
    isCutFunctor
  have hboundary (n : ℕ) (x : Option (ULift.{u} (Fin n))) :
      cutRel n x = boundaryCut n x := by
    cases x <;> rfl
  refine ⟨?_, ?_⟩
  · intro n
    constructor
    · intro x y h
      exact boundaryCut_injective n
        ((hboundary n x).symm.trans ((congrArg Subtype.val h).trans (hboundary n y)))
    · intro r
      obtain ⟨x, hx⟩ := boundaryCut_surjective n r.1 r.2
      exact ⟨x, Subtype.ext ((hboundary n x).trans hx)⟩
  let : SmallCategory AssocObj := cutTargetCategory _ _ isCutFunctor
  -- Identify the tagged objects and the two universe lifts of the simplex category.
  let toTagged : AssocOperators.{u} ⥤ AssocObj :=
    { obj := fun a ↦ ⟨PUnit.unit, a.base⟩
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let deltaEquiv : (AsSmall.{u} SimplexCategory)ᵒᵖ ≌ DeltaOp.{u} :=
    (AsSmall.equiv (C := SimplexCategory)).symm.op.trans (AsSmall.equiv (C := SimplexCategoryᵒᵖ))
  let Cut := deltaEquiv.functor ⋙ Ch04S08S04I010Helpers.cutFunctor ⋙ toTagged
  have hobj : ∀ n, Cut.obj (obj n) = mkObj (FinitePointed.obj n) := fun _ ↦ rfl
  have map_eq {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌)
      (h : ∀ k, Cut.obj (obj k) = mkObj (FinitePointed.obj k)) :
      eqToHom (h m).symm ≫ Cut.map (AsSmall.up.map α).op ≫ eqToHom (h n) =
        Cut.map (AsSmall.up.map α).op := by
    change 𝟙 _ ≫ Cut.map (AsSmall.up.map α).op ≫ 𝟙 _ = _
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hCut : isCutFunctor Cut := by
    refine ⟨hobj, ?_⟩
    intro n m α
    dsimp only
    rw [map_eq α hobj]
    exact ⟨fun i j ↦ cutMapFun_eq_some α i j, fun _ _ ↦ Iff.rfl⟩
  refine ⟨Cut, hCut, ?_, ?_⟩
  · intro Cut' hCut'
    obtain ⟨hobj', hmap'⟩ := hCut'
    have standard (x : deltaOp) : obj (AsSmall.down.obj x.unop).len = x := by
      change op (AsSmall.up.obj ⦋(AsSmall.down.obj x.unop).len⦌) = x
      rw [SimplexCategory.mk_len]
      rfl
    have h (x : deltaOp) : Cut'.obj x = Cut.obj x := by
      rw [← standard x]
      exact (hobj' _).trans (hobj _).symm
    refine CategoryTheory.Functor.ext h ?_
    intro x y f
    obtain ⟨m, rfl⟩ : ∃ m, obj m = x := ⟨_, standard x⟩
    obtain ⟨n, rfl⟩ : ∃ n, obj n = y := ⟨_, standard y⟩
    obtain ⟨α, rfl⟩ : ∃ α : ⦋n⦌ ⟶ ⦋m⦌, (AsSmall.up.map α).op = f :=
      ⟨AsSmall.down.map f.unop, rfl⟩
    let f' : AssocHom (mkObj (FinitePointed.obj m)) (mkObj (FinitePointed.obj n)) :=
      eqToHom (hobj' m).symm ≫ Cut'.map (AsSmall.up.map α).op ≫ eqToHom (hobj' n)
    let g : AssocHom (mkObj (FinitePointed.obj m)) (mkObj (FinitePointed.obj n)) :=
      Cut.map (AsSmall.up.map α).op
    have hpoint : f'.1.1 = g.1.1 := by
      refine Pointed.Hom.ext (funext fun i ↦ ?_)
      cases i with
      | none => exact f'.1.1.map_point.trans g.1.1.map_point.symm
      | some i =>
        exact Option.ext fun j ↦ ((hmap' α).1 i j).trans (cutMapFun_eq_some α i j).symm
    have horder : f'.1.2 = g.1.2 := by
      funext a b
      apply propext
      exact ((hmap' α).2 a b).trans (hpoint ▸ Iff.rfl)
    have hmaps : f' = g := Subtype.ext (Prod.ext hpoint horder)
    change Cut'.map (AsSmall.up.map α).op =
      eqToHom (hobj' m) ≫ g ≫ eqToHom (hobj' n).symm
    rw [← hmaps]
    simp [f']
  · intro h n m α
    dsimp only
    rw [map_eq α h]
    intro x
    change (fun a b ↦ cutRel m x (α.toOrderHom a) (α.toOrderHom b)) =
      cutRel n ((cutMapFun α).toFun x)
    rw [hboundary, hboundary]
    exact boundaryCut_pullback α x

end HABook
