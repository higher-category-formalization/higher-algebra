module

public import HigherAlgebra.FinitePointed.Defs

@[expose] public section

open CategoryTheory HigherAlgebra Opposite SSet
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Construction 4.1.2.9 (pp. 462–463).

A cut in `[n]` is an equivalence relation on `[n]` with at most two equivalence classes, each of
which is a convex subset of `[n]`. The set of cuts `Cut([n])` is in canonical bijection with
`⟨n⟩`, carrying the basepoint `*` to the trivial (one-class) equivalence relation and `i ∈ ⟨n⟩°`
(0-indexed as `i : Fin n`) to the two-class partition `{0, …, i} ∪ {i + 1, …, n}`.

Pulling back cuts along `α : [n] ⟶ [m]` in `Δ`, with each non-basepoint fiber linearly ordered
by inclusion of lower classes (equivalently, the usual ordering on `⟨m⟩°`, correcting the printed
typo "`⟨n⟩°`" on p. 463), defines a unique functor `Cut : Δᵒᵖ ⥤ Assoc⊗` into the associative
operad category `Assoc⊗` (Definition 4.1.1.3 / Remark 4.1.1.4) satisfying:
* `(1)` `Cut([n]) = ⟨n⟩` for every `n ≥ 0`;
* `(2)` for every `α : [n] ⟶ [m]` in `Δ`, `Cut(α)(i) = j` iff `α(j - 1) < i ≤ α(j)` (0-indexed:
  `α(j.castSucc) ≤ i.castSucc < α(j.succ)`) and `Cut(α)(i) = *` otherwise, with each
  non-basepoint fiber linearly ordered by its usual ordering in `⟨m⟩°`.

Here `Assoc⊗` is written out directly as in Remark 4.1.1.4: objects are finite pointed sets `⟨n⟩`
(tagged as `Σ _ : PUnit, FinitePointed` to keep its `SmallCategory` instance separate from
`FinitePointed`), and morphisms `M ⟶ N` are pointed maps `α : M ⟶ N` together with a linear
ordering on each non-basepoint fiber `α⁻¹{j}` (represented as a partial relation supported on
equal non-basepoint fibers), composed lexicographically. -/
def cutFunctor : Prop :=
  let AssocObj := Σ _ : PUnit.{1}, FinitePointed.{u}
  let mkObj (M : FinitePointed.{u}) : AssocObj := ⟨PUnit.unit, M⟩
  let AssocHom (M N : AssocObj) : Type u :=
    {p : (M.2 ⟶ N.2) × (ULift.{u} (Fin M.2.arity) → ULift.{u} (Fin M.2.arity) → Prop) //
      (∀ x y, p.2 x y → ∃ j, p.1.toFun (some x) = some j ∧ p.1.toFun (some y) = some j) ∧
      (∀ x j, p.1.toFun (some x) = some j → p.2 x x) ∧
      (∀ x y z, p.2 x y → p.2 y z → p.2 x z) ∧
      (∀ x y, p.2 x y → p.2 y x → x = y) ∧
      (∀ x y j, p.1.toFun (some x) = some j → p.1.toFun (some y) = some j → p.2 x y ∨ p.2 y x)}
  let compRel {M N : FinitePointed.{u}} (f : M ⟶ N)
      (rf : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop)
      (rg : ULift.{u} (Fin N.arity) → ULift.{u} (Fin N.arity) → Prop)
      (x y : ULift.{u} (Fin M.arity)) : Prop :=
    ∃ fx fy, f.toFun (some x) = some fx ∧ f.toFun (some y) = some fy ∧
      rg fx fy ∧ (fx = fy → rf x y)
  have idCompRel : ∀ {M : FinitePointed.{u}}
      (rg : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop),
      compRel (𝟙 M) (fun x y ↦ x = y) rg = rg := by
    intro M rg; funext x y; apply propext; constructor
    · rintro ⟨fx, fy, hfx, hfy, hg, _⟩
      cases Option.some.inj hfx; cases Option.some.inj hfy; exact hg
    · intro hg; exact ⟨x, y, rfl, rfl, hg, id⟩
  have compIdRel : ∀ {M N : FinitePointed.{u}} (f : M ⟶ N)
      (rf : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop),
      (∀ x y, rf x y → ∃ j, f.toFun (some x) = some j ∧ f.toFun (some y) = some j) →
      compRel f rf (fun x y ↦ x = y) = rf := by
    intro M N f rf hdom; funext x y; apply propext; constructor
    · rintro ⟨_, _, _, _, heq, hf⟩; exact hf heq
    · intro hf; rcases hdom x y hf with ⟨j, hx, hy⟩; exact ⟨j, j, hx, hy, rfl, fun _ ↦ hf⟩
  have assocRel : ∀ {M N P : FinitePointed.{u}} (f : M ⟶ N) (g : N ⟶ P)
      (rf : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop)
      (rg : ULift.{u} (Fin N.arity) → ULift.{u} (Fin N.arity) → Prop)
      (rh : ULift.{u} (Fin P.arity) → ULift.{u} (Fin P.arity) → Prop),
      compRel (f ≫ g) (compRel f rf rg) rh = compRel f rf (compRel g rg rh) := by
    intro M N P f g rf rg rh
    funext x y; apply propext; constructor
    · rintro ⟨gx, gy, hgx, hgy, hh, hfg⟩
      change g.toFun (f.toFun (some x)) = some gx at hgx
      change g.toFun (f.toFun (some y)) = some gy at hgy
      cases hfx : f.toFun (some x) with
      | none => rw [hfx, g.map_point] at hgx; contradiction
      | some fx =>
        cases hfy : f.toFun (some y) with
        | none => rw [hfy, g.map_point] at hgy; contradiction
        | some fy =>
          rw [hfx] at hgx; rw [hfy] at hgy
          refine ⟨fx, fy, hfx, hfy, ⟨gx, gy, hgx, hgy, hh, fun hge ↦ ?_⟩, fun hfe ↦ ?_⟩
          · rcases hfg hge with ⟨fx', fy', hfx', hfy', hg', _⟩
            have h₁ : fx' = fx := Option.some.inj (hfx'.symm.trans hfx)
            have h₂ : fy' = fy := Option.some.inj (hfy'.symm.trans hfy)
            rwa [h₁, h₂] at hg'
          · rw [hfe] at hgx
            have hge : gx = gy := Option.some.inj (hgx.symm.trans hgy)
            rcases hfg hge with ⟨fx', fy', hfx', hfy', _, hf'⟩
            have h₁ : fx' = fx := Option.some.inj (hfx'.symm.trans hfx)
            have h₂ : fy' = fy := Option.some.inj (hfy'.symm.trans hfy)
            exact hf' (h₁.trans (hfe.trans h₂.symm))
    · rintro ⟨fx, fy, hfx, hfy, ⟨gx, gy, hgx, hgy, hh, hg⟩, hf⟩
      exact ⟨gx, gy, by change g.toFun (f.toFun (some x)) = _; rw [hfx, hgx],
        by change g.toFun (f.toFun (some y)) = _; rw [hfy, hgy],
        hh, fun hge ↦ ⟨fx, fy, hfx, hfy, hg hge, hf⟩⟩
  letI : SmallCategory AssocObj :=
    { Hom := AssocHom
      id := fun M ↦ ⟨(𝟙 M.2, fun x y ↦ x = y),
        fun _ _ h ↦ ⟨_, rfl, h ▸ rfl⟩,
        fun _ _ _ ↦ rfl,
        fun _ _ _ h₁ h₂ ↦ h₁.trans h₂,
        fun _ _ h _ ↦ h,
        fun _ _ _ hx hy ↦ Or.inl (Option.some.inj (hx.trans hy.symm))⟩
      comp := fun {M N P} f g ↦
        ⟨(f.1.1 ≫ g.1.1, compRel f.1.1 f.1.2 g.1.2),
          by
            rintro x y ⟨fx, fy, hfx, hfy, hle, _⟩
            rcases g.2.1 fx fy hle with ⟨k, hgx, hgy⟩
            exact ⟨k, by change g.1.1.toFun (f.1.1.toFun (some x)) = _; rw [hfx, hgx],
              by change g.1.1.toFun (f.1.1.toFun (some y)) = _; rw [hfy, hgy]⟩,
          by
            intro x k hk
            change g.1.1.toFun (f.1.1.toFun (some x)) = some k at hk
            cases hfx : f.1.1.toFun (some x) with
            | none => rw [hfx, g.1.1.map_point] at hk; contradiction
            | some fx =>
              rw [hfx] at hk
              exact ⟨fx, fx, hfx, hfx, g.2.2.1 fx k hk, fun _ ↦ f.2.2.1 x fx hfx⟩,
          by
            rintro x y z ⟨fx, fy, hfx, hfy, hg₁, hf₁⟩ ⟨fy', fz, hfy', hfz, hg₂, hf₂⟩
            have heq : fy' = fy := Option.some.inj (hfy'.symm.trans hfy)
            rw [heq] at hg₂ hf₂
            refine ⟨fx, fz, hfx, hfz, g.2.2.2.1 fx fy fz hg₁ hg₂, fun hxz ↦ ?_⟩
            rw [hxz] at hg₁
            have hzy : fz = fy := g.2.2.2.2.1 fz fy hg₁ hg₂
            exact f.2.2.2.1 x y z (hf₁ (hxz.trans hzy)) (hf₂ hzy.symm),
          by
            rintro x y ⟨fx, fy, hfx, hfy, hg₁, hf₁⟩ ⟨fy', fx', hfy', hfx', hg₂, hf₂⟩
            have h₁ : fx' = fx := Option.some.inj (hfx'.symm.trans hfx)
            have h₂ : fy' = fy := Option.some.inj (hfy'.symm.trans hfy)
            rw [h₁, h₂] at hg₂ hf₂
            have heq : fx = fy := g.2.2.2.2.1 fx fy hg₁ hg₂
            exact f.2.2.2.2.1 x y (hf₁ heq) (hf₂ heq.symm),
          by
            intro x y k hxk hyk
            change g.1.1.toFun (f.1.1.toFun (some x)) = some k at hxk
            change g.1.1.toFun (f.1.1.toFun (some y)) = some k at hyk
            cases hfx : f.1.1.toFun (some x) with
            | none => rw [hfx, g.1.1.map_point] at hxk; contradiction
            | some fx =>
              cases hfy : f.1.1.toFun (some y) with
              | none => rw [hfy, g.1.1.map_point] at hyk; contradiction
              | some fy =>
                rw [hfx] at hxk; rw [hfy] at hyk
                by_cases h : fx = fy
                · rw [h] at hfx hxk
                  rcases f.2.2.2.2.2 x y fy hfx hfy with hxy | hyx
                  · exact Or.inl ⟨fy, fy, hfx, hfy, g.2.2.1 fy k hxk, fun _ ↦ hxy⟩
                  · exact Or.inr ⟨fy, fy, hfy, hfx, g.2.2.1 fy k hyk, fun _ ↦ hyx⟩
                · rcases g.2.2.2.2.2 fx fy k hxk hyk with hxy | hyx
                  · exact Or.inl ⟨fx, fy, hfx, hfy, hxy, fun hc ↦ (h hc).elim⟩
                  · exact Or.inr ⟨fy, fx, hfy, hfx, hyx, fun hc ↦ (h hc.symm).elim⟩⟩
      id_comp := fun {M N} g ↦
        Subtype.ext (Prod.ext (Category.id_comp g.1.1) (idCompRel g.1.2))
      comp_id := fun {M N} f ↦
        Subtype.ext (Prod.ext (Category.comp_id f.1.1) (compIdRel f.1.1 f.1.2 f.2.1))
      assoc := fun {M N P Q} f g h ↦
        Subtype.ext (Prod.ext (Category.assoc f.1.1 g.1.1 h.1.1)
          (assocRel f.1.1 g.1.1 f.1.2 g.1.2 h.1.2)) }
  let Δop := (AsSmall.{u} SimplexCategory)ᵒᵖ
  let obj (n : ℕ) : Δop := op (AsSmall.up.obj ⦋n⦌)
  let IsCut (n : ℕ) (r : Fin (n + 1) → Fin (n + 1) → Prop) : Prop :=
    Equivalence r ∧
    (∀ a b c : Fin (n + 1), a ≤ b → b ≤ c → r a c → r a b) ∧
    (∀ a b c : Fin (n + 1), r a b ∨ r a c ∨ r b c)
  let cutRel (n : ℕ) : Option (ULift.{u} (Fin n)) → (Fin (n + 1) → Fin (n + 1) → Prop)
    | none => fun _ _ ↦ True
    | some i => fun a b ↦ (a ≤ i.down.castSucc ↔ b ≤ i.down.castSucc)
  let isCutFunctor (Cut : Δop ⥤ AssocObj) : Prop :=
    ∃ hobj : ∀ n : ℕ, Cut.obj (obj n) = mkObj (FinitePointed.obj n),
      ∀ {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌),
        let f : AssocHom (mkObj (FinitePointed.obj m)) (mkObj (FinitePointed.obj n)) :=
          eqToHom (hobj m).symm ≫ Cut.map (AsSmall.up.map α).op ≫ eqToHom (hobj n)
        (∀ (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)),
          f.1.1.toFun (some i) = some j ↔
            α.toOrderHom j.down.castSucc ≤ i.down.castSucc ∧
              i.down.castSucc < α.toOrderHom j.down.succ) ∧
        (∀ x y : ULift.{u} (Fin m),
          f.1.2 x y ↔
            (∃ j, f.1.1.toFun (some x) = some j ∧ f.1.1.toFun (some y) = some j) ∧
              x.down ≤ y.down)
  (∀ n : ℕ,
    Function.Bijective (fun x : Option (ULift.{u} (Fin n)) ↦
      (⟨cutRel n x, by
        cases x with
        | none =>
          exact ⟨⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩,
            fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ ↦ Or.inl trivial⟩
        | some i =>
          exact ⟨⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩,
            fun a b c hab hbc hac ↦ ⟨fun ha ↦ hbc.trans (hac.1 ha), fun hb ↦ hab.trans hb⟩,
            fun a b c ↦ by by_cases ha : a ≤ i.down.castSucc <;>
              by_cases hb : b ≤ i.down.castSucc <;>
              by_cases hc : c ≤ i.down.castSucc <;> simp [cutRel, ha, hb, hc]⟩⟩ :
        {r // IsCut n r}))) ∧
  (∃ Cut : Δop ⥤ AssocObj,
    isCutFunctor Cut ∧
    (∀ Cut' : Δop ⥤ AssocObj, isCutFunctor Cut' → Cut' = Cut) ∧
    ∀ (hobj : ∀ n : ℕ, Cut.obj (obj n) = mkObj (FinitePointed.obj n)) {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌),
      let f : AssocHom (mkObj (FinitePointed.obj m)) (mkObj (FinitePointed.obj n)) :=
        eqToHom (hobj m).symm ≫ Cut.map (AsSmall.up.map α).op ≫ eqToHom (hobj n)
      ∀ x : Option (ULift.{u} (Fin m)),
        (fun a b : Fin (n + 1) ↦ cutRel m x (α.toOrderHom a) (α.toOrderHom b)) =
          cutRel n (f.1.1.toFun x))

end HASpec
