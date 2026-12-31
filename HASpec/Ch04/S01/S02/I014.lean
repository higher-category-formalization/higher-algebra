module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory

@[expose] public section

open CategoryTheory HigherAlgebra Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge IsLocallyCocartesianEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.1.2.14 (p. 464).

The functor `Cut : N(Δᵒᵖ) ⟶ Assoc⊗` of Construction 4.1.2.9 restricts along the semisimplex
inclusion `Δₛ ⊆ Δ` (Definition 4.1.2.12) to a functor `Cut|N(Δₛᵒᵖ) : N(Δₛᵒᵖ) ⟶ Assoc⊗_nu` into
the nonunital associative ∞-operad `Assoc⊗_nu` (Variant 4.1.1.9 / Definition 5.4.4.1, spanned by
surjective pointed maps), and this restricted functor is an approximation to `Assoc⊗_nu`
(Definition 2.3.3.6). -/
def cutSemiSimplexIsApproximation : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ p = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧ inert f) ∧
      IsCocartesianEdge p e
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ p = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧ active f
  let isApproxFibration {X O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : X ⟶ O) : Prop :=
    IsCategoricalFibration f ∧
    (∀ (c : X _⦋0⦌) (N : FinitePointed.{u}),
      (f ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
      ∀ i : ULift.{u} (Fin N.arity),
        ∃ (c' : X _⦋0⦌) (e : Edge c c'),
          (f ≫ p).app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (ρ N i) ∧
          IsLocallyCocartesianEdge (f ≫ p) (SSet.yonedaEquiv.symm e.edge) ∧
          inertEdge p (SSet.yonedaEquiv.symm e.edge ≫ f)) ∧
    (∀ (c : X _⦋0⦌) (x : O _⦋0⦌) (α : Edge x (f.app (op ⦋0⦌) c)),
      activeEdge p (SSet.yonedaEquiv.symm α.edge) →
      ∃ (c' : X _⦋0⦌) (e : Edge c' c),
        f.app (op ⦋1⦌) e.edge = α.edge ∧
        IsCartesianEdge f (SSet.yonedaEquiv.symm e.edge))
  let isApproximation {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (f' : C ⟶ C') (f'' : C' ⟶ O),
      f' ≫ f'' = f ∧ IsCategoricalEquivalence f' ∧ isApproxFibration p f''
  let AssocNuObj := Σ _ : PUnit.{1}, FinitePointed.{u}
  let mkObj (M : FinitePointed.{u}) : AssocNuObj := ⟨PUnit.unit, M⟩
  let AssocNuHom (M N : AssocNuObj) : Type u :=
    {p : (M.2 ⟶ N.2) × (ULift.{u} (Fin M.2.arity) → ULift.{u} (Fin M.2.arity) → Prop) //
      Function.Surjective p.1.toFun ∧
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
  letI : SmallCategory AssocNuObj :=
    { Hom := AssocNuHom
      id := fun M ↦ ⟨(𝟙 M.2, fun x y ↦ x = y),
        fun x ↦ ⟨x, rfl⟩,
        fun _ _ h ↦ ⟨_, rfl, h ▸ rfl⟩,
        fun _ _ _ ↦ rfl,
        fun _ _ _ h₁ h₂ ↦ h₁.trans h₂,
        fun _ _ h _ ↦ h,
        fun _ _ _ hx hy ↦ Or.inl (Option.some.inj (hx.trans hy.symm))⟩
      comp := fun {M N P} f g ↦
        ⟨(f.1.1 ≫ g.1.1, compRel f.1.1 f.1.2 g.1.2),
          g.2.1.comp f.2.1,
          by
            rintro x y ⟨fx, fy, hfx, hfy, hle, _⟩
            rcases g.2.2.1 fx fy hle with ⟨k, hgx, hgy⟩
            exact ⟨k, by change g.1.1.toFun (f.1.1.toFun (some x)) = _; rw [hfx, hgx],
              by change g.1.1.toFun (f.1.1.toFun (some y)) = _; rw [hfy, hgy]⟩,
          by
            intro x k hk
            change g.1.1.toFun (f.1.1.toFun (some x)) = some k at hk
            cases hfx : f.1.1.toFun (some x) with
            | none => rw [hfx, g.1.1.map_point] at hk; contradiction
            | some fx =>
              rw [hfx] at hk
              exact ⟨fx, fx, hfx, hfx, g.2.2.2.1 fx k hk, fun _ ↦ f.2.2.2.1 x fx hfx⟩,
          by
            rintro x y z ⟨fx, fy, hfx, hfy, hg₁, hf₁⟩ ⟨fy', fz, hfy', hfz, hg₂, hf₂⟩
            have heq : fy' = fy := Option.some.inj (hfy'.symm.trans hfy)
            rw [heq] at hg₂ hf₂
            refine ⟨fx, fz, hfx, hfz, g.2.2.2.2.1 fx fy fz hg₁ hg₂, fun hxz ↦ ?_⟩
            rw [hxz] at hg₁
            have hzy : fz = fy := g.2.2.2.2.2.1 fz fy hg₁ hg₂
            exact f.2.2.2.2.1 x y z (hf₁ (hxz.trans hzy)) (hf₂ hzy.symm),
          by
            rintro x y ⟨fx, fy, hfx, hfy, hg₁, hf₁⟩ ⟨fy', fx', hfy', hfx', hg₂, hf₂⟩
            have h₁ : fx' = fx := Option.some.inj (hfx'.symm.trans hfx)
            have h₂ : fy' = fy := Option.some.inj (hfy'.symm.trans hfy)
            rw [h₁, h₂] at hg₂ hf₂
            have heq : fx = fy := g.2.2.2.2.2.1 fx fy hg₁ hg₂
            exact f.2.2.2.2.2.1 x y (hf₁ heq) (hf₂ heq.symm),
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
                  rcases f.2.2.2.2.2.2 x y fy hfx hfy with hxy | hyx
                  · exact Or.inl ⟨fy, fy, hfx, hfy, g.2.2.2.1 fy k hxk, fun _ ↦ hxy⟩
                  · exact Or.inr ⟨fy, fy, hfy, hfx, g.2.2.2.1 fy k hyk, fun _ ↦ hyx⟩
                · rcases g.2.2.2.2.2.2 fx fy k hxk hyk with hxy | hyx
                  · exact Or.inl ⟨fx, fy, hfx, hfy, hxy, fun hc ↦ (h hc).elim⟩
                  · exact Or.inr ⟨fy, fx, hfy, hfx, hyx, fun hc ↦ (h hc.symm).elim⟩⟩
      id_comp := fun {M N} g ↦
        Subtype.ext (Prod.ext (Category.id_comp g.1.1) (idCompRel g.1.2))
      comp_id := fun {M N} f ↦
        Subtype.ext (Prod.ext (Category.comp_id f.1.1) (compIdRel f.1.1 f.1.2 f.2.2.1))
      assoc := fun {M N P Q} f g h ↦
        Subtype.ext (Prod.ext (Category.assoc f.1.1 g.1.1 h.1.1)
          (assocRel f.1.1 g.1.1 f.1.2 g.1.2 h.1.2)) }
  let pAssocNu : AssocNuObj ⥤ FinitePointed.{u} :=
    { obj := fun M ↦ M.2
      map := fun f ↦ f.1.1
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let ΔsOp := (AsSmall.{u} SemiSimplexCategory)ᵒᵖ
  let objS (n : ℕ) : ΔsOp := op (AsSmall.up.obj ⦋n⦌ₛ)
  let isCutNuFunctor (CutNu : ΔsOp ⥤ AssocNuObj) : Prop :=
    ∃ hobj : ∀ n : ℕ, CutNu.obj (objS n) = mkObj (FinitePointed.obj n),
      ∀ {n m : ℕ} (α : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ),
        let f : AssocNuHom (mkObj (FinitePointed.obj m)) (mkObj (FinitePointed.obj n)) :=
          eqToHom (hobj m).symm ≫ CutNu.map (AsSmall.up.map α).op ≫ eqToHom (hobj n)
        let e := SemiSimplexCategory.homEquiv α
        (∀ (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)),
          f.1.1.toFun (some i) = some j ↔
            e j.down.castSucc ≤ i.down.castSucc ∧ i.down.castSucc < e j.down.succ) ∧
        (∀ x y : ULift.{u} (Fin m),
          f.1.2 x y ↔
            (∃ j, f.1.1.toFun (some x) = some j ∧ f.1.1.toFun (some y) = some j) ∧
              x.down ≤ y.down)
  ∃ CutNu : ΔsOp ⥤ AssocNuObj, isCutNuFunctor CutNu ∧
    isApproximation (nerveMap pAssocNu) (nerveMap CutNu)

end HASpec
