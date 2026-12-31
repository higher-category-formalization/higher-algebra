module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter4.CoproductColimits
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsLimitDiagram discreteDiagram discreteNerveVertex fullSubcategory
  simplicialJoinStdIso simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConeFunctor
  simplicialLeftConePoint)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 4.1.2.15 (p. 465).

Let `C` be an ∞-category which admits finite products. Then precomposition with the restricted
functor `Cut|N(Δₛᵒᵖ) : N(Δₛᵒᵖ) ⟶ Assoc⊗_nu` (Proposition 4.1.2.14) induces an equivalence of
∞-categories `Mon_{Assoc_nu}(C) ⟶ Mon^{nu}(C)` from `Assoc_nu`-monoid objects of `C`
(Definition 2.4.2.1) to nonunital monoid objects of `C` (Definition 4.1.2.12). -/
def nonunitalAssocMonoidEquiv : Prop :=
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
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
  let ΔsOp := (AsSmall.{u} SemiSimplexCategory)ᵒᵖ
  let NΔsOp : SSet.{u} := nerve ΔsOp
  let NAssocNu : SSet.{u} := nerve AssocNuObj
  let objS (n : ℕ) : ΔsOp := op (AsSmall.up.obj ⦋n⦌ₛ)
  let edgeInclSemi (n : ℕ) (i : ULift.{u} (Fin n)) : objS n ⟶ objS 1 :=
    (AsSmall.up.map (SemiSimplexCategory.homEquiv.symm
      (OrderEmbedding.ofStrictMono (fun j : Fin 2 ↦ if j = 0 then i.down.castSucc else i.down.succ)
        (by
          intro a b h
          fin_cases a <;> fin_cases b
          · exact (lt_irrefl _ h).elim
          · exact Fin.castSucc_lt_succ
          · exact (Nat.not_lt_zero _ h).elim
          · exact (lt_irrefl _ h).elim)))).op
  let ρAssocNu (n : ℕ) (i : ULift.{u} (Fin n)) :
      mkObj (FinitePointed.obj n) ⟶ mkObj (FinitePointed.obj 1) :=
    ⟨(ρ (FinitePointed.obj n) i, fun x y ↦ x = i ∧ y = i),
      by
        intro y
        cases y with
        | none => exact ⟨none, by simp [ρ]⟩
        | some j =>
          refine ⟨some i, ?_⟩
          have hj : j = ⟨0⟩ := by cases j with | up k => congr; exact Subsingleton.elim k 0
          simp [ρ, hj],
      fun _ _ h ↦ ⟨⟨0⟩, by simp [ρ, h.1], by simp [ρ, h.2]⟩,
      fun x _ h ↦ by by_cases hx : x = i <;> simp [ρ, hx] at h ⊢,
      fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2⟩,
      fun _ _ h _ ↦ h.1.trans h.2.symm,
      fun x y _ hx hy ↦ by
        by_cases hxi : x = i <;> by_cases hyi : y = i <;> simp [ρ, hxi, hyi] at hx hy ⊢⟩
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
  let isProductCone {A : Type u} {C : SSet.{u}} (x : C _⦋0⦌)
      (e : A → ((Δ[1] : SSet.{u}) ⟶ C)) : Prop :=
    ∃ q : simplicialLeftCone (nerve (Discrete A)) ⟶ C,
      simplicialLeftConePoint.app _ ≫ q = SSet.const x ∧
      (∀ a : A, simplicialLeftConeFunctor.map (discreteNerveVertex A a) ≫ q =
        (simplicialJoinStdIso 0 0).hom ≫ e a) ∧
      IsLimitDiagram q
  let admitsFiniteProducts (C : SSet.{u}) : Prop :=
    ∀ (n : ℕ) (x : ULift.{u} (Fin n) → C _⦋0⦌),
      ∃ q : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin n)))) ⟶ C,
        simplicialLeftConeDiagram.app _ ≫ q = discreteDiagram x ∧ IsLimitDiagram q
  let isAssocNuMonoid {C : SSet.{u}} (M : NAssocNu ⟶ C) : Prop :=
    ∀ n : ℕ, isProductCone (M.app (op ⦋0⦌) (ComposableArrows.mk₀ (mkObj (FinitePointed.obj n))))
      (fun i : ULift.{u} (Fin n) ↦ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (ρAssocNu n i)) ≫ M)
  let isNonunitalMonoid {C : SSet.{u}} (X : NΔsOp ⟶ C) : Prop :=
    ∀ n : ℕ, isProductCone (X.app (op ⦋0⦌) (ComposableArrows.mk₀ (objS n)))
      (fun i : ULift.{u} (Fin n) ↦ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (edgeInclSemi n i)) ≫ X)
  let MonAssocNu (C : SSet.{u}) : ((ihom NAssocNu).obj C).Subcomplex :=
    fullSubcategory ((ihom NAssocNu).obj C) fun M ↦
      isAssocNuMonoid ((functionSpaceVertexEquiv NAssocNu C).symm (HomotopyCategory.objEquiv M))
  let MonNu (C : SSet.{u}) : ((ihom NΔsOp).obj C).Subcomplex :=
    fullSubcategory ((ihom NΔsOp).obj C) fun X ↦
      isNonunitalMonoid ((functionSpaceVertexEquiv NΔsOp C).symm (HomotopyCategory.objEquiv X))
  ∃ CutNu : ΔsOp ⥤ AssocNuObj, isCutNuFunctor CutNu ∧
    ∀ (C : SSet.{u}) [C.Quasicategory], admitsFiniteProducts C →
      ∃ θ : (MonAssocNu C : SSet.{u}) ⟶ (MonNu C : SSet.{u}),
        θ ≫ (MonNu C).ι = (MonAssocNu C).ι ≫ (pre (nerveMap CutNu)).app C ∧
        IsCategoricalEquivalence θ

end HASpec
