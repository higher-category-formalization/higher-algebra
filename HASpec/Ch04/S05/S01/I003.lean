module

public import HASpec.Ch04.S05.S01.I001
public import Mathlib.CategoryTheory.Category.Cat.AsSmall
public import Mathlib.Data.Finset.Max

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (nerveEdge overMappingSpace)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

namespace Ch04S05S01

private theorem yonedaEquiv_stdSimplex_map_comp' {X : SSet.{u}} {m n : SimplexCategoryᵒᵖ}
    (φ : m ⟶ n) (f : stdSimplex.obj m.unop ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.map φ.unop ≫ f) = X.map φ (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  have h := NatTrans.naturality_apply f φ (stdSimplex.objEquiv.symm (𝟙 m.unop))
  have h1 : ((stdSimplex.obj m.unop).map φ) (stdSimplex.objEquiv.symm (𝟙 m.unop)) =
      stdSimplex.objEquiv.symm φ.unop := by
    change stdSimplex.objEquiv.symm (φ.unop ≫ 𝟙 m.unop) = stdSimplex.objEquiv.symm φ.unop
    rw [Category.comp_id]
  rw [h1] at h
  exact h

private theorem pushforwardSimplex_fiber_app_eq {K S T C : SSet.{u}}
    {e₀ : K ⟶ S} {e₁ : K ⟶ T} {p : C ⟶ T} {n k : SimplexCategoryᵒᵖ}
    {s₁ s₂ : PushforwardSimplex e₀ e₁ p n} (h : s₁ = s₂)
    (a : (stdSimplex.obj n.unop).obj k) (b : K.obj k)
    (h1 : s₁.base.app k a = e₀.app k b) (h2 : s₂.base.app k a = e₀.app k b) :
    s₁.fiber.app k ⟨(a, b), h1⟩ = s₂.fiber.app k ⟨(a, b), h2⟩ := by
  subst h
  rfl

private theorem delta0_obj_eq {n : SimplexCategoryᵒᵖ} (a b : (Δ[0] : SSet.{u}).obj n) : a = b :=
  ULift.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
    Fin.ext (by
      have h1 : (a.down.toOrderHom i).val < 1 := (a.down.toOrderHom i).isLt
      have h2 : (b.down.toOrderHom i).val < 1 := (b.down.toOrderHom i).isLt
      omega))))

private theorem const_app_eq_map {X : SSet.{u}} (v : X _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (y : (Δ[0] : SSet.{u}).obj n) :
    (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X).app n y =
      X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v := by
  have hy : y = (Δ[0] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := delta0_obj_eq _ _
  rw [hy]
  have hnat := NatTrans.naturality_apply (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X)
    (SimplexCategory.const n.unop ⦋0⦌ 0).op (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  have hv : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X).app (op ⦋0⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = v := by
    simp
  exact hnat.trans (congrArg (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op) hv)

private theorem composableArrows_mk₁_eq {C : Type u} [Category C] {X Y : C}
    (a : ComposableArrows C 1) (f : X ⟶ Y)
    (h0 : a.obj 0 = X) (h1 : a.obj 1 = Y)
    (hm : a.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = eqToHom h0 ≫ f ≫ eqToHom h1.symm) :
    a = ComposableArrows.mk₁ f := by
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · fin_cases i
    · exact h0
    · exact h1
  · have hi0 : i = 0 := Nat.lt_one_iff.1 hi
    subst hi0
    exact hm

private theorem nerveEdge_eq_of_app_id {C : Type u} [Category C] {X Y : C}
    {e : (Δ[1] : SSet.{u}) ⟶ nerve C} {f : X ⟶ Y}
    (h0 : (e.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).obj 0 = X)
    (h1 : (e.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).obj 1 = Y)
    (hm : (e.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).map
        (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = eqToHom h0 ≫ f ≫ eqToHom h1.symm) :
    e = nerveEdge f := by
  apply SSet.yonedaEquiv.injective
  have hr : SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f := by
    dsimp [nerveEdge]
    exact Equiv.apply_symm_apply _ _
  exact (composableArrows_mk₁_eq _ f h0 h1 hm).trans hr.symm

private theorem nerveEdge_comp_nerveMap {C D : Type u} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    nerveEdge f ≫ nerveMap F = nerveEdge (F.map f) :=
  nerveEdge_eq_of_app_id rfl rfl
    ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

private theorem yonedaEquiv_symm_const_app {S : SSet.{u}} (v : S _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (y : (Δ[0] : SSet.{u}).obj n) :
    SSet.yonedaEquiv.symm ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ S).app n y) =
      SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫ SSet.const v := by
  have h1 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm y ≫ SSet.const v) =
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ S).app n y := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [← h1, Equiv.symm_apply_apply]
  congr 1
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem strictPullback_comm {A B S : SSet.{u}} (f : A ⟶ S) (g : B ⟶ S) :
    strictPullbackFst f g ≫ f = strictPullbackSnd f g ≫ g := by
  ext n x
  exact x.2

private theorem strictPullbackLift_fst {X A B S : SSet.{u}} {f : A ⟶ S} {g : B ⟶ S}
    (u : X ⟶ A) (v : X ⟶ B) (h : u ≫ f = v ≫ g) :
    strictPullbackLift u v h ≫ strictPullbackFst f g = u :=
  rfl

private theorem strictPullbackLift_snd {X A B S : SSet.{u}} {f : A ⟶ S} {g : B ⟶ S}
    (u : X ⟶ A) (v : X ⟶ B) (h : u ≫ f = v ≫ g) :
    strictPullbackLift u v h ≫ strictPullbackSnd f g = v :=
  rfl

private theorem nerve_const_eq {C : Type u} [Category C] {S : SSet.{u}} (X : C)
    (F : S ⟶ nerve C)
    (hobj : ∀ n (s : S.obj n) (k : Fin (n.unop.len + 1)), (F.app n s).obj k = X)
    (hmap : ∀ n (s : S.obj n) (i : ℕ) (hi : i < n.unop.len),
      (F.app n s).map (homOfLE (Nat.le_succ i)) =
        eqToHom (hobj n s ⟨i, Nat.lt_succ_of_lt hi⟩) ≫ 𝟙 X ≫
          eqToHom (hobj n s ⟨i + 1, Nat.succ_lt_succ hi⟩).symm) :
    F = SSet.stdSimplex.isTerminalObj₀.from S ≫ SSet.const (ComposableArrows.mk₀ X) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  refine ComposableArrows.ext (fun k ↦ hobj n s k) (fun i hi ↦ ?_)
  exact hmap n s i hi

/-! ### The associative ∞-operad `Assoc⊗` (HA Remark 4.1.1.4) -/

/-- Objects of the category `Assoc⊗` (HA Remark 4.1.1.4): finite pointed sets `⟨n⟩`. -/
structure AssocOperad : Type u where
  obj : FinitePointed.{u}

/-- Morphisms in `Assoc⊗` (HA Remark 4.1.1.4): maps `α : ⟨m⟩ ⟶ ⟨n⟩` in `Fin∗` together with a
strict linear ordering on each fiber `α⁻¹{i}` (`i ∈ ⟨n⟩°`), represented globally as a relation
`lt` supported on pairs lying in the same non-basepoint fiber. -/
structure AssocHom (M N : AssocOperad.{u}) : Type u where
  toFinStar : M.obj ⟶ N.obj
  lt : ULift.{u} (Fin M.obj.arity) → ULift.{u} (Fin M.obj.arity) → Prop
  same_fiber : ∀ {x y}, lt x y →
    ∃ i, toFinStar.toFun (some x) = some i ∧ toFinStar.toFun (some y) = some i
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ {x y i}, toFinStar.toFun (some x) = some i → toFinStar.toFun (some y) = some i →
    x ≠ y → lt x y ∨ lt y x

@[ext]
theorem AssocHom.ext {M N : AssocOperad.{u}} {f g : AssocHom M N}
    (hmap : f.toFinStar = g.toFinStar) (hlt : ∀ x y, f.lt x y ↔ g.lt x y) : f = g := by
  cases f; cases g
  simp only at hmap hlt
  subst hmap
  have hlt' : _ = _ := funext fun x ↦ funext fun y ↦ propext (hlt x y)
  subst hlt'
  rfl

/-- Helper: if `(f ≫ g) (some x) = some k` in `Fin∗`, then `f (some x) ≠ none`. -/
theorem finStar_comp_some_fst {M N P : FinitePointed.{u}} (f : M ⟶ N) (g : N ⟶ P)
    {x : ULift.{u} (Fin M.arity)} {k : ULift.{u} (Fin P.arity)}
    (h : (f ≫ g).toFun (some x) = some k) :
    ∃ y : ULift.{u} (Fin N.arity), f.toFun (some x) = some y ∧ g.toFun (some y) = some k := by
  cases hfx : f.toFun (some x) with
  | none =>
    have hnone : (f ≫ g).toFun (some x) = none := by
      change g.toFun (f.toFun (some x)) = none
      rw [hfx]
      exact g.map_point
    rw [h] at hnone
    exact absurd hnone (by simp)
  | some y =>
    refine ⟨y, rfl, ?_⟩
    change g.toFun (f.toFun (some x)) = some k at h
    rwa [hfx] at h

/-- Identity morphism in `Assoc⊗`. -/
def AssocHom.id (M : AssocOperad.{u}) : AssocHom M M where
  toFinStar := 𝟙 M.obj
  lt _ _ := False
  same_fiber h := False.elim h
  irrefl _ h := h
  trans h _ := False.elim h
  total := by
    intro x y i hx hy hne
    have : x = y := Option.some.inj (hx.trans hy.symm)
    exact absurd this hne

/-- Lexicographic composition of morphisms in `Assoc⊗`. -/
def AssocHom.comp {M N P : AssocOperad.{u}} (f : AssocHom M N) (g : AssocHom N P) :
    AssocHom M P where
  toFinStar := f.toFinStar ≫ g.toFinStar
  lt x y :=
    ∃ (ix iy : ULift.{u} (Fin N.obj.arity)),
      f.toFinStar.toFun (some x) = some ix ∧
      f.toFinStar.toFun (some y) = some iy ∧
      (g.lt ix iy ∨ (ix = iy ∧ (∃ k, g.toFinStar.toFun (some ix) = some k) ∧ f.lt x y))
  same_fiber := by
    intro x y h
    rcases h with ⟨ix, iy, hfx, hfy, hlt | ⟨rfl, ⟨k, hk⟩, _⟩⟩
    · rcases g.same_fiber hlt with ⟨k, hgx, hgy⟩
      exact ⟨k, by change g.toFinStar.toFun (f.toFinStar.toFun (some x)) = some k; rw [hfx, hgx],
        by change g.toFinStar.toFun (f.toFinStar.toFun (some y)) = some k; rw [hfy, hgy]⟩
    · exact ⟨k, by change g.toFinStar.toFun (f.toFinStar.toFun (some x)) = some k; rw [hfx, hk],
        by change g.toFinStar.toFun (f.toFinStar.toFun (some y)) = some k; rw [hfy, hk]⟩
  irrefl := by
    intro x h
    rcases h with ⟨ix, iy, hfx, hfy, hlt | ⟨_, _, hfx'⟩⟩
    · have : ix = iy := Option.some.inj (hfx.symm.trans hfy)
      subst this
      exact g.irrefl ix hlt
    · exact f.irrefl x hfx'
  trans := by
    intro x y z hxy hyz
    rcases hxy with ⟨ix, iy, hfx, hfy, h1⟩
    rcases hyz with ⟨iy', iz, hfy', hfz, h2⟩
    have : iy = iy' := Option.some.inj (hfy.symm.trans hfy')
    subst this
    refine ⟨ix, iz, hfx, hfz, ?_⟩
    rcases h1 with h1 | ⟨rfl, ⟨k, hk⟩, hf1⟩
    · rcases h2 with h2 | ⟨rfl, _, _⟩
      · exact Or.inl (g.trans h1 h2)
      · exact Or.inl h1
    · rcases h2 with h2 | ⟨rfl, _, hf2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, ⟨k, hk⟩, f.trans hf1 hf2⟩
  total := by
    intro x y k hx hy hne
    rcases finStar_comp_some_fst f.toFinStar g.toFinStar hx with ⟨ix, hfx, hgx⟩
    rcases finStar_comp_some_fst f.toFinStar g.toFinStar hy with ⟨iy, hfy, hgy⟩
    by_cases hixy : ix = iy
    · subst hixy
      rcases f.total hfx hfy hne with hlt | hlt
      · exact Or.inl ⟨ix, ix, hfx, hfy, Or.inr ⟨rfl, ⟨k, hgx⟩, hlt⟩⟩
      · exact Or.inr ⟨ix, ix, hfy, hfx, Or.inr ⟨rfl, ⟨k, hgx⟩, hlt⟩⟩
    · rcases g.total hgx hgy hixy with hlt | hlt
      · exact Or.inl ⟨ix, iy, hfx, hfy, Or.inl hlt⟩
      · exact Or.inr ⟨iy, ix, hfy, hfx, Or.inl hlt⟩

theorem AssocHom.id_comp {M N : AssocOperad.{u}} (f : AssocHom M N) :
    AssocHom.comp (AssocHom.id M) f = f := by
  refine AssocHom.ext (Category.id_comp f.toFinStar) ?_
  intro x y
  constructor
  · rintro ⟨ix, iy, hix, hiy, hlt | ⟨rfl, _, hf⟩⟩
    · have hx : x = ix := Option.some.inj hix
      have hy : y = iy := Option.some.inj hiy
      subst hx; subst hy; exact hlt
    · exact False.elim hf
  · intro hf
    exact ⟨x, y, rfl, rfl, Or.inl hf⟩

theorem AssocHom.comp_id {M N : AssocOperad.{u}} (f : AssocHom M N) :
    AssocHom.comp f (AssocHom.id N) = f := by
  refine AssocHom.ext (Category.comp_id f.toFinStar) ?_
  intro x y
  constructor
  · rintro ⟨ix, iy, hfx, hfy, hlt | ⟨rfl, _, hf⟩⟩
    · exact False.elim hlt
    · exact hf
  · intro hf
    rcases f.same_fiber hf with ⟨k, hfx, hfy⟩
    exact ⟨k, k, hfx, hfy, Or.inr ⟨rfl, ⟨k, rfl⟩, hf⟩⟩

theorem AssocHom.assoc {W X Y Z : AssocOperad.{u}}
    (f : AssocHom W X) (g : AssocHom X Y) (h : AssocHom Y Z) :
    AssocHom.comp (AssocHom.comp f g) h = AssocHom.comp f (AssocHom.comp g h) := by
  refine AssocHom.ext (Category.assoc f.toFinStar g.toFinStar h.toFinStar) ?_
  intro x y
  constructor
  · rintro ⟨jx, jy, hfgx, hfgy, hlt | ⟨rfl, ⟨k, hk⟩, hfg_lt⟩⟩
    · rcases finStar_comp_some_fst f.toFinStar g.toFinStar hfgx with ⟨ix, hfx, hgx⟩
      rcases finStar_comp_some_fst f.toFinStar g.toFinStar hfgy with ⟨iy, hfy, hgy⟩
      exact ⟨ix, iy, hfx, hfy, Or.inl ⟨jx, jy, hgx, hgy, Or.inl hlt⟩⟩
    · rcases hfg_lt with ⟨ix, iy, hfx, hfy, hglt | ⟨rfl, ⟨j', hj'⟩, hflt⟩⟩
      · have hgx : g.toFinStar.toFun (some ix) = some jx := by
          change g.toFinStar.toFun (f.toFinStar.toFun (some x)) = some jx at hfgx
          rwa [hfx] at hfgx
        have hgy : g.toFinStar.toFun (some iy) = some jx := by
          change g.toFinStar.toFun (f.toFinStar.toFun (some y)) = some jx at hfgy
          rwa [hfy] at hfgy
        exact ⟨ix, iy, hfx, hfy, Or.inl ⟨jx, jx, hgx, hgy, Or.inr ⟨rfl, ⟨k, hk⟩, hglt⟩⟩⟩
      · have hgx : g.toFinStar.toFun (some ix) = some jx := by
          change g.toFinStar.toFun (f.toFinStar.toFun (some x)) = some jx at hfgx
          rwa [hfx] at hfgx
        refine ⟨ix, ix, hfx, hfy, Or.inr ⟨rfl, ⟨k, ?_⟩, hflt⟩⟩
        change h.toFinStar.toFun (g.toFinStar.toFun (some ix)) = some k
        rw [hgx, hk]
  · rintro ⟨ix, iy, hfx, hfy, hgh_lt | ⟨rfl, ⟨k, hk⟩, hflt⟩⟩
    · rcases hgh_lt with ⟨jx, jy, hgx, hgy, hhlt | ⟨rfl, ⟨k, hk⟩, hglt⟩⟩
      · refine ⟨jx, jy, ?_, ?_, Or.inl hhlt⟩
        · change g.toFinStar.toFun (f.toFinStar.toFun (some x)) = some jx; rw [hfx, hgx]
        · change g.toFinStar.toFun (f.toFinStar.toFun (some y)) = some jy; rw [hfy, hgy]
      · refine ⟨jx, jx, ?_, ?_, Or.inr ⟨rfl, ⟨k, hk⟩, ⟨ix, iy, hfx, hfy, Or.inl hglt⟩⟩⟩
        · change g.toFinStar.toFun (f.toFinStar.toFun (some x)) = some jx; rw [hfx, hgx]
        · change g.toFinStar.toFun (f.toFinStar.toFun (some y)) = some jx; rw [hfy, hgy]
    · rcases finStar_comp_some_fst g.toFinStar h.toFinStar hk with ⟨jx, hgx, hhk⟩
      refine ⟨jx, jx, ?_, ?_, Or.inr ⟨rfl, ⟨k, hhk⟩, ⟨ix, ix, hfx, hfy, Or.inr ⟨rfl, ⟨jx, hgx⟩, hflt⟩⟩⟩⟩
      · change g.toFinStar.toFun (f.toFinStar.toFun (some x)) = some jx; rw [hfx, hgx]
      · change g.toFinStar.toFun (f.toFinStar.toFun (some y)) = some jx; rw [hfy, hgx]

instance : SmallCategory AssocOperad.{u} where
  Hom := AssocHom
  id := AssocHom.id
  comp := AssocHom.comp
  id_comp := AssocHom.id_comp
  comp_id := AssocHom.comp_id
  assoc := AssocHom.assoc

/-- Forgetful functor `Assoc⊗ ⥤ Fin∗`. -/
def assocForget : AssocOperad.{u} ⥤ FinitePointed.{u} where
  obj M := M.obj
  map f := AssocHom.toFinStar f

/-- The associative ∞-operad `Assoc⊗ = N(Assoc⊗)` (HA Definition 4.1.1.3). -/
abbrev assocNerve : SSet.{u} := nerve AssocOperad.{u}

/-- Structure map `Assoc⊗ ⟶ N(Fin∗)`. -/
def assocProj : assocNerve.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap assocForget.{u}

/-- Inert edges of `Assoc⊗`: edges whose image in `Fin∗` is inert. -/
def isInertAssocEdge (e : (Δ[1] : SSet.{u}) ⟶ assocNerve.{u}) : Prop :=
  ∃ (M N : AssocOperad.{u}) (f : M ⟶ N), e = nerveEdge f ∧ isInertFinStar (AssocHom.toFinStar f)

/-! ### The left-module ∞-operad `LM⊗` (HA Notation 4.2.1.6 and Definition 4.2.1.7) -/

/-- Objects of the category `LM⊗` (HA Notation 4.2.1.6): pairs `(⟨n⟩, S)` with `S ⊆ ⟨n⟩°`. -/
structure LMOperad : Type u where
  obj : FinitePointed.{u}
  marked : Set (ULift.{u} (Fin obj.arity))

/-- Morphisms in `LM⊗` (HA Notation 4.2.1.6): morphisms in `Assoc⊗` preserving marked points
(with basepoint) such that each marked target element has a unique marked preimage, which is
maximal in its fiber. -/
structure LMHom (M N : LMOperad.{u}) : Type u where
  toAssoc : AssocHom ⟨M.obj⟩ ⟨N.obj⟩
  maps_marked : ∀ {s t}, s ∈ M.marked → toAssoc.toFinStar.toFun (some s) = some t → t ∈ N.marked
  unique_marked : ∀ {t}, t ∈ N.marked → ∃! s, s ∈ M.marked ∧ toAssoc.toFinStar.toFun (some s) = some t
  marked_is_max : ∀ {s t x}, s ∈ M.marked → t ∈ N.marked →
    toAssoc.toFinStar.toFun (some s) = some t → toAssoc.toFinStar.toFun (some x) = some t →
    x ≠ s → toAssoc.lt x s

@[ext]
theorem LMHom.ext {M N : LMOperad.{u}} {f g : LMHom M N} (h : f.toAssoc = g.toAssoc) : f = g := by
  cases f; cases g
  simp only at h
  subst h
  rfl

/-- Identity morphism in `LM⊗`. -/
def LMHom.id (M : LMOperad.{u}) : LMHom M M where
  toAssoc := AssocHom.id ⟨M.obj⟩
  maps_marked := by
    intro s t hs hst
    have : s = t := Option.some.inj hst
    subst this; exact hs
  unique_marked := by
    intro t ht
    exact ⟨t, ⟨ht, rfl⟩, fun _ ⟨_, hy⟩ ↦ Option.some.inj hy⟩
  marked_is_max := by
    intro s t x _ _ hs hx hne
    exact absurd (Option.some.inj (hx.trans hs.symm)) hne

/-- Composition of morphisms in `LM⊗`. -/
def LMHom.comp {M N P : LMOperad.{u}} (f : LMHom M N) (g : LMHom N P) : LMHom M P where
  toAssoc := AssocHom.comp f.toAssoc g.toAssoc
  maps_marked := by
    intro s u hs hsu
    rcases finStar_comp_some_fst f.toAssoc.toFinStar g.toAssoc.toFinStar hsu with ⟨t, hfs, hgt⟩
    exact g.maps_marked (f.maps_marked hs hfs) hgt
  unique_marked := by
    intro u hu
    rcases g.unique_marked hu with ⟨t, ⟨ht, hgt⟩, ht_uniq⟩
    rcases f.unique_marked ht with ⟨s, ⟨hs, hfs⟩, hs_uniq⟩
    refine ⟨s, ⟨hs, ?_⟩, ?_⟩
    · change g.toAssoc.toFinStar.toFun (f.toAssoc.toFinStar.toFun (some s)) = some u
      rw [hfs, hgt]
    · rintro s' ⟨hs', hfg'⟩
      rcases finStar_comp_some_fst f.toAssoc.toFinStar g.toAssoc.toFinStar hfg' with ⟨t', hfs', hgt'⟩
      have ht' : t' ∈ N.marked := f.maps_marked hs' hfs'
      have htt' : t' = t := ht_uniq t' ⟨ht', hgt'⟩
      subst htt'
      exact hs_uniq s' ⟨hs', hfs'⟩
  marked_is_max := by
    intro s u x hs hu hsu hxu hne
    rcases finStar_comp_some_fst f.toAssoc.toFinStar g.toAssoc.toFinStar hsu with ⟨ts, hfs, hgts⟩
    rcases finStar_comp_some_fst f.toAssoc.toFinStar g.toAssoc.toFinStar hxu with ⟨tx, hfx, hgtx⟩
    have hts : ts ∈ N.marked := f.maps_marked hs hfs
    by_cases htxs : tx = ts
    · subst htxs
      exact ⟨tx, tx, hfx, hfs, Or.inr ⟨rfl, ⟨u, hgts⟩, f.marked_is_max hs hts hfs hfx hne⟩⟩
    · exact ⟨tx, ts, hfx, hfs, Or.inl (g.marked_is_max hts hu hgts hgtx htxs)⟩

instance : SmallCategory LMOperad.{u} where
  Hom := LMHom
  id := LMHom.id
  comp := LMHom.comp
  id_comp f := LMHom.ext (AssocHom.id_comp f.toAssoc)
  comp_id f := LMHom.ext (AssocHom.comp_id f.toAssoc)
  assoc f g h := LMHom.ext (AssocHom.assoc f.toAssoc g.toAssoc h.toAssoc)

/-- Forgetful functor `LM⊗ ⥤ Assoc⊗` (HA Remark 4.2.1.9). -/
def lmToAssoc : LMOperad.{u} ⥤ AssocOperad.{u} where
  obj M := ⟨M.obj⟩
  map f := LMHom.toAssoc f

/-- Inclusion `Assoc⊗ ⥤ LM⊗` sending `⟨n⟩ ↦ (⟨n⟩, ∅)` (HA Remark 4.2.1.10). -/
def assocToLM : AssocOperad.{u} ⥤ LMOperad.{u} where
  obj M := ⟨M.obj, ∅⟩
  map f :=
    LMHom.mk f (fun h _ ↦ False.elim h) (fun h ↦ False.elim h) (fun h _ _ _ _ ↦ False.elim h)

/-- The left-module ∞-operad `LM⊗ = N(LM⊗)` (HA Definition 4.2.1.7). -/
abbrev lmNerve : SSet.{u} := nerve LMOperad.{u}

/-- Forgetful map `LM⊗ ⟶ Assoc⊗`. -/
def lmToAssocMap : lmNerve.{u} ⟶ assocNerve.{u} :=
  nerveMap lmToAssoc.{u}

/-- Inclusion `Assoc⊗ ⟶ LM⊗`. -/
def assocToLMMap : assocNerve.{u} ⟶ lmNerve.{u} :=
  nerveMap assocToLM.{u}

/-- Structure map `LM⊗ ⟶ N(Fin∗)`. -/
def lmProj : lmNerve.{u} ⟶ FinitePointed.nerve.{u} :=
  lmToAssocMap.{u} ≫ assocProj.{u}

theorem assocToLMMap_comp_lmProj : assocToLMMap.{u} ≫ lmProj.{u} = assocProj.{u} := by
  ext n x
  rfl

/-- Inert edges of `LM⊗`: edges whose image in `Fin∗` is inert. -/
def isInertLMEdge (e : (Δ[1] : SSet.{u}) ⟶ lmNerve.{u}) : Prop :=
  ∃ (M N : LMOperad.{u}) (f : M ⟶ N),
    e = nerveEdge f ∧ isInertFinStar (LMHom.toAssoc f).toFinStar

/-! ### The functors `Cut`, `LCut`, and `γ : N(Δ^op) × Δ¹ ⟶ LM⊗` (HA 4.1.2.9, 4.2.2.6, 4.2.2.8) -/

/-- The underlying map `LCut(α) : ⟨n + 1⟩° ⟶ ⟨m + 1⟩` of HA Construction 4.2.2.6, sending `i`
to the largest `j : Fin (m + 1)` with `α(j) ≤ i` (or `none` if `i < α(0)`). -/
def lcutFun {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (n + 1)) : Option (Fin (m + 1)) :=
  let s := Finset.univ.filter fun r : Fin (m + 1) ↦ α.toOrderHom r ≤ i
  if h : s.Nonempty then some (s.max' h) else none

theorem lcutFun_eq_some_iff {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    lcutFun α i = some j ↔ α.toOrderHom j ≤ i ∧ ∀ r : Fin (m + 1), α.toOrderHom r ≤ i → r ≤ j := by
  dsimp [lcutFun]
  split_ifs with h
  · constructor
    · intro heq
      have hj := Option.some.inj heq
      subst hj
      refine ⟨(Finset.mem_filter.1 (Finset.max'_mem _ h)).2, fun r hr ↦ ?_⟩
      exact Finset.le_max' _ r (Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩)
    · rintro ⟨hj, hmax⟩
      congr 1
      apply le_antisymm
      · exact hmax _ (Finset.mem_filter.1 (Finset.max'_mem _ h)).2
      · exact Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
  · constructor
    · intro heq; simp at heq
    · rintro ⟨hj, _⟩
      exact absurd ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩ h

theorem lcutFun_eq_none_iff {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (n + 1)) :
    lcutFun α i = none ↔ ∀ r : Fin (m + 1), i < α.toOrderHom r := by
  dsimp [lcutFun]
  split_ifs with h
  · constructor
    · intro heq; simp at heq
    · intro hall
      rcases h with ⟨r, hr⟩
      exact absurd (Finset.mem_filter.1 hr).2 (not_le.2 (hall r))
  · constructor
    · intro _ r
      by_contra hle
      exact h ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, not_lt.1 hle⟩⟩
    · intro _; rfl

theorem lcutFun_id (n : ℕ) (i : Fin (n + 1)) : lcutFun (𝟙 ⦋n⦌) i = some i :=
  (lcutFun_eq_some_iff _ _ _).2 ⟨le_rfl, fun _ hr ↦ hr⟩

theorem lcutFun_comp {k m n : ℕ} (α : ⦋k⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (n + 1)) :
    lcutFun (α ≫ β) i = (lcutFun β i).bind (lcutFun α) := by
  cases hβ : lcutFun β i with
  | none =>
    rw [Option.bind_none, lcutFun_eq_none_iff]
    intro r
    exact (lcutFun_eq_none_iff β i).1 hβ (α.toOrderHom r)
  | some q =>
    rw [Option.bind_some]
    have hq := (lcutFun_eq_some_iff β i q).1 hβ
    have hiff : ∀ r : Fin (k + 1), (α ≫ β).toOrderHom r ≤ i ↔ α.toOrderHom r ≤ q := by
      intro r
      constructor
      · intro hr; exact hq.2 (α.toOrderHom r) hr
      · intro hr; exact (β.toOrderHom.monotone hr).trans hq.1
    cases hα : lcutFun α q with
    | none =>
      rw [lcutFun_eq_none_iff]
      intro r
      by_contra hle
      have h1 := (hiff r).1 (not_lt.1 hle)
      exact absurd h1 (not_le.2 ((lcutFun_eq_none_iff α q).1 hα r))
    | some j =>
      rw [lcutFun_eq_some_iff]
      have hj := (lcutFun_eq_some_iff α q j).1 hα
      exact ⟨(hiff j).2 hj.1, fun r hr ↦ hj.2 r ((hiff r).1 hr)⟩

theorem lcutFun_mono {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin (m + 1)}
    (h1 : lcutFun α i₁ = some j₁) (h2 : lcutFun α i₂ = some j₂) (hle : i₁ ≤ i₂) : j₁ ≤ j₂ :=
  ((lcutFun_eq_some_iff α i₂ j₂).1 h2).2 j₁ (((lcutFun_eq_some_iff α i₁ j₁).1 h1).1.trans hle)

theorem lcutFun_last {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    lcutFun α (Fin.last n) = some (Fin.last m) :=
  (lcutFun_eq_some_iff _ _ _).2 ⟨Fin.le_last _, fun r _ ↦ Fin.le_last r⟩

/-- The projection `θ_n : ⟨n + 1⟩° ⟶ ⟨n⟩` sending `Fin.last n` to `none` and `i.castSucc` to
`some i` (HA Remark 4.2.2.8). -/
def thetaFin {n : ℕ} (i : Fin (n + 1)) : Option (Fin n) :=
  if h : i.val < n then some ⟨i.val, h⟩ else none

theorem thetaFin_castSucc {n : ℕ} (i : Fin n) : thetaFin i.castSucc = some i := by
  simp [thetaFin, i.isLt]

theorem thetaFin_last (n : ℕ) : thetaFin (Fin.last n) = none := by
  simp [thetaFin]

/-- The underlying map `Cut(α) : ⟨n⟩° ⟶ ⟨m⟩` of HA Construction 4.1.2.9. -/
def cutFun {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin n) : Option (Fin m) :=
  (lcutFun α i.castSucc).bind thetaFin

theorem cutFun_id (n : ℕ) (i : Fin n) : cutFun (𝟙 ⦋n⦌) i = some i := by
  simp [cutFun, lcutFun_id, thetaFin_castSucc]

theorem cutFun_comp {k m n : ℕ} (α : ⦋k⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin n) :
    cutFun (α ≫ β) i = (cutFun β i).bind (cutFun α) := by
  dsimp [cutFun]
  rw [lcutFun_comp]
  cases hβ : lcutFun β i.castSucc with
  | none => rfl
  | some q =>
    by_cases hq : q.val < m
    · have hq' : q = (⟨q.val, hq⟩ : Fin m).castSucc := by ext; rfl
      rw [hq', Option.bind_some, Option.bind_some, thetaFin_castSucc, Option.bind_some]
      rfl
    · have hq' : q = Fin.last m := by
        ext; change q.val = m; omega
      rw [hq', Option.bind_some, Option.bind_some, lcutFun_last, thetaFin_last, Option.bind_none,
        Option.bind_some, thetaFin_last]

theorem cutFun_mono {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) {i₁ i₂ : Fin n} {j₁ j₂ : Fin m}
    (h1 : cutFun α i₁ = some j₁) (h2 : cutFun α i₂ = some j₂) (hle : i₁ ≤ i₂) : j₁ ≤ j₂ := by
  dsimp [cutFun] at h1 h2
  cases hl1 : lcutFun α i₁.castSucc with
  | none => rw [hl1] at h1; simp at h1
  | some q1 =>
    cases hl2 : lcutFun α i₂.castSucc with
    | none => rw [hl2] at h2; simp at h2
    | some q2 =>
      rw [hl1, Option.bind_some] at h1
      rw [hl2, Option.bind_some] at h2
      dsimp [thetaFin] at h1 h2
      split_ifs at h1 with hq1
      split_ifs at h2 with hq2
      have hq12 : q1 ≤ q2 := lcutFun_mono α hl1 hl2 hle
      have hj1 := Option.some.inj h1
      have hj2 := Option.some.inj h2
      rw [← hj1, ← hj2]
      exact hq12

private theorem option_map_ulift_eq_some {α : Type} {o : Option α} {j : ULift.{u} α}
    (h : o.map ULift.up = some j) : o = some j.down := by
  cases o with
  | none => simp at h
  | some a =>
    simp at h
    exact congrArg Option.some (congrArg ULift.down h)

/-- `Cut(α)` as a morphism in `Assoc⊗` (HA Construction 4.1.2.9). -/
def cutHom {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (⟨FinitePointed.obj.{u} n⟩ : AssocOperad.{u}) ⟶ ⟨FinitePointed.obj.{u} m⟩ :=
  AssocHom.mk
    { toFun x := x.bind fun i ↦ (cutFun α i.down).map ULift.up
      map_point := rfl }
    (fun x y ↦ x.down < y.down ∧ ∃ j, cutFun α x.down = some j ∧ cutFun α y.down = some j)
    (by
      rintro x y ⟨_, j, hx, hy⟩
      exact ⟨ULift.up j, by simp [hx], by simp [hy]⟩)
    (fun x h ↦ lt_irrefl x.down h.1)
    (by
      rintro x y z ⟨hxy, j, hx, hy⟩ ⟨hyz, j', hy', hz⟩
      have : j = j' := Option.some.inj (hy.symm.trans hy')
      subst this
      exact ⟨lt_trans hxy hyz, j, hx, hz⟩)
    (by
      intro x y j hx hy hne
      have hcx : cutFun α x.down = some j.down := option_map_ulift_eq_some hx
      have hcy : cutFun α y.down = some j.down := option_map_ulift_eq_some hy
      have hne' : x.down ≠ y.down := fun h ↦ hne (ULift.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨hlt, j.down, hcx, hcy⟩
      · exact Or.inr ⟨hgt, j.down, hcy, hcx⟩)

theorem cutHom_id (n : ℕ) :
    cutHom.{u} (𝟙 ⦋n⦌) = 𝟙 (⟨FinitePointed.obj.{u} n⟩ : AssocOperad.{u}) := by
  apply AssocHom.ext
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i =>
      change (cutFun (𝟙 ⦋n⦌) i.down).map ULift.up = some i
      rw [cutFun_id]
      rfl
  · intro x y
    change (x.down < y.down ∧ ∃ j, cutFun (𝟙 ⦋n⦌) x.down = some j ∧
      cutFun (𝟙 ⦋n⦌) y.down = some j) ↔ False
    simp only [cutFun_id, Option.some.injEq, iff_false]
    rintro ⟨hlt, j, rfl, h⟩
    exact lt_irrefl _ (h ▸ hlt)

theorem cutHom_comp {k m n : ℕ} (α : ⦋k⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) :
    cutHom.{u} (α ≫ β) = cutHom.{u} β ≫ cutHom.{u} α := by
  apply AssocHom.ext
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i =>
      change (cutFun (α ≫ β) i.down).map ULift.up =
        ((cutFun β i.down).map ULift.up).bind fun j ↦ (cutFun α j.down).map ULift.up
      rw [cutFun_comp]
      cases cutFun β i.down <;> rfl
  · intro x y
    constructor
    · rintro ⟨hxy, r, hx, hy⟩
      rw [cutFun_comp] at hx hy
      cases hbx : cutFun β x.down with
      | none => rw [hbx] at hx; simp at hx
      | some ix =>
        cases hby : cutFun β y.down with
        | none => rw [hby] at hy; simp at hy
        | some iy =>
          rw [hbx, Option.bind_some] at hx
          rw [hby, Option.bind_some] at hy
          refine ⟨ULift.up ix, ULift.up iy, by simp [cutHom, hbx], by simp [cutHom, hby], ?_⟩
          have hle : ix ≤ iy := cutFun_mono β hbx hby hxy.le
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact Or.inl ⟨hlt, r, hx, hy⟩
          · exact Or.inr ⟨rfl, ⟨ULift.up r, by simp [cutHom, hx]⟩, ⟨hxy, ix, hbx, hby⟩⟩
    · rintro ⟨ix, iy, hbx, hby, hlt | ⟨rfl, ⟨r, hr⟩, hflt⟩⟩
      · have hbx' : cutFun β x.down = some ix.down := option_map_ulift_eq_some hbx
        have hby' : cutFun β y.down = some iy.down := option_map_ulift_eq_some hby
        rcases hlt with ⟨hixy, r, hax, hay⟩
        have hxy : x.down < y.down := by
          by_contra hle
          exact absurd (cutFun_mono β hby' hbx' (not_lt.1 hle)) (not_le.2 hixy)
        exact ⟨hxy, r, by rw [cutFun_comp, hbx', Option.bind_some, hax],
          by rw [cutFun_comp, hby', Option.bind_some, hay]⟩
      · have hbx' : cutFun β x.down = some ix.down := option_map_ulift_eq_some hbx
        have hby' : cutFun β y.down = some ix.down := option_map_ulift_eq_some hby
        have har : cutFun α ix.down = some r.down := option_map_ulift_eq_some hr
        exact ⟨hflt.1, r.down, by rw [cutFun_comp, hbx', Option.bind_some, har],
          by rw [cutFun_comp, hby', Option.bind_some, har]⟩

/-- The `Assoc⊗` morphism underlying `LCut(α)` (HA Construction 4.2.2.6). -/
def lcutAssocHom {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    AssocHom ⟨FinitePointed.obj.{u} (n + 1)⟩ ⟨FinitePointed.obj.{u} (m + 1)⟩ where
  toFinStar :=
    { toFun x := x.bind fun i ↦ (lcutFun α i.down).map ULift.up
      map_point := rfl }
  lt x y := x.down < y.down ∧ ∃ j, lcutFun α x.down = some j ∧ lcutFun α y.down = some j
  same_fiber := by
    rintro x y ⟨_, j, hx, hy⟩
    exact ⟨ULift.up j, by simp [hx], by simp [hy]⟩
  irrefl x h := lt_irrefl x.down h.1
  trans := by
    rintro x y z ⟨hxy, j, hx, hy⟩ ⟨hyz, j', hy', hz⟩
    have : j = j' := Option.some.inj (hy.symm.trans hy')
    subst this
    exact ⟨lt_trans hxy hyz, j, hx, hz⟩
  total := by
    intro x y j hx hy hne
    have hcx : lcutFun α x.down = some j.down := option_map_ulift_eq_some hx
    have hcy : lcutFun α y.down = some j.down := option_map_ulift_eq_some hy
    have hne' : x.down ≠ y.down := fun h ↦ hne (ULift.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact Or.inl ⟨hlt, j.down, hcx, hcy⟩
    · exact Or.inr ⟨hgt, j.down, hcy, hcx⟩

/-- `LCut(α)` as a morphism in `LM⊗` (HA Construction 4.2.2.6). -/
def lcutHom {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (⟨FinitePointed.obj.{u} (n + 1), {ULift.up (Fin.last n)}⟩ : LMOperad.{u}) ⟶
      ⟨FinitePointed.obj.{u} (m + 1), {ULift.up (Fin.last m)}⟩ :=
  LMHom.mk (lcutAssocHom.{u} α)
    (by
      intro s t hs hst
      simp only [Set.mem_singleton_iff] at hs ⊢
      subst hs
      simp only [lcutAssocHom, Option.bind_some, lcutFun_last, Option.map_some,
        Option.some.injEq] at hst
      exact hst.symm)
    (by
      intro t ht
      simp only [Set.mem_singleton_iff] at ht
      subst ht
      refine ⟨ULift.up (Fin.last n), ⟨rfl, by simp [lcutAssocHom, lcutFun_last]⟩, ?_⟩
      rintro s ⟨hs, _⟩
      exact hs)
    (by
      intro s t x hs ht hst hxt hne
      simp only [Set.mem_singleton_iff] at hs ht
      subst hs; subst ht
      have hcx : lcutFun α x.down = some (Fin.last m) := option_map_ulift_eq_some hxt
      have hlt : x.down < Fin.last n :=
        lt_of_le_of_ne (Fin.le_last x.down) (fun h ↦ hne (ULift.ext h))
      exact ⟨hlt, Fin.last m, hcx, lcutFun_last α⟩)

theorem lcutHom_id (n : ℕ) :
    lcutHom.{u} (𝟙 ⦋n⦌) =
      𝟙 (⟨FinitePointed.obj.{u} (n + 1), {ULift.up (Fin.last n)}⟩ : LMOperad.{u}) := by
  apply LMHom.ext
  apply AssocHom.ext
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i =>
      change (lcutFun (𝟙 ⦋n⦌) i.down).map ULift.up = some i
      rw [lcutFun_id]
      rfl
  · intro x y
    change (x.down < y.down ∧ ∃ j, lcutFun (𝟙 ⦋n⦌) x.down = some j ∧
      lcutFun (𝟙 ⦋n⦌) y.down = some j) ↔ False
    simp only [lcutFun_id, Option.some.injEq, iff_false]
    rintro ⟨hlt, j, rfl, h⟩
    exact lt_irrefl _ (h ▸ hlt)

theorem lcutHom_comp {k m n : ℕ} (α : ⦋k⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) :
    lcutHom.{u} (α ≫ β) = lcutHom.{u} β ≫ lcutHom.{u} α := by
  apply LMHom.ext
  apply AssocHom.ext
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i =>
      change (lcutFun (α ≫ β) i.down).map ULift.up =
        ((lcutFun β i.down).map ULift.up).bind fun j ↦ (lcutFun α j.down).map ULift.up
      rw [lcutFun_comp]
      cases lcutFun β i.down <;> rfl
  · intro x y
    constructor
    · rintro ⟨hxy, r, hx, hy⟩
      rw [lcutFun_comp] at hx hy
      cases hbx : lcutFun β x.down with
      | none => rw [hbx] at hx; simp at hx
      | some ix =>
        cases hby : lcutFun β y.down with
        | none => rw [hby] at hy; simp at hy
        | some iy =>
          rw [hbx, Option.bind_some] at hx
          rw [hby, Option.bind_some] at hy
          refine ⟨ULift.up ix, ULift.up iy, by simp [lcutHom, lcutAssocHom, hbx],
            by simp [lcutHom, lcutAssocHom, hby], ?_⟩
          have hle : ix ≤ iy := lcutFun_mono β hbx hby hxy.le
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact Or.inl ⟨hlt, r, hx, hy⟩
          · exact Or.inr ⟨rfl, ⟨ULift.up r, by simp [lcutHom, lcutAssocHom, hx]⟩,
              ⟨hxy, ix, hbx, hby⟩⟩
    · rintro ⟨ix, iy, hbx, hby, hlt | ⟨rfl, ⟨r, hr⟩, hflt⟩⟩
      · have hbx' : lcutFun β x.down = some ix.down := option_map_ulift_eq_some hbx
        have hby' : lcutFun β y.down = some iy.down := option_map_ulift_eq_some hby
        rcases hlt with ⟨hixy, r, hax, hay⟩
        have hxy : x.down < y.down := by
          by_contra hle
          exact absurd (lcutFun_mono β hby' hbx' (not_lt.1 hle)) (not_le.2 hixy)
        exact ⟨hxy, r, by rw [lcutFun_comp, hbx', Option.bind_some, hax],
          by rw [lcutFun_comp, hby', Option.bind_some, hay]⟩
      · have hbx' : lcutFun β x.down = some ix.down := option_map_ulift_eq_some hbx
        have hby' : lcutFun β y.down = some ix.down := option_map_ulift_eq_some hby
        have har : lcutFun α ix.down = some r.down := option_map_ulift_eq_some hr
        exact ⟨hflt.1, r.down, by rw [lcutFun_comp, hbx', Option.bind_some, har],
          by rw [lcutFun_comp, hby', Option.bind_some, har]⟩

/-- The inert projection `θ_n : (⟨n + 1⟩, {n}) ⟶ (⟨n⟩, ∅)` in `LM⊗` (HA Remark 4.2.2.8). -/
def thetaLMHom (n : ℕ) :
    (⟨FinitePointed.obj.{u} (n + 1), {ULift.up (Fin.last n)}⟩ : LMOperad.{u}) ⟶
      ⟨FinitePointed.obj.{u} n, ∅⟩ :=
  LMHom.mk
    { toFinStar :=
        { toFun x := x.bind fun i ↦ (thetaFin i.down).map ULift.up
          map_point := rfl }
      lt _ _ := False
      same_fiber h := False.elim h
      irrefl _ h := h
      trans h _ := False.elim h
      total := by
        intro x y j hx hy hne
        dsimp [thetaFin] at hx hy
        split_ifs at hx with h1
        · split_ifs at hy with h2
          · have heq : x.down.val = y.down.val := by
              have h' := Option.some.inj (hx.trans hy.symm)
              exact congrArg (fun z : ULift (Fin n) ↦ z.down.val) h'
            exact absurd (ULift.ext (Fin.ext heq)) hne
          · simp at hy
        · simp at hx }
    (by
      intro s t hs hst
      simp only [Set.mem_singleton_iff] at hs
      subst hs
      simp [thetaFin_last] at hst)
    (fun h ↦ False.elim h)
    (fun _ h _ _ _ ↦ False.elim h)

theorem lcutHom_comp_thetaLMHom {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    lcutHom.{u} α ≫ thetaLMHom.{u} m =
      thetaLMHom.{u} n ≫ assocToLM.{u}.map (cutHom.{u} α) := by
  apply LMHom.ext
  apply AssocHom.ext
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i =>
      change ((lcutFun α i.down).map ULift.up).bind (fun j ↦ (thetaFin j.down).map ULift.up) =
        ((thetaFin i.down).map ULift.up).bind (fun j ↦ (cutFun α j.down).map ULift.up)
      by_cases hi : i.down.val < n
      · have hi' : i.down = (⟨i.down.val, hi⟩ : Fin n).castSucc := by ext; rfl
        rw [hi', thetaFin_castSucc, Option.map_some, Option.bind_some]
        dsimp [cutFun]
        cases h : lcutFun α (⟨i.down.val, hi⟩ : Fin n).castSucc <;> rw [hi', h] <;> rfl
      · have hlt : i.down.val < n + 1 := i.down.isLt
        have hi' : i.down = Fin.last n := by ext; change i.down.val = n; omega
        rw [hi', lcutFun_last, Option.map_some, Option.bind_some, thetaFin_last, thetaFin_last]
        rfl
  · intro x y
    constructor
    · rintro ⟨ix, iy, hfx, hfy, hlt | ⟨rfl, ⟨k, hk⟩, hflt⟩⟩
      · exact False.elim hlt
      · have hfx' : lcutFun α x.down = some ix.down := option_map_ulift_eq_some hfx
        have hfy' : lcutFun α y.down = some ix.down := option_map_ulift_eq_some hfy
        have hix_lt : ix.down.val < m := by
          by_contra hge
          have hlt' : ix.down.val < m + 1 := ix.down.isLt
          have hix' : ix.down = Fin.last m := by ext; change ix.down.val = m; omega
          simp [thetaLMHom, hix', thetaFin_last] at hk
        have hx_lt : x.down.val < n := by
          by_contra hge
          have hlt' : x.down.val < n + 1 := x.down.isLt
          have hx' : x.down = Fin.last n := by ext; change x.down.val = n; omega
          rw [hx', lcutFun_last] at hfx'
          have : ix.down = Fin.last m := (Option.some.inj hfx').symm
          rw [this] at hix_lt
          exact lt_irrefl m hix_lt
        have hy_lt : y.down.val < n := by
          by_contra hge
          have hlt' : y.down.val < n + 1 := y.down.isLt
          have hy' : y.down = Fin.last n := by ext; change y.down.val = n; omega
          rw [hy', lcutFun_last] at hfy'
          have : ix.down = Fin.last m := (Option.some.inj hfy').symm
          rw [this] at hix_lt
          exact lt_irrefl m hix_lt
        let x' : Fin n := ⟨x.down.val, hx_lt⟩
        let y' : Fin n := ⟨y.down.val, hy_lt⟩
        refine ⟨ULift.up x', ULift.up y', ?_, ?_, Or.inl ⟨hflt.1, ⟨ix.down.val, hix_lt⟩, ?_, ?_⟩⟩
        · have hx' : x.down = x'.castSucc := by ext; rfl
          simp [thetaLMHom, hx', thetaFin_castSucc]
        · have hy' : y.down = y'.castSucc := by ext; rfl
          simp [thetaLMHom, hy', thetaFin_castSucc]
        · have hx' : x'.castSucc = x.down := by ext; rfl
          dsimp [cutFun]; rw [hx', hfx', Option.bind_some]; simp [thetaFin, hix_lt]
        · have hy' : y'.castSucc = y.down := by ext; rfl
          dsimp [cutFun]; rw [hy', hfy', Option.bind_some]; simp [thetaFin, hix_lt]
    · rintro ⟨ix, iy, hfx, hfy, hlt | ⟨_, _, hflt⟩⟩
      · rcases hlt with ⟨hixy, j, hcx, hcy⟩
        have hx' : x.down = ix.down.castSucc := by
          dsimp [thetaLMHom, thetaFin] at hfx
          split_ifs at hfx with h1
          · ext
            have h' := Option.some.inj hfx
            exact congrArg (fun z : ULift (Fin n) ↦ z.down.val) h'
          · simp at hfx
        have hy' : y.down = iy.down.castSucc := by
          dsimp [thetaLMHom, thetaFin] at hfy
          split_ifs at hfy with h1
          · ext
            have h' := Option.some.inj hfy
            exact congrArg (fun z : ULift (Fin n) ↦ z.down.val) h'
          · simp at hfy
        have hlcx : lcutFun α x.down = some j.castSucc := by
          rw [hx']
          dsimp [cutFun] at hcx
          cases h : lcutFun α ix.down.castSucc with
          | none => rw [h] at hcx; simp at hcx
          | some q =>
            rw [h, Option.bind_some] at hcx
            dsimp [thetaFin] at hcx
            split_ifs at hcx with hq
            congr 1; ext; exact congrArg (fun z : Fin m ↦ z.val) (Option.some.inj hcx)
        have hlcy : lcutFun α y.down = some j.castSucc := by
          rw [hy']
          dsimp [cutFun] at hcy
          cases h : lcutFun α iy.down.castSucc with
          | none => rw [h] at hcy; simp at hcy
          | some q =>
            rw [h, Option.bind_some] at hcy
            dsimp [thetaFin] at hcy
            split_ifs at hcy with hq
            congr 1; ext; exact congrArg (fun z : Fin m ↦ z.val) (Option.some.inj hcy)
        have hxy : x.down < y.down := by rw [hx', hy']; exact hixy
        refine ⟨ULift.up j.castSucc, ULift.up j.castSucc, by simp [lcutHom, lcutAssocHom, hlcx],
          by simp [lcutHom, lcutAssocHom, hlcy],
          Or.inr ⟨rfl, ⟨ULift.up j, by simp [thetaLMHom, thetaFin_castSucc]⟩,
            ⟨hxy, j.castSucc, hlcx, hlcy⟩⟩⟩
      · exact False.elim hflt

/-- The universe-lifted nerve `N(Δ^op)`. -/
abbrev deltaOpNerve : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)

/-- The functor `Cut : Δ^op ⥤ Assoc⊗` (HA Construction 4.1.2.9). -/
def cutFunctor : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ AssocOperad.{u} where
  obj n := ⟨FinitePointed.obj.{u} (AsSmall.down.obj n).unop.len⟩
  map α := cutHom.{u} (AsSmall.down.map α).unop
  map_id n := cutHom_id.{u} (AsSmall.down.obj n).unop.len
  map_comp α β := cutHom_comp.{u} (AsSmall.down.map β).unop (AsSmall.down.map α).unop

/-- The simplicial map `Cut : N(Δ^op) ⟶ Assoc⊗`. -/
def cutMap : deltaOpNerve.{u} ⟶ assocNerve.{u} :=
  nerveMap cutFunctor.{u}

/-- The composite `N(Δ^op) ⟶ Assoc⊗ ⟶ N(Fin∗)`. -/
def cutProj : deltaOpNerve.{u} ⟶ FinitePointed.nerve.{u} :=
  cutMap.{u} ≫ assocProj.{u}

theorem cutMap_comp_assocProj : cutMap.{u} ≫ assocProj.{u} = cutProj.{u} := rfl

/-- Inert morphisms in `Δ` (HA Definition 4.1.2.8): order-preserving injections
`α : [m] ⟶ [n]` satisfying `α(i + 1) = α(i) + 1`. -/
def isInertSimplexHom {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : Prop :=
  ∀ i : Fin m, (α.toOrderHom i.succ).val = (α.toOrderHom i.castSucc).val + 1

/-- Inert edges in `N(Δ^op)`. -/
def isInertDeltaOpEdge (e : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u}) : Prop :=
  ∃ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌),
    e = nerveEdge (𝒜 := AsSmall.{u} SimplexCategoryᵒᵖ)
      (A := AsSmall.up.obj (op ⦋n⦌)) (B := AsSmall.up.obj (op ⦋m⦌))
      (AsSmall.up.map α.op) ∧
    isInertSimplexHom α

/-- Object assignment for `γ : N(Δ^op) × Δ¹ ⟶ LM⊗` (HA Remark 4.2.2.8). -/
def γObj (n : ℕ) (i : Fin 2) : LMOperad.{u} :=
  match i with
  | 0 => ⟨FinitePointed.obj.{u} (n + 1), {ULift.up (Fin.last n)}⟩
  | 1 => ⟨FinitePointed.obj.{u} n, ∅⟩

/-- Morphism assignment for `γ : N(Δ^op) × Δ¹ ⟶ LM⊗` (HA Remark 4.2.2.8). -/
def γHom {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) {i j : Fin 2} (hij : i ≤ j) :
    γObj.{u} n i ⟶ γObj.{u} m j :=
  match i, j, hij with
  | 0, 0, _ => lcutHom.{u} α
  | 1, 1, _ => assocToLM.{u}.map (cutHom.{u} α)
  | 0, 1, _ => lcutHom.{u} α ≫ thetaLMHom.{u} m
  | 1, 0, h => absurd h (by decide)

theorem γHom_id (n : ℕ) (i : Fin 2) : γHom.{u} (𝟙 ⦋n⦌) (le_refl i) = 𝟙 (γObj.{u} n i) := by
  fin_cases i
  · exact lcutHom_id.{u} n
  · dsimp [γHom, γObj]; rw [cutHom_id]; exact assocToLM.map_id _

theorem γHom_comp {k m n : ℕ} (α : ⦋k⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌)
    {i j l : Fin 2} (hij : i ≤ j) (hjl : j ≤ l) :
    γHom.{u} β hij ≫ γHom.{u} α hjl = γHom.{u} (α ≫ β) (hij.trans hjl) := by
  fin_cases i <;> fin_cases j <;> fin_cases l
  · exact (lcutHom_comp.{u} α β).symm
  · change lcutHom.{u} β ≫ lcutHom.{u} α ≫ thetaLMHom.{u} k =
      lcutHom.{u} (α ≫ β) ≫ thetaLMHom.{u} k
    rw [← Category.assoc, ← lcutHom_comp.{u} α β]
  · exact absurd hjl (by decide)
  · change (lcutHom.{u} β ≫ thetaLMHom.{u} m) ≫ assocToLM.{u}.map (cutHom.{u} α) =
      lcutHom.{u} (α ≫ β) ≫ thetaLMHom.{u} k
    have h1 : (lcutHom.{u} β ≫ thetaLMHom.{u} m) ≫ assocToLM.{u}.map (cutHom.{u} α) =
        lcutHom.{u} β ≫ thetaLMHom.{u} m ≫ assocToLM.{u}.map (cutHom.{u} α) :=
      Category.assoc (lcutHom.{u} β) (thetaLMHom.{u} m) (assocToLM.{u}.map (cutHom.{u} α))
    have h2 : lcutHom.{u} β ≫ thetaLMHom.{u} m ≫ assocToLM.{u}.map (cutHom.{u} α) =
        lcutHom.{u} β ≫ lcutHom.{u} α ≫ thetaLMHom.{u} k :=
      congrArg (lcutHom.{u} β ≫ ·) (lcutHom_comp_thetaLMHom.{u} α).symm
    have h3 : lcutHom.{u} β ≫ lcutHom.{u} α ≫ thetaLMHom.{u} k =
        (lcutHom.{u} β ≫ lcutHom.{u} α) ≫ thetaLMHom.{u} k :=
      (Category.assoc (lcutHom.{u} β) (lcutHom.{u} α) (thetaLMHom.{u} k)).symm
    have h4 : (lcutHom.{u} β ≫ lcutHom.{u} α) ≫ thetaLMHom.{u} k =
        lcutHom.{u} (α ≫ β) ≫ thetaLMHom.{u} k :=
      congrArg (· ≫ thetaLMHom.{u} k) (lcutHom_comp.{u} α β).symm
    exact h1.trans (h2.trans (h3.trans h4))
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hjl (by decide)
  · change assocToLM.{u}.map (cutHom.{u} β) ≫ assocToLM.{u}.map (cutHom.{u} α) =
      assocToLM.{u}.map (cutHom.{u} (α ≫ β))
    rw [← assocToLM.map_comp, ← cutHom_comp.{u} α β]

/-- The approximation `γ : N(Δ^op) × Δ¹ ⟶ LM⊗` of HA Remark 4.2.2.8. -/
def γMap : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ lmNerve.{u} where
  app n := TypeCat.ofHom fun pair ↦
    let p1 : ComposableArrows (AsSmall.{u} SimplexCategoryᵒᵖ) n.unop.len :=
      (fst deltaOpNerve.{u} (Δ[1] : SSet.{u})).app n pair
    let p2 : (Δ[1] : SSet.{u}).obj n := (snd deltaOpNerve.{u} (Δ[1] : SSet.{u})).app n pair
    { obj k := γObj.{u} (AsSmall.down.obj (p1.obj k)).unop.len (p2.down.toOrderHom k)
      map {k l} hkl := γHom.{u} (AsSmall.down.map (p1.map hkl)).unop
        (p2.down.toOrderHom.monotone hkl.le)
      map_id k := by
        have h : (AsSmall.down.map (p1.map (𝟙 k))).unop = 𝟙 _ := by
          rw [p1.map_id]
          exact congrArg Quiver.Hom.unop (AsSmall.down.map_id (p1.obj k))
        rw [h]
        exact γHom_id.{u} _ _
      map_comp f g := by
        have h : (AsSmall.down.map (p1.map (f ≫ g))).unop =
            (AsSmall.down.map (p1.map g)).unop ≫ (AsSmall.down.map (p1.map f)).unop := by
          rw [p1.map_comp]
          exact congrArg Quiver.Hom.unop (AsSmall.down.map_comp (p1.map f) (p1.map g))
        rw [h]
        exact (γHom_comp.{u} _ _ _ _).symm }
  naturality _ _ _ := by
    ext _
    rfl

/-- The composite `N(Δ^op) × Δ¹ ⟶ LM⊗ ⟶ N(Fin∗)`. -/
def γProj : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  γMap.{u} ≫ lmProj.{u}

theorem γMap_comp_lmProj : γMap.{u} ≫ lmProj.{u} = γProj.{u} := rfl

/-- The vertex `0` of `Δ¹`. -/
def delta1VertexZero : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  ULift.up (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)

/-- The vertex `1` of `Δ¹`. -/
def delta1VertexOne : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  ULift.up (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)

/-- The inclusion `N(Δ^op) × {1} ↪ N(Δ^op) × Δ¹`. -/
def deltaOpInclOne : deltaOpNerve.{u} ⟶ deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) :=
  lift (𝟙 deltaOpNerve.{u})
    (SSet.stdSimplex.isTerminalObj₀.from deltaOpNerve.{u} ≫ SSet.const delta1VertexOne.{u})

theorem deltaOpInclOne_comp_γMap :
    deltaOpInclOne.{u} ≫ γMap.{u} = cutMap.{u} ≫ assocToLMMap.{u} := by
  ext n x
  refine ComposableArrows.ext (fun k ↦ rfl) (fun k hk ↦ ?_)
  exact (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)

theorem deltaOpInclOne_comp_γProj :
    deltaOpInclOne.{u} ≫ γProj.{u} = cutProj.{u} := by
  rw [γProj, ← Category.assoc, deltaOpInclOne_comp_γMap, Category.assoc,
    assocToLMMap_comp_lmProj, cutProj]

/-! ### The fiber `Step_{[1]}` (HA Definition 4.4.1.12 / Construction 4.4.1.24) -/

/-- Objects of `Step_{[1]} = Step ×_{Δ^op} {[1]}` (HA Definition 4.4.1.12): morphisms
`f : [n] ⟶ [1]` in `Δ` (the step condition `f(i + 1) ≤ f(i) + 1` holds automatically for
maps into `[1]`). -/
structure Step1Cat : Type u where
  len : ULift.{u} ℕ
  arrow : ⦋len.down⦌ ⟶ ⦋1⦌

/-- Morphisms in `Step_{[1]}` (in `Fun([1], Δ)^op` over `[1]`): maps `α : [m] ⟶ [n]` in `Δ`
satisfying `α ≫ f = g`. -/
structure Step1Hom (X Y : Step1Cat.{u}) : Type u where
  hom : ⦋Y.len.down⦌ ⟶ ⦋X.len.down⦌
  comm : hom ≫ X.arrow = Y.arrow

@[ext]
theorem Step1Hom.ext {X Y : Step1Cat.{u}} {f g : Step1Hom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

instance : SmallCategory Step1Cat.{u} where
  Hom := Step1Hom
  id X := ⟨𝟙 ⦋X.len.down⦌, Category.id_comp _⟩
  comp f g := ⟨g.hom ≫ f.hom, by rw [Category.assoc, f.comm, g.comm]⟩
  id_comp _ := Step1Hom.ext (Category.comp_id _)
  comp_id _ := Step1Hom.ext (Category.id_comp _)
  assoc _ _ _ := Step1Hom.ext (Category.assoc _ _ _).symm

/-- Inert edges in `N(Step_{[1]})` (HA Remark 4.4.1.14). -/
def isInertStep1Edge (e : (Δ[1] : SSet.{u}) ⟶ nerve Step1Cat.{u}) : Prop :=
  ∃ (X Y : Step1Cat.{u}) (α : X ⟶ Y), e = nerveEdge α ∧ isInertSimplexHom (Step1Hom.hom α)

/-- The functor `Step_{[1]} ⥤ Assoc⊗` sending `(f : [n] ⟶ [1])` to `Cut([n]) = ⟨n⟩`. -/
def step1ToAssoc : Step1Cat.{u} ⥤ AssocOperad.{u} where
  obj X := ⟨FinitePointed.obj.{u} X.len.down⟩
  map α := cutHom.{u} (Step1Hom.hom α)
  map_id X := cutHom_id.{u} X.len.down
  map_comp α β := cutHom_comp.{u} (Step1Hom.hom β) (Step1Hom.hom α)

/-- The composite `N(Step_{[1]}) ⟶ Assoc⊗ ⟶ N(Fin∗)`. -/
def step1Proj : nerve Step1Cat.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap step1ToAssoc.{u} ≫ assocProj.{u}

/-- The arrow `lastJump n : [n + 1] ⟶ [1]` sending `0, …, n ↦ 0` and `n + 1 ↦ 1`. -/
def lastJump (n : ℕ) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if i.val ≤ n then 0 else 1, by
    intro a b hab
    change (if a.val ≤ n then (0 : Fin 2) else 1) ≤ if b.val ≤ n then 0 else 1
    split_ifs <;> omega⟩

/-- The constant arrow `constZero n : [n] ⟶ [1]` sending every element to `0`. -/
def constZero (n : ℕ) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.const ⦋n⦌ ⦋1⦌ 0

/-- Given `α : [m] ⟶ [n]`, `joinLast α : [m + 1] ⟶ [n + 1]` acts as `α` on `0, …, m` and
sends `m + 1 ↦ n + 1`. -/
def joinLast {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦
    if h : i.val ≤ m then (α.toOrderHom ⟨i.val, Nat.lt_succ_of_le h⟩).castSucc
    else Fin.last (n + 1), by
    intro a b hab
    change (if h : a.val ≤ m then _ else _) ≤ if h : b.val ≤ m then _ else _
    split_ifs with ha hb
    · exact Fin.castSucc_le_castSucc_iff.2 (α.toOrderHom.monotone hab)
    · exact Fin.le_last _
    · omega
    · exact le_rfl⟩

theorem joinLast_castSucc {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (joinLast α).toOrderHom i.castSucc = (α.toOrderHom i).castSucc := by
  have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  change (if h : i.val ≤ m then (α.toOrderHom ⟨i.val, Nat.lt_succ_of_le h⟩).castSucc
    else Fin.last (n + 1)) = (α.toOrderHom i).castSucc
  rw [dite_eq_left hi]

theorem joinLast_last {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (joinLast α).toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) := by
  simp [joinLast]

theorem joinLast_id (n : ℕ) : joinLast (𝟙 ⦋n⦌) = 𝟙 ⦋n + 1⦌ := by
  ext i
  by_cases hi : i.val ≤ n
  · change (if h : i.val ≤ n then (⟨i.val, Nat.lt_succ_of_le h⟩ : Fin (n + 1)).castSucc
      else Fin.last (n + 1)).val = i.val
    rw [dite_eq_left hi]; rfl
  · have hlt : i.val < n + 2 := i.isLt
    have hval : i.val = n + 1 := by omega
    change (if h : i.val ≤ n then (⟨i.val, Nat.lt_succ_of_le h⟩ : Fin (n + 1)).castSucc
      else Fin.last (n + 1)).val = i.val
    rw [dite_eq_right hi]
    exact hval.symm

theorem joinLast_comp {k m n : ℕ} (α : ⦋k⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) :
    joinLast (α ≫ β) = joinLast α ≫ joinLast β := by
  ext i
  by_cases hi : i.val ≤ k
  · let i' : Fin (k + 1) := ⟨i.val, Nat.lt_succ_of_le hi⟩
    have hi' : i = i'.castSucc := by ext; rfl
    change ((joinLast (α ≫ β)).toOrderHom i).val =
      ((joinLast β).toOrderHom ((joinLast α).toOrderHom i)).val
    rw [hi', joinLast_castSucc, joinLast_castSucc, joinLast_castSucc]
    rfl
  · have hlt : i.val < k + 2 := i.isLt
    have hi' : i = Fin.last (k + 1) := by ext; change i.val = k + 1; omega
    change ((joinLast (α ≫ β)).toOrderHom i).val =
      ((joinLast β).toOrderHom ((joinLast α).toOrderHom i)).val
    rw [hi', joinLast_last, joinLast_last, joinLast_last]

theorem joinLast_comp_lastJump {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    joinLast α ≫ lastJump n = lastJump m := by
  ext i
  by_cases hi : i.val ≤ m
  · have hα : (α.toOrderHom ⟨i.val, Nat.lt_succ_of_le hi⟩).val ≤ n :=
      Nat.le_of_lt_succ (α.toOrderHom _).isLt
    simp [joinLast, lastJump, hi, hα]
  · simp [joinLast, lastJump, hi]

/-- The inclusion `castSuccHom n : [n] ⟶ [n + 1]` sending `i ↦ i.castSucc`. -/
def castSuccHom (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.castSucc, fun _ _ h ↦ h⟩

theorem castSuccHom_comp_lastJump (n : ℕ) : castSuccHom n ≫ lastJump n = constZero n := by
  ext i
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  change (if i.val ≤ n then (0 : Fin 2) else 1).val = 0
  rw [ite_eq_left hi]; rfl

theorem castSuccHom_comp_joinLast {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    castSuccHom m ≫ joinLast α = α ≫ castSuccHom n := by
  ext i
  change ((joinLast α).toOrderHom i.castSucc).val = ((α.toOrderHom i).castSucc).val
  rw [joinLast_castSucc]

theorem cutFun_joinLast {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (n + 1)) :
    cutFun (joinLast α) i = lcutFun α i := by
  dsimp [cutFun]
  cases hl : lcutFun α i with
  | none =>
    have hnone : lcutFun (joinLast α) i.castSucc = none := by
      rw [lcutFun_eq_none_iff]
      intro r
      by_cases hr : r.val ≤ m
      · have hr' : r = (⟨r.val, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)).castSucc := by ext; rfl
        rw [hr', joinLast_castSucc]
        exact (lcutFun_eq_none_iff α i).1 hl _
      · have hr' : r = Fin.last (m + 1) := by ext; change r.val = m + 1; omega
        rw [hr', joinLast_last]
        exact i.isLt
    rw [hnone, Option.bind_none]
  | some j =>
    have hj := (lcutFun_eq_some_iff α i j).1 hl
    have hsome : lcutFun (joinLast α) i.castSucc = some j.castSucc := by
      rw [lcutFun_eq_some_iff]
      refine ⟨by rw [joinLast_castSucc]; exact hj.1, fun r hr ↦ ?_⟩
      by_cases hrm : r.val ≤ m
      · have hr' : r = (⟨r.val, Nat.lt_succ_of_le hrm⟩ : Fin (m + 1)).castSucc := by ext; rfl
        rw [hr', joinLast_castSucc] at hr
        rw [hr']
        exact hj.2 _ hr
      · have hr' : r = Fin.last (m + 1) := by ext; change r.val = m + 1; omega
        rw [hr', joinLast_last] at hr
        exact absurd hr (not_le.2 i.isLt)
    rw [hsome, Option.bind_some, thetaFin_castSucc]

theorem cutHom_joinLast {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    cutHom.{u} (joinLast α) = (LMHom.toAssoc (lcutHom.{u} α)) := by
  apply AssocHom.ext
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i => simp [cutHom, lcutHom, lcutAssocHom, cutFun_joinLast]
  · intro x y
    simp [cutHom, lcutHom, lcutAssocHom, cutFun_joinLast]

theorem cutFun_castSuccHom (n : ℕ) (i : Fin (n + 1)) :
    cutFun (castSuccHom n) i = thetaFin i := by
  dsimp [cutFun]
  by_cases hi : i.val < n
  · have hl : lcutFun (castSuccHom n) i.castSucc = some i := by
      rw [lcutFun_eq_some_iff]
      exact ⟨le_rfl, fun r hr ↦ hr⟩
    rw [hl, Option.bind_some]
  · have hi' : i = Fin.last n := by ext; change i.val = n; omega
    have hl : lcutFun (castSuccHom n) i.castSucc = some (Fin.last n) := by
      rw [lcutFun_eq_some_iff]
      refine ⟨by rw [hi']; exact le_rfl, fun r _ ↦ Fin.le_last r⟩
    rw [hl, Option.bind_some, hi', thetaFin_last]

theorem cutHom_castSuccHom (n : ℕ) :
    cutHom.{u} (castSuccHom n) = LMHom.toAssoc (thetaLMHom.{u} n) := by
  apply AssocHom.ext
  · apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i => simp [cutHom, thetaLMHom, cutFun_castSuccHom]
  · intro x y
    simp only [cutHom, thetaLMHom, cutFun_castSuccHom, iff_false]
    rintro ⟨hlt, j, hx, hy⟩
    dsimp [thetaFin] at hx hy
    split_ifs at hx with h1
    · split_ifs at hy with h2
      · have hval : x.down.val = y.down.val := by
          have h' := Option.some.inj (hx.trans hy.symm)
          exact congrArg (fun z : Fin n ↦ z.val) h'
        exact lt_irrefl _ (Fin.ext hval ▸ hlt)

/-- Object assignment for `γ_step : N(Δ^op) × Δ¹ ⟶ N(Step_{[1]})`. -/
def γStepObj (n : ℕ) (i : Fin 2) : Step1Cat.{u} :=
  match i with
  | 0 => ⟨ULift.up (n + 1), lastJump n⟩
  | 1 => ⟨ULift.up n, constZero n⟩

/-- Morphism assignment for `γ_step : N(Δ^op) × Δ¹ ⟶ N(Step_{[1]})`. -/
def γStepHom {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) {i j : Fin 2} (hij : i ≤ j) :
    γStepObj.{u} n i ⟶ γStepObj.{u} m j :=
  match i, j, hij with
  | 0, 0, _ => Step1Hom.mk (joinLast α) (joinLast_comp_lastJump α)
  | 1, 1, _ => Step1Hom.mk α (by ext k; rfl)
  | 0, 1, _ => Step1Hom.mk (α ≫ castSuccHom n) (by
      show (α ≫ castSuccHom n) ≫ lastJump n = constZero m
      rw [Category.assoc, castSuccHom_comp_lastJump]
      ext k; rfl)
  | 1, 0, h => absurd h (by decide)

theorem γStepHom_id (n : ℕ) (i : Fin 2) :
    γStepHom.{u} (𝟙 ⦋n⦌) (le_refl i) = 𝟙 (γStepObj.{u} n i) := by
  fin_cases i
  · exact Step1Hom.ext (joinLast_id n)
  · exact Step1Hom.ext rfl

theorem γStepHom_comp {k m n : ℕ} (α : ⦋k⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌)
    {i j l : Fin 2} (hij : i ≤ j) (hjl : j ≤ l) :
    γStepHom.{u} β hij ≫ γStepHom.{u} α hjl = γStepHom.{u} (α ≫ β) (hij.trans hjl) := by
  fin_cases i <;> fin_cases j <;> fin_cases l
  · exact Step1Hom.ext (joinLast_comp α β).symm
  · apply Step1Hom.ext
    change (α ≫ castSuccHom m) ≫ joinLast β = (α ≫ β) ≫ castSuccHom n
    rw [Category.assoc, castSuccHom_comp_joinLast, Category.assoc]
  · exact absurd hjl (by decide)
  · apply Step1Hom.ext
    change α ≫ (β ≫ castSuccHom n) = (α ≫ β) ≫ castSuccHom n
    rw [Category.assoc]
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hjl (by decide)
  · exact Step1Hom.ext rfl

/-- The functor `γ_step : N(Δ^op) × Δ¹ ⟶ N(Step_{[1]})` realizing the forgetful map
`Bim'(C)_{[1]} ⟶ LMod^{A∞}(C)` of HA Construction 4.5.1.3. -/
def γStepMap : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ nerve Step1Cat.{u} where
  app n := TypeCat.ofHom fun pair ↦
    let p1 : ComposableArrows (AsSmall.{u} SimplexCategoryᵒᵖ) n.unop.len :=
      (fst deltaOpNerve.{u} (Δ[1] : SSet.{u})).app n pair
    let p2 : (Δ[1] : SSet.{u}).obj n := (snd deltaOpNerve.{u} (Δ[1] : SSet.{u})).app n pair
    { obj k := γStepObj.{u} (AsSmall.down.obj (p1.obj k)).unop.len (p2.down.toOrderHom k)
      map {k l} hkl := γStepHom.{u} (AsSmall.down.map (p1.map hkl)).unop
        (p2.down.toOrderHom.monotone hkl.le)
      map_id k := by
        have h : (AsSmall.down.map (p1.map (𝟙 k))).unop = 𝟙 _ := by
          rw [p1.map_id]
          exact congrArg Quiver.Hom.unop (AsSmall.down.map_id (p1.obj k))
        rw [h]
        exact γStepHom_id.{u} _ _
      map_comp f g := by
        have h : (AsSmall.down.map (p1.map (f ≫ g))).unop =
            (AsSmall.down.map (p1.map g)).unop ≫ (AsSmall.down.map (p1.map f)).unop := by
          rw [p1.map_comp]
          exact congrArg Quiver.Hom.unop (AsSmall.down.map_comp (p1.map f) (p1.map g))
        rw [h]
        exact (γStepHom_comp.{u} _ _ _ _).symm }
  naturality _ _ _ := by
    ext _
    rfl

private theorem step1ToAssoc_γStepObj (n : ℕ) (i : Fin 2) :
    step1ToAssoc.{u}.obj (γStepObj.{u} n i) = lmToAssoc.{u}.obj (γObj.{u} n i) := by
  fin_cases i <;> rfl

private theorem step1ToAssoc_γStepHom {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) {i j : Fin 2} (hij : i ≤ j) :
    step1ToAssoc.{u}.map (γStepHom.{u} α hij) =
      eqToHom (step1ToAssoc_γStepObj n i) ≫
        lmToAssoc.{u}.map (γHom.{u} α hij) ≫
        eqToHom (step1ToAssoc_γStepObj m j).symm := by
  fin_cases i <;> fin_cases j
  · change cutHom.{u} (joinLast α) =
      𝟙 _ ≫ LMHom.toAssoc (lcutHom.{u} α) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact cutHom_joinLast.{u} α
  · change cutHom.{u} (α ≫ castSuccHom n) =
      𝟙 _ ≫ LMHom.toAssoc (lcutHom.{u} α ≫ thetaLMHom.{u} m) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, cutHom_comp, cutHom_castSuccHom]
    exact (congrArg LMHom.toAssoc (lcutHom_comp_thetaLMHom.{u} α)).symm
  · exact absurd hij (by decide)
  · change cutHom.{u} α = 𝟙 _ ≫ cutHom.{u} α ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

theorem γStepMap_comp_step1ToAssoc :
    γStepMap.{u} ≫ nerveMap step1ToAssoc.{u} = γMap.{u} ≫ lmToAssocMap.{u} := by
  ext n pair
  let p1 : ComposableArrows (AsSmall.{u} SimplexCategoryᵒᵖ) n.unop.len :=
    (fst deltaOpNerve.{u} (Δ[1] : SSet.{u})).app n pair
  let p2 : (Δ[1] : SSet.{u}).obj n := (snd deltaOpNerve.{u} (Δ[1] : SSet.{u})).app n pair
  refine ComposableArrows.ext (fun k ↦ step1ToAssoc_γStepObj _ _) (fun k hk ↦ ?_)
  exact step1ToAssoc_γStepHom (AsSmall.down.map (p1.map _)).unop _

theorem γStepMap_comp_step1Proj :
    γStepMap.{u} ≫ step1Proj.{u} = γProj.{u} := by
  dsimp [step1Proj, γProj, lmProj]
  rw [← Category.assoc, γStepMap_comp_step1ToAssoc, Category.assoc]

/-! ### `Mod^{Assoc}(C)` (HA Remark 4.5.1.2) -/

/-- The category of semi-inert arrows in `Assoc⊗`, whose nerve is `K_Assoc`
(HA Notation 3.3.2.1). -/
structure SemiInertAssoc : Type u where
  arrow : Arrow AssocOperad.{u}
  semiInert : isSemiInertFinStar (AssocHom.toFinStar arrow.hom)

instance : SmallCategory SemiInertAssoc.{u} where
  Hom f g := f.arrow ⟶ g.arrow
  id f := 𝟙 f.arrow
  comp α β := α ≫ β

/-- The full subcategory of null arrows in `Assoc⊗`, whose nerve is `K^0_Assoc`. -/
structure NullAssoc : Type u where
  arrow : Arrow AssocOperad.{u}
  isNull : isNullFinStar (AssocHom.toFinStar arrow.hom)

instance : SmallCategory NullAssoc.{u} where
  Hom f g := f.arrow ⟶ g.arrow
  id f := 𝟙 f.arrow
  comp α β := α ≫ β

/-- Source projection `e₀ : K_Assoc ⟶ Assoc⊗`. -/
def kAssocE0 : nerve SemiInertAssoc.{u} ⟶ assocNerve.{u} :=
  nerveMap { obj := fun f ↦ f.arrow.left, map := fun α ↦ α.left }

/-- Target projection `e₁ : K_Assoc ⟶ Assoc⊗`. -/
def kAssocE1 : nerve SemiInertAssoc.{u} ⟶ assocNerve.{u} :=
  nerveMap { obj := fun f ↦ f.arrow.right, map := fun α ↦ α.right }

/-- Inclusion `K^0_Assoc ↪ K_Assoc`. -/
def k0AssocIncl : nerve NullAssoc.{u} ⟶ nerve SemiInertAssoc.{u} :=
  nerveMap
    { obj := fun f ↦ ⟨f.arrow, fun _ x _ hx _ ↦ absurd (hx.symm.trans (f.isNull x)) (by simp)⟩
      map := fun α ↦ α }

/-- Source projection `e⁰₀ : K^0_Assoc ⟶ Assoc⊗`. -/
def k0AssocE0 : nerve NullAssoc.{u} ⟶ assocNerve.{u} :=
  k0AssocIncl.{u} ≫ kAssocE0.{u}

/-- Target projection `e⁰₁ : K^0_Assoc ⟶ Assoc⊗`. -/
def k0AssocE1 : nerve NullAssoc.{u} ⟶ assocNerve.{u} :=
  k0AssocIncl.{u} ≫ kAssocE1.{u}

/-- Forgetful functor `K_Assoc ⟶ K_Comm` induced by `Assoc⊗ ⥤ Fin∗` (HA Remark 4.5.1.2). -/
def kAssocToKComm : nerve SemiInertAssoc.{u} ⟶ nerve SemiInertFinStar.{u} :=
  nerveMap
    { obj := fun f ↦ ⟨assocForget.mapArrow.obj f.arrow, f.semiInert⟩
      map := fun α ↦ assocForget.mapArrow.map α }

/-- Forgetful functor `K^0_Assoc ⟶ K^0_Comm`. -/
def k0AssocToK0Comm : nerve NullAssoc.{u} ⟶ nerve NullFinStar.{u} :=
  nerveMap
    { obj := fun f ↦ ⟨assocForget.mapArrow.obj f.arrow, f.isNull⟩
      map := fun α ↦ assocForget.mapArrow.map α }

/-- Inert edges in `K_Assoc`. -/
def isInertKAssocEdge (e : (Δ[1] : SSet.{u}) ⟶ nerve SemiInertAssoc.{u}) : Prop :=
  (∃ (M N : AssocOperad.{u}) (f : M ≅ N), e ≫ kAssocE0.{u} = nerveEdge f.hom) ∧
    (∃ (M' N' : AssocOperad.{u}) (g : M' ⟶ N'),
      e ≫ kAssocE1.{u} = nerveEdge g ∧ isInertFinStar (AssocHom.toFinStar g))

/-- The functor `Step_{[1]} ⥤ SemiInertAssoc` of HA Construction 4.4.1.27 over `[1]`, sending
`f : [n] ⟶ [1]` to `Cut(f) : ⟨1⟩ ⟶ ⟨n⟩`. -/
def step1ToSemiInertAssoc : Step1Cat.{u} ⥤ SemiInertAssoc.{u} where
  obj X :=
    { arrow := Arrow.mk (cutHom.{u} X.arrow)
      semiInert := by
        intro j x y hx hy
        cases x with
        | none => simp [cutHom] at hx
        | some x =>
          cases y with
          | none => simp [cutHom] at hy
          | some y =>
            have hx0 : x.down.val = 0 := Nat.lt_one_iff.1 x.down.isLt
            have hy0 : y.down.val = 0 := Nat.lt_one_iff.1 y.down.isLt
            exact congrArg Option.some (ULift.ext (Fin.ext (hx0.trans hy0.symm))) }
  map α := Arrow.homMk (𝟙 _) (cutHom.{u} (Step1Hom.hom α)) (by
    change 𝟙 _ ≫ cutHom.{u} _ = cutHom.{u} _ ≫ cutHom.{u} _
    rw [Category.id_comp, ← cutHom_comp, Step1Hom.comm α])
  map_id X := by
    apply Arrow.hom_ext
    · rfl
    · exact cutHom_id.{u} X.len.down
  map_comp α β := by
    apply Arrow.hom_ext
    · exact (Category.id_comp (𝟙 (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u}))).symm
    · exact cutHom_comp.{u} (Step1Hom.hom β) (Step1Hom.hom α)

theorem cutFun_constZero (n : ℕ) (i : Fin 1) : cutFun (constZero n) i = none := by
  dsimp [cutFun]
  have hl : lcutFun (constZero n) i.castSucc = some (Fin.last n) := by
    rw [lcutFun_eq_some_iff]
    exact ⟨Fin.zero_le _, fun r _ ↦ Fin.le_last r⟩
  rw [hl, Option.bind_some, thetaFin_last]

/-! ### General precomposition on `overMappingSpace` -/

noncomputable section

/-- Precomposition `Map_S(Y, Z) ⟶ Map_S(X, Z)` along a map `f : X ⟶ Y` over `S`. -/
def overMappingSpacePrecomp {S X Y Z : SSet.{u}}
    (qX : X ⟶ S) (qY : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ qY = qX) (p : Z ⟶ S) :
    overMappingSpace (Over.mk qY) (Over.mk p) ⟶ overMappingSpace (Over.mk qX) (Over.mk p) where
  app n := TypeCat.ofHom fun x ↦
    let ev := LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qY
      (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm x)
    SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qX
      (stdSimplex.obj n.unop)).symm
      ⟨(f ▷ stdSimplex.obj n.unop) ≫ ev.val, by
        rw [Category.assoc, ev.property, ← Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, hf]⟩)
  naturality m n φ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.yonedaEquiv.symm.injective
    apply (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qX (stdSimplex.obj n.unop)).injective
    apply Subtype.ext
    let evM := LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qY
      (stdSimplex.obj m.unop) (SSet.yonedaEquiv.symm x)
    let imgM : stdSimplex.obj m.unop ⟶ overMappingSpace (Over.mk qX) (Over.mk p) :=
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qX
        (stdSimplex.obj m.unop)).symm
        ⟨(f ▷ stdSimplex.obj m.unop) ≫ evM.val, by
          rw [Category.assoc, evM.property, ← Category.assoc,
            CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, hf]⟩
    have hmap : SSet.yonedaEquiv.symm ((overMappingSpace (Over.mk qX) (Over.mk p)).map φ
        (SSet.yonedaEquiv imgM)) = stdSimplex.map φ.unop ≫ imgM := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp']
    have hx : stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm x =
        SSet.yonedaEquiv.symm ((overMappingSpace (Over.mk qY) (Over.mk p)).map φ x) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp', Equiv.apply_symm_apply]
    change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qX (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val =
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qX (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((overMappingSpace (Over.mk qX) (Over.mk p)).map φ
        (SSet.yonedaEquiv imgM)))).val
    rw [hmap, LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    have hx' : SSet.yonedaEquiv.symm
        (((overMappingSpace (Over.mk qY) (Over.mk p)).map φ).hom'.toFun x) =
        stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm x := hx.symm
    change (f ▷ stdSimplex.obj n.unop) ≫
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qY (stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm
          (((overMappingSpace (Over.mk qY) (Over.mk p)).map φ).hom'.toFun x))).val = _
    rw [hx', LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter]
    simp only [← Category.assoc]
    refine congrArg (· ≫ evM.val) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp

theorem overVertexMap_precomp {S X Y Z : SSet.{u}}
    {qX : X ⟶ S} {qY : Y ⟶ S} (f : X ⟶ Y) (hf : f ≫ qY = qX) (p : Z ⟶ S)
    (z : (overMappingSpace (Over.mk qY) (Over.mk p)) _⦋0⦌) :
    overVertexMap qX p ((overMappingSpacePrecomp qX qY f hf p).app (op ⦋0⦌) z) =
      f ≫ overVertexMap qY p z := by
  dsimp [overVertexMap, overMappingSpacePrecomp]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem overMappingSpacePrecomp_comp {S W X Y Z : SSet.{u}}
    {qW : W ⟶ S} {qX : X ⟶ S} {qY : Y ⟶ S}
    (f : W ⟶ X) (hf : f ≫ qX = qW) (g : X ⟶ Y) (hg : g ≫ qY = qX) (p : Z ⟶ S) :
    overMappingSpacePrecomp qX qY g hg p ≫ overMappingSpacePrecomp qW qX f hf p =
      overMappingSpacePrecomp qW qY (f ≫ g) (by rw [Category.assoc, hg, hf]) p := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  apply (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qW (stdSimplex.obj n.unop)).injective
  apply Subtype.ext
  let evY := LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qY
    (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm x)
  let imgX := (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qX
    (stdSimplex.obj n.unop)).symm
    ⟨(g ▷ stdSimplex.obj n.unop) ≫ evY.val, by
      rw [Category.assoc, evY.property, ← Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, hg]⟩
  have hL : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qW (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((overMappingSpacePrecomp qW qX f hf p).app n
        ((overMappingSpacePrecomp qX qY g hg p).app n x)))).val =
      (f ▷ stdSimplex.obj n.unop) ≫
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qX (stdSimplex.obj n.unop)
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv imgX))).val := by
    dsimp [overMappingSpacePrecomp]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hM : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qX (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv imgX))).val =
      (g ▷ stdSimplex.obj n.unop) ≫ evY.val := by
    rw [Equiv.symm_apply_apply]
    dsimp [imgX]
    rw [Equiv.apply_symm_apply]
  have hR : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qW (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((overMappingSpacePrecomp qW qY (f ≫ g)
        (by rw [Category.assoc, hg, hf]) p).app n x))).val =
      ((f ≫ g) ▷ stdSimplex.obj n.unop) ≫ evY.val := by
    dsimp [overMappingSpacePrecomp]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qW (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((overMappingSpacePrecomp qW qX f hf p).app n
        ((overMappingSpacePrecomp qX qY g hg p).app n x)))).val =
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qW (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((overMappingSpacePrecomp qW qY (f ≫ g)
        (by rw [Category.assoc, hg, hf]) p).app n x))).val
  rw [hL, hM, hR, ← Category.assoc]
  refine congrArg (· ≫ evY.val) ?_
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Lifting `overMappingSpacePrecomp` to full subcategories without unfolding `overMappingSpace`. -/
def overMappingSpacePrecompLift {S X Y Z : SSet.{u}}
    (qX : X ⟶ S) (qY : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ qY = qX) (p : Z ⟶ S)
    (P : HomotopyCategory (overMappingSpace (Over.mk qY) (Over.mk p)) → Prop)
    (Q : HomotopyCategory (overMappingSpace (Over.mk qX) (Over.mk p)) → Prop)
    (hPQ : ∀ z : (overMappingSpace (Over.mk qY) (Over.mk p)) _⦋0⦌,
      P (HomotopyCategory.mk z) →
      Q (HomotopyCategory.mk ((overMappingSpacePrecomp qX qY f hf p).app (op ⦋0⦌) z))) :
    (HigherToposTheory.fullSubcategory (overMappingSpace (Over.mk qY) (Over.mk p)) P : SSet.{u}) ⟶
      (HigherToposTheory.fullSubcategory (overMappingSpace (Over.mk qX) (Over.mk p)) Q : SSet.{u}) :=
  Subcomplex.lift
    ((HigherToposTheory.fullSubcategory _ P).ι ≫ overMappingSpacePrecomp qX qY f hf p)
    (by
      intro n s hs
      rcases hs with ⟨x, rfl⟩
      rw [HigherToposTheory.mem_fullSubcategory_obj]
      intro v
      have hx := (HigherToposTheory.mem_fullSubcategory_obj _ _).1 x.2 v
      have hnat : (overMappingSpacePrecomp qX qY f hf p).app (op ⦋0⦌)
          ((overMappingSpace (Over.mk qY) (Over.mk p)).map v.op x.1) =
          (overMappingSpace (Over.mk qX) (Over.mk p)).map v.op
            ((overMappingSpacePrecomp qX qY f hf p).app n x.1) :=
        congrArg (fun g : (overMappingSpace (Over.mk qY) (Over.mk p)).obj n ⟶
          (overMappingSpace (Over.mk qX) (Over.mk p)).obj (op ⦋0⦌) ↦ g x.1)
          ((overMappingSpacePrecomp qX qY f hf p).naturality v.op)
      change Q (HomotopyCategory.mk ((overMappingSpace (Over.mk qX) (Over.mk p)).map v.op
        ((overMappingSpacePrecomp qX qY f hf p).app n x.1)))
      rw [← hnat]
      exact hPQ _ hx)

private theorem overMappingSpacePrecompLift_comp_ι {S X Y Z : SSet.{u}}
    (qX : X ⟶ S) (qY : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ qY = qX) (p : Z ⟶ S)
    (P : HomotopyCategory (overMappingSpace (Over.mk qY) (Over.mk p)) → Prop)
    (Q : HomotopyCategory (overMappingSpace (Over.mk qX) (Over.mk p)) → Prop)
    (hPQ : ∀ z : (overMappingSpace (Over.mk qY) (Over.mk p)) _⦋0⦌,
      P (HomotopyCategory.mk z) →
      Q (HomotopyCategory.mk ((overMappingSpacePrecomp qX qY f hf p).app (op ⦋0⦌) z))) :
    overMappingSpacePrecompLift qX qY f hf p P Q hPQ ≫ (HigherToposTheory.fullSubcategory _ Q).ι =
      (HigherToposTheory.fullSubcategory _ P).ι ≫ overMappingSpacePrecomp qX qY f hf p :=
  Subcomplex.lift_ι _ _

private theorem overMappingSpacePrecompLift_eval {S X Y Z : SSet.{u}}
    (qX : X ⟶ S) (qY : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ qY = qX) (p : Z ⟶ S)
    (P : HomotopyCategory (overMappingSpace (Over.mk qY) (Over.mk p)) → Prop)
    (Q : HomotopyCategory (overMappingSpace (Over.mk qX) (Over.mk p)) → Prop)
    (hPQ : ∀ z : (overMappingSpace (Over.mk qY) (Over.mk p)) _⦋0⦌,
      P (HomotopyCategory.mk z) →
      Q (HomotopyCategory.mk ((overMappingSpacePrecomp qX qY f hf p).app (op ⦋0⦌) z)))
    (n : SimplexCategoryᵒᵖ)
    (x : (HigherToposTheory.fullSubcategory (overMappingSpace (Over.mk qY) (Over.mk p)) P : SSet.{u}).obj n) :
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qX (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm ((HigherToposTheory.fullSubcategory _ Q).ι.app n
        ((overMappingSpacePrecompLift qX qY f hf p P Q hPQ).app n x)))).val =
      (f ▷ stdSimplex.obj n.unop) ≫
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qY (stdSimplex.obj n.unop)
          (SSet.yonedaEquiv.symm ((HigherToposTheory.fullSubcategory _ P).ι.app n x))).val := by
  change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p qX (stdSimplex.obj n.unop)
    (SSet.yonedaEquiv.symm ((overMappingSpacePrecomp qX qY f hf p).app n x.1))).val = _
  dsimp [overMappingSpacePrecomp]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

/-! ### Algebras, modules, bimodules, and `A∞`-modules over `C⊗` -/

/-- The ∞-category `Alg(C) = Alg_{Assoc}(C)` of associative algebra objects (HA 4.1.1.6). -/
def assocAlgebras {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (overMappingSpace (Over.mk assocProj.{u}) (Over.mk p)).Subcomplex :=
  HigherToposTheory.fullSubcategory
    (overMappingSpace (Over.mk assocProj.{u}) (Over.mk p)) fun F ↦
    ∀ e : (Δ[1] : SSet.{u}) ⟶ assocNerve.{u},
      isInertAssocEdge e →
        isInertEdge p (e ≫ overVertexMap assocProj.{u} p (HomotopyCategory.objEquiv F))

/-- The ∞-category `LMod(C) = Alg_{LM}(C)` of left module objects (HA Example 4.2.1.16). -/
def leftModules {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (overMappingSpace (Over.mk lmProj.{u}) (Over.mk p)).Subcomplex :=
  HigherToposTheory.fullSubcategory
    (overMappingSpace (Over.mk lmProj.{u}) (Over.mk p)) fun F ↦
    ∀ e : (Δ[1] : SSet.{u}) ⟶ lmNerve.{u},
      isInertLMEdge e →
        isInertEdge p (e ≫ overVertexMap lmProj.{u} p (HomotopyCategory.objEquiv F))

/-- The ∞-category `Alg^{A∞}(C)` of `A∞`-algebra objects (HA Definition 4.1.3.16 / Variant
4.1.3.18). -/
def aInfAlgebras {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (overMappingSpace (Over.mk cutProj.{u}) (Over.mk p)).Subcomplex :=
  HigherToposTheory.fullSubcategory
    (overMappingSpace (Over.mk cutProj.{u}) (Over.mk p)) fun F ↦
    ∀ e : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u},
      isInertDeltaOpEdge e →
        isInertEdge p (e ≫ overVertexMap cutProj.{u} p (HomotopyCategory.objEquiv F))

/-- The ∞-category `LMod^{A∞}(C)` of left `A∞`-module objects (HA Definition 4.2.2.10). -/
def aInfLeftModules {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (overMappingSpace (Over.mk γProj.{u}) (Over.mk p)).Subcomplex :=
  HigherToposTheory.fullSubcategory
    (overMappingSpace (Over.mk γProj.{u}) (Over.mk p)) fun F ↦
    let f := overVertexMap γProj.{u} p (HomotopyCategory.objEquiv F)
    (∀ e : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u},
      isInertDeltaOpEdge e → isInertEdge p (e ≫ deltaOpInclOne.{u} ≫ f)) ∧
    (∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌),
      isInertSimplexHom α → α.toOrderHom (Fin.last m) = Fin.last n →
        isInertEdge p (lift
          (nerveEdge (𝒜 := AsSmall.{u} SimplexCategoryᵒᵖ)
            (A := AsSmall.up.obj (op ⦋n⦌)) (B := AsSmall.up.obj (op ⦋m⦌))
            (AsSmall.up.map α.op))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
            SSet.const delta1VertexZero.{u}) ≫ f)) ∧
    (∀ n : ℕ,
      isInertEdge p (lift
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
          SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌)) : deltaOpNerve.{u} _⦋0⦌))
        (𝟙 (Δ[1] : SSet.{u})) ≫ f))

/-- The fiber `Bim'(C)_{[1]}` of Construction 4.4.1.24 over `[1] ∈ Δ^op`. -/
def bimPrimeOne {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (overMappingSpace (Over.mk step1Proj.{u}) (Over.mk p)).Subcomplex :=
  HigherToposTheory.fullSubcategory
    (overMappingSpace (Over.mk step1Proj.{u}) (Over.mk p)) fun F ↦
    ∀ e : (Δ[1] : SSet.{u}) ⟶ nerve Step1Cat.{u},
      isInertStep1Edge e →
        isInertEdge p (e ≫ overVertexMap step1Proj.{u} p (HomotopyCategory.objEquiv F))

/-- The auxiliary simplicial set `Mod̃^{Assoc}(C)^⊗` of HA Definition 3.3.3.2 for `Assoc⊗`. -/
def modTildeAssocOperad {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (strictPushforward kAssocE0.{u} (kAssocE1.{u} ≫ assocProj.{u}) p).Subcomplex :=
  HigherToposTheory.fullSubcategory
    (strictPushforward kAssocE0.{u} (kAssocE1.{u} ≫ assocProj.{u}) p) fun v ↦
    ∀ e : (Δ[1] : SSet.{u}) ⟶ strictPullback (HomotopyCategory.objEquiv v).base kAssocE0.{u},
      isInertKAssocEdge (e ≫ strictPullbackSnd (HomotopyCategory.objEquiv v).base kAssocE0.{u}) →
        isInertEdge p (e ≫ (HomotopyCategory.objEquiv v).fiber)

/-- The auxiliary simplicial set `pAlg_{/Assoc}(C)` of HA Definition 3.3.3.2 for `Assoc⊗`. -/
def pAlgAssocOperad {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (strictPushforward k0AssocE0.{u} (k0AssocE1.{u} ≫ assocProj.{u}) p).Subcomplex :=
  HigherToposTheory.fullSubcategory
    (strictPushforward k0AssocE0.{u} (k0AssocE1.{u} ≫ assocProj.{u}) p) fun v ↦
    ∀ e : (Δ[1] : SSet.{u}) ⟶ strictPullback (HomotopyCategory.objEquiv v).base k0AssocE0.{u},
      isInertKAssocEdge
        (e ≫ strictPullbackSnd (HomotopyCategory.objEquiv v).base k0AssocE0.{u} ≫ k0AssocIncl.{u}) →
        isInertEdge p (e ≫ (HomotopyCategory.objEquiv v).fiber)

/-- Restriction `Mod̃^{Assoc}(C)^⊗ ⟶ pAlg_{/Assoc}(C)` along `K^0_Assoc ↪ K_Assoc`. -/
def modTildeAssocToPAlg {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (modTildeAssocOperad p : SSet.{u}) ⟶ (pAlgAssocOperad p : SSet.{u}) :=
  Subcomplex.lift
    ((modTildeAssocOperad p).ι ≫
      strictPushforwardPrecomp (e₀' := k0AssocE0.{u}) (e₁' := k0AssocE1.{u} ≫ assocProj.{u})
        k0AssocIncl.{u} rfl (by simp [k0AssocE1, Category.assoc]) p)
    (by
      intro n s hs
      rcases hs with ⟨x, rfl⟩
      rw [pAlgAssocOperad, HigherToposTheory.mem_fullSubcategory_obj]
      intro v e he
      have hv0 := (HigherToposTheory.mem_fullSubcategory_obj _ _).1 x.2 v
      let s0 := HomotopyCategory.objEquiv (HomotopyCategory.mk
        ((strictPushforward kAssocE0.{u} (kAssocE1.{u} ≫ assocProj.{u}) p).map v.op x.1))
      let liftK : strictPullback s0.base k0AssocE0.{u} ⟶ strictPullback s0.base kAssocE0.{u} :=
        strictPullbackLift (strictPullbackFst s0.base k0AssocE0.{u})
          (strictPullbackSnd s0.base k0AssocE0.{u} ≫ k0AssocIncl.{u}) (by ext k y; exact y.2)
      let e' : (Δ[1] : SSet.{u}) ⟶ strictPullback s0.base k0AssocE0.{u} := e
      have he_eq : (e' ≫ liftK) ≫ strictPullbackSnd s0.base kAssocE0.{u} =
          e' ≫ strictPullbackSnd s0.base k0AssocE0.{u} ≫ k0AssocIncl.{u} := by
        ext k y; rfl
      exact hv0 (e' ≫ liftK) (by rwa [he_eq]))

/-- The canonical comparison `Assoc⊗ × Alg(C) ⟶ pAlg_{/Assoc}(C)` of HA Remark 3.3.3.6. -/
def assocProdAlgToPAlg {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    assocNerve.{u} ⊗ (assocAlgebras p : SSet.{u}) ⟶ (pAlgAssocOperad p : SSet.{u}) :=
  let raw : assocNerve.{u} ⊗ (assocAlgebras p : SSet.{u}) ⟶
      strictPushforward k0AssocE0.{u} (k0AssocE1.{u} ≫ assocProj.{u}) p :=
    { app n := TypeCat.ofHom fun pair ↦
        let p1 : assocNerve.{u}.obj n := (fst assocNerve.{u} _).app n pair
        let p2 : (assocAlgebras p : SSet.{u}).obj n := (snd assocNerve.{u} _).app n pair
        let σ : stdSimplex.obj n.unop ⟶ assocNerve.{u} := SSet.yonedaEquiv.symm p1
        let evalA := LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u}
          (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm ((assocAlgebras p).ι.app n p2))
        PushforwardSimplex.mk σ
          (lift (strictPullbackSnd σ k0AssocE0.{u} ≫ k0AssocE1.{u})
            (strictPullbackFst σ k0AssocE0.{u}) ≫ evalA.val)
          (by
            rw [Category.assoc, evalA.property, ← Category.assoc,
              CartesianMonoidalCategory.lift_fst, Category.assoc])
      naturality m n φ := by
        apply ConcreteCategory.hom_ext
        intro pair
        let p1 : assocNerve.{u}.obj m := (fst assocNerve.{u} _).app m pair
        let p2 : (assocAlgebras p : SSet.{u}).obj m := (snd assocNerve.{u} _).app m pair
        have hb : stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm p1 =
            SSet.yonedaEquiv.symm (assocNerve.{u}.map φ p1) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp', Equiv.apply_symm_apply]
        have ha : stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm ((assocAlgebras p).ι.app m p2) =
            SSet.yonedaEquiv.symm ((assocAlgebras p).ι.app n ((assocAlgebras p : SSet.{u}).map φ p2)) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp', Equiv.apply_symm_apply]
          exact (NatTrans.naturality_apply (assocAlgebras p).ι φ p2).symm
        refine PushforwardSimplex.ext hb.symm ?_
        intro k x
        have hcomp :
            lift (strictPullbackSnd (SSet.yonedaEquiv.symm (assocNerve.{u}.map φ p1))
                k0AssocE0.{u} ≫ k0AssocE1.{u})
              (strictPullbackFst (SSet.yonedaEquiv.symm (assocNerve.{u}.map φ p1))
                k0AssocE0.{u}) ≫
              (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u}
                (stdSimplex.obj n.unop)
                (SSet.yonedaEquiv.symm
                  ((assocAlgebras p).ι.app n ((assocAlgebras p : SSet.{u}).map φ p2)))).val =
            lift (strictPullbackSnd (SSet.yonedaEquiv.symm (assocNerve.{u}.map φ p1))
                k0AssocE0.{u} ≫ k0AssocE1.{u})
              (strictPullbackFst (SSet.yonedaEquiv.symm (assocNerve.{u}.map φ p1))
                k0AssocE0.{u} ≫ stdSimplex.map φ.unop) ≫
              (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u}
                (stdSimplex.obj m.unop)
                (SSet.yonedaEquiv.symm ((assocAlgebras p).ι.app m p2))).val := by
          rw [← ha, LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter,
            ← Category.assoc]
          rfl
        exact congrArg (fun f ↦ f.app k x) hcomp }
  Subcomplex.lift raw (by
    intro n s hs
    rcases hs with ⟨pair, rfl⟩
    let p1 : assocNerve.{u}.obj n := (fst assocNerve.{u} _).app n pair
    let p2 : (assocAlgebras p : SSet.{u}).obj n := (snd assocNerve.{u} _).app n pair
    rw [pAlgAssocOperad, HigherToposTheory.mem_fullSubcategory_obj]
    intro v e he
    have hmap := (HigherToposTheory.mem_fullSubcategory_obj _ _).1 p2.2 v
    have he1 : isInertAssocEdge (e ≫ strictPullbackSnd _ k0AssocE0.{u} ≫ k0AssocE1.{u}) := by
      rcases he.2 with ⟨M', N', g, hg, hfin⟩
      refine ⟨M', N', g, ?_, hfin⟩
      change (e ≫ strictPullbackSnd _ k0AssocE0.{u} ≫ k0AssocIncl.{u}) ≫ kAssocE1.{u} = nerveEdge g at hg
      rw [Category.assoc, Category.assoc] at hg
      exact hg
    have hres := hmap _ he1
    have ha : stdSimplex.map v ≫ SSet.yonedaEquiv.symm ((assocAlgebras p).ι.app n p2) =
        SSet.yonedaEquiv.symm
          ((assocAlgebras p).ι.app (op ⦋0⦌) ((assocAlgebras p : SSet.{u}).map v.op p2)) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (stdSimplex.map v.op.unop ≫ _) = _
      rw [yonedaEquiv_stdSimplex_map_comp' v.op, Equiv.apply_symm_apply]
      exact (NatTrans.naturality_apply (assocAlgebras p).ι v.op p2).symm
    have hF : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u} Δ[0]
        (SSet.yonedaEquiv.symm
          ((assocAlgebras p).ι.app (op ⦋0⦌) ((assocAlgebras p : SSet.{u}).map v.op p2)))).val =
        fst assocNerve.{u} (Δ[0] : SSet.{u}) ≫
          overVertexMap assocProj.{u} p
            ((assocAlgebras p).ι.app (op ⦋0⦌) ((assocAlgebras p : SSet.{u}).map v.op p2)) :=
      (fst_comp_overVertexMap assocProj.{u} p _).symm
    have hEq :
        e ≫ (HomotopyCategory.objEquiv (HomotopyCategory.mk
          ((strictPushforward k0AssocE0.{u} (k0AssocE1.{u} ≫ assocProj.{u}) p).map v.op
            (raw.app n pair)))).fiber =
        (e ≫ strictPullbackSnd _ k0AssocE0.{u} ≫ k0AssocE1.{u}) ≫
          overVertexMap assocProj.{u} p
            ((assocAlgebras p).ι.app (op ⦋0⦌) ((assocAlgebras p : SSet.{u}).map v.op p2)) := by
      let e' : (Δ[1] : SSet.{u}) ⟶
          strictPullback (stdSimplex.map v ≫ SSet.yonedaEquiv.symm p1) k0AssocE0.{u} := e
      change e' ≫ (strictPullbackMapLeft (stdSimplex.map v) (SSet.yonedaEquiv.symm p1) k0AssocE0.{u} ≫
        lift (strictPullbackSnd _ k0AssocE0.{u} ≫ k0AssocE1.{u})
          (strictPullbackFst _ k0AssocE0.{u}) ≫
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u}
          (stdSimplex.obj n.unop)
          (SSet.yonedaEquiv.symm ((assocAlgebras p).ι.app n p2))).val) =
        (e' ≫ strictPullbackSnd _ k0AssocE0.{u} ≫ k0AssocE1.{u}) ≫
          overVertexMap assocProj.{u} p
            ((assocAlgebras p).ι.app (op ⦋0⦌) ((assocAlgebras p : SSet.{u}).map v.op p2))
      rw [← CartesianMonoidalCategory.lift_fst
        (e' ≫ strictPullbackSnd _ k0AssocE0.{u} ≫ k0AssocE1.{u})
        (e' ≫ strictPullbackFst _ k0AssocE0.{u}), Category.assoc, ← hF, ← ha,
        LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter,
        ← Category.assoc (lift _ _), ← Category.assoc (strictPullbackMapLeft _ _ _),
        ← Category.assoc e']
      refine congrArg (· ≫ (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u}
        (stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm ((assocAlgebras p).ι.app n p2))).val) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerLeft_fst]
        ext k x; rfl
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerLeft_snd]
        ext k x; rfl
    rwa [hEq])

/-- The generalized ∞-operad `Mod^{Assoc}(C)^⊗` (HA Definition 3.3.3.8 / Remark 4.5.1.2). -/
def assocModulesOperad {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
  strictPullback (modTildeAssocToPAlg p) (assocProdAlgToPAlg p)

/-- Structure map `Mod^{Assoc}(C)^⊗ ⟶ Assoc⊗`. -/
def assocModulesOperadToAssoc {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    assocModulesOperad p ⟶ assocNerve.{u} :=
  strictPullbackSnd (modTildeAssocToPAlg p) (assocProdAlgToPAlg p) ≫
    fst assocNerve.{u} (assocAlgebras p : SSet.{u})

/-- The underlying ∞-category `Mod^{Assoc}(C) = Mod^{Assoc}(C)^⊗ ×_{Assoc⊗} {⟨1⟩}`
(HA Construction 4.5.1.3). -/
def assocModules {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
  strictPullback (assocModulesOperadToAssoc p)
    (SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :
      (Δ[0] : SSet.{u}) ⟶ assocNerve.{u})

/-! ### Forgetful functors between algebra and module ∞-categories -/

/-- Forgetful functor `CAlg(C) ⟶ Alg(C)` induced by `Assoc⊗ ⟶ N(Fin∗)`. -/
def calgToAlg {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (commAlgebras p : SSet.{u}) ⟶ (assocAlgebras p : SSet.{u}) :=
  overMappingSpacePrecompLift assocProj.{u} (𝟙 FinitePointed.nerve.{u}) assocProj.{u}
    (Category.comp_id _) p _ _ (by
      intro z hz e he
      change isInertEdge p (e ≫ overVertexMap assocProj.{u} p
        ((overMappingSpacePrecomp assocProj.{u} (𝟙 FinitePointed.nerve.{u}) assocProj.{u}
          (Category.comp_id _) p).app (op ⦋0⦌) z))
      rw [overVertexMap_precomp, ← Category.assoc]
      rcases he with ⟨M, N, f, rfl, hfin⟩
      refine hz.2 (nerveEdge f ≫ assocProj.{u})
        ⟨⟨M.obj, N.obj, AssocHom.toFinStar f, ?_, hfin⟩, ?_⟩
      · rw [Category.comp_id]; exact nerveEdge_comp_nerveMap assocForget.{u} f
      · exact (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn
          (𝟙 FinitePointed.nerve.{u}) _).2 fun _ _ c sq _ ↦
            CommSq.HasLift.mk' ⟨c, sq.w.symm.trans (Category.comp_id _), Category.comp_id c⟩)

/-- Helper lemma: `Cut(α)` is inert in `Fin∗` whenever `α` is inert in `Δ`. -/
theorem isInertFinStar_cutHom {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (hα : isInertSimplexHom α) :
    isInertFinStar (AssocHom.toFinStar (cutHom.{u} α)) := by
  have hval : ∀ r : Fin (m + 1), (α.toOrderHom r).val = (α.toOrderHom 0).val + r.val := by
    intro r
    rcases r with ⟨r, hr⟩
    induction r with
    | zero => simp
    | succ r ih =>
      have hr' : r < m := Nat.lt_of_succ_lt_succ hr
      have h1 := hα ⟨r, hr'⟩
      have h2 := ih (Nat.lt_succ_of_lt hr')
      change (α.toOrderHom ⟨r + 1, hr⟩).val = (α.toOrderHom 0).val + (r + 1)
      have hs : (⟨r + 1, hr⟩ : Fin (m + 1)) = (⟨r, hr'⟩ : Fin m).succ := by ext; rfl
      have hc : (⟨r, Nat.lt_succ_of_lt hr'⟩ : Fin (m + 1)) = (⟨r, hr'⟩ : Fin m).castSucc := by
        ext; rfl
      rw [hs, h1, ← hc, h2]
      rfl
  intro j
  have hj_lt : (α.toOrderHom 0).val + j.down.val < n := by
    have hlast := hval (Fin.last m)
    have hbound : (α.toOrderHom (Fin.last m)).val ≤ n := Nat.le_of_lt_succ (α.toOrderHom _).isLt
    have hj : j.down.val < m := j.down.isLt
    change (α.toOrderHom (Fin.last m)).val = (α.toOrderHom 0).val + m at hlast
    omega
  let x₀ : Fin n := ⟨(α.toOrderHom 0).val + j.down.val, hj_lt⟩
  have hx₀_lcut : lcutFun α x₀.castSucc = some j.down.castSucc := by
    rw [lcutFun_eq_some_iff]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · change (α.toOrderHom j.down.castSucc).val ≤ x₀.val
      rw [hval j.down.castSucc]
      exact le_rfl
    · change r.val ≤ j.down.val
      have hr' : (α.toOrderHom r).val ≤ x₀.val := hr
      rw [hval r] at hr'
      change (α.toOrderHom 0).val + r.val ≤ (α.toOrderHom 0).val + j.down.val at hr'
      omega
  refine ⟨some (ULift.up x₀), ?_, ?_⟩
  · change (cutFun α x₀).map ULift.up = some j
    dsimp [cutFun]; rw [hx₀_lcut, Option.bind_some, thetaFin_castSucc]; rfl
  · intro x hx
    cases x with
    | none => simp [cutHom] at hx
    | some x =>
      have hcx : cutFun α x.down = some j.down := option_map_ulift_eq_some hx
      have hlc : lcutFun α x.down.castSucc = some j.down.castSucc := by
        dsimp [cutFun] at hcx
        cases h : lcutFun α x.down.castSucc with
        | none => rw [h] at hcx; simp at hcx
        | some q =>
          rw [h, Option.bind_some] at hcx
          dsimp [thetaFin] at hcx
          split_ifs at hcx with hq
          congr 1; ext; exact congrArg (fun z : Fin m ↦ z.val) (Option.some.inj hcx)
      have h1 := ((lcutFun_eq_some_iff α x.down.castSucc j.down.castSucc).1 hlc).1
      have h2 : ¬ α.toOrderHom j.down.succ ≤ x.down.castSucc := by
        intro hle
        have := ((lcutFun_eq_some_iff α x.down.castSucc j.down.castSucc).1 hlc).2 j.down.succ hle
        exact absurd this (not_le.2 (Fin.castSucc_lt_succ (i := j.down)))
      have hv1 : (α.toOrderHom 0).val + j.down.val ≤ x.down.val := by
        have := hval j.down.castSucc
        change (α.toOrderHom j.down.castSucc).val = (α.toOrderHom 0).val + j.down.val at this
        change (α.toOrderHom j.down.castSucc).val ≤ x.down.val at h1
        omega
      have hv2 : x.down.val < (α.toOrderHom 0).val + (j.down.val + 1) := by
        have := hval j.down.succ
        have hlt : x.down.val < (α.toOrderHom j.down.succ).val := not_le.1 h2
        change (α.toOrderHom j.down.succ).val = (α.toOrderHom 0).val + (j.down.val + 1) at this
        omega
      exact congrArg Option.some (ULift.ext (Fin.ext
        (by change x.down.val = (α.toOrderHom 0).val + j.down.val; omega)))

/-- Forgetful functor `Alg(C) ⟶ Alg^{A∞}(C)` induced by `Cut : N(Δ^op) ⟶ Assoc⊗`
(HA Proposition 4.1.3.19). -/
def algToAlgAInf {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (assocAlgebras p : SSet.{u}) ⟶ (aInfAlgebras p : SSet.{u}) :=
  overMappingSpacePrecompLift cutProj.{u} assocProj.{u} cutMap.{u} cutMap_comp_assocProj p _ _ (by
    intro z hz e he
    change isInertEdge p (e ≫ overVertexMap cutProj.{u} p
      ((overMappingSpacePrecomp cutProj.{u} assocProj.{u} cutMap.{u}
        cutMap_comp_assocProj p).app (op ⦋0⦌) z))
    rw [overVertexMap_precomp, ← Category.assoc]
    rcases he with ⟨m, k, α, rfl, hα⟩
    refine hz (nerveEdge (AsSmall.up.map α.op) ≫ cutMap.{u})
      ⟨⟨FinitePointed.obj k⟩, ⟨FinitePointed.obj m⟩, cutHom.{u} α,
        nerveEdge_comp_nerveMap cutFunctor.{u} (AsSmall.up.map α.op),
        isInertFinStar_cutHom α hα⟩)

/-- Forgetful functor `CAlg(C) ⟶ Alg(C) ⟶ Alg^{A∞}(C)`. -/
def calgToAlgAInf {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (commAlgebras p : SSet.{u}) ⟶ (aInfAlgebras p : SSet.{u}) :=
  calgToAlg p ≫ algToAlgAInf p

/-- Forgetful functor `LMod(C) ⟶ Alg(C)` induced by `Assoc⊗ ↪ LM⊗` (HA 4.2.1.13). -/
def lmodToAlg {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (leftModules p : SSet.{u}) ⟶ (assocAlgebras p : SSet.{u}) :=
  overMappingSpacePrecompLift assocProj.{u} lmProj.{u} assocToLMMap.{u}
    assocToLMMap_comp_lmProj p _ _ (by
      intro z hz e he
      change isInertEdge p (e ≫ overVertexMap assocProj.{u} p
        ((overMappingSpacePrecomp assocProj.{u} lmProj.{u} assocToLMMap.{u}
          assocToLMMap_comp_lmProj p).app (op ⦋0⦌) z))
      rw [overVertexMap_precomp, ← Category.assoc]
      rcases he with ⟨M, N, f, rfl, hfin⟩
      refine hz (nerveEdge f ≫ assocToLMMap.{u})
        ⟨assocToLM.obj M, assocToLM.obj N, assocToLM.map f,
          nerveEdge_comp_nerveMap assocToLM.{u} f, hfin⟩)

/-- Helper lemma: `joinLast α` is inert in `Δ` when `α` is inert with `α(m) = n`. -/
theorem isInertSimplexHom_joinLast {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (hα : isInertSimplexHom α) (hlast : α.toOrderHom (Fin.last m) = Fin.last n) :
    isInertSimplexHom (joinLast α) := by
  intro i
  by_cases hi : i.val < m
  · let i' : Fin m := ⟨i.val, hi⟩
    have h1 : i.castSucc = i'.castSucc.castSucc := by ext; rfl
    have h2 : i.succ = i'.succ.castSucc := by ext; rfl
    rw [h1, h2, joinLast_castSucc, joinLast_castSucc]
    exact hα i'
  · have hi' : i = Fin.last m := by ext; change i.val = m; omega
    rw [hi']
    have h1 : (Fin.last m).castSucc = (Fin.last m).castSucc := rfl
    have h2 : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [h1, h2, joinLast_castSucc, joinLast_last, hlast]
    rfl

/-- Helper lemma: `castSuccHom n : [n] ⟶ [n + 1]` is inert in `Δ`. -/
theorem isInertSimplexHom_castSuccHom (n : ℕ) : isInertSimplexHom (castSuccHom n) := by
  intro i; rfl

/-- Comparison functor `LMod(C) ⟶ LMod^{A∞}(C)` induced by `γ : N(Δ^op) × Δ¹ ⟶ LM⊗`
(HA Proposition 4.2.2.12). -/
def lmodToLModAInf {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (leftModules p : SSet.{u}) ⟶ (aInfLeftModules p : SSet.{u}) :=
  overMappingSpacePrecompLift γProj.{u} lmProj.{u} γMap.{u} γMap_comp_lmProj p _ _ (by
    intro z hz
    have hrewrite : overVertexMap γProj.{u} p ((overMappingSpacePrecomp γProj.{u} lmProj.{u}
        γMap.{u} γMap_comp_lmProj p).app (op ⦋0⦌) z) = γMap.{u} ≫ overVertexMap lmProj.{u} p z :=
      overVertexMap_precomp γMap.{u} γMap_comp_lmProj p z
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      change isInertEdge p (e ≫ deltaOpInclOne.{u} ≫ overVertexMap γProj.{u} p
        ((overMappingSpacePrecomp γProj.{u} lmProj.{u} γMap.{u}
          γMap_comp_lmProj p).app (op ⦋0⦌) z))
      rw [hrewrite, ← Category.assoc, ← Category.assoc, Category.assoc e, deltaOpInclOne_comp_γMap]
      rcases he with ⟨m, k, α, rfl, hα⟩
      refine hz (nerveEdge (AsSmall.up.map α.op) ≫ cutMap.{u} ≫ assocToLMMap.{u})
        ⟨assocToLM.obj ⟨FinitePointed.obj k⟩, assocToLM.obj ⟨FinitePointed.obj m⟩,
          assocToLM.map (cutHom.{u} α), ?_, isInertFinStar_cutHom α hα⟩
      dsimp [cutMap, assocToLMMap]
      rw [← Category.assoc, nerveEdge_comp_nerveMap cutFunctor.{u},
        nerveEdge_comp_nerveMap assocToLM.{u}]
      rfl
    · intro m k α hα hlast
      let ed : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) :=
        lift (nerveEdge (𝒜 := AsSmall.{u} SimplexCategoryᵒᵖ)
          (A := AsSmall.up.obj (op ⦋k⦌)) (B := AsSmall.up.obj (op ⦋m⦌))
          (AsSmall.up.map α.op))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.const delta1VertexZero.{u})
      change isInertEdge p (ed ≫ overVertexMap γProj.{u} p
        ((overMappingSpacePrecomp γProj.{u} lmProj.{u} γMap.{u}
          γMap_comp_lmProj p).app (op ⦋0⦌) z))
      rw [hrewrite, ← Category.assoc]
      refine hz (ed ≫ γMap.{u}) ⟨γObj.{u} k 0, γObj.{u} m 0, lcutHom.{u} α, ?_, ?_⟩
      · exact nerveEdge_eq_of_app_id rfl rfl
          ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
      · change isInertFinStar (LMHom.toAssoc (lcutHom.{u} α)).toFinStar
        rw [← cutHom_joinLast]
        exact isInertFinStar_cutHom (joinLast α) (isInertSimplexHom_joinLast α hα hlast)
    · intro k
      let ed : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) :=
        lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
          SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋k⦌)) : deltaOpNerve.{u} _⦋0⦌))
          (𝟙 (Δ[1] : SSet.{u}))
      change isInertEdge p (ed ≫ overVertexMap γProj.{u} p
        ((overMappingSpacePrecomp γProj.{u} lmProj.{u} γMap.{u}
          γMap_comp_lmProj p).app (op ⦋0⦌) z))
      rw [hrewrite, ← Category.assoc]
      refine hz (ed ≫ γMap.{u}) ⟨γObj.{u} k 0, γObj.{u} k 1, thetaLMHom.{u} k, ?_, ?_⟩
      · exact nerveEdge_eq_of_app_id rfl rfl (by
          change lcutHom.{u} (𝟙 ⦋k⦌) ≫ thetaLMHom.{u} k = 𝟙 _ ≫ thetaLMHom.{u} k ≫ 𝟙 _
          rw [lcutHom_id, Category.comp_id])
      · change isInertFinStar (LMHom.toAssoc (thetaLMHom.{u} k)).toFinStar
        rw [← cutHom_castSuccHom]
        exact isInertFinStar_cutHom (castSuccHom k) (isInertSimplexHom_castSuccHom k))

/-- Forgetful functor `LMod^{A∞}(C) ⟶ Alg^{A∞}(C)` given by restriction along
`N(Δ^op) × {1} ↪ N(Δ^op) × Δ¹` (HA Definition 4.2.2.10). -/
def lmodAInfToAlgAInf {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (aInfLeftModules p : SSet.{u}) ⟶ (aInfAlgebras p : SSet.{u}) :=
  overMappingSpacePrecompLift cutProj.{u} γProj.{u} deltaOpInclOne.{u}
    deltaOpInclOne_comp_γProj p _ _ (by
      intro z hz e he
      change isInertEdge p (e ≫ overVertexMap cutProj.{u} p
        ((overMappingSpacePrecomp cutProj.{u} γProj.{u} deltaOpInclOne.{u}
          deltaOpInclOne_comp_γProj p).app (op ⦋0⦌) z))
      rw [overVertexMap_precomp]
      exact hz.1 e he)

theorem lmodToLModAInf_comp_lmodAInfToAlgAInf {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    lmodToLModAInf p ≫ lmodAInfToAlgAInf p = lmodToAlg p ≫ algToAlgAInf p := by
  apply (cancel_mono (aInfAlgebras p).ι).1
  have h1 : (lmodToLModAInf p ≫ lmodAInfToAlgAInf p) ≫ (aInfAlgebras p).ι =
      (leftModules p).ι ≫
        overMappingSpacePrecomp γProj.{u} lmProj.{u} γMap.{u} γMap_comp_lmProj p ≫
        overMappingSpacePrecomp cutProj.{u} γProj.{u} deltaOpInclOne.{u}
          deltaOpInclOne_comp_γProj p := by
    rw [Category.assoc]
    have ha : lmodAInfToAlgAInf p ≫ (aInfAlgebras p).ι =
        (aInfLeftModules p).ι ≫ overMappingSpacePrecomp cutProj.{u} γProj.{u} deltaOpInclOne.{u}
          deltaOpInclOne_comp_γProj p :=
      overMappingSpacePrecompLift_comp_ι _ _ _ _ _ _ _ _
    have hb : lmodToLModAInf p ≫ (aInfLeftModules p).ι =
        (leftModules p).ι ≫ overMappingSpacePrecomp γProj.{u} lmProj.{u} γMap.{u}
          γMap_comp_lmProj p :=
      overMappingSpacePrecompLift_comp_ι _ _ _ _ _ _ _ _
    rw [ha, ← Category.assoc, hb, Category.assoc]
  have h2 : (lmodToAlg p ≫ algToAlgAInf p) ≫ (aInfAlgebras p).ι =
      (leftModules p).ι ≫
        overMappingSpacePrecomp assocProj.{u} lmProj.{u} assocToLMMap.{u}
          assocToLMMap_comp_lmProj p ≫
        overMappingSpacePrecomp cutProj.{u} assocProj.{u} cutMap.{u} cutMap_comp_assocProj p := by
    rw [Category.assoc]
    have ha : algToAlgAInf p ≫ (aInfAlgebras p).ι =
        (assocAlgebras p).ι ≫ overMappingSpacePrecomp cutProj.{u} assocProj.{u} cutMap.{u}
          cutMap_comp_assocProj p :=
      overMappingSpacePrecompLift_comp_ι _ _ _ _ _ _ _ _
    have hb : lmodToAlg p ≫ (assocAlgebras p).ι =
        (leftModules p).ι ≫ overMappingSpacePrecomp assocProj.{u} lmProj.{u} assocToLMMap.{u}
          assocToLMMap_comp_lmProj p :=
      overMappingSpacePrecompLift_comp_ι _ _ _ _ _ _ _ _
    rw [ha, ← Category.assoc, hb, Category.assoc]
  rw [h1, h2, overMappingSpacePrecomp_comp, overMappingSpacePrecomp_comp]
  congr 1

/-- Strict fiber `LMod_A(C) = LMod(C) ×_{Alg(C)} {A}` (HA Notation 4.2.1.13). -/
abbrev leftModulesOver {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (A : (assocAlgebras p : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  strictPullback (lmodToAlg p) (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (assocAlgebras p : SSet.{u}))

/-- Strict fiber `LMod^{A∞}_A(C) = LMod^{A∞}(C) ×_{Alg^{A∞}(C)} {A}` (HA Definition 4.2.2.10). -/
abbrev aInfLeftModulesOver {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (A : (aInfAlgebras p : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  strictPullback (lmodAInfToAlgAInf p)
    (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (aInfAlgebras p : SSet.{u}))

/-- Induced fiber comparison `LMod_A(C) ⟶ LMod^{A∞}_A(C)`. -/
def lmodToLModAInfOver {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (A : (assocAlgebras p : SSet.{u}) _⦋0⦌) :
    leftModulesOver p A ⟶ aInfLeftModulesOver p ((algToAlgAInf p).app (op ⦋0⦌) A) :=
  strictPullbackLift
    (strictPullbackFst (lmodToAlg p) (SSet.const A : (Δ[0] : SSet.{u}) ⟶ _) ≫ lmodToLModAInf p)
    (strictPullbackSnd (lmodToAlg p) (SSet.const A : (Δ[0] : SSet.{u}) ⟶ _))
    (by
      have hcomm : strictPullbackFst (lmodToAlg p) (SSet.const A : (Δ[0] : SSet.{u}) ⟶ _) ≫
            lmodToAlg p =
          strictPullbackSnd (lmodToAlg p) (SSet.const A : (Δ[0] : SSet.{u}) ⟶ _) ≫
            (SSet.const A : (Δ[0] : SSet.{u}) ⟶ _) :=
        strictPullback_comm _ _
      rw [Category.assoc, lmodToLModAInf_comp_lmodAInfToAlgAInf, ← Category.assoc, hcomm,
        Category.assoc]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      change (algToAlgAInf p).app n ((SSet.const A : (Δ[0] : SSet.{u}) ⟶ _).app n x.1.2) =
        (SSet.const ((algToAlgAInf p).app (op ⦋0⦌) A) : (Δ[0] : SSet.{u}) ⟶ _).app n x.1.2
      rw [const_app_eq_map, const_app_eq_map]
      exact congrArg (fun g : (assocAlgebras p : SSet.{u}).obj (op ⦋0⦌) ⟶
        (aInfAlgebras p : SSet.{u}).obj n ↦ g A)
        ((algToAlgAInf p).naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op))

/-! ### Construction 4.5.1.3: `Mod(C) ⟶ Mod^{Assoc}(C) ⟶ Bim'(C)_{[1]} ⟶ LMod^{A∞}(C)` -/

/-- Step 1 of Construction 4.5.1.3 (HA Remark 4.5.1.2): the forgetful functor
`θ : Mod(C) ⟶ Mod^{Assoc}(C)`. -/
def commModToAssocMod {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    commModules p ⟶ assocModules p :=
  let toModTildeAssoc : commModules p ⟶ (modTildeAssocOperad p : SSet.{u}) :=
    let raw : commModules p ⟶
        strictPushforward kAssocE0.{u} (kAssocE1.{u} ≫ assocProj.{u}) p :=
      { app n := TypeCat.ofHom fun x ↦
          let σA : stdSimplex.obj n.unop ⟶ assocNerve.{u} :=
            SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫
              SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u}))
          let m := x.1.1.1.1.1
          have hmBase : m.base = σA ≫ assocProj.{u} := by
            have h1 : m.base = SSet.yonedaEquiv.symm
                ((fst FinitePointed.nerve.{u} _).app n x.1.1.1.2) :=
              congrArg (fun z : (pAlgOperad p : SSet.{u}).obj n ↦ z.1.base) x.1.1.2
            have h2 : (fst FinitePointed.nerve.{u} _).app n x.1.1.1.2 =
                (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
                  (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n x.1.2 := x.2
            have h3 : SSet.yonedaEquiv.symm
                ((SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
                  (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n x.1.2) =
                SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫
                  SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :=
              yonedaEquiv_symm_const_app (S := FinitePointed.nerve.{u})
                (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) n x.1.2
            rw [h1, h2, h3]
            rw [Category.assoc]
            apply congrArg (SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫ ·)
            apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro y
            refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ ?_)
            exact (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)
          let toCommPB :
              strictPullback σA kAssocE0.{u} ⟶ strictPullback m.base kCommE0.{u} :=
            strictPullbackLift
              (strictPullbackFst σA kAssocE0.{u})
              (strictPullbackSnd σA kAssocE0.{u} ≫ kAssocToKComm.{u})
              (by
                rw [hmBase, ← Category.assoc, strictPullback_comm, Category.assoc]
                rfl)
          PushforwardSimplex.mk σA (toCommPB ≫ m.fiber) (by
            rw [Category.assoc, m.comm, ← Category.assoc, strictPullbackLift_snd, Category.assoc]
            rfl)
        naturality m n φ := by
          apply ConcreteCategory.hom_ext
          intro x
          refine PushforwardSimplex.ext ?_ ?_
          · ext k y; rfl
          · intro k y; rfl }
    Subcomplex.lift raw (by
      intro n s hs
      rcases hs with ⟨x, rfl⟩
      rw [modTildeAssocOperad, HigherToposTheory.mem_fullSubcategory_obj]
      intro v e he
      have hv0 := (HigherToposTheory.mem_fullSubcategory_obj _ _).1 x.1.1.1.1.2 v
      let m := x.1.1.1.1.1
      let σA : stdSimplex.obj n.unop ⟶ assocNerve.{u} :=
        SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫
          SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u}))
      have hmBase : m.base = σA ≫ assocProj.{u} := by
        have h1 : m.base = SSet.yonedaEquiv.symm
            ((fst FinitePointed.nerve.{u} _).app n x.1.1.1.2) :=
          congrArg (fun z : (pAlgOperad p : SSet.{u}).obj n ↦ z.1.base) x.1.1.2
        have h2 : (fst FinitePointed.nerve.{u} _).app n x.1.1.1.2 =
            (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
              (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n x.1.2 := x.2
        have h3 : SSet.yonedaEquiv.symm
            ((SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
              (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n x.1.2) =
            SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫
              SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :=
          yonedaEquiv_symm_const_app (S := FinitePointed.nerve.{u})
            (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) n x.1.2
        rw [h1, h2, h3, Category.assoc]
        apply congrArg (SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫ ·)
        apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro y
        refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ ?_)
        exact (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)
      let sComm := HomotopyCategory.objEquiv (HomotopyCategory.mk
        ((strictPushforward kCommE0.{u} kCommE1.{u} p).map v.op m))
      let toComm0 :
          strictPullback (stdSimplex.map v ≫ σA) kAssocE0.{u} ⟶
            strictPullback sComm.base kCommE0.{u} :=
        strictPullbackLift
          (strictPullbackFst _ kAssocE0.{u})
          (strictPullbackSnd _ kAssocE0.{u} ≫ kAssocToKComm.{u})
          (by
            have hbase : sComm.base = stdSimplex.map v ≫ m.base := rfl
            have hcomm : strictPullbackFst (stdSimplex.map v ≫ σA) kAssocE0.{u} ≫
                stdSimplex.map v ≫ σA =
                strictPullbackSnd (stdSimplex.map v ≫ σA) kAssocE0.{u} ≫ kAssocE0.{u} :=
              strictPullback_comm _ _
            have h1 : strictPullbackFst (stdSimplex.map v ≫ σA) kAssocE0.{u} ≫ sComm.base =
                (strictPullbackFst (stdSimplex.map v ≫ σA) kAssocE0.{u} ≫ stdSimplex.map v ≫ σA) ≫
                  assocProj.{u} := by
              rw [hbase, hmBase, ← Category.assoc, ← Category.assoc]
              rfl
            rw [h1, hcomm, Category.assoc]
            rfl)
      let e' : (Δ[1] : SSet.{u}) ⟶ strictPullback (stdSimplex.map v ≫ σA) kAssocE0.{u} := e
      have heComm : isInertKCommEdge
          ((e' ≫ toComm0) ≫ strictPullbackSnd sComm.base kCommE0.{u}) := by
        rcases he with ⟨⟨M, N, f, hf⟩, ⟨M', N', g, hg, hfin⟩⟩
        have hf' : (e' ≫ strictPullbackSnd (stdSimplex.map v ≫ σA) kAssocE0.{u}) ≫ kAssocE0.{u} =
            nerveEdge f.hom := hf
        have hg' : (e' ≫ strictPullbackSnd (stdSimplex.map v ≫ σA) kAssocE0.{u}) ≫ kAssocE1.{u} =
            nerveEdge g := hg
        refine ⟨⟨M.obj, N.obj, (assocForget.mapIso f).hom, ?_, ?_⟩,
          ⟨M'.obj, N'.obj, AssocHom.toFinStar g, ?_, hfin⟩⟩
        · have h1 : ((e' ≫ toComm0) ≫ strictPullbackSnd sComm.base kCommE0.{u}) ≫ kCommE0.{u} =
              ((e' ≫ strictPullbackSnd (stdSimplex.map v ≫ σA) kAssocE0.{u}) ≫ kAssocE0.{u}) ≫
                assocProj.{u} := by
            ext k y; rfl
          rw [h1, hf']
          exact nerveEdge_comp_nerveMap assocForget.{u} f.hom
        · intro i
          refine ⟨(assocForget.mapIso f).inv.toFun (some i), ?_, ?_⟩
          · exact congrArg (fun h : N.obj ⟶ N.obj ↦ h.toFun (some i))
              (assocForget.mapIso f).inv_hom_id
          · intro x hx
            have h1 := congrArg (fun h : M.obj ⟶ M.obj ↦ h.toFun x)
              (assocForget.mapIso f).hom_inv_id
            change (assocForget.mapIso f).inv.toFun ((assocForget.mapIso f).hom.toFun x) = x at h1
            rw [hx] at h1
            exact h1.symm
        · have h1 : ((e' ≫ toComm0) ≫ strictPullbackSnd sComm.base kCommE0.{u}) ≫ kCommE1.{u} =
              ((e' ≫ strictPullbackSnd (stdSimplex.map v ≫ σA) kAssocE0.{u}) ≫ kAssocE1.{u}) ≫
                assocProj.{u} := by
            ext k y; rfl
          rw [h1, hg']
          exact nerveEdge_comp_nerveMap assocForget.{u} g
      exact hv0 (e' ≫ toComm0) heComm)
  let toAssocProdAlg : commModules p ⟶ assocNerve.{u} ⊗ (assocAlgebras p : SSet.{u}) :=
    lift
      (strictPullbackSnd _ _ ≫
        SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})))
      (commModulesToCAlg p ≫ calgToAlg p)
  strictPullbackLift
    (strictPullbackLift toModTildeAssoc toAssocProdAlg (by
      apply (cancel_mono (pAlgAssocOperad p).ι).1
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      refine PushforwardSimplex.ext ?_ ?_
      · ext k y; rfl
      · intro k y
        let m := x.1.1.1.1.1
        have hmBase : m.base =
            (SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫
              SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u}))) ≫
            assocProj.{u} := by
          have h1 : m.base = SSet.yonedaEquiv.symm
              ((fst FinitePointed.nerve.{u} _).app n x.1.1.1.2) :=
            congrArg (fun z : (pAlgOperad p : SSet.{u}).obj n ↦ z.1.base) x.1.1.2
          have h2 : (fst FinitePointed.nerve.{u} _).app n x.1.1.1.2 =
              (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
                (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n x.1.2 := x.2
          have h3 : SSet.yonedaEquiv.symm
              ((SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
                (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n x.1.2) =
              SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫
                SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :=
            yonedaEquiv_symm_const_app (S := FinitePointed.nerve.{u})
              (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) n x.1.2
          rw [h1, h2, h3, Category.assoc]
          apply congrArg (SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫ ·)
          apply NatTrans.ext; funext r; apply ConcreteCategory.hom_ext; intro y0
          refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ ?_)
          exact (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)
        let yComm : (strictPullback m.base k0CommE0.{u}).obj k :=
          ⟨(y.1.1, k0AssocToK0Comm.{u}.app k y.1.2), by
            have hy : (SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫
                SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u}))).app k y.1.1 =
                k0AssocE0.{u}.app k y.1.2 := y.2
            have hy' := congrArg (assocProj.{u}.app k) hy
            exact (congrArg (fun f : stdSimplex.obj n.unop ⟶ FinitePointed.nerve.{u} ↦ f.app k y.1.1)
              hmBase).trans hy'⟩
        have hcalg : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u}
            (stdSimplex.obj n.unop)
            (SSet.yonedaEquiv.symm ((assocAlgebras p).ι.app n
              ((calgToAlg p).app n ((commModulesToCAlg p).app n x))))).val =
            (assocProj.{u} ▷ stdSimplex.obj n.unop) ≫
              (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p
                (𝟙 FinitePointed.nerve.{u}) (stdSimplex.obj n.unop)
                (SSet.yonedaEquiv.symm ((commAlgebras p).ι.app n
                  ((commModulesToCAlg p).app n x)))).val := by
          change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u}
            (stdSimplex.obj n.unop)
            (SSet.yonedaEquiv.symm
              ((overMappingSpacePrecomp assocProj.{u} (𝟙 FinitePointed.nerve.{u}) assocProj.{u}
                (Category.comp_id _) p).app n
                ((commAlgebras p).ι.app n ((commModulesToCAlg p).app n x))))).val = _
          dsimp [overMappingSpacePrecomp]
          rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        have hCommBase : ((finStarProdCAlgToPAlg p).app n x.1.1.1.2).1.base.app k y.1.1 =
            k0CommE0.{u}.app k (k0AssocToK0Comm.{u}.app k y.1.2) := by
          have hb : m.base = ((finStarProdCAlgToPAlg p).app n x.1.1.1.2).1.base :=
            congrArg (fun z : (pAlgOperad p : SSet.{u}).obj n ↦ z.1.base) x.1.1.2
          rw [← hb]
          exact yComm.2
        have hEq1 : ((modTildeToPAlg p).app n x.1.1.1.1).1.fiber.app k yComm =
            ((finStarProdCAlgToPAlg p).app n x.1.1.1.2).1.fiber.app k
              ⟨(y.1.1, k0AssocToK0Comm.{u}.app k y.1.2), hCommBase⟩ :=
          pushforwardSimplex_fiber_app_eq
            (congrArg (fun z : (pAlgOperad p : SSet.{u}).obj n ↦ z.1) x.1.1.2)
            y.1.1 (k0AssocToK0Comm.{u}.app k y.1.2) yComm.2 hCommBase
        have hLHS : m.fiber.app k ⟨(y.1.1, kAssocToKComm.{u}.app k (k0AssocIncl.{u}.app k y.1.2)),
            by
              change m.base.app k y.1.1 = kCommE0.{u}.app k (kAssocToKComm.{u}.app k (k0AssocIncl.{u}.app k y.1.2))
              exact yComm.2⟩ =
            ((modTildeToPAlg p).app n x.1.1.1.1).1.fiber.app k yComm := rfl
        have hRHS : ((finStarProdCAlgToPAlg p).app n x.1.1.1.2).1.fiber.app k
              ⟨(y.1.1, k0AssocToK0Comm.{u}.app k y.1.2), hCommBase⟩ =
            (lift (strictPullbackSnd _ k0AssocE0.{u} ≫ k0AssocE1.{u})
              (strictPullbackFst _ k0AssocE0.{u}) ≫
              (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u}
                (stdSimplex.obj n.unop)
                (SSet.yonedaEquiv.symm ((assocAlgebras p).ι.app n
                  ((calgToAlg p).app n ((commModulesToCAlg p).app n x))))).val).app k y := by
          rw [hcalg]
          rfl
        exact hLHS.trans (hEq1.trans hRHS)))
    (strictPullbackSnd _ _)
    (by
      dsimp [assocModulesOperadToAssoc, toAssocProdAlg]
      ext n x
      rfl)

/-- Step 2 of Construction 4.5.1.3 (HA Construction 4.4.1.27 over `[1]`): the functor
`Mod^{Assoc}(C) ⟶ Bim'(C)_{[1]}`. -/
def assocModToBimPrimeOne {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    assocModules p ⟶ (bimPrimeOne p : SSet.{u}) :=
  let raw : assocModules p ⟶ overMappingSpace (Over.mk step1Proj.{u}) (Over.mk p) :=
    { app n := TypeCat.ofHom fun x ↦
        let m := x.1.1.1.1.1
        have hmBase : m.base =
            SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫
              SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) := by
          have h1 : m.base = SSet.yonedaEquiv.symm ((fst assocNerve.{u} _).app n x.1.1.1.2) :=
            congrArg (fun z : (pAlgAssocOperad p : SSet.{u}).obj n ↦ z.1.base) x.1.1.2
          have h2 : (fst assocNerve.{u} _).app n x.1.1.1.2 =
              (SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :
                (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}).app n x.1.2 := x.2
          rw [h1, h2]
          exact yonedaEquiv_symm_const_app (S := assocNerve.{u})
            (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) n x.1.2
        let step1ProdToPB :
            nerve Step1Cat.{u} ⊗ stdSimplex.obj n.unop ⟶ strictPullback m.base kAssocE0.{u} :=
          strictPullbackLift
            (snd (nerve Step1Cat.{u}) (stdSimplex.obj n.unop))
            (fst (nerve Step1Cat.{u}) (stdSimplex.obj n.unop) ≫
              nerveMap step1ToSemiInertAssoc.{u})
            (by
              rw [hmBase]
              have h1 : fst (nerve Step1Cat.{u}) (stdSimplex.obj n.unop) ≫
                  nerveMap step1ToSemiInertAssoc.{u} ≫ kAssocE0.{u} =
                  SSet.stdSimplex.isTerminalObj₀.from _ ≫
                    SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :=
                nerve_const_eq _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦
                  (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
              rw [Category.assoc, h1, ← Category.assoc]
              exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
        SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p step1Proj.{u}
          (stdSimplex.obj n.unop)).symm
          ⟨step1ProdToPB ≫ m.fiber, by
            rw [Category.assoc, m.comm, ← Category.assoc, strictPullbackLift_snd, Category.assoc]
            rfl⟩)
      naturality m n φ := by
        apply ConcreteCategory.hom_ext
        intro x
        apply SSet.yonedaEquiv.symm.injective
        apply (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p step1Proj.{u}
          (stdSimplex.obj n.unop)).injective
        apply Subtype.ext
        let mX := x.1.1.1.1.1
        have hmBase : mX.base =
            SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj m.unop) ≫
              SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) := by
          have h1 : mX.base = SSet.yonedaEquiv.symm ((fst assocNerve.{u} _).app m x.1.1.1.2) :=
            congrArg (fun z : (pAlgAssocOperad p : SSet.{u}).obj m ↦ z.1.base) x.1.1.2
          have h2 : (fst assocNerve.{u} _).app m x.1.1.1.2 =
              (SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :
                (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}).app m x.1.2 := x.2
          rw [h1, h2]
          exact yonedaEquiv_symm_const_app (S := assocNerve.{u})
            (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) m x.1.2
        let step1ProdToPB :
            nerve Step1Cat.{u} ⊗ stdSimplex.obj m.unop ⟶ strictPullback mX.base kAssocE0.{u} :=
          strictPullbackLift
            (snd (nerve Step1Cat.{u}) (stdSimplex.obj m.unop))
            (fst (nerve Step1Cat.{u}) (stdSimplex.obj m.unop) ≫
              nerveMap step1ToSemiInertAssoc.{u})
            (by
              rw [hmBase]
              have h1 : fst (nerve Step1Cat.{u}) (stdSimplex.obj m.unop) ≫
                  nerveMap step1ToSemiInertAssoc.{u} ≫ kAssocE0.{u} =
                  SSet.stdSimplex.isTerminalObj₀.from _ ≫
                    SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :=
                nerve_const_eq _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦
                  (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
              rw [Category.assoc, h1, ← Category.assoc]
              exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
        let imgM : stdSimplex.obj m.unop ⟶ overMappingSpace (Over.mk step1Proj.{u}) (Over.mk p) :=
          (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p step1Proj.{u}
            (stdSimplex.obj m.unop)).symm
            ⟨step1ProdToPB ≫ mX.fiber, by
              rw [Category.assoc, mX.comm, ← Category.assoc, strictPullbackLift_snd, Category.assoc]
              rfl⟩
        have hmap : SSet.yonedaEquiv.symm ((overMappingSpace (Over.mk step1Proj.{u}) (Over.mk p)).map φ
            (SSet.yonedaEquiv imgM)) = stdSimplex.map φ.unop ≫ imgM := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp']
        change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p step1Proj.{u}
          (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val =
          (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p step1Proj.{u}
          (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm
            ((overMappingSpace (Over.mk step1Proj.{u}) (Over.mk p)).map φ
              (SSet.yonedaEquiv imgM)))).val
        rw [hmap, LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter,
          Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        ext k pair
        rfl }
  Subcomplex.lift raw (by
    intro n s hs
    rcases hs with ⟨x, rfl⟩
    rw [bimPrimeOne, HigherToposTheory.mem_fullSubcategory_obj]
    intro v e he
    have hv0 := (HigherToposTheory.mem_fullSubcategory_obj _ _).1 x.1.1.1.1.2 v
    have hnat : raw.app (op ⦋0⦌) ((assocModules p).map v.op x) =
        (overMappingSpace (Over.mk step1Proj.{u}) (Over.mk p)).map v.op (raw.app n x) :=
      congrArg (fun g : (assocModules p).obj n ⟶
        (overMappingSpace (Over.mk step1Proj.{u}) (Over.mk p)).obj (op ⦋0⦌) ↦ g x)
        (raw.naturality v.op)
    let m0 := HomotopyCategory.objEquiv (HomotopyCategory.mk
      ((strictPushforward kAssocE0.{u} (kAssocE1.{u} ≫ assocProj.{u}) p).map v.op x.1.1.1.1.1))
    let liftE : (Δ[1] : SSet.{u}) ⟶ strictPullback m0.base kAssocE0.{u} :=
      strictPullbackLift
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
        (e ≫ nerveMap step1ToSemiInertAssoc.{u})
        (by
          have hbase : m0.base =
              SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) := by
            have h1 : x.1.1.1.1.1.base =
                SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫
                  SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) := by
              have ha : x.1.1.1.1.1.base = SSet.yonedaEquiv.symm
                  ((fst assocNerve.{u} _).app n x.1.1.1.2) :=
                congrArg (fun z : (pAlgAssocOperad p : SSet.{u}).obj n ↦ z.1.base) x.1.1.2
              have hb : (fst assocNerve.{u} _).app n x.1.1.1.2 =
                  (SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :
                    (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}).app n x.1.2 := x.2
              rw [ha, hb]
              exact yonedaEquiv_symm_const_app (S := assocNerve.{u})
                (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) n x.1.2
            change stdSimplex.map v ≫ x.1.1.1.1.1.base = _
            rw [h1, ← Category.assoc]
            have ht : stdSimplex.map v ≫ SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) =
                𝟙 (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [ht]
            exact Category.id_comp _
          rw [hbase]
          have h1 : e ≫ nerveMap step1ToSemiInertAssoc.{u} ≫ kAssocE0.{u} =
              SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
                SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :=
            nerve_const_eq _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦
              (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
          rw [Category.assoc, h1])
    have heK : isInertKAssocEdge (liftE ≫ strictPullbackSnd m0.base kAssocE0.{u}) := by
      rcases he with ⟨X, Y, α, rfl, hα⟩
      refine ⟨⟨⟨FinitePointed.obj 1⟩, ⟨FinitePointed.obj 1⟩, Iso.refl _, ?_⟩,
        ⟨⟨FinitePointed.obj X.len.down⟩, ⟨FinitePointed.obj Y.len.down⟩, cutHom.{u} (Step1Hom.hom α),
          ?_, isInertFinStar_cutHom (Step1Hom.hom α) hα⟩⟩
      · exact nerveEdge_eq_of_app_id rfl rfl
          ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
      · exact nerveEdge_eq_of_app_id rfl rfl
          ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
    have hres := hv0 liftE heK
    have hEq : e ≫ overVertexMap step1Proj.{u} p
        ((overMappingSpace (Over.mk step1Proj.{u}) (Over.mk p)).map v.op (raw.app n x)) =
        liftE ≫ m0.fiber := by
      rw [← hnat]
      dsimp [overVertexMap, raw]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      ext k y
      rfl
    change isInertEdge p (e ≫ overVertexMap step1Proj.{u} p
      ((overMappingSpace (Over.mk step1Proj.{u}) (Over.mk p)).map v.op (raw.app n x)))
    rwa [hEq])

private theorem assocModToBimPrimeOne_eval {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (n k : SimplexCategoryᵒᵖ) (s1 : (assocModules p).obj n)
    (q1 : (nerve Step1Cat.{u}).obj k) (q2 : (stdSimplex.obj n.unop).obj k)
    (hq : s1.1.1.1.1.1.base.app k q2 = kAssocE0.{u}.app k ((nerveMap step1ToSemiInertAssoc.{u}).app k q1)) :
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p step1Proj.{u}
      (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm (((bimPrimeOne p).ι).app n ((assocModToBimPrimeOne p).app n s1)))).val.app k
      (q1, q2) =
      s1.1.1.1.1.1.fiber.app k ⟨(q2, (nerveMap step1ToSemiInertAssoc.{u}).app k q1), hq⟩ := by
  have h1 : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p step1Proj.{u}
      (stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm (((bimPrimeOne p).ι).app n ((assocModToBimPrimeOne p).app n s1)))).val =
      strictPullbackLift
        (snd (nerve Step1Cat.{u}) (stdSimplex.obj n.unop))
        (fst (nerve Step1Cat.{u}) (stdSimplex.obj n.unop) ≫ nerveMap step1ToSemiInertAssoc.{u})
        (by
          let a1 : assocNerve.{u} _⦋0⦌ :=
            ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})
          have hmBase : s1.1.1.1.1.1.base =
              SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫
                (SSet.const a1 : (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}) := by
            have ha : s1.1.1.1.1.1.base =
                SSet.yonedaEquiv.symm ((fst assocNerve.{u} _).app n s1.1.1.1.2) :=
              congrArg (fun z : (pAlgAssocOperad p : SSet.{u}).obj n ↦ z.1.base) s1.1.1.2
            have hb : (fst assocNerve.{u} _).app n s1.1.1.1.2 =
                (SSet.const a1 : (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}).app n s1.1.2 :=
              s1.2
            rw [ha, hb]
            exact yonedaEquiv_symm_const_app (S := assocNerve.{u}) a1 n s1.1.2
          rw [hmBase]
          have hK : fst (nerve Step1Cat.{u}) (stdSimplex.obj n.unop) ≫
              nerveMap step1ToSemiInertAssoc.{u} ≫ kAssocE0.{u} =
              SSet.stdSimplex.isTerminalObj₀.from _ ≫
                (SSet.const a1 : (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}) :=
            nerve_const_eq _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦
              (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
          rw [Category.assoc, hK, ← Category.assoc]
          exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) ≫
      s1.1.1.1.1.1.fiber := by
    change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p step1Proj.{u}
      (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [h1]
  rfl

/-- Step 3 of Construction 4.5.1.3: the forgetful functor `Bim'(C)_{[1]} ⟶ LMod^{A∞}(C)`. -/
def bimPrimeOneToLModAInf {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    (bimPrimeOne p : SSet.{u}) ⟶ (aInfLeftModules p : SSet.{u}) :=
  overMappingSpacePrecompLift γProj.{u} step1Proj.{u} γStepMap.{u}
    γStepMap_comp_step1Proj p _ _ (by
      intro z hz
      have hrewrite : overVertexMap γProj.{u} p ((overMappingSpacePrecomp γProj.{u} step1Proj.{u}
          γStepMap.{u} γStepMap_comp_step1Proj p).app (op ⦋0⦌) z) =
          γStepMap.{u} ≫ overVertexMap step1Proj.{u} p z :=
        overVertexMap_precomp γStepMap.{u} γStepMap_comp_step1Proj p z
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        change isInertEdge p (e ≫ deltaOpInclOne.{u} ≫ overVertexMap γProj.{u} p
          ((overMappingSpacePrecomp γProj.{u} step1Proj.{u} γStepMap.{u}
            γStepMap_comp_step1Proj p).app (op ⦋0⦌) z))
        rw [hrewrite, ← Category.assoc, ← Category.assoc]
        rcases he with ⟨m, k, α, rfl, hα⟩
        refine hz (nerveEdge (AsSmall.up.map α.op) ≫ deltaOpInclOne.{u} ≫ γStepMap.{u})
          ⟨γStepObj.{u} k 1, γStepObj.{u} m 1, γStepHom.{u} α (le_refl 1), ?_, hα⟩
        exact nerveEdge_eq_of_app_id rfl rfl
          ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
      · intro m k α hα hlast
        let ed : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) :=
          lift (nerveEdge (𝒜 := AsSmall.{u} SimplexCategoryᵒᵖ)
            (A := AsSmall.up.obj (op ⦋k⦌)) (B := AsSmall.up.obj (op ⦋m⦌))
            (AsSmall.up.map α.op))
            (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
              SSet.const delta1VertexZero.{u})
        change isInertEdge p (ed ≫ overVertexMap γProj.{u} p
          ((overMappingSpacePrecomp γProj.{u} step1Proj.{u} γStepMap.{u}
            γStepMap_comp_step1Proj p).app (op ⦋0⦌) z))
        rw [hrewrite, ← Category.assoc]
        refine hz (ed ≫ γStepMap.{u}) ⟨γStepObj.{u} k 0, γStepObj.{u} m 0, γStepHom.{u} α (le_refl 0), ?_,
          isInertSimplexHom_joinLast α hα hlast⟩
        exact nerveEdge_eq_of_app_id rfl rfl
          ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
      · intro k
        let ed : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) :=
          lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
            SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋k⦌)) : deltaOpNerve.{u} _⦋0⦌))
            (𝟙 (Δ[1] : SSet.{u}))
        change isInertEdge p (ed ≫ overVertexMap γProj.{u} p
          ((overMappingSpacePrecomp γProj.{u} step1Proj.{u} γStepMap.{u}
            γStepMap_comp_step1Proj p).app (op ⦋0⦌) z))
        rw [hrewrite, ← Category.assoc]
        refine hz (ed ≫ γStepMap.{u}) ⟨γStepObj.{u} k 0, γStepObj.{u} k 1,
          γStepHom.{u} (𝟙 ⦋k⦌) (by decide), ?_, by
            change isInertSimplexHom (𝟙 ⦋k⦌ ≫ castSuccHom k)
            rw [Category.id_comp]
            exact isInertSimplexHom_castSuccHom k⟩
        exact nerveEdge_eq_of_app_id rfl rfl
          ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)))

/-- The functor `Θ : Mod(C) ⟶ LMod^{A∞}(C)` of HA Construction 4.5.1.3, defined as the
composite `Mod(C) →θ→ Mod^{Assoc}(C) → Bim'(C)_{[1]} → LMod^{A∞}(C)`. -/
def commModToLModAInf {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    commModules p ⟶ (aInfLeftModules p : SSet.{u}) :=
  commModToAssocMod p ≫ assocModToBimPrimeOne p ≫ bimPrimeOneToLModAInf p

/-- The commutative square of HA Construction 4.5.1.3 commutes strictly on the nose:
`Θ ≫ (LMod^{A∞}(C) → Alg^{A∞}(C)) = (Mod(C) → CAlg(C)) ≫ (CAlg(C) → Alg^{A∞}(C))`. -/
theorem commModSquare_w {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    commModToLModAInf p ≫ lmodAInfToAlgAInf p = commModulesToCAlg p ≫ calgToAlgAInf p := by
  apply (cancel_mono (aInfAlgebras p).ι).1
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  apply (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p cutProj.{u}
    (stdSimplex.obj n.unop)).injective
  apply Subtype.ext
  ext k pair
  let m := x.1.1.1.1.1
  have hmBase : m.base =
      SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop) ≫
        SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) := by
    have h1 : m.base = SSet.yonedaEquiv.symm
        ((fst FinitePointed.nerve.{u} _).app n x.1.1.1.2) :=
      congrArg (fun z : (pAlgOperad p : SSet.{u}).obj n ↦ z.1.base) x.1.1.2
    have h2 : (fst FinitePointed.nerve.{u} _).app n x.1.1.1.2 =
        (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
          (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app n x.1.2 := x.2
    rw [h1, h2]
    exact yonedaEquiv_symm_const_app (S := FinitePointed.nerve.{u})
      (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) n x.1.2
  let toK0Comm : deltaOpNerve.{u} ⟶ nerve NullFinStar.{u} :=
    nerveMap
      { obj := fun d ↦
          { arrow := Arrow.mk (AssocHom.toFinStar (cutHom.{u} (constZero (AsSmall.down.obj d).unop.len)))
            null := fun i ↦ by
              cases i with
              | none => rfl
              | some i =>
                change (cutFun (constZero _) i.down).map ULift.up = none
                rw [cutFun_constZero]; rfl }
        map := fun α ↦
          Arrow.homMk (𝟙 _) (AssocHom.toFinStar (cutHom.{u} (AsSmall.down.map α).unop)) (by
            apply Pointed.Hom.ext
            funext y
            cases y with
            | none => rfl
            | some i =>
              change (cutFun (constZero _) i.down).map ULift.up =
                ((cutFun (constZero _) i.down).map ULift.up).bind fun j ↦
                  (cutFun (AsSmall.down.map α).unop j.down).map ULift.up
              rw [cutFun_constZero, cutFun_constZero]
              rfl)
        map_id := fun d ↦ by
          apply Arrow.hom_ext
          · rfl
          · exact congrArg AssocHom.toFinStar (cutHom_id.{u} (AsSmall.down.obj d).unop.len)
        map_comp := fun α β ↦ by
          apply Arrow.hom_ext
          · exact (Category.id_comp (𝟙 (FinitePointed.obj.{u} 1))).symm
          · exact congrArg AssocHom.toFinStar
              (cutHom_comp.{u} (AsSmall.down.map β).unop (AsSmall.down.map α).unop) }
  let p1 : deltaOpNerve.{u}.obj k := (fst deltaOpNerve.{u} _).app k pair
  let p2 : (stdSimplex.obj n.unop).obj k := (snd deltaOpNerve.{u} _).app k pair
  let yNull : (strictPullback m.base k0CommE0.{u}).obj k :=
    ⟨(p2, toK0Comm.app k p1), by
      have hbaseK : toK0Comm ≫ k0CommE0.{u} =
          SSet.stdSimplex.isTerminalObj₀.from deltaOpNerve.{u} ≫
            SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :=
        nerve_const_eq _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦
          (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
      have h1 : (toK0Comm ≫ k0CommE0.{u}).app k p1 =
          (SSet.stdSimplex.isTerminalObj₀.from deltaOpNerve.{u} ≫
            SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1))).app k p1 :=
        congrArg (fun f : deltaOpNerve.{u} ⟶ FinitePointed.nerve.{u} ↦ f.app k p1) hbaseK
      rw [hmBase]
      change (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
          (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app k
            ((SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop)).app k p2) =
        (toK0Comm ≫ k0CommE0.{u}).app k p1
      rw [h1]
      exact congrArg ((SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}).app k)
        (delta0_obj_eq ((SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop)).app k p2)
          ((SSet.stdSimplex.isTerminalObj₀.from deltaOpNerve.{u}).app k p1))⟩
  have hNullBase : ((finStarProdCAlgToPAlg p).app n x.1.1.1.2).1.base.app k p2 =
      k0CommE0.{u}.app k (toK0Comm.app k p1) := by
    have hb : m.base = ((finStarProdCAlgToPAlg p).app n x.1.1.1.2).1.base :=
      congrArg (fun z : (pAlgOperad p : SSet.{u}).obj n ↦ z.1.base) x.1.1.2
    rw [← hb]
    exact yNull.2
  have hEq1 : ((modTildeToPAlg p).app n x.1.1.1.1).1.fiber.app k yNull =
      ((finStarProdCAlgToPAlg p).app n x.1.1.1.2).1.fiber.app k
        ⟨(p2, toK0Comm.app k p1), hNullBase⟩ :=
    pushforwardSimplex_fiber_app_eq
      (congrArg (fun z : (pAlgOperad p : SSet.{u}).obj n ↦ z.1) x.1.1.2)
      p2 (toK0Comm.app k p1) yNull.2 hNullBase
  have hLHS :
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p cutProj.{u} (stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm (((aInfAlgebras p).ι).app n
          (((commModToLModAInf p ≫ lmodAInfToAlgAInf p).app n x))))).val.app k pair =
      ((modTildeToPAlg p).app n x.1.1.1.1).1.fiber.app k yNull := by
    let s1 := (commModToAssocMod p).app n x
    let s2 := (assocModToBimPrimeOne p).app n s1
    let s3 := (bimPrimeOneToLModAInf p).app n s2
    have hstep1 : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p cutProj.{u}
        (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((aInfAlgebras p).ι).app n
          ((lmodAInfToAlgAInf p).app n s3)))).val =
        (deltaOpInclOne.{u} ▷ stdSimplex.obj n.unop) ≫
          (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p γProj.{u}
            (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((aInfLeftModules p).ι).app n s3))).val :=
      overMappingSpacePrecompLift_eval cutProj.{u} γProj.{u} deltaOpInclOne.{u}
        deltaOpInclOne_comp_γProj p _ _ _ n s3
    have hstep2 : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p γProj.{u}
        (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((aInfLeftModules p).ι).app n s3))).val =
        (γStepMap.{u} ▷ stdSimplex.obj n.unop) ≫
          (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p step1Proj.{u}
            (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((bimPrimeOne p).ι).app n s2))).val :=
      overMappingSpacePrecompLift_eval γProj.{u} step1Proj.{u} γStepMap.{u}
        γStepMap_comp_step1Proj p _ _ _ n s2
    have hstep3 : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p step1Proj.{u}
        (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((bimPrimeOne p).ι).app n s2))).val.app k
        ((γStepMap.{u} ▷ stdSimplex.obj n.unop).app k
          ((deltaOpInclOne.{u} ▷ stdSimplex.obj n.unop).app k pair)) =
        ((modTildeToPAlg p).app n x.1.1.1.1).1.fiber.app k yNull := by
      have hs1Base : s1.1.1.1.1.1.base.app k p2 =
          kAssocE0.{u}.app k ((nerveMap step1ToSemiInertAssoc.{u}).app k
            (γStepMap.{u}.app k (deltaOpInclOne.{u}.app k p1))) := by
        have hK : deltaOpInclOne.{u} ≫ γStepMap.{u} ≫ nerveMap step1ToSemiInertAssoc.{u} ≫ kAssocE0.{u} =
            SSet.stdSimplex.isTerminalObj₀.from deltaOpNerve.{u} ≫
              SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :=
          nerve_const_eq _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦
            (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
        have hKpt := congrArg (fun f : deltaOpNerve.{u} ⟶ assocNerve.{u} ↦ f.app k p1) hK
        change (SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :
            (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}).app k
              ((SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop)).app k p2) =
          (deltaOpInclOne.{u} ≫ γStepMap.{u} ≫ nerveMap step1ToSemiInertAssoc.{u} ≫ kAssocE0.{u}).app k p1
        rw [hKpt]
        exact congrArg ((SSet.const (ComposableArrows.mk₀ (⟨FinitePointed.obj.{u} 1⟩ : AssocOperad.{u})) :
          (Δ[0] : SSet.{u}) ⟶ assocNerve.{u}).app k)
          (delta0_obj_eq ((SSet.stdSimplex.isTerminalObj₀.from (stdSimplex.obj n.unop)).app k p2)
            ((SSet.stdSimplex.isTerminalObj₀.from deltaOpNerve.{u}).app k p1))
      have hraw : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p step1Proj.{u}
          (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((bimPrimeOne p).ι).app n s2))).val.app k
          ((γStepMap.{u} ▷ stdSimplex.obj n.unop).app k
            ((deltaOpInclOne.{u} ▷ stdSimplex.obj n.unop).app k pair)) =
          s1.1.1.1.1.1.fiber.app k
            ⟨(p2, (nerveMap step1ToSemiInertAssoc.{u}).app k
              (γStepMap.{u}.app k (deltaOpInclOne.{u}.app k p1))), hs1Base⟩ :=
        assocModToBimPrimeOne_eval p n k s1 (γStepMap.{u}.app k (deltaOpInclOne.{u}.app k p1)) p2 hs1Base
      rw [hraw]
      change m.fiber.app k _ = m.fiber.app k _
      congr 1
    change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p cutProj.{u}
      (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((aInfAlgebras p).ι).app n
        ((lmodAInfToAlgAInf p).app n s3)))).val.app k pair = _
    rw [hstep1]
    change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p γProj.{u}
      (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((aInfLeftModules p).ι).app n s3))).val.app k
      ((deltaOpInclOne.{u} ▷ stdSimplex.obj n.unop).app k pair) = _
    rw [hstep2]
    exact hstep3
  have hRHS :
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p cutProj.{u} (stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm (((aInfAlgebras p).ι).app n
          (((commModulesToCAlg p ≫ calgToAlgAInf p).app n x))))).val.app k pair =
      ((finStarProdCAlgToPAlg p).app n x.1.1.1.2).1.fiber.app k
        ⟨(p2, toK0Comm.app k p1), hNullBase⟩ := by
    let a1 := (calgToAlg p).app n ((commModulesToCAlg p).app n x)
    have hstep1 : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p cutProj.{u}
        (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((aInfAlgebras p).ι).app n
          ((algToAlgAInf p).app n a1)))).val =
        (cutMap.{u} ▷ stdSimplex.obj n.unop) ≫
          (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u}
            (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((assocAlgebras p).ι).app n a1))).val :=
      overMappingSpacePrecompLift_eval cutProj.{u} assocProj.{u} cutMap.{u}
        cutMap_comp_assocProj p _ _ _ n a1
    have hstep2 : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u}
        (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((assocAlgebras p).ι).app n a1))).val =
        (assocProj.{u} ▷ stdSimplex.obj n.unop) ≫
          (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p (𝟙 FinitePointed.nerve.{u})
            (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((commAlgebras p).ι).app n
              ((commModulesToCAlg p).app n x)))).val :=
      overMappingSpacePrecompLift_eval assocProj.{u} (𝟙 FinitePointed.nerve.{u}) assocProj.{u}
        (Category.comp_id _) p _ _ _ n ((commModulesToCAlg p).app n x)
    change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p cutProj.{u}
      (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((aInfAlgebras p).ι).app n
        ((algToAlgAInf p).app n a1)))).val.app k pair = _
    rw [hstep1]
    change (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p assocProj.{u}
      (stdSimplex.obj n.unop) (SSet.yonedaEquiv.symm (((assocAlgebras p).ι).app n a1))).val.app k
      ((cutMap.{u} ▷ stdSimplex.obj n.unop).app k pair) = _
    rw [hstep2]
    rfl
  exact hLHS.trans (hEq1.trans hRHS.symm)

/-- The commutative square of HA Construction 4.5.1.3 and Proposition 4.5.1.4. -/
theorem commModSquare {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    CommSq (commModToLModAInf p) (commModulesToCAlg p)
      (lmodAInfToAlgAInf p) (calgToAlgAInf p) :=
  ⟨commModSquare_w p⟩

/-- Canonical map `Mod_A(C) ⟶ Mod(C)` embedding the fiber over `A ∈ CAlg(C)`. -/
def commModulesOverToCommModules {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌) :
    commModulesOver p A ⟶ commModules p where
  app _ := TypeCat.ofHom fun x ↦ ⟨(x.1.1.1.1, x.1.2), x.2⟩
  naturality _ _ _ := rfl

/-- The induced functor on fibers `Mod_A(C) ⟶ LMod^{A∞}_A(C)` of HA Corollary 4.5.1.5. -/
def commModToLModAInfOver {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (A : (commAlgebras p : SSet.{u}) _⦋0⦌) :
    commModulesOver p A ⟶ aInfLeftModulesOver p ((calgToAlgAInf p).app (op ⦋0⦌) A) :=
  strictPullbackLift
    (commModulesOverToCommModules p A ≫ commModToLModAInf p)
    { app _ := TypeCat.ofHom fun x ↦ x.1.1.1.2
      naturality _ _ _ := rfl }
    (by
      rw [Category.assoc, commModSquare_w]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      change (calgToAlgAInf p).app n ((commModulesOperadToCAlg p).app n x.1.1.1.1) =
        (SSet.const ((calgToAlgAInf p).app (op ⦋0⦌) A) :
          (Δ[0] : SSet.{u}) ⟶ (aInfAlgebras p : SSet.{u})).app n x.1.1.1.2
      rw [x.1.1.2, const_app_eq_map, const_app_eq_map]
      exact congrArg (fun g : (commAlgebras p : SSet.{u}).obj (op ⦋0⦌) ⟶
        (aInfAlgebras p : SSet.{u}).obj n ↦ g A)
        ((calgToAlgAInf p).naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op))

end

end Ch04S05S01

/-- Higher Algebra, Construction 4.5.1.3 (Sept 2017, p. 593). Let `p : C⊗ ⟶ N(Fin∗)` be an
∞-operad. Applying Remark 4.5.1.2 to `Assoc⊗ ⟶ N(Fin∗)` yields the forgetful functor
`θ : Mod(C) ⟶ Mod^{Assoc}(C)`; composing with `Mod^{Assoc}(C) ⟶ Bim'(C)_{[1]}` (Construction
4.4.1.27 over `[1]`) and the forgetful functor `Bim'(C)_{[1]} ⟶ LMod^{A∞}(C)` yields the
functor `Θ : Mod(C) ⟶ LMod^{A∞}(C)` fitting into the commutative square
`Mod(C) → LMod^{A∞}(C)` over `CAlg(C) → Alg^{A∞}(C)`.

The specification asserts the ∞-category and categorical-fibration properties of the objects and
vertical forgetful functors in Construction 4.5.1.3, together with the factorization of `Θ` and
commutativity of the square. -/
def commModuleToAInfLeftModule : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}),
    Ch04S05S01.isInfinityOperad C p →
      Nonempty (Ch04S05S01.commModules p).Quasicategory ∧
      Nonempty (Ch04S05S01.assocModules p).Quasicategory ∧
      Nonempty (Ch04S05S01.bimPrimeOne p : SSet.{u}).Quasicategory ∧
      Nonempty (Ch04S05S01.aInfLeftModules p : SSet.{u}).Quasicategory ∧
      Nonempty (Ch04S05S01.commAlgebras p : SSet.{u}).Quasicategory ∧
      Nonempty (Ch04S05S01.aInfAlgebras p : SSet.{u}).Quasicategory ∧
      IsCategoricalFibration (Ch04S05S01.commModulesToCAlg p) ∧
      IsCategoricalFibration (Ch04S05S01.lmodAInfToAlgAInf p) ∧
      Ch04S05S01.commModToLModAInf p =
        Ch04S05S01.commModToAssocMod p ≫
          Ch04S05S01.assocModToBimPrimeOne p ≫
          Ch04S05S01.bimPrimeOneToLModAInf p ∧
      Ch04S05S01.commModToLModAInf p ≫ Ch04S05S01.lmodAInfToAlgAInf p =
        Ch04S05S01.commModulesToCAlg p ≫ Ch04S05S01.calgToAlgAInf p

end HASpec
