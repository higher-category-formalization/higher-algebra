module

public import HASpec.Ch04.S03.S02.I001

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (fullSubcategory)
open HASpec.Bimodules
open scoped Simplicial

universe u

namespace HASpec

namespace Bimodules

noncomputable section

/-! ### Construction 4.3.2.2: `LMod(C_m)⊗_bar` and `LMod(C_m)⊗` over `RM⊗` -/

theorem yonedaEquiv_symm_map_op {X : SSet.{u}} {d₁ d₂ : SimplexCategoryᵒᵖ}
    (θ : d₁ ⟶ d₂) (x : X.obj d₁) :
    stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm x = SSet.yonedaEquiv.symm (X.map θ x) := by
  simpa using SSet.yonedaEquiv_symm_naturality_left θ.unop x

/-- A `d`-simplex of `LMod(C_m)⊗_bar`: a pair `(base, map)` with `base ∈ RM_d` and
`map : LM ⊗ Δ[d] ⟶ O` satisfying `map ≫ q = (LM ◁ yonedaEquiv.symm base) ≫ prMap`. -/
@[ext]
structure LModBarSimplex {O : SSet.{u}} (q : O ⟶ BM.{u}) (d : SimplexCategoryᵒᵖ) where
  base : RM.{u}.obj d
  map : LM.{u} ⊗ Δ[d.unop.len] ⟶ O
  comm : map ≫ q = (LM.{u} ◁ SSet.yonedaEquiv.symm base) ≫ prMap

/-- The simplicial set `LMod(C_m)⊗_bar` over `RM⊗` (HA Construction 4.3.2.2), defined directly by
its Yoneda universal property. -/
def LModBar {O : SSet.{u}} (q : O ⟶ BM.{u}) : SSet.{u} where
  obj d := LModBarSimplex q d
  map {d₁ d₂} θ := ↾fun p ↦
    ⟨RM.map θ p.base, (LM.{u} ◁ stdSimplex.map θ.unop) ≫ p.map, by
      rw [Category.assoc, p.comm, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        yonedaEquiv_symm_map_op]⟩
  map_id d := by
    apply ConcreteCategory.hom_ext; intro p; apply LModBarSimplex.ext
    · exact ConcreteCategory.congr_hom (RM.map_id d) p.base
    · change (LM.{u} ◁ stdSimplex.map (𝟙 d.unop)) ≫ p.map = p.map
      rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  map_comp {d₁ d₂ d₃} θ₁ θ₂ := by
    apply ConcreteCategory.hom_ext; intro p; apply LModBarSimplex.ext
    · exact ConcreteCategory.congr_hom (RM.map_comp θ₁ θ₂) p.base
    · change (LM.{u} ◁ stdSimplex.map (θ₂.unop ≫ θ₁.unop)) ≫ p.map =
        (LM.{u} ◁ stdSimplex.map θ₂.unop) ≫ (LM.{u} ◁ stdSimplex.map θ₁.unop) ≫ p.map
      rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The structure projection `LMod(C_m)⊗_bar ⟶ RM⊗`. -/
def lModBarProj {O : SSet.{u}} (q : O ⟶ BM.{u}) : LModBar q ⟶ RM.{u} where
  app _ := ↾fun p ↦ LModBarSimplex.base p
  naturality _ _ _ := rfl

/-- Simplexwise evaluation of `LModBar q` on a pair `(x, p) ∈ LM_d × (LModBar q)_d`. -/
def lModBarEvalSimplex {O : SSet.{u}} (q : O ⟶ BM.{u}) {d : SimplexCategoryᵒᵖ}
    (x : LM.obj d) (p : (LModBar q).obj d) : O.obj d :=
  SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm x) (𝟙 Δ[d.unop.len]) ≫ LModBarSimplex.map p)

/-- The universal evaluation map `LM⊗ × LMod(C_m)⊗_bar ⟶ O` over `BM⊗`. -/
def lModBarEval {O : SSet.{u}} (q : O ⟶ BM.{u}) : LM.{u} ⊗ LModBar q ⟶ O where
  app d := ↾fun s ↦
    lModBarEvalSimplex q ((fst LM (LModBar q)).app d s) ((snd LM (LModBar q)).app d s)
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext; intro s
    have hx : (fst LM (LModBar q)).app d₂ ((LM ⊗ LModBar q).map θ s) =
        LM.map θ ((fst LM (LModBar q)).app d₁ s) :=
      ConcreteCategory.congr_hom ((fst LM (LModBar q)).naturality θ) s
    have hp : (snd LM (LModBar q)).app d₂ ((LM ⊗ LModBar q).map θ s) =
        (LModBar q).map θ ((snd LM (LModBar q)).app d₁ s) :=
      ConcreteCategory.congr_hom ((snd LM (LModBar q)).naturality θ) s
    change lModBarEvalSimplex q
        ((fst LM (LModBar q)).app d₂ ((LM ⊗ LModBar q).map θ s))
        ((snd LM (LModBar q)).app d₂ ((LM ⊗ LModBar q).map θ s)) =
      O.map θ (lModBarEvalSimplex q
        ((fst LM (LModBar q)).app d₁ s) ((snd LM (LModBar q)).app d₁ s))
    rw [hx, hp]
    generalize (fst LM (LModBar q)).app d₁ s = x
    generalize (snd LM (LModBar q)).app d₁ s = p
    dsimp only [lModBarEvalSimplex]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply,
      ← yonedaEquiv_symm_map_op θ
        (SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm x) (𝟙 Δ[d₁.unop.len]) ≫
          LModBarSimplex.map p)),
      Equiv.symm_apply_apply]
    change lift (SSet.yonedaEquiv.symm (LM.map θ x)) (𝟙 _) ≫
        (LM ◁ stdSimplex.map θ.unop) ≫ LModBarSimplex.map p =
      stdSimplex.map θ.unop ≫ lift (SSet.yonedaEquiv.symm x) (𝟙 _) ≫ LModBarSimplex.map p
    rw [← Category.assoc, ← Category.assoc]
    congr 1

theorem lModBarEval_proj {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    lModBarEval q ≫ q = (LM.{u} ◁ lModBarProj q) ≫ prMap := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
  have h1 : (fst LM RM).app d (((LM ◁ lModBarProj q)).app d s) = (fst LM (LModBar q)).app d s := by
    have h := congrArg (fun (f : LM ⊗ LModBar q ⟶ LM) ↦ f.app d s)
      (CartesianMonoidalCategory.whiskerLeft_fst LM (lModBarProj q))
    simpa only [NatTrans.comp_app, types_comp_apply] using h
  have h2 : (snd LM RM).app d (((LM ◁ lModBarProj q)).app d s) =
      (lModBarProj q).app d ((snd LM (LModBar q)).app d s) := by
    have h := congrArg (fun (f : LM ⊗ LModBar q ⟶ RM) ↦ f.app d s)
      (CartesianMonoidalCategory.whiskerLeft_snd LM (lModBarProj q))
    simpa only [NatTrans.comp_app, types_comp_apply] using h
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm (q.app d (lModBarEvalSimplex q
      ((fst LM (LModBar q)).app d s) ((snd LM (LModBar q)).app d s))) =
    SSet.yonedaEquiv.symm (prMap.app d ((LM ◁ lModBarProj q).app d s))
  dsimp only [lModBarEvalSimplex]
  rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Category.assoc,
    LModBarSimplex.comm ((snd LM (LModBar q)).app d s), ← Category.assoc]
  have hlift : lift (SSet.yonedaEquiv.symm ((fst LM (LModBar q)).app d s)) (𝟙 Δ[d.unop.len]) ≫
      (LM ◁ SSet.yonedaEquiv.symm (LModBarSimplex.base ((snd LM (LModBar q)).app d s))) =
      SSet.yonedaEquiv.symm ((LM ◁ lModBarProj q).app d s) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.lift_fst, SSet.yonedaEquiv_symm_comp, h1]
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd, Category.id_comp, SSet.yonedaEquiv_symm_comp, h2]
      rfl
  rw [hlift, SSet.yonedaEquiv_symm_comp]

/-- Inverse construction for `lModBarHomEquiv`: a map `LM ⊗ K ⟶ O` over `prMap` yields
a map `K ⟶ LModBar q` over `RM`. -/
def lModBarInv {O : SSet.{u}} (q : O ⟶ BM.{u}) {K : SSet.{u}} (f : K ⟶ RM.{u})
    (h : { h : LM.{u} ⊗ K ⟶ O // h ≫ q = (LM.{u} ◁ f) ≫ prMap }) :
    K ⟶ LModBar q where
  app d := ↾fun k ↦
    LModBarSimplex.mk (f.app d k) ((LM.{u} ◁ SSet.yonedaEquiv.symm k) ≫ h.1) (by
      rw [Category.assoc, h.2, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        SSet.yonedaEquiv_symm_comp])
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext; intro k; apply LModBarSimplex.ext
    · exact ConcreteCategory.congr_hom (f.naturality θ) k
    · change (LM.{u} ◁ SSet.yonedaEquiv.symm (K.map θ k)) ≫ h.1 =
        (LM.{u} ◁ stdSimplex.map θ.unop) ≫ (LM.{u} ◁ SSet.yonedaEquiv.symm k) ≫ h.1
      rw [← yonedaEquiv_symm_map_op, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Universal property bijection of `LModBar q` (HA Construction 4.3.2.2):
`Hom_{/RM⊗}(K, LMod(C_m)⊗_bar) ≃ Hom_{/BM⊗}(LM⊗ × K, O)`. -/
def lModBarHomEquiv {O : SSet.{u}} (q : O ⟶ BM.{u}) {K : SSet.{u}} (f : K ⟶ RM.{u}) :
    { g : K ⟶ LModBar q // g ≫ lModBarProj q = f } ≃
      { h : LM.{u} ⊗ K ⟶ O // h ≫ q = (LM.{u} ◁ f) ≫ prMap } where
  toFun g :=
    ⟨(LM.{u} ◁ g.1) ≫ lModBarEval q, by
      rw [Category.assoc, lModBarEval_proj, ← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, g.2]⟩
  invFun h := ⟨lModBarInv q f h, rfl⟩
  left_inv g := by
    apply Subtype.ext; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro k
    apply LModBarSimplex.ext
    · exact congrArg (fun (φ : K ⟶ RM) ↦ φ.app d k) g.2.symm
    · change (LM.{u} ◁ SSet.yonedaEquiv.symm k) ≫ (LM.{u} ◁ g.1) ≫ lModBarEval q =
        LModBarSimplex.map (g.1.app d k)
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, SSet.yonedaEquiv_symm_comp]
      apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext; intro s
      have h1 : (fst LM (LModBar q)).app d'
          (((LM ◁ SSet.yonedaEquiv.symm (g.1.app d k))).app d' s) =
          (fst LM Δ[d.unop.len]).app d' s := by
        have h := congrArg (fun (φ : LM ⊗ Δ[d.unop.len] ⟶ LM) ↦ φ.app d' s)
          (CartesianMonoidalCategory.whiskerLeft_fst LM (SSet.yonedaEquiv.symm (g.1.app d k)))
        simpa only [NatTrans.comp_app, types_comp_apply] using h
      have h2 : (snd LM (LModBar q)).app d'
          (((LM ◁ SSet.yonedaEquiv.symm (g.1.app d k))).app d' s) =
          (SSet.yonedaEquiv.symm (g.1.app d k)).app d' ((snd LM Δ[d.unop.len]).app d' s) := by
        have h := congrArg (fun (φ : LM ⊗ Δ[d.unop.len] ⟶ LModBar q) ↦ φ.app d' s)
          (CartesianMonoidalCategory.whiskerLeft_snd LM (SSet.yonedaEquiv.symm (g.1.app d k)))
        simpa only [NatTrans.comp_app, types_comp_apply] using h
      change lModBarEvalSimplex q
          ((fst LM (LModBar q)).app d' (((LM ◁ SSet.yonedaEquiv.symm (g.1.app d k))).app d' s))
          ((snd LM (LModBar q)).app d' (((LM ◁ SSet.yonedaEquiv.symm (g.1.app d k))).app d' s)) =
        (LModBarSimplex.map (g.1.app d k)).app d' s
      rw [h1, h2]
      dsimp only [lModBarEvalSimplex]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      set θ : d'.unop ⟶ d.unop := stdSimplex.objEquiv ((snd LM Δ[d.unop.len]).app d' s)
      have hθ : (SSet.yonedaEquiv.symm (g.1.app d k)).app d' ((snd LM Δ[d.unop.len]).app d' s) =
          (LModBar q).map θ.op (g.1.app d k) := rfl
      rw [hθ]
      change lift (SSet.yonedaEquiv.symm ((fst LM Δ[d.unop.len]).app d' s)) (𝟙 Δ[d'.unop.len]) ≫
          (LM ◁ stdSimplex.map θ) ≫ LModBarSimplex.map (g.1.app d k) =
        SSet.yonedaEquiv.symm ((LModBarSimplex.map (g.1.app d k)).app d' s)
      rw [← Category.assoc]
      have hpair : lift (SSet.yonedaEquiv.symm ((fst LM Δ[d.unop.len]).app d' s)) (𝟙 _) ≫
          (LM ◁ stdSimplex.map θ) = SSet.yonedaEquiv.symm s := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.lift_fst, SSet.yonedaEquiv_symm_comp]
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
            CartesianMonoidalCategory.lift_snd, Category.id_comp, SSet.yonedaEquiv_symm_comp]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
          exact Equiv.symm_apply_apply stdSimplex.objEquiv _
      rw [hpair, SSet.yonedaEquiv_symm_comp]
  right_inv h := by
    apply Subtype.ext; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    have h1 : (fst LM (LModBar q)).app d ((LM ◁ lModBarInv q f h).app d s) =
        (fst LM K).app d s := by
      have h' := congrArg (fun (φ : LM ⊗ K ⟶ LM) ↦ φ.app d s)
        (CartesianMonoidalCategory.whiskerLeft_fst LM (lModBarInv q f h))
      simpa only [NatTrans.comp_app, types_comp_apply] using h'
    have h2 : (snd LM (LModBar q)).app d ((LM ◁ lModBarInv q f h).app d s) =
        (lModBarInv q f h).app d ((snd LM K).app d s) := by
      have h' := congrArg (fun (φ : LM ⊗ K ⟶ LModBar q) ↦ φ.app d s)
        (CartesianMonoidalCategory.whiskerLeft_snd LM (lModBarInv q f h))
      simpa only [NatTrans.comp_app, types_comp_apply] using h'
    change lModBarEvalSimplex q
        ((fst LM (LModBar q)).app d ((LM ◁ lModBarInv q f h).app d s))
        ((snd LM (LModBar q)).app d ((LM ◁ lModBarInv q f h).app d s)) =
      h.1.app d s
    rw [h1, h2]
    dsimp only [lModBarEvalSimplex]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    change lift (SSet.yonedaEquiv.symm ((fst LM K).app d s)) (𝟙 Δ[d.unop.len]) ≫
        (LM ◁ SSet.yonedaEquiv.symm ((snd LM K).app d s)) ≫ h.1 =
      SSet.yonedaEquiv.symm (h.1.app d s)
    rw [← Category.assoc]
    have hpair : lift (SSet.yonedaEquiv.symm ((fst LM K).app d s)) (𝟙 Δ[d.unop.len]) ≫
        (LM ◁ SSet.yonedaEquiv.symm ((snd LM K).app d s)) = SSet.yonedaEquiv.symm s := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, SSet.yonedaEquiv_symm_comp]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
          CartesianMonoidalCategory.lift_snd, Category.id_comp, SSet.yonedaEquiv_symm_comp]
    rw [hpair, SSet.yonedaEquiv_symm_comp]

/-- The full simplicial subset `LMod(C_m)⊗ ⊆ LMod(C_m)⊗_bar` spanned by vertices whose
corresponding functor `LM⊗ × {X} ⟶ O` carries inert morphisms in `LM⊗` to inert morphisms in `O`
(HA Construction 4.3.2.2). -/
def LModTensor {O : SSet.{u}} (q : O ⟶ BM.{u}) : (LModBar q).Subcomplex :=
  fullSubcategory (LModBar q) fun v ↦
    ∀ e : (Δ[1] : SSet.{u}) ⟶ LM.{u}, inertEdge lmMap e →
      inertEdge (q ≫ bmMap)
        (e ≫ lift (𝟙 LM.{u}) (SSet.stdSimplex.isTerminalObj₀.from LM.{u}) ≫
          LModBarSimplex.map (HomotopyCategory.objEquiv v))

/-- The projection `p : LMod(C_m)⊗ ⟶ RM⊗` of HA Construction 4.3.2.2. -/
def lModTensorProj {O : SSet.{u}} (q : O ⟶ BM.{u}) : (LModTensor q : SSet.{u}) ⟶ RM.{u} :=
  (LModTensor q).ι ≫ lModBarProj q

/-- The evaluation map `LM⊗ × LMod(C_m)⊗ ⟶ O` over `BM⊗`. -/
def lModTensorEval {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    LM.{u} ⊗ (LModTensor q : SSet.{u}) ⟶ O :=
  (LM.{u} ◁ (LModTensor q).ι) ≫ lModBarEval q

theorem lModTensorEval_proj {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    lModTensorEval q ≫ q = (LM.{u} ◁ lModTensorProj q) ≫ prMap := by
  dsimp only [lModTensorEval, lModTensorProj]
  rw [Category.assoc, lModBarEval_proj, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]

end

end Bimodules

open Bimodules

/-- Higher Algebra, Construction 4.3.2.2 (p. 541) and Remark 4.3.2.4. Given a fibration of
∞-operads `q : O ⟶ BM⊗`, `LModBar q ⟶ RM⊗` represents the functor
`K ↦ Hom_{/BM⊗}(LM⊗ × K, O)` naturally in `(K → RM⊗)`, and `LModTensor q ⊆ LModBar q` is the
full simplicial subset spanned by vertices preserving inert morphisms of `LM⊗`. Moreover, its
fiber `LMod(C_m)⊗ ×_{RM⊗} {m}` over `m ∈ RM⊗` is canonically isomorphic to `LMod(C_m)`. -/
def leftModuleOperadConstruction : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ BM.{u}),
    isOperadFibration bmMap q →
      (∀ (K L : SSet.{u}) (f : L ⟶ RM.{u}) (u : K ⟶ L)
          (g : { g : L ⟶ LModBar q // g ≫ lModBarProj q = f }),
        (lModBarHomEquiv q (u ≫ f) ⟨u ≫ g.1, by rw [Category.assoc, g.2]⟩).1 =
          (LM.{u} ◁ u) ≫ (lModBarHomEquiv q f g).1) ∧
      Nonempty (pullback (lModTensorProj q)
          (SSet.const (Y := RM.{u}) (nerveEquiv.symm objRM_m.{u}) : (Δ[0] : SSet.{u}) ⟶ RM.{u}) ≅
        (AlgOver bmMap lmIncl q : SSet.{u}))

end HASpec
