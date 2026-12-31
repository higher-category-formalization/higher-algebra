module

public import HASpec.Ch02.S02.S04.I003
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Nerve.HomotopyCategoryFunctors
import HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter2.HomotopySubcategories
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
-- Use the edge formula and multiplicativity of the right class from the pinned proof.
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.LocalObjectLimits

/-!
# The symmetric monoidal envelope over the one-element set

[Higher Algebra, Remark 2.2.4.3](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=212).
The inert-active factorization system supplies the subcategory of active edges.
Over ⟨1⟩ the extra datum in the envelope is a family of active arrows to ⟨1⟩.
For every parameter simplicial set it exists exactly when the source diagram has
active edges, and is then unique. This gives the strict isomorphism over the operad.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra HigherToposTheory
open scoped Simplicial
universe u

namespace HABook
namespace SymmetricEnvelopeFiber

noncomputable section

private abbrev B := FinitePointed.nerve.{u}
private abbrev one := FinitePointed.obj.{u} 1
private abbrev point : B.{u} _⦋0⦌ := ComposableArrows.mk₀ one

private def active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  f.toFun ⁻¹' {none} = {none}

private def activeEdge {C : SSet.{u}} (p : C ⟶ B) (e : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f

set_option backward.isDefEq.respectTransparency false in
private theorem active_iff {C : SSet.{u}} (p : C ⟶ B) (e : (Δ[1] : SSet.{u}) ⟶ C) :
    activeEdge p e ↔ active (SSet.yonedaEquiv (e ≫ p)).hom := by
  constructor
  · rintro ⟨M, N, f, hf, ha⟩
    rw [hf, yonedaEquiv_nerveEdge]
    exact ha
  · intro h
    exact ⟨_, _, _, SSet.yonedaEquiv.injective (by
      rw [yonedaEquiv_nerveEdge, ComposableArrows.mk₁_hom]), h⟩

private def acts {C : SSet.{u}} (p : C ⟶ B) : C.Subcomplex where
  obj n := {s | ∀ e : ⦋1⦌ ⟶ n.unop, activeEdge p (SSet.yonedaEquiv.symm (C.map e.op s))}
  map f s hs e := by
    have h := hs (e ≫ f.unop)
    rwa [op_comp, Functor.map_comp_apply] at h

private theorem wide_mem {C : SSet.{u}} (W : MorphismProperty C.HomotopyCategory)
    [W.IsMultiplicative] {n : SimplexCategoryᵒᵖ} (s : C.obj n)
    (h : ∀ e : ⦋1⦌ ⟶ n.unop, C.map e.op s ∈ (wideHomotopySubcategory C W).obj (op ⦋1⦌)) :
    s ∈ (wideHomotopySubcategory C W).obj n := by
  apply (mem_wideHomotopySubcategory_iff_edges _ _ _).2
  intro e
  have ht := (mem_wideHomotopySubcategory_iff_edges _ _ _).1 (h e) (𝟙 _)
  rw [op_id, C.map_id] at ht
  exact ht

private theorem acts_eq {C : SSet.{u}} [C.Quasicategory] {p : C ⟶ B}
    (h : Operad.HasInertLifts p) : acts p = h.isFactorizationSystem.rightSubcategory := by
  have key (s : C _⦋1⦌) :
      s ∈ h.isFactorizationSystem.rightSubcategory.obj (op ⦋1⦌) ↔
        activeEdge p (SSet.yonedaEquiv.symm s) := by
    have t := h.isFactorizationSystem.mem_rightSubcategory_edge_iff (SSet.yonedaEquiv.symm s)
    rw [Equiv.apply_symm_apply] at t
    exact t
  apply le_antisymm
  · intro n s hs
    let _ := h.isFactorizationSystem.rightMorphismProperty_isMultiplicative
    exact wide_mem h.isFactorizationSystem.rightMorphismProperty s (fun e ↦ (key _).2 (hs e))
  · exact fun _ _ hs e ↦ (key _).1 (h.isFactorizationSystem.rightSubcategory.map e.op hs)

-- There is exactly one active arrow from a finite pointed set to ⟨1⟩.
private def fold (M : FinitePointed.{u}) : M ⟶ one :=
  ⟨Option.map (fun _ ↦ ⟨0⟩), rfl⟩

private theorem fold_active (M : FinitePointed.{u}) : active (fold M) :=
  (FinitePointed.active_iff_exists _ _ _).2 ⟨fun _ ↦ ⟨0⟩, fun _ ↦ rfl⟩

private theorem fold_unique {M : FinitePointed.{u}} (f : M ⟶ one) (hf : active f) :
    f = fold M := by
  obtain ⟨g, hg⟩ := (FinitePointed.active_iff_exists _ _ _).1 hf
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact f.map_point
  | some i => exact (hg i).trans (congrArg some (Subsingleton.elim (g i) ⟨0⟩))

-- The folds form a natural transformation on the homotopy category of the parameter.
-- Its nerve gives a cylinder over the original simplicial set by the adjunction unit.
private theorem active_cylinder {Y : SSet.{u}} (f : Y ⟶ B)
    (hf : ∀ s : Y _⦋1⦌, active (f.app (op ⦋1⦌) s).hom) :
    ∃ H : Y ⊗ Δ[1] ⟶ B, ι₀ ≫ H = f ∧ ι₁ ≫ H = SSet.const point ∧
      ∀ y : Y _⦋0⦌, active (cylinderEdge H y).hom := by
  let F : Y.HomotopyCategory ⥤ FinitePointed.{u} :=
    ((nerveAdjunction.homEquiv Y (Cat.of FinitePointed.{u})).symm f).toFunctor
  let v : Y ⟶ nerve Y.HomotopyCategory := nerveAdjunction.unit.app Y
  have hF : v ≫ nerveMap F = f :=
    (nerveAdjunction.homEquiv Y (Cat.of FinitePointed.{u})).apply_symm_apply f
  have hv (s : Y _⦋1⦌) : v.app (op ⦋1⦌) s =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk (Edge.mk' s)) :=
    HigherAlgebra.nerveAdjunction_unit_app_edge s
  have h (x y : Y.HomotopyCategory) (g : x ⟶ y) : active (F.map g) := by
    induction g using SSet.HomotopyCategory.hom_rec with
    | homMk e =>
      have t := hf e.edge
      rw [← hF, NatTrans.comp_app, ConcreteCategory.comp_apply] at t
      rw [hv, nerveMap_app_mk₁] at t
      cases e with
      | mk s hx hy => cases hx; cases hy; exact t
    | comp g k hg hk =>
      rw [F.map_comp]
      exact FinitePointed.active_comp _ _ _ _ _ hg hk
  let α : F ⟶ (Functor.const _).obj one :=
    { app x := fold (F.obj x)
      naturality := fun x y g ↦ by
        change F.map g ≫ fold _ = fold _ ≫ 𝟙 _
        rw [Category.comp_id]
        exact fold_unique _ (FinitePointed.active_comp _ _ _ _ _ (h _ _ g) (fold_active _)) }
  refine ⟨v ▷ _ ≫ nerveNatTransCylinder α, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, ι₀_nerveNatTransCylinder, hF]
  · rw [ι₁_comp_assoc, ι₁_nerveNatTransCylinder]
    apply HigherAlgebra.nerve_hom_ext_of_edges (E := FinitePointed.{u})
    intro s
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [hv, nerveMap_app_mk₁]
    exact (nerve.σ₀_mk₀_eq one).symm
  · intro y
    rw [cylinderEdge_whiskerRight, WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder]
    exact fold_active _

-- A triangle with active second leg has active diagonal precisely when its first leg is active.
set_option backward.isDefEq.respectTransparency false in
private theorem triangle (t : B.{u} _⦋2⦌) (h : active (B.δ 0 t).hom) :
    active (B.δ 1 t).hom ↔ active (B.δ 2 t).hom := by
  obtain ⟨a, b, c, f, g, rfl⟩ := ComposableArrows.mk₂_surjective t
  rw [nerve.δ₀_mk₂_eq] at h
  rw [nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq]
  change f.toFun ⁻¹' (g.toFun ⁻¹' {none}) = {none} ↔ active f
  rw [show g.toFun ⁻¹' {none} = {none} from h]
  rfl

private abbrev intervalEdge : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)

private theorem interval_src :
    (Δ[1] : SSet.{u}).δ 1 intervalEdge = stdSimplex.obj₀Equiv.symm 0 := by
  rw [intervalEdge, ← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id,
    stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]

private theorem interval_tgt :
    (Δ[1] : SSet.{u}).δ 0 intervalEdge = stdSimplex.obj₀Equiv.symm 1 := by
  rw [intervalEdge, ← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id,
    stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]

-- The upper and lower triangles of each naturality square.
private theorem cylinder_active {Y : SSet.{u}} (H : Y ⊗ Δ[1] ⟶ B)
    (ht : ι₁ ≫ H = SSet.const point) (hv : ∀ y : Y _⦋0⦌, active (cylinderEdge H y).hom)
    (s : Y _⦋1⦌) :
    active (H.app (op ⦋1⦌) (s, intervalEdge)).hom ∧ active ((ι₀ ≫ H).app (op ⦋1⦌) s).hom := by
  let I : SSet.{u} := Δ[1]
  have faces (i : Fin 3) (a : Y _⦋2⦌) (b : I _⦋2⦌) :
      B.δ i (H.app (op ⦋2⦌) (a, b)) = H.app (op ⦋1⦌) (Y.δ i a, I.δ i b) := by
    have n (x : (Y ⊗ I) _⦋2⦌) := H.naturality_apply (SimplexCategory.δ i).op x
    exact (n (a, b)).symm
  have hi : active ((ι₁ ≫ H).app (op ⦋1⦌) s).hom := by
    rw [ht]
    exact FinitePointed.active_iso one one (Iso.refl _)
  have vertical (y : Y _⦋0⦌) : active (H.app (op ⦋1⦌) (Y.σ 0 y, intervalEdge)).hom := by
    have hy : (SSet.const y : (Δ[1] : SSet.{u}) ⟶ Y).app (op ⦋1⦌) intervalEdge = Y.σ 0 y :=
      (SSet.yonedaEquiv.symm.injective (by
        rw [yonedaEquiv_symm_σ_zero, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply,
          Category.id_comp]))
    rw [← hy]
    have t := hv y
    rw [cylinderEdge, SSet.yonedaEquiv_comp] at t
    exact t
  have upper := triangle (H.app (op ⦋2⦌) (Y.σ 0 s, I.σ 1 intervalEdge))
  rw [faces, faces, faces] at upper
  have e₁ : Y.δ 0 (Y.σ 0 s) = s := ConcreteCategory.congr_hom (Y.δ_comp_σ_self (i := 0)) s
  have e₂ : Y.δ 1 (Y.σ 0 s) = s := ConcreteCategory.congr_hom (Y.δ_comp_σ_succ (i := 0)) s
  have e₃ : Y.δ 2 (Y.σ 0 s) = Y.σ 0 (Y.δ 1 s) :=
    ConcreteCategory.congr_hom (Y.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)) s
  have a₁ : I.δ 0 (I.σ 1 intervalEdge) = I.σ 0 (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← interval_tgt]
    exact ConcreteCategory.congr_hom (I.δ_comp_σ_of_le (i := 0) (j := 0) (by decide)) _
  have a₂ : I.δ 1 (I.σ 1 intervalEdge) = intervalEdge :=
    ConcreteCategory.congr_hom (I.δ_comp_σ_self (i := 1)) _
  have a₃ : I.δ 2 (I.σ 1 intervalEdge) = intervalEdge :=
    ConcreteCategory.congr_hom (I.δ_comp_σ_succ (i := 1)) _
  rw [e₁, e₂, e₃, a₁, a₂, a₃] at upper
  have d : active (H.app (op ⦋1⦌) (s, intervalEdge)).hom := (upper hi).2 (vertical _)
  have lower := triangle (H.app (op ⦋2⦌) (Y.σ 1 s, I.σ 0 intervalEdge))
  rw [faces, faces, faces] at lower
  have e₄ : Y.δ 0 (Y.σ 1 s) = Y.σ 0 (Y.δ 0 s) :=
    ConcreteCategory.congr_hom (Y.δ_comp_σ_of_le (i := 0) (j := 0) (by decide)) s
  have e₅ : Y.δ 1 (Y.σ 1 s) = s := ConcreteCategory.congr_hom (Y.δ_comp_σ_self (i := 1)) s
  have e₆ : Y.δ 2 (Y.σ 1 s) = s := ConcreteCategory.congr_hom (Y.δ_comp_σ_succ (i := 1)) s
  have a₄ : I.δ 0 (I.σ 0 intervalEdge) = intervalEdge :=
    ConcreteCategory.congr_hom (I.δ_comp_σ_self (i := 0)) _
  have a₅ : I.δ 1 (I.σ 0 intervalEdge) = intervalEdge :=
    ConcreteCategory.congr_hom (I.δ_comp_σ_succ (i := 0)) _
  have a₆ : I.δ 2 (I.σ 0 intervalEdge) = I.σ 0 (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← interval_src]
    exact ConcreteCategory.congr_hom (I.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)) _
  rw [e₄, e₅, e₆, a₄, a₅, a₆] at lower
  exact ⟨d, (lower (vertical _)).1 d⟩

private theorem fold_ext {s t : B.{u} _⦋1⦌} (hs : active s.hom) (ht : active t.hom)
    (h : B.δ 1 s = B.δ 1 t) (h₁ : B.δ 0 s = point) (h₂ : B.δ 0 t = point) : s = t := by
  obtain ⟨M, N, f, rfl⟩ := ComposableArrows.mk₁_surjective s
  obtain ⟨M', N', g, rfl⟩ := ComposableArrows.mk₁_surjective t
  have e : M = M' := congrArg nerveEquiv h
  have e₁ : N = one := congrArg nerveEquiv h₁
  have e₂ : N' = one := congrArg nerveEquiv h₂
  subst M' N N'
  rw [fold_unique f hs, fold_unique g ht]

-- Equality on the two ends and uniqueness of the active diagonals settle all edges.
private theorem cylinder_unique {Y : SSet.{u}} (H G : Y ⊗ Δ[1] ⟶ B)
    (h : ι₀ ≫ H = ι₀ ≫ G) (ht : ι₁ ≫ H = SSet.const point) (gt : ι₁ ≫ G = SSet.const point)
    (hv : ∀ y : Y _⦋0⦌, active (cylinderEdge H y).hom)
    (gv : ∀ y : Y _⦋0⦌, active (cylinderEdge G y).hom) : H = G := by
  apply HigherAlgebra.nerve_hom_ext_of_edges (E := FinitePointed.{u})
  rintro ⟨s, t⟩
  rcases stdSimplex_one_edge_eq_id_or_const (SSet.yonedaEquiv.symm t) with e | ⟨i, e⟩
  · have et : t = intervalEdge := SSet.yonedaEquiv.symm.injective (e.trans
      (SSet.yonedaEquiv.symm_apply_apply _).symm)
    subst t
    have face (F : Y ⊗ Δ[1] ⟶ B) (i : Fin 2) :
        B.δ i (F.app (op ⦋1⦌) (s, intervalEdge)) =
          F.app (op ⦋0⦌) (Y.δ i s, (Δ[1] : SSet.{u}).δ i intervalEdge) := by
      have n (x : (Y ⊗ (Δ[1] : SSet.{u})) _⦋1⦌) := F.naturality_apply (SimplexCategory.δ i).op x
      exact (n (s, intervalEdge)).symm
    refine fold_ext (cylinder_active _ ht hv s).1 (cylinder_active _ gt gv s).1 ?_ ?_ ?_
    · rw [face, face, interval_src]
      exact ConcreteCategory.congr_hom (congr_app h _) (Y.δ 1 s)
    · rw [face, interval_tgt]
      exact ConcreteCategory.congr_hom (congr_app ht _) (Y.δ 0 s)
    · rw [face, interval_tgt]
      exact ConcreteCategory.congr_hom (congr_app gt _) (Y.δ 0 s)
  · have et := congrArg SSet.yonedaEquiv e
    rw [Equiv.apply_symm_apply] at et
    subst t
    fin_cases i
    · exact ConcreteCategory.congr_hom (congr_app h _) s
    · exact ConcreteCategory.congr_hom (congr_app (ht.trans gt.symm) _) s

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

-- Restrict the exponential adjunction to the full subcategory of active arrows.
private def arrows : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex :=
  HigherToposTheory.fullSubcategory _ fun α ↦ activeEdge (𝟙 B)
    ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv α))

private abbrev ev (i : Fin 2) : (arrows.{u} : SSet.{u}) ⟶ B :=
  arrows.ι ≫ evalAtVertex (vertex i) B

private def cylinder {Y : SSet.{u}} (g : Y ⟶ (arrows : SSet.{u})) : Y ⊗ Δ[1] ⟶ B :=
  (β_ _ _).hom ≫ uncurry (g ≫ arrows.ι)

private theorem cylinder_ends {Y : SSet.{u}} (g : Y ⟶ (arrows : SSet.{u})) (i : Fin 2) :
    lift (𝟙 Y) (SSet.const (vertex i)) ≫ cylinder g = g ≫ ev i := by
  rw [cylinder, ← Category.assoc, lift_braiding_hom, ev, ← Category.assoc,
    comp_evalAtVertex]

private theorem cylinder_vertical {Y : SSet.{u}} (g : Y ⟶ (arrows : SSet.{u})) (y : Y _⦋0⦌) :
    active (cylinderEdge (cylinder g) y).hom := by
  have h := (mem_fullSubcategory_obj_zero _ _).1 (g.app (op ⦋0⦌) y).property
  change activeEdge (𝟙 B) ((functionSpaceVertexEquiv _ _).symm
    ((g ≫ arrows.ι).app (op ⦋0⦌) y)) at h
  rw [active_iff, Category.comp_id, LocalEquivalences.functionSpaceVertexEquiv_symm_app] at h
  rw [cylinderEdge, cylinder, ← Category.assoc, lift_braiding_hom]
  exact h

private theorem arrows_ext {Y : SSet.{u}} {g k : Y ⟶ (arrows : SSet.{u})}
    (h : g ≫ ev 0 = k ≫ ev 0) (hg : g ≫ ev 1 = SSet.const point)
    (hk : k ≫ ev 1 = SSet.const point) : g = k := by
  rw [← cylinder_ends, ← cylinder_ends k] at h
  rw [← cylinder_ends] at hg hk
  have t := cylinder_unique (cylinder g) (cylinder k) h hg hk
    (cylinder_vertical g) (cylinder_vertical k)
  exact (cancel_mono arrows.ι).1 (uncurry_injective ((cancel_epi (β_ _ _).hom).1 t))

private theorem lift_arrows {Y : SSet.{u}} (f : Y ⟶ B)
    (hf : ∀ s : Y _⦋1⦌, active (f.app (op ⦋1⦌) s).hom) :
    ∃ g : Y ⟶ (arrows : SSet.{u}), g ≫ ev 0 = f ∧ g ≫ ev 1 = SSet.const point := by
  obtain ⟨H, h₀, h₁, hv⟩ := active_cylinder f hf
  let G := MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) Y).hom ≫ H)
  have hG : Subcomplex.range G ≤ arrows := by
    apply range_le_fullSubcategory_of_vertices
    intro y
    change activeEdge (𝟙 B) ((functionSpaceVertexEquiv _ _).symm (G.app _ y))
    rw [active_iff, Category.comp_id, LocalEquivalences.functionSpaceVertexEquiv_symm_app,
      show uncurry G = _ from uncurry_curry _, ← Category.assoc, lift_braiding_hom]
    exact hv y
  refine ⟨Subcomplex.lift G hG, ?_, ?_⟩
  · rw [ev, ← Category.assoc, Subcomplex.lift_ι, comp_evalAtVertex,
      show uncurry G = _ from uncurry_curry _, ← Category.assoc, lift_braiding_hom]
    exact h₀
  · rw [ev, ← Category.assoc, Subcomplex.lift_ι, comp_evalAtVertex,
      show uncurry G = _ from uncurry_curry _, ← Category.assoc, lift_braiding_hom]
    exact h₁

private abbrev target {C : SSet.{u}} (p : C ⟶ B) : pullback p (ev 0) ⟶ B :=
  pullback.snd _ _ ≫ ev 1

private abbrev fiber {C : SSet.{u}} (p : C ⟶ B) :=
  pullback (target p) (SSet.const point : (Δ[0] : SSet.{u}) ⟶ B)

private abbrev proj {C : SSet.{u}} (p : C ⟶ B) : fiber p ⟶ C :=
  pullback.fst _ _ ≫ pullback.fst _ _

private abbrev family {C : SSet.{u}} (p : C ⟶ B) : fiber p ⟶ (arrows : SSet.{u}) :=
  pullback.fst _ _ ≫ pullback.snd _ _

private theorem source_eq {C : SSet.{u}} (p : C ⟶ B) :
    family p ≫ ev 0 = proj p ≫ p := by
  rw [family, proj, Category.assoc, Category.assoc, pullback.condition]

private theorem target_eq {C : SSet.{u}} (p : C ⟶ B) :
    family p ≫ ev 1 = SSet.const point := by
  rw [family, Category.assoc]
  exact pullback.condition.trans (SSet.comp_const _ _)

-- The active arrow above a family of objects is forced by its source and target.
private theorem mono_proj {C : SSet.{u}} (p : C ⟶ B) : Mono (proj p) where
  right_cancellation {Y} g k h := by
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    apply pullback.hom_ext
    · simpa only [proj, Category.assoc] using h
    · have t (l : Y ⟶ fiber p) : (l ≫ family p) ≫ ev 1 = SSet.const point := by
        rw [Category.assoc, target_eq, SSet.comp_const]
      have a : g ≫ family p = k ≫ family p := by
        refine arrows_ext ?_ (t _) (t _)
        rw [Category.assoc g, Category.assoc k, source_eq, ← Category.assoc g, h, Category.assoc]
      simpa only [family, Category.assoc] using a

private theorem range_proj {C : SSet.{u}} (p : C ⟶ B) :
    Subcomplex.range (proj p) ≤ acts p := by
  have ht : ι₁ ≫ cylinder (family p) = SSet.const point :=
    (cylinder_ends _ 1).trans (target_eq p)
  have hs : ι₀ ≫ cylinder (family p) = proj p ≫ p :=
    (cylinder_ends _ 0).trans (source_eq p)
  rintro n _ ⟨s, rfl⟩ e
  have h := (cylinder_active _ ht (cylinder_vertical _) ((fiber p).map e.op s)).2
  rw [hs, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  rw [active_iff, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    ← NatTrans.naturality_apply]
  exact h

-- The lift of the inclusion and the restricted projection cancel by monicity over C.
private theorem fiber_iso {C : SSet.{u}} (p : C ⟶ B) :
    ∃ e : fiber p ≅ (acts p : SSet.{u}), e.hom ≫ (acts p).ι = proj p := by
  have ha (s : (acts p : SSet.{u}) _⦋1⦌) :
      active (((acts p).ι ≫ p).app (op ⦋1⦌) s).hom := by
    have h := (active_iff p _).1 (s.property (𝟙 _))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, op_id, C.map_id] at h
    exact h
  obtain ⟨g, h₀, h₁⟩ := lift_arrows _ ha
  let i := Subcomplex.lift (proj p) (range_proj p)
  let j := pullback.lift (acts p).ι g h₀.symm
  have hj : j ≫ target p = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const point := by
    rw [target, ← Category.assoc, show j ≫ _ = g from pullback.lift_snd _ _ _, h₁, SSet.comp_const]
  let k : (acts p : SSet.{u}) ⟶ fiber p := pullback.lift j _ hj
  have hi : i ≫ (acts p).ι = proj p := Subcomplex.lift_ι _ _
  have hk : k ≫ proj p = (acts p).ι := by
    rw [proj, ← Category.assoc, show k ≫ _ = j from pullback.lift_fst _ _ _]
    exact pullback.lift_fst _ _ _
  let _ := mono_proj p
  refine ⟨⟨i, k, ?_, ?_⟩, hi⟩
  · rw [← cancel_mono (proj p), Category.assoc, hk, hi, Category.id_comp]
  · rw [← cancel_mono (acts p).ι, Category.assoc, hi, hk, Category.id_comp]

end
end SymmetricEnvelopeFiber

open SymmetricEnvelopeFiber in
/-- Higher Algebra, Remark 2.2.4.3. The fiber of the symmetric monoidal envelope over ⟨1⟩
projects isomorphically to the subcategory on all objects and active morphisms. -/
public theorem symmetricEnvelopeFiber : HASpec.symmetricEnvelopeFiber.{u} := by
  intro C _ p hp
  have h := Operad.HasInertLifts.isFactorizationSystem (p := p) hp.1
  refine ⟨?_, ?_, ?_, fiber_iso p⟩
  · change (acts p : SSet.{u}).Quasicategory
    rw [acts_eq (p := p) hp.1]
    exact h.quasicategory_rightSubcategory
  · intro x
    change x ∈ (acts p).obj _
    rw [acts_eq (p := p) hp.1]
    exact h.mem_rightSubcategory_vertex x
  · intro f
    change f ∈ (acts p).obj _ ↔ activeEdge p (SSet.yonedaEquiv.symm f)
    rw [acts_eq (p := p) hp.1]
    have t := h.mem_rightSubcategory_edge_iff (SSet.yonedaEquiv.symm f)
    rw [Equiv.apply_symm_apply] at t
    exact t

end HABook
