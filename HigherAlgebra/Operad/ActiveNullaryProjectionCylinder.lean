module

public import HigherAlgebra.Operad.StrictConcatenation
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
The first projection after adjoining a nullary object to an active diagram
(HA 3.1.1.2). Its vertical edges are cocartesian over pointed isomorphisms.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift lift_whiskerRight lift_fst lift_snd)
open HigherAlgebra.Quasicategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Operad.StrictConcatenation
noncomputable section

/-- When the second block is nullary, the prescribed first block projection is
an isomorphism of finite pointed sets, including when both blocks are empty. -/
public theorem isIso_binaryProjection_of_nullary (M : Fin 2 → FinitePointed.{u})
    (hzero : (M 1).arity = 0)
    (f : FinitePointed.obj (∑ j : Fin 2, (M j).arity) ⟶ M 0)
    (hf : ∀ y : Fin (M 0).arity,
      f.toFun (some ⟨finSigmaFinEquiv ⟨0, y⟩⟩) = some ⟨y⟩) :
    IsIso f := by
  let g : M 0 ⟶ FinitePointed.obj (∑ j : Fin 2, (M j).arity) :=
    ⟨fun x ↦ x.map fun y ↦ ⟨finSigmaFinEquiv ⟨0, y.down⟩⟩, rfl⟩
  refine ⟨⟨g, Pointed.Hom.ext (funext ?_), Pointed.Hom.ext (funext ?_)⟩⟩
  · rintro (_ | y)
    · exact congrArg g.toFun f.map_point
    · cases y with
      | up y =>
        obtain ⟨⟨i, z⟩, rfl⟩ := finSigmaFinEquiv.surjective y
        have hi : i = 0 := by
          fin_cases i
          · rfl
          · have hz : z.val < (M 1).arity := z.isLt
            omega
        subst i
        change g.toFun (f.toFun (some ⟨finSigmaFinEquiv ⟨0, z⟩⟩)) = _
        rw [hf]
        rfl
  · rintro (_ | y)
    · exact f.map_point
    · exact hf y.down

/-- An edge lying over an active pointed map. -/
public abbrev activeOver {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
    e ≫ p = nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}

-- The two horizontal tests and the vertex tests detect the diagonal by a
-- triangle in the image of the product of two edges.
open HigherToposTheory.NerveSimplices in
set_option backward.isDefEq.respectTransparency false in
/-- An active cylinder lifts exactly through the subcomplex detected by active edges. -/
public theorem cylinder_lifts_active {D C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})
    (H : D ⊗ Δ[1] ⟶ C)
    (A : C.Subcomplex)
    (hA : ∀ (m : SimplexCategoryᵒᵖ) (s : C.obj m), s ∈ A.obj m ↔
      ∀ α : ⦋1⦌ ⟶ Opposite.unop m, activeOver p (SSet.yonedaEquiv.symm (C.map α.op s)))
    (a b : D ⟶ (A : SSet.{u}))
    (ha : ι₀ ≫ H = a ≫ A.ι) (hb : ι₁ ≫ H = b ≫ A.ι)
    (hv : ∀ x : D _⦋0⦌, activeOver p (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) :
    ∃ H' : D ⊗ Δ[1] ⟶ (A : SSet.{u}), H' ≫ A.ι = H := by
  have edgeActive (e : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u})) :
      activeOver p (e ≫ A.ι) := by
    let x := SSet.yonedaEquiv e
    have h := (hA _ x.val).1 x.property (𝟙 _)
    simp only [op_id, Functor.map_id_apply] at h
    have ex : SSet.yonedaEquiv.symm x.val = e ≫ A.ι := by
      have h' := SSet.yonedaEquiv_symm_comp x A.ι
      rw [show SSet.yonedaEquiv.symm x = e from Equiv.symm_apply_apply _ _] at h'
      exact h'.symm
    rw [ex] at h
    exact h
  have hdiag (l : (Δ[1] : SSet.{u}) ⟶ D) :
      activeOver p (lift l (𝟙 Δ[1]) ≫ H) := by
    let t := lift (stdSimplex.σ (0 : Fin 2) ≫ l) (stdSimplex.σ (1 : Fin 2)) ≫ H ≫ p
    have simpσ (i : Fin 3) (j : Fin 2)
        (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 ⦋1⦌) :
        stdSimplex.{u}.δ i ≫ stdSimplex.σ j = 𝟙 _ := by
      change stdSimplex.{u}.map (SimplexCategory.δ i) ≫
        stdSimplex.map (SimplexCategory.σ j) = _
      rw [← stdSimplex.map_comp, h]
      exact stdSimplex.map_id _
    have s20 : stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
      change stdSimplex.{u}.map (SimplexCategory.δ (2 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
          stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1
      decide
    have s01 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
      change stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1
      decide
    have atSrc : stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ l =
        (SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ l)) : Δ[1] ⟶ D) := by
      let x := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ l)
      change _ = SSet.const x
      have eq : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const x := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
      rw [eq, SSet.comp_const]
    have f01 : stdSimplex.δ (2 : Fin 3) ≫ t =
        lift (SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ l))) (𝟙 Δ[1]) ≫ H ≫ p := by
      change stdSimplex.δ (2 : Fin 3) ≫ lift _ _ ≫ H ≫ p = _
      simp only [← Category.assoc]
      congr 2
      apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, lift_fst, lift_snd]
      · rw [← Category.assoc, s20, Category.assoc]
        exact atSrc
      · exact simpσ 2 1 (SimplexCategory.δ_comp_σ_succ' rfl)
    have f12 : stdSimplex.δ (0 : Fin 3) ≫ t = l ≫ ι₁ ≫ H ≫ p := by
      change stdSimplex.δ (0 : Fin 3) ≫ lift _ _ ≫ H ≫ p = _
      simp only [← Category.assoc]
      congr 2
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, lift_fst, lift_snd, ι₁_fst, ι₁_snd, SSet.comp_const, Category.comp_id]
      · rw [← Category.assoc, simpσ 0 0 (SimplexCategory.δ_comp_σ_self' rfl), Category.id_comp]
      · rw [s01, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have f02 : stdSimplex.δ (1 : Fin 3) ≫ t = lift l (𝟙 Δ[1]) ≫ H ≫ p := by
      change stdSimplex.δ (1 : Fin 3) ≫ lift _ _ ≫ H ≫ p = _
      simp only [← Category.assoc]
      congr 2
      apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, lift_fst, lift_snd]
      · rw [← Category.assoc, simpσ 1 0 (SimplexCategory.δ_comp_σ_succ' rfl), Category.id_comp]
      · exact simpσ 1 1 (SimplexCategory.δ_comp_σ_self' rfl)
    obtain ⟨P, Q, R, f, g, ht⟩ := triangle_exists t
    rw [← ht, triangle_face01] at f01
    rw [← ht, triangle_face12, ← Category.assoc ι₁ H p, hb, Category.assoc, ← Category.assoc l b] at f12
    rw [← ht, triangle_face02] at f02
    obtain ⟨U, V, f', hf', hfa⟩ := hv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ l))
    obtain ⟨U', V', g', hg', hga⟩ := edgeActive (l ≫ b)
    change _ = edge f' at hf'
    change _ = edge g' at hg'
    have e₁ := arrow_eq_of_edge_eq (f01.trans (by simpa only [Category.assoc] using hf'))
    have e₂ := arrow_eq_of_edge_eq (f12.trans (by simpa only [Category.assoc] using hg'))
    have hfa' : f.toFun ⁻¹' {none} = {none} := by cases e₁; exact hfa
    have hga' : g.toFun ⁻¹' {none} = {none} := by cases e₂; exact hga
    have feq : (lift l (𝟙 Δ[1]) ≫ H) ≫ p = nerveEdge (f ≫ g) := by
      change _ = edge (f ≫ g)
      exact (Category.assoc _ _ _).trans f02.symm
    exact ⟨P, R, f ≫ g, feq,
      FinitePointed.active_comp _ _ _ _ _ hfa' hga'⟩
  refine ⟨SSet.Subcomplex.lift H ?_, rfl⟩
  rintro m _ ⟨s, rfl⟩
  apply (hA _ _).2
  intro α
  rw [← NatTrans.naturality_apply, ← SSet.yonedaEquiv_symm_comp]
  let e : (Δ[1] : SSet.{u}) ⟶ D ⊗ Δ[1] :=
    SSet.yonedaEquiv.symm ((D ⊗ Δ[1]).map α.op s)
  let l := e ≫ CartesianMonoidalCategory.fst D Δ[1]
  let v := e ≫ CartesianMonoidalCategory.snd D Δ[1]
  change activeOver p (e ≫ H)
  rw [show e = lift l v from (CartesianMonoidalCategory.lift_comp_fst_snd e).symm]
  have hv' : v = 𝟙 _ ∨ v = SSet.const (stdSimplex.obj₀Equiv.symm 0) ∨
      v = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    let f := stdSimplex.asOrderHom (SSet.yonedaEquiv v)
    have hf := f.monotone (show (0 : Fin 2) ≤ 1 by decide)
    have cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases cases (f 0) with e₀ | e₀ <;> rcases cases (f 1) with e₁ | e₁
    · right; left
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i
      · exact congrArg Fin.val e₀
      · exact congrArg Fin.val e₁
    · left
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i
      · exact congrArg Fin.val e₀
      · exact congrArg Fin.val e₁
    · rw [e₀, e₁] at hf
      exact (by decide : ¬ (1 : Fin 2) ≤ 0) hf |>.elim
    · right; right
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i
      · exact congrArg Fin.val e₀
      · exact congrArg Fin.val e₁
  rcases hv' with h | h | h
  · rw [h]; exact hdiag l
  · rw [h, show lift l (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = l ≫ ι₀ from rfl,
      Category.assoc, ha, ← Category.assoc]
    exact edgeActive (l ≫ a)
  · rw [h, show lift l (SSet.const (stdSimplex.obj₀Equiv.symm 1)) = l ≫ ι₁ from rfl,
      Category.assoc, hb, ← Category.assoc]
    exact edgeActive (l ≫ b)

/-- Pair a diagram with a constant second input. -/
public abbrev nullaryTuple {X : SSet.{u}} {D : SSet.{u}}
    (c : D ⟶ X) (z : X _⦋0⦌) : D ⟶ ∏ᶜ fun _ : Fin 2 ↦ X :=
  Pi.lift (fun i : Fin 2 ↦ if i = 0 then c else SSet.const z)

private theorem isEquivalenceEdge_of_cocartesian {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsCocartesianEdge p e) (hp : IsEquivalenceEdge (e ≫ p)) :
    IsEquivalenceEdge e := by
  let f := Edge.mk' (SSet.yonedaEquiv e)
  have hf : SSet.yonedaEquiv.symm f.edge = e := SSet.yonedaEquiv.symm_apply_apply e
  have hfp : SSet.yonedaEquiv.symm (f.map p).edge = e ≫ p := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hf]
  rw [← hf, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
  exact (isIso_homMk_iff_nonempty_invStruct f).2
    (nonempty_invStruct_of_isCocartesianEdge f (hf.symm ▸ he)
      ((isIso_homMk_iff_nonempty_invStruct (f.map p)).1
        ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff (f.map p)).1 (hfp.symm ▸ hp))))

private theorem nerveEdge_equiv_of_iso {U V : FinitePointed.{u}} (f : U ⟶ V) [IsIso f] :
    IsEquivalenceEdge (nerveEdge f) := by
  have h : nerveEdge f = SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
    rw [nerve.edgeMk_edge]
    rfl
  rw [h]
  apply (EdgeClass.isEquivalenceEdge_edge_iff (nerve.edgeMk f)).2
  exact (isIso_homMk_nerve_iff (nerve.edgeMk f)).2 (by rwa [nerve.homEquiv_edgeMk])

private theorem nullaryBlockIso (M : Fin 2 → FinitePointed.{u})
    (hzero : (M 1).arity = 0) : IsIso (orderedBlockProjection M 0) := by
  apply isIso_binaryProjection_of_nullary M hzero
  intro j
  let e : (Σ i : Fin 2, Fin (M i).arity) ≃ Fin (∑ i : Fin 2, (M i).arity) := finSigmaFinEquiv
  change (if h : (e.symm (e ⟨0, j⟩)).1 = 0 then some ⟨h ▸ (e.symm (e ⟨0, j⟩)).2⟩
    else none) = (some ⟨j⟩ : Option (ULift.{u} (Fin (M 0).arity)))
  rw [Equiv.symm_apply_apply]
  rfl

-- Evaluate the exposed projection cylinder on its vertical edge.
private theorem projectionSlice {n : ℕ} (x : (∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}) _⦋0⦌)
    (i : Fin n) :
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ finProjNerve n i =
      nerveEdge (orderedBlockProjection
        (fun j ↦ ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app _ x).obj 0) i) := by
  apply SSet.yonedaEquiv.eq_symm_apply.mpr
  rw [SSet.yonedaEquiv_comp]
  let P := ∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}
  let π (j : Fin n) : P ⟶ FinitePointed.nerve.{u} := Pi.π _ j
  let M (j : Fin n) := ((π j).app (op ⦋0⦌) x).obj 0
  let e₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let y : P _⦋1⦌ := (SSet.const x : (Δ[1] : SSet.{u}) ⟶ P).app (op ⦋1⦌) e₁
  have hy (j : Fin n) : (π j).app (op ⦋1⦌) y = ComposableArrows.mk₁ (𝟙 (M j)) := by
    change (π j).app (op ⦋1⦌) (P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = _
    have he : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext k
      let a : Fin 1 := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom k
      let b : Fin 1 := (SimplexCategory.σ (0 : Fin 1)).toOrderHom k
      exact congrArg Fin.val (Subsingleton.elim a b)
    rw [he, NatTrans.naturality_apply]
    have hx : (π j).app (op ⦋0⦌) x = ComposableArrows.mk₀ (M j) := ComposableArrows.ext₀ rfl
    rw [hx]
    exact nerve.σ₀_mk₀_eq (M j)
  change (finProjNerve n i).app (op ⦋1⦌) (y, e₁) = ComposableArrows.mk₁ (orderedBlockProjection M i)
  let c : Fin 2 ⥤ ULift.{u} (Fin 2) :=
    Monotone.functor (f := fun k ↦ ULift.up ((stdSimplex.asOrderHom e₁) k))
      (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom e₁).monotone h))
  change ((Functor.pi' (fun j ↦ (π j).app (op ⦋1⦌) y)).prod' c) ⋙ finConcatHomotopy n i =
    ComposableArrows.mk₁ (orderedBlockProjection M i)
  rw [show (fun j ↦ (π j).app (op ⦋1⦌) y) = fun j ↦ ComposableArrows.mk₁ (𝟙 (M j)) from
    funext hy]
  apply ComposableArrows.ext
  case h => intro k; fin_cases k <;> rfl
  case w =>
    intro k hk
    change k < 1 at hk
    have eq : k = 0 := by omega
    subst k
    change orderedBlockProjection M i ≫ 𝟙 (M i) = 𝟙 _ ≫ orderedBlockProjection M i ≫ 𝟙 _
    simp

set_option backward.isDefEq.respectTransparency false in
/-- The first projection off a nullary summand has active equivalences as vertical edges. -/
public theorem nullaryProjectionCylinder {D C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) [InnerFibration q] [InnerFibration (q ≫ r)]
    (c : D ⟶ (actSub (q ≫ r) : SSet.{u}))
    (z : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌)
    (hz : ((actSub (q ≫ r)).ι ≫ q ≫ r).app (op ⦋0⦌) z =
      ComposableArrows.mk₀ (FinitePointed.obj 0))
    (F : (∏ᶜ fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{u})) ⟶ (actSub (q ≫ r) : SSet.{u}))
    (hF : IsConcat 2 (q ≫ r) F) :
    ∃ H : D ⊗ Δ[1] ⟶ C, ι₀ ≫ H = nullaryTuple c z ≫ F ≫ (actSub (q ≫ r)).ι ∧
      ι₁ ≫ H = c ≫ (actSub (q ≫ r)).ι ∧
      ∀ x : D _⦋0⦌, IsEquivalenceEdge (lift (SSet.const x) (𝟙 Δ[1]) ≫ H) ∧
        activeOver (q ≫ r) (lift (SSet.const x) (𝟙 Δ[1]) ≫ H) := by
  let p := q ≫ r
  let A := actSub p
  let b := nullaryTuple c z
  let a := Limits.Pi.map (fun _ : Fin 2 ↦ A.ι ≫ p)
  obtain ⟨H, h₀, h₁, hB, hco⟩ := hF.2 0
  have hc₀ : ι₀ ≫ ((b ▷ Δ[1]) ≫ H) = b ≫ F ≫ A.ι := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, h₀]
  have hc₁ : ι₁ ≫ ((b ▷ Δ[1]) ≫ H) = c ≫ A.ι := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, h₁, ← Category.assoc, Pi.lift_comp_π, ite_eq_left rfl]
  refine ⟨(b ▷ Δ[1]) ≫ H, hc₀, hc₁, fun x ↦ ?_⟩
  rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
  let v := b.app (op ⦋0⦌) x
  let y := a.app (op ⦋0⦌) v
  let M : Fin 2 → FinitePointed.{u} := fun i ↦
    ((Pi.π (fun _ : Fin 2 ↦ FinitePointed.nerve.{u}) i).app (op ⦋0⦌) y).obj 0
  have heq : lift (SSet.const v) (𝟙 Δ[1]) ≫ H ≫ p = nerveEdge (orderedBlockProjection M 0) := by
    rw [hB]
    change lift (SSet.const v) (𝟙 Δ[1]) ≫ (a ▷ Δ[1]) ≫ finProjNerve 2 0 = _
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    exact projectionSlice y 0
  have hzero : (M 1).arity = 0 := by
    have h : (b ≫ a) ≫ Pi.π (fun _ : Fin 2 ↦ FinitePointed.nerve.{u}) 1 =
        (SSet.const z : D ⟶ (A : SSet.{u})) ≫ A.ι ≫ p := by
      rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Pi.lift_comp_π]
      rfl
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x
    rw [SSet.const_comp] at h'
    have hz' : (SSet.const ((A.ι ≫ p).app (op ⦋0⦌) z) : D ⟶ FinitePointed.nerve.{u}).app
        (op ⦋0⦌) x = (A.ι ≫ p).app (op ⦋0⦌) z := by simp
    rw [hz'] at h'
    change (Pi.π (fun _ : Fin 2 ↦ FinitePointed.nerve.{u}) 1).app (op ⦋0⦌) y =
      (A.ι ≫ p).app (op ⦋0⦌) z at h'
    rw [show (A.ι ≫ p).app (op ⦋0⦌) z = _ from hz] at h'
    exact congrArg (fun k : FinitePointed.nerve.{u} _⦋0⦌ ↦ (k.obj 0).arity) h'
  let f := orderedBlockProjection M 0
  have : IsIso f := nullaryBlockIso M hzero
  have hE : (lift (SSet.const v) (𝟙 Δ[1]) ≫ H) ≫ p = nerveEdge f :=
    (Category.assoc _ _ _).trans heq
  exact ⟨isEquivalenceEdge_of_cocartesian p _ (hco v) (hE.symm ▸ nerveEdge_equiv_of_iso f),
    _, _, f, hE, FinitePointed.active_iso _ _ (asIso f)⟩

end
end HigherAlgebra.Operad.StrictConcatenation
