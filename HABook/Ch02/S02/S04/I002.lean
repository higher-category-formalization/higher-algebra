module

public import HASpec.Ch02.S02.S04.I002
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (evalAtVertex fullSubcategory)
open scoped Simplicial

universe u

namespace HABook

section

variable {C O : SSet.{u}} (p : C ⟶ O) (P : ((Δ[1] : SSet.{u}) ⟶ O) → Prop)

private abbrev interval := (Δ[1] : SSet.{u})
local notation "I" => interval
local notation "v₀" => (stdSimplex.obj₀Equiv.symm 0 : I _⦋0⦌)
local notation "v₁" => (stdSimplex.obj₀Equiv.symm 1 : I _⦋0⦌)

private abbrev pairs :=
  Σ (c : C _⦋0⦌) (x : O _⦋0⦌),
    { e : Edge (p.app (op ⦋0⦌) c) x // P (SSet.yonedaEquiv.symm e.edge) }

private theorem pairs_ext {a b : pairs p P} (hc : a.1 = b.1)
    (hx : a.2.1 = b.2.1) (he : a.2.2.1.edge = b.2.2.1.edge) : a = b := by
  obtain ⟨c, x, e, h⟩ := a
  obtain ⟨d, y, f, k⟩ := b
  change c = d at hc
  change x = y at hx
  subst d y
  have : e = f := Edge.ext he
  subst f
  rfl

-- Unpack the strict pullback in degree zero. The argument works for any class of arrows.
private theorem vertexPairs :
    let E := functionSpaceVertexEquiv I O
    let A := fullSubcategory ((ihom I).obj O) fun x ↦ P (E.symm (HomotopyCategory.objEquiv x))
    let q := A.ι ≫ evalAtVertex v₀ O
    ∃ Φ : (pullback p q) _⦋0⦌ ≃ pairs p P, ∀ z,
      (Φ z).1 = (pullback.fst p q).app (op ⦋0⦌) z ∧
      (Φ z).2.1 = (pullback.snd p q ≫ A.ι ≫ evalAtVertex v₁ O).app (op ⦋0⦌) z ∧
      SSet.yonedaEquiv.symm (Φ z).2.2.1.edge =
        E.symm ((pullback.snd p q ≫ A.ι).app (op ⦋0⦌) z) := by
  let E := functionSpaceVertexEquiv I O
  let Q : ObjectProperty ((ihom I).obj O).HomotopyCategory :=
    fun x ↦ P (E.symm (HomotopyCategory.objEquiv x))
  let A := fullSubcategory ((ihom I).obj O) Q
  let q := A.ι ≫ evalAtVertex v₀ O
  let a := pullback.fst p q
  let b := pullback.snd p q
  let F (z : (pullback p q) _⦋0⦌) := E.symm ((b ≫ A.ι).app (op ⦋0⦌) z)
  have ev (z) (v : I _⦋0⦌) : (F z).app (op ⦋0⦌) v =
      (b ≫ A.ι ≫ evalAtVertex v O).app (op ⦋0⦌) z := by
    rw [← HigherToposTheory.evalAtVertex_app_functionSpaceVertexEquiv]
    dsimp only [F, E]
    rw [Equiv.apply_symm_apply]
    rfl
  have hs (z) : O.δ 1 (SSet.yonedaEquiv (F z)) = p.app (op ⦋0⦌) (a.app (op ⦋0⦌) z) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const, ev]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := p)
      (g := q)).symm (op ⦋0⦌)) z
  have ht (z) : O.δ 0 (SSet.yonedaEquiv (F z)) = (F z).app (op ⦋0⦌) v₁ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  let Φ : (pullback p q) _⦋0⦌ → pairs p P := fun z ↦
    ⟨a.app _ z, (F z).app _ v₁, Edge.mk (SSet.yonedaEquiv (F z)) (hs z) (ht z), by
      change P (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (F z)))
      rw [Equiv.symm_apply_apply]
      exact (HigherToposTheory.mem_fullSubcategory_obj_zero Q _).1 (b.app (op ⦋0⦌) z).2⟩
  refine ⟨Equiv.ofBijective Φ ⟨?_, ?_⟩, fun z ↦ ⟨rfl, ev z v₁, Equiv.symm_apply_apply _ _⟩⟩
  · intro z w h
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm (congrArg Sigma.fst h)
    · apply (cancel_mono A.ι).1
      rw [Category.assoc, Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      apply congrArg SSet.yonedaEquiv.symm
      apply E.symm.injective
      exact SSet.yonedaEquiv.injective (congrArg (fun t : pairs p P ↦ t.2.2.1.edge) h)
  · rintro ⟨c, x, e, he⟩
    let f := SSet.yonedaEquiv.symm e.edge
    let t : (A : SSet.{u}) _⦋0⦌ := ⟨E f, (HigherToposTheory.mem_fullSubcategory_obj_zero Q _).2 (by
      change P (E.symm (E f))
      rwa [Equiv.symm_apply_apply])⟩
    have hq : q.app (op ⦋0⦌) t = p.app (op ⦋0⦌) c := by
      change (evalAtVertex v₀ O).app _ (functionSpaceVertexEquiv I O f) = _
      rw [HigherToposTheory.evalAtVertex_app_functionSpaceVertexEquiv,
        ← SSet.yonedaEquiv_const (X := I) v₀, ← SSet.yonedaEquiv_comp,
        ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp]
      exact (congrArg (O.δ 1) (Equiv.apply_symm_apply _ e.edge)).trans e.src_eq
    let g : (Δ[0] : SSet.{u}) ⟶ pullback p q :=
      pullback.lift (SSet.const c) (SSet.const t) (by rw [SSet.const_comp, SSet.const_comp, hq])
    let z := SSet.yonedaEquiv g
    have hf : F z = f := by
      change E.symm ((b ≫ A.ι).app _ (SSet.yonedaEquiv g)) = f
      rw [← SSet.yonedaEquiv_comp, ← Category.assoc]
      unfold g b
      rw [pullback.lift_snd, SSet.const_comp, SSet.yonedaEquiv_const]
      exact E.symm_apply_apply f
    refine ⟨z, pairs_ext p P ?_ ?_ ?_⟩
    · change a.app _ (SSet.yonedaEquiv g) = c
      rw [← SSet.yonedaEquiv_comp]
      unfold g a
      rw [pullback.lift_fst, SSet.yonedaEquiv_const]
    · change (F z).app _ v₁ = x
      rw [← ht, hf]
      exact (congrArg (O.δ 0) (Equiv.apply_symm_apply _ e.edge)).trans e.tgt_eq
    · change SSet.yonedaEquiv (F z) = e.edge
      rw [hf]
      exact Equiv.apply_symm_apply _ _

end

/-- Higher Algebra, Remark 2.2.4.2. A morphism consists of a morphism in the source
and a square with active horizontal edges. The left edge is fixed by the pullback. -/
theorem monoidalEnvelopeObjects : HASpec.monoidalEnvelopeObjects.{u} := by
  intro O C _ _ r _ p _ _ _
  let P := fun e : (Δ[1] : SSet.{u}) ⟶ O ↦
    ∃ (M N : HigherAlgebra.FinitePointed.{u}) (f : M ⟶ N),
      e ≫ r = HigherToposTheory.nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}
  refine ⟨vertexPairs p P, ?_⟩
  let E := functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O
  let Q : ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj O).HomotopyCategory :=
    fun x ↦ P (E.symm (HomotopyCategory.objEquiv x))
  let A := fullSubcategory _ Q
  let v (i : Fin 2) := (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)
  let q := A.ι ≫ evalAtVertex (v 0) O
  let a := pullback.fst p q
  let b := pullback.snd p q
  let T := { t : ((Δ[1] : SSet.{u}) ⟶ C) × ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ O) //
    lift (SSet.const (v 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ t.2 = t.1 ≫ p ∧
    P (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (v 0)) ≫ t.2) ∧
    P (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (v 1)) ≫ t.2) }
  have ends (h : (Δ[1] : SSet.{u}) ⟶ pullback p q) (i : Fin 2) :
      P (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (v i)) ≫ uncurry (h ≫ b ≫ A.ι)) := by
    rw [← HigherToposTheory.curry_vertex, curry_uncurry]
    exact (HigherToposTheory.mem_fullSubcategory_obj_zero Q _).1 ((h ≫ b).app (op ⦋0⦌) (v i)).2
  let Ψ : ((Δ[1] : SSet.{u}) ⟶ pullback p q) → T := fun h ↦
    ⟨⟨h ≫ a, uncurry (h ≫ b ≫ A.ι)⟩, by
      dsimp only
      rw [← HigherToposTheory.comp_evalAtVertex, Category.assoc, Category.assoc, Category.assoc]
      exact congrArg (h ≫ ·) (pullback.condition (f := p) (g := q)).symm,
      ends h 0, ends h 1⟩
  refine ⟨Equiv.ofBijective Ψ ⟨?_, ?_⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
  · intro h k e
    apply pullback.hom_ext (congrArg (fun t : T ↦ t.1.1) e)
    apply (cancel_mono A.ι).1
    rw [Category.assoc, Category.assoc]
    have he : uncurry (h ≫ b ≫ A.ι) = uncurry (k ≫ b ≫ A.ι) := congrArg (fun t : T ↦ t.1.2) e
    exact (curry_uncurry _).symm.trans ((congrArg curry he).trans (curry_uncurry _))
  · rintro ⟨⟨g, s⟩, hs, h₀, h₁⟩
    have hr : Subcomplex.range (curry s) ≤ A := by
      apply HigherToposTheory.range_le_fullSubcategory_of_vertices
      intro x
      change P ((functionSpaceVertexEquiv _ _).symm ((curry s).app (op ⦋0⦌) x))
      rw [HigherToposTheory.curry_vertex]
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases i
      · exact h₀
      · exact h₁
    let t := Subcomplex.lift _ hr
    have ht : g ≫ p = t ≫ q := by
      unfold q t
      rw [← Category.assoc, Subcomplex.lift_ι, HigherToposTheory.comp_evalAtVertex, uncurry_curry]
      exact hs.symm
    refine ⟨pullback.lift g t ht, Subtype.ext (Prod.ext (pullback.lift_fst _ _ _) ?_)⟩
    change uncurry (pullback.lift g t ht ≫ pullback.snd p q ≫ A.ι) = s
    rw [← Category.assoc, pullback.lift_snd, show t ≫ A.ι = curry s from Subcomplex.lift_ι _ hr,
      uncurry_curry]

end HABook
