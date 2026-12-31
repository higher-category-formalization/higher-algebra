module

public import HigherAlgebra.Operad.Generalized.PullbackFibers
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# Extension of coCartesian lifts in ∞-operads

Let `q : X ⟶ N(Fin∗)` be an ∞-operad. We show that two coCartesian edges `y ⟶ w` and `y' ⟶ w` over
the right and the bottom morphism of an inert pushout square extend to a square of coCartesian edges
(`IsInfinityOperad.hasInertSquareExtensions`). The new corner is a product of the components of `y`
and of those components of `y'` that do not occur in `w`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert isInert_ρ ρ)

variable {X : SSet.{u}} {q : X ⟶ FinitePointed.nerve.{u}}

/-- The composite of two coCartesian lifts is a coCartesian lift. -/
private theorem IsCocartesianLift.comp [InnerFibration q] {x y z : X _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} (τ : Nonempty (Edge.CompStruct e f g))
    {L M N : FinitePointed.{u}} {a : L ⟶ M} {b : M ⟶ N} (he : IsCocartesianLift q e a)
    (hf : IsCocartesianLift q f b) : IsCocartesianLift q g (a ≫ b) :=
  ⟨he.1.comp τ.some hf.1, (isCocartesianEdge_iff_of_compStruct τ.some he.2).1 hf.2⟩

variable [X.Quasicategory]

/-- An edge over an inert morphism `g` with prescribed coCartesian components is coCartesian. -/
private theorem exists_isCocartesianLift (h : IsInfinityOperad q) {M N : FinitePointed.{u}}
    {g : M ⟶ N} (hg : IsInert g) {x y : X _⦋0⦌} (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    {z : ULift.{u} (Fin N.arity) → X _⦋0⦌} {e : ∀ i, Edge y (z i)}
    (he : ∀ i, IsCocartesianLift q (e i) (ρ N i)) (hy : q.app (op ⦋0⦌) y = ComposableArrows.mk₀ N)
    {d : ∀ i, Edge x (z i)} (hd : ∀ i, IsCocartesianLift q (d i) (g ≫ ρ N i)) :
    ∃ b : Edge x y, IsCocartesianLift q b g ∧ ∀ i, Nonempty (Edge.CompStruct b (e i) (d i)) := by
  obtain ⟨b, hb, τ⟩ := (h.2.1 M N g x y hx hy z e he).exists_edge d fun i ↦ (hd i).1
  exact ⟨b, ⟨hb, (isCocartesianEdge_iff_forall_ρ h.1 h.2.1 hg hb he fun i ↦ (τ i).some).2
    fun i ↦ (hd i).2⟩, τ⟩

/-- **Extension of coCartesian lifts.** In an ∞-operad, two coCartesian edges over the right and the
bottom morphism of an inert pushout square extend to a square of coCartesian edges. -/
theorem IsInfinityOperad.hasInertSquareExtensions (hq : IsInfinityOperad q) :
    HasInertSquareExtensions q := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  intro M N M' N' f g h k H y y' w d e hd he
  obtain ⟨w', hf, hg, hh, hk, H⟩ := H
  have hw (m) : h.toFun (f.toFun (some m)) = k.toFun (g.toFun (some m)) :=
    congrArg (fun t : M ⟶ N' ↦ t.toFun (some m)) w'
  -- the components of `y'`, which factor through `w` whenever this is possible
  have h₁ (j : ULift.{u} (Fin M'.arity)) : ∃ (z : X _⦋0⦌) (r : Edge y' z),
      IsCocartesianLift q r (ρ M' j) ∧ ∀ l, k.toFun (some j) = some l →
        ∃ v : Edge w z, IsCocartesianLift q v (ρ N' l) ∧ homMk e ≫ homMk v = homMk r := by
    cases hj : k.toFun (some j) with
    | none =>
      obtain ⟨z, r, hr⟩ := hq.1 _ _ _ (isInert_ρ M' j) y' he.1.source
      exact ⟨z, r, hr, fun l hl ↦ absurd hl (Option.some_ne_none l).symm⟩
    | some l =>
      obtain ⟨z, v, hv⟩ := hq.1 _ _ _ (isInert_ρ N' l) w he.1.target
      obtain ⟨r, τ⟩ := exists_compStruct e v
      refine ⟨z, r, comp_ρ_eq hk hj ▸ IsCocartesianLift.comp τ he hv, fun l' hl' ↦ ?_⟩
      obtain rfl := Option.some.inj hl'
      exact ⟨v, hv, homMk_comp_homMk τ.some⟩
  choose z' r hr h₁ using h₁
  choose v hv hv' using h₁
  choose z p hp using fun i ↦ hq.1 _ _ _ (isInert_ρ N i) y hd.1.source
  -- the components of the new corner
  have h₂ (m : ULift.{u} (Fin M.arity)) : ∃ t : X _⦋0⦌,
      (∀ i, f.toFun (some m) = some i → t = z i) ∧
        (∀ j, f.toFun (some m) = none → g.toFun (some m) = some j → t = z' j) := by
    cases hm : f.toFun (some m) with
    | some i => exact ⟨z i, fun _ h ↦ Option.some.inj h ▸ rfl, fun _ h ↦ absurd h (by simp)⟩
    | none =>
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 ((H m).1.resolve_left (not_not.2 hm))
      exact ⟨z' j, fun _ h ↦ absurd h (by simp), fun j' _ h ↦
        Option.some.inj (hj.symm.trans h) ▸ rfl⟩
  choose t ht ht' using h₂
  have h₃ (m : ULift.{u} (Fin M.arity)) :
      q.app (op ⦋0⦌) (t m) = ComposableArrows.mk₀ (FinitePointed.obj 1) := by
    cases hm : f.toFun (some m) with
    | some i => exact ht m i hm ▸ (hp i).1.target
    | none =>
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 ((H m).1.resolve_left (not_not.2 hm))
      exact ht' m j hm hj ▸ (hr j).1.target
  obtain ⟨x, s, hx, hs⟩ := hq.2.2 M t h₃
  have h₄ (m) {t' : X _⦋0⦌} (hm : t m = t') : ∃ s' : Edge x t', IsCocartesianLift q s' (ρ M m) := by
    subst hm
    exact ⟨s m, hs m⟩
  -- the edge to `y`
  have h₅ (i : ULift.{u} (Fin N.arity)) : ∃ s' : Edge x (z i),
      IsCocartesianLift q s' (f ≫ ρ N i) := by
    obtain ⟨_ | m, hm, -⟩ := hf i
    · exact absurd (f.map_point.symm.trans hm) (Option.some_ne_none i).symm
    · exact comp_ρ_eq hf hm ▸ h₄ m (ht m i hm)
  choose a' ha' using h₅
  obtain ⟨a, ha, -⟩ := exists_isCocartesianLift hq hf hx hp hd.1.source ha'
  obtain ⟨c, ⟨τ⟩⟩ := exists_compStruct a d
  have hc := IsCocartesianLift.comp ⟨τ⟩ ha hd
  -- the edge to `y'`
  have h₆ (j : ULift.{u} (Fin M'.arity)) : ∃ s' : Edge x (z' j),
      IsCocartesianLift q s' (g ≫ ρ M' j) ∧ ∀ l (hl : k.toFun (some j) = some l),
        homMk c ≫ homMk (v j l hl) = homMk s' := by
    by_cases hj : k.toFun (some j) = none
    · obtain ⟨_ | m, hm, -⟩ := hg j
      · exact absurd (g.map_point.symm.trans hm) (Option.some_ne_none j).symm
      have hm' : f.toFun (some m) = none := by
        by_contra hm'
        refine (H m).2 hm' (hm.trans_ne (Option.some_ne_none j)) ?_
        exact (hw m).trans ((congrArg k.toFun hm).trans hj)
      obtain ⟨s', hs'⟩ := h₄ m (ht' m j hm' hm)
      exact ⟨s', comp_ρ_eq hg hm ▸ hs', fun l hl ↦
        absurd (hj.symm.trans hl) (Option.some_ne_none l).symm⟩
    · obtain ⟨l, hj⟩ := Option.ne_none_iff_exists'.1 hj
      obtain ⟨s', ⟨τ'⟩⟩ := exists_compStruct c (v j l hj)
      refine ⟨s', ?_, fun l' hl' ↦ ?_⟩
      · rw [← comp_ρ_eq hk hj, ← Category.assoc, ← w']
        exact IsCocartesianLift.comp ⟨τ'⟩ hc (hv j l hj)
      · obtain rfl := Option.some.inj (hj.symm.trans hl')
        exact homMk_comp_homMk τ'
  choose b' hb' hb'' using h₆
  obtain ⟨b, hb, σ⟩ := exists_isCocartesianLift hq hg hx hr he.1.source hb'
  refine ⟨x, a, b, c, ha, hb, ⟨τ⟩, ?_⟩
  obtain ⟨c', ⟨τ'⟩⟩ := exists_compStruct b e
  refine nonempty_compStruct_iff.2 ((homMk_comp_homMk τ').trans ?_)
  -- compare the components in `w`
  have h₇ (l : ULift.{u} (Fin N'.arity)) : ∃ j, k.toFun (some j) = some l := by
    obtain ⟨_ | j, hj, -⟩ := hk l
    · exact absurd (k.map_point.symm.trans hj) (Option.some_ne_none l).symm
    · exact ⟨j, hj⟩
  choose j hj using h₇
  refine (hq.2.1 M N' (f ≫ h) x w hx he.1.target _ (fun l ↦ v (j l) l (hj l))
    fun l ↦ hv (j l) l (hj l)).homMk_eq (w'.symm ▸ hb.1.comp τ' he.1) hc.1 fun l ↦ ?_
  rw [hb'', ← homMk_comp_homMk τ', Category.assoc, hv' (j l) l (hj l),
    homMk_comp_homMk (σ (j l)).some]

end HigherAlgebra.Operad
