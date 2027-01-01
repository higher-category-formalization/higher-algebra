module

public import HigherAlgebra.Operad.StrictConcatenation
public import HigherAlgebra.Operad.SmashPattern
public import HigherAlgebra.Quasicategory.RelativeLimitHomotopies
import all HigherAlgebra.Operad.StrictConcatenation
import HigherAlgebra.Operad.NaturalPreoperad
import HigherAlgebra.Quasicategory.FunctorRelativeLimits
import HigherAlgebra.Fibrations.CylinderLifting
import HigherAlgebra.Operad.Generalized.InertProducts
import HigherAlgebra.Operad.FiberProducts
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.NormalizedUnitCylinder

/-!
# Uniqueness of operadic concatenation

The relative limit construction generalizes the binary
`HABook.OperadicComparison.strictRelativeLimitCone` from the draft of HA 3.1.1.2 (Hub #6190).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.Quasicategory
open HigherAlgebra.Operad.StrictConcatenation (actSub)
open HigherAlgebra.Operad.SmashPattern (Decomposition shape SpecifiedCone)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.ConcatenationUniqueness

noncomputable section

variable {D X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}


/-- The actual base cylinders restrict to a block decomposition at each vertex of the domain. -/
abbrev IsBlockFamily {J : Type} (b : D ⟶ FinitePointed.nerve.{u}) (β : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})) : Prop :=
  ∀ d : D _⦋0⦌, ∃ (M : FinitePointed.{u}) (N : J → FinitePointed.{u}) (f : ∀ i, M ⟶ N i),
    b.app (op ⦋0⦌) d = ComposableArrows.mk₀ M ∧ Decomposition (fun i : ULift.{u} J ↦ f i.down) ∧
    ∀ i, lift (SSet.const d) (𝟙 Δ[1]) ≫ β i = nerveEdge (f i)

/-- A map over `b` with coCartesian projection cylinders over the prescribed block projections. -/
def HasProjectionData {J : Type} (p : X ⟶ FinitePointed.nerve.{u})
    (W : D ⟶ X) (b : D ⟶ FinitePointed.nerve.{u}) (a : J → (D ⟶ (actSub p : SSet.{u})))
    (β : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})) : Prop :=
  W ≫ p = b ∧ IsBlockFamily b β ∧
    ∀ i, ∃ H : D ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = W ∧ ι₁ ≫ H = a i ≫ (actSub p).ι ∧ H ≫ p = β i ∧
      ∀ d : D _⦋0⦌, IsCocartesianEdge p (lift (SSet.const d) (𝟙 Δ[1]) ≫ H)


set_option backward.isDefEq.respectTransparency false in
/-- The cone comparison over a fixed base gives a coherent equivalence between the tips. -/
private theorem verticalOfCones {J : Type u} {W W' : D ⟶ X}
    [InnerFibration p] (hW : W ≫ p = W' ≫ p)
    {c c' : shape J ⟶ (ihom D).obj X}
    (hc : IsRelativeLimitDiagram ((ihom D).map p) c)
    (hc' : IsRelativeLimitDiagram ((ihom D).map p) c')
    {a : J → (D ⟶ X)}
    (ht : simplicialLeftConePoint.app _ ≫ c = SSet.const (functionSpaceVertexEquiv D X W))
    (ht' : simplicialLeftConePoint.app _ ≫ c' = SSet.const (functionSpaceVertexEquiv D X W'))
    (hd : ∀ i : J, discreteVertex i ≫ simplicialLeftConeDiagram.app _ ≫ c =
      SSet.const (functionSpaceVertexEquiv D X (a i)))
    (hd' : ∀ i : J, discreteVertex i ≫ simplicialLeftConeDiagram.app _ ≫ c' =
      SSet.const (functionSpaceVertexEquiv D X (a i)))
    (hb : ∀ i : J, discreteConeLeg i ≫ c ≫ (ihom D).map p =
      discreteConeLeg i ≫ c' ≫ (ihom D).map p) :
    ∃ k : D ⊗ coherentIso.{u} ⟶ X,
      lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ k = W ∧
      lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ k = W' ∧
      k ≫ p = fst D coherentIso.{u} ≫ W ≫ p := by
  let L := nerve (Discrete J)
  let tip := simplicialLeftConePoint.app L
  let P := (ihom D).map p
  have hdiag : simplicialLeftConeDiagram.app L ≫ c = simplicialLeftConeDiagram.app L ≫ c' := by
    obtain ⟨χ⟩ := nonempty_isColimit_discreteVertex J
    apply Cofan.IsColimit.hom_ext χ
    intro i
    change discreteVertex i ≫ simplicialLeftConeDiagram.app L ≫ c =
      discreteVertex i ≫ simplicialLeftConeDiagram.app L ≫ c'
    exact (hd i).trans (hd' i).symm
  have htip : tip ≫ (c ≫ P) = SSet.const (functionSpaceVertexEquiv D _ (W ≫ p)) := by
    rw [← Category.assoc, ht, SSet.const_comp, SSet.functionSpaceVertexEquiv_post]
  have htip' : tip ≫ (c' ≫ P) = SSet.const (functionSpaceVertexEquiv D _ (W ≫ p)) := by
    rw [← Category.assoc, ht', SSet.const_comp, SSet.functionSpaceVertexEquiv_post, ← hW]
  obtain ⟨z, _, hz⟩ := existsUnique_discreteCone (functionSpaceVertexEquiv D _ (W ≫ p))
    (fun i : J ↦ discreteConeLeg i ≫ (c ≫ P))
    (fun i ↦ by rw [← Category.assoc, δ_one_discreteConeLeg, htip])
  have hbase : c ≫ P = c' ≫ P := (hz _ ⟨htip, fun _ ↦ rfl⟩).trans
    (hz _ ⟨htip', fun i ↦ (hb i).symm⟩).symm
  obtain ⟨H, H₀, H₁, _, Hp⟩ := exists_homotopy_of_isRelativeLimitDiagram P hc hc' hdiag hbase
  let t := stdSimplex.isTerminalObj₀.from coherentIso.{u}
  let v := lift (t ≫ tip) (𝟙 coherentIso.{u}) ≫ H
  have atEnd (x : coherentIso.{u} _⦋0⦌) (g : shape J ⟶ (ihom D).obj X)
      (hx : lift (𝟙 (shape J)) (SSet.const x) ≫ H = g) :
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫ v = tip ≫ g := by
    have he : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫
        lift (t ≫ tip) (𝟙 coherentIso.{u}) = tip ≫ lift (𝟙 (shape J)) (SSet.const x) := by
      have hx' : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫ t = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, reassoc_of% hx']
        exact (Category.comp_id tip).symm
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
        exact (SSet.comp_const tip x).symm
    change _ ≫ lift (t ≫ tip) (𝟙 coherentIso.{u}) ≫ H = _
    rw [← Category.assoc, he, Category.assoc, hx]
  have endUncurry (x : coherentIso.{u} _⦋0⦌) (F : D ⟶ X)
      (hf : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫ v =
        SSet.const (functionSpaceVertexEquiv D X F)) :
      lift (𝟙 D) (SSet.const x) ≫ uncurry v = F := by
    have he : lift (𝟙 D) (SSet.const x) = lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫
        (D ◁ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.comp_const]
    rw [he, Category.assoc, ← uncurry_natural_left, hf,
      HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.uncurry_const_functionSpaceVertexEquiv,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  refine ⟨uncurry v, endUncurry _ _ ((atEnd _ c H₀).trans ht),
    endUncurry _ _ ((atEnd _ c' H₁).trans ht'), ?_⟩
  have hv : v ≫ P = SSet.const (functionSpaceVertexEquiv D _ (W ≫ p)) := by
    change (lift (t ≫ tip) (𝟙 coherentIso.{u}) ≫ H) ≫ P = _
    rw [Category.assoc, Hp, CartesianMonoidalCategory.lift_fst_assoc, Category.assoc, htip,
      SSet.comp_const]
  rw [← uncurry_natural_right, hv,
    HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.uncurry_const_functionSpaceVertexEquiv]

open HigherAlgebra.Limits (comp_transpose transpose transpose_evalAtVertex)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft)
open HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
  (uncurry_const_functionSpaceVertexEquiv)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- CoCartesian projections over a block decomposition form a relative limit in the functor
category. The tip and the adjoints of the supplied projection cylinders are retained. -/
theorem exists_relativeLimitCone [X.Quasicategory] (hp : IsInfinityOperad p)
    {J : Type} {W : D ⟶ X} {b : D ⟶ FinitePointed.nerve.{u}}
    {a : J → (D ⟶ (actSub p : SSet.{u}))} {β : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})}
    (h : HasProjectionData p W b a β) :
    ∃ c : shape (ULift.{u} J) ⟶ (ihom D).obj X,
      IsRelativeLimitDiagram ((ihom D).map p) c ∧
      simplicialLeftConePoint.app _ ≫ c = SSet.const (functionSpaceVertexEquiv D X W) ∧
      (∀ i : ULift.{u} J, discreteVertex i ≫ simplicialLeftConeDiagram.app _ ≫ c =
        SSet.const (functionSpaceVertexEquiv D X (a i.down ≫ (actSub p).ι))) ∧
      ∀ i : ULift.{u} J, ∃ H : D ⊗ Δ[1] ⟶ X,
        ι₀ ≫ H = W ∧ ι₁ ≫ H = a i.down ≫ (actSub p).ι ∧ H ≫ p = β i.down ∧
        (∀ d : D _⦋0⦌, IsCocartesianEdge p (lift (SSet.const d) (𝟙 Δ[1]) ≫ H)) ∧
        discreteConeLeg i ≫ c = curry H := by
  let _ : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  let L := nerve (Discrete (ULift.{u} J))
  let tip := simplicialLeftConePoint.app L
  let legs := discreteConeLeg (J := ULift.{u} J)
  choose H hH₀ hH₁ hHp hHco using h.2.2
  obtain ⟨l, ht, hl⟩ := StrictConcatenation.exists_coneOfCylinders (J := ULift.{u} J)
    W (fun i ↦ H i.down) (fun i ↦ hH₀ i.down)
  have hleg (i : ULift.{u} J) :
      (legs i ▷ D) ≫ l = (β_ Δ[1] D).hom ≫ H i.down := by
    have e := congrArg ((β_ Δ[1] D).hom ≫ ·) (hl i)
    change (β_ Δ[1] D).hom ≫ (β_ D Δ[1]).hom ≫ (legs i ▷ D) ≫ l = _ at e
    rw [SymmetricCategory.symmetry_assoc] at e
    exact e
  have source (v : D _⦋0⦌) {T : SSet.{u}} (f : T ⟶ shape (ULift.{u} J)) :
      f ≫ sliceLeft l v = lift (𝟙 T) (SSet.const v) ≫ (f ▷ D) ≫ l := by
    rw [sliceLeft, ← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      Category.comp_id, SSet.comp_const, CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp]
  have slice (v : D _⦋0⦌) (i : ULift.{u} J) :
      legs i ≫ sliceLeft l v = lift (SSet.const v) (𝟙 _) ≫ H i.down := by
    rw [source, hleg, ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
  have atTip (v : D _⦋0⦌) :
      tip ≫ sliceLeft l v = SSet.const (W.app (op ⦋0⦌) v) := by
    rw [source, ht, ← Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.const_comp]
  let Z := naturalPreoperad p
  let t := (HigherAlgebra.MarkedOver.isTerminalBase const_mem_inertEdges).from Z
  have htp : t.hom.left.hom = p := HigherAlgebra.MarkedOver.hom_base _ _
  have pointwise (v : D _⦋0⦌) : IsRelativeLimitDiagram p (sliceLeft l v) := by
    obtain ⟨M,N,f,hM,hf,hlegs⟩ := h.2.1 v
    have atBase (i : ULift.{u} J) : legs i ≫ sliceLeft l v ≫ p = nerveEdge (f i.down) := by
      rw [← Category.assoc, slice, Category.assoc, hHp, hlegs]
    have hsp : SpecifiedCone (sliceLeft l v ≫ p) := by
      refine ⟨M, fun i ↦ N i.down, fun i ↦ f i.down, hf, ?_, atBase⟩
      rw [← Category.assoc, atTip, SSet.const_comp]
      exact congrArg (SSet.const (X := (Δ[0] : SSet.{u})))
        ((ConcreteCategory.congr_hom (congr_app h.1 (op ⦋0⦌)) v).trans hM)
    have hlim := (hsp.tests (isMarkedOperad_naturalPreoperad hp)).1
      (sliceLeft l v) (by
        refine ⟨(congrArg (sliceLeft l v ≫ ·) htp), fun i ↦ ?_⟩
        apply (marked_naturalPreoperad p).ge
        refine ⟨⟨_, _, _, atBase i, hf.1 i⟩, ?_⟩
        change IsCocartesianEdge p (legs i ≫ sliceLeft l v)
        rw [slice]
        exact hHco i.down v)
    exact (congrArg (fun k : X ⟶ FinitePointed.nerve.{u} =>
      IsRelativeLimitDiagram k (sliceLeft l v)) htp) ▸ hlim
  refine ⟨transpose l, isRelativeLimitDiagram_ihom_of_pointwise p _ (fun v ↦ ?_), ?_, ?_, ?_⟩
  · rw [transpose_evalAtVertex]
    exact pointwise v
  · rw [comp_transpose, ht, transpose, ← Category.assoc,
      CartesianMonoidalCategory.braiding_hom_snd, ← uncurry_const_functionSpaceVertexEquiv W, curry_uncurry]
  · intro i
    change discreteVertex i ≫ simplicialLeftConeDiagram.app L ≫ transpose l = _
    rw [← Category.assoc, show discreteVertex i ≫ simplicialLeftConeDiagram.app L =
      stdSimplex.δ (0 : Fin 2) ≫ legs i from (δ_zero_discreteConeLeg i).symm,
      Category.assoc, comp_transpose, hleg, transpose, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp, ← curry_natural_left]
    have eq : D ◁ stdSimplex.δ (0 : Fin 2) = fst D Δ[0] ≫ ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [eq, Category.assoc, hH₁, ← uncurry_const_functionSpaceVertexEquiv, curry_uncurry]
  · intro i
    refine ⟨H i.down, hH₀ i.down, hH₁ i.down, hHp i.down, hHco i.down, ?_⟩
    rw [comp_transpose, hleg, transpose, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

/-- Two maps with the same projection data are coherently equivalent over the common base.
The result holds in arity zero, since the data include the base of the tip. -/
theorem exists_verticalEquivalence [X.Quasicategory] (hp : IsInfinityOperad p)
    {J : Type} {W W' : D ⟶ X} {b : D ⟶ FinitePointed.nerve.{u}}
    {a : J → (D ⟶ (actSub p : SSet.{u}))} {β : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})}
    (h : HasProjectionData p W b a β) (h' : HasProjectionData p W' b a β) :
    ∃ k : D ⊗ coherentIso.{u} ⟶ X,
      lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ k = W ∧
      lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ k = W' ∧
      k ≫ p = fst D coherentIso.{u} ≫ b := by
  let _ : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  obtain ⟨c, hc, ht, hd, hs⟩ := exists_relativeLimitCone hp h
  obtain ⟨c', hc', ht', hd', hs'⟩ := exists_relativeLimitCone hp h'
  have hbase (i : ULift.{u} J) : discreteConeLeg i ≫ c ≫ (ihom D).map p =
      discreteConeLeg i ≫ c' ≫ (ihom D).map p := by
    obtain ⟨H, _, _, hH, _, hl⟩ := hs i
    obtain ⟨H', _, _, hH', _, hl'⟩ := hs' i
    rw [← Category.assoc, ← Category.assoc (discreteConeLeg i) c', hl, hl',
      ← curry_natural_right, ← curry_natural_right, hH, hH']
  obtain ⟨k,h₀,h₁,hk⟩ := verticalOfCones (h.1.trans h'.1.symm) hc hc' ht ht' hd hd' hbase
  exact ⟨k,h₀,h₁,hk.trans (congrArg (fst D coherentIso.{u} ≫ ·) h.1)⟩

private abbrev coherentEdge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem slice_whiskerLeft {A S T : SSet.{u}} (d : A _⦋0⦌) (f : S ⟶ T) :
    f ≫ lift (SSet.const d) (𝟙 T) = lift (SSet.const d) (𝟙 S) ≫ (A ◁ f) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem intervalEnd_comp {A T : SSet.{u}} (v : T _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ T) (i : Fin 2)
    (h : stdSimplex.δ i ≫ e = SSet.const v) :
    (if i = 1 then (ι₀ : A ⟶ A ⊗ Δ[1]) else ι₁) ≫ (A ◁ e) =
      lift (𝟙 A) (SSet.const v) := by
  have he : SSet.const (X := A) (stdSimplex.obj₀Equiv.symm i.rev) ≫ e = SSet.const v := by
    have hh : stdSimplex.δ i = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      fin_cases i
      · exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.δ_one_eq_const
    rw [hh] at h
    have hs : (SSet.const (X := A) (stdSimplex.obj₀Equiv.symm i.rev)) =
        stdSimplex.isTerminalObj₀.from A ≫ SSet.const (stdSimplex.obj₀Equiv.symm i.rev) :=
      (SSet.comp_const _ _).symm
    rw [hs, Category.assoc, h, SSet.comp_const]
  have hι : (if i = 1 then (ι₀ : A ⟶ A ⊗ Δ[1]) else ι₁) =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) := by
    fin_cases i <;> rfl
  rw [hι, CartesianMonoidalCategory.lift_whiskerLeft, he]

private theorem triangleEnd {A : SSet.{u}} :
    (ι₀ : A ⟶ A ⊗ Δ[1]) ≫ (A ◁ stdSimplex.δ (1 : Fin 3)) =
      ι₀ ≫ (A ◁ stdSimplex.δ (2 : Fin 3)) ∧
    (ι₁ : A ⟶ A ⊗ Δ[1]) ≫ (A ◁ stdSimplex.δ (1 : Fin 3)) =
      ι₁ ≫ (A ◁ stdSimplex.δ (0 : Fin 3)) := by
  have source : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ 1 ≫ stdSimplex.δ (2 : Fin 3) := by
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg stdSimplex.map (by decide)
  have target : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ 0 ≫ stdSimplex.δ (0 : Fin 3) := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg stdSimplex.map (by decide)
  refine ⟨?_, ?_⟩
  · change lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ _ =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ _
    have h : (SSet.const (X := A) (stdSimplex.obj₀Equiv.symm 0)) =
        stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [CartesianMonoidalCategory.lift_whiskerLeft, CartesianMonoidalCategory.lift_whiskerLeft,
      h, Category.assoc, Category.assoc, source]
  · change lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ _ =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ _
    have h : (SSet.const (X := A) (stdSimplex.obj₀Equiv.symm 1)) =
        stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ (0 : Fin 2) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [CartesianMonoidalCategory.lift_whiskerLeft, CartesianMonoidalCategory.lift_whiskerLeft,
      h, Category.assoc, Category.assoc, target]

set_option backward.isDefEq.respectTransparency false in
/-- Compose cylinders with coCartesian components over the long face of a prescribed base prism. -/
private theorem composeCylinders [InnerFibration p] (B : D ⊗ Δ[2] ⟶ FinitePointed.nerve.{u})
    (F G : D ⊗ Δ[1] ⟶ X) (h : ι₁ ≫ F = ι₀ ≫ G)
    (hF : F ≫ p = (D ◁ stdSimplex.δ (2 : Fin 3)) ≫ B)
    (hG : G ≫ p = (D ◁ stdSimplex.δ (0 : Fin 3)) ≫ B)
    (hFc : ∀ d : D _⦋0⦌, IsCocartesianEdge p (lift (SSet.const d) (𝟙 Δ[1]) ≫ F))
    (hGc : ∀ d : D _⦋0⦌, IsCocartesianEdge p (lift (SSet.const d) (𝟙 Δ[1]) ≫ G)) :
    ∃ H : D ⊗ Δ[1] ⟶ X, ι₀ ≫ H = ι₀ ≫ F ∧ ι₁ ≫ H = ι₁ ≫ G ∧
      H ≫ p = (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ B ∧
      ∀ d : D _⦋0⦌, IsCocartesianEdge p (lift (SSet.const d) (𝟙 Δ[1]) ≫ H) := by
  obtain ⟨T, hT, h₂, h₀⟩ := HigherAlgebra.Fibrations.exists_prism_lift p B F G h hF hG
  refine ⟨(D ◁ stdSimplex.δ (1 : Fin 3)) ≫ T, ?_, ?_, by rw [Category.assoc, hT], fun d ↦ ?_⟩
  · rw [← Category.assoc, triangleEnd.1, Category.assoc, h₂]
  · rw [← Category.assoc, triangleEnd.2, Category.assoc, h₀]
  · let T' := lift (SSet.const d) (𝟙 Δ[2]) ≫ T
    have face (i : Fin 3) : stdSimplex.δ i ≫ T' =
        lift (SSet.const d) (𝟙 Δ[1]) ≫ (D ◁ stdSimplex.δ i) ≫ T := by
      dsimp only [T']
      rw [← Category.assoc, slice_whiskerLeft, Category.assoc]
    have h₂' : IsCocartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ T') := by
      rw [face, h₂]
      exact hFc d
    have h₀' : IsCocartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ T') := by
      rw [face, h₀]
      exact hGc d
    have h := (LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
      p T' ((isCocartesianEdge_iff_shared _ _).1 h₂')).1 ((isCocartesianEdge_iff_shared _ _).1 h₀')
    exact (face 1) ▸ (isCocartesianEdge_iff_shared _ _).2 h

set_option backward.isDefEq.respectTransparency false in
private theorem longFace_nerve {C : Type u} [SmallCategory C] {P Q R : C}
    {g : P ⟶ Q} {h : Q ⟶ R} {T : Δ[2] ⟶ nerve C}
    (hg : stdSimplex.δ (2 : Fin 3) ≫ T = nerveEdge g)
    (hh : stdSimplex.δ (0 : Fin 3) ≫ T = nerveEdge h) :
    stdSimplex.δ (1 : Fin 3) ≫ T = nerveEdge (g ≫ h) := by
  obtain ⟨P', Q', R', g', h', rfl⟩ := NerveSimplices.triangle_exists T
  rw [NerveSimplices.triangle_face01] at hg
  rw [NerveSimplices.triangle_face12] at hh
  have hg' := NerveSimplices.arrow_eq_of_edge_eq hg
  have hh' := NerveSimplices.arrow_eq_of_edge_eq hh
  have hp : P' = P := congrArg Arrow.left hg'
  have hq : Q' = Q := congrArg Arrow.right hg'
  have hr : R' = R := congrArg Arrow.right hh'
  subst P'
  subst Q'
  subst R'
  have eg : g' = g := NerveSimplices.eq_of_edge_eq hg
  have eh : h' = h := NerveSimplices.eq_of_edge_eq hh
  subst g'
  subst h'
  exact NerveSimplices.triangle_face02 _ _

private theorem precomposeDecomposition {J : Type u} {M N : FinitePointed.{u}}
    {P : J → FinitePointed.{u}} {f : ∀ j, N ⟶ P j} (h : Decomposition f) (g : M ⟶ N)
    [IsIso g] : Decomposition (fun j ↦ g ≫ f j) := by
  obtain ⟨hi, a, ha⟩ := h
  let e : Option (SmashPattern.ordinary N) ≃ Option (SmashPattern.ordinary M) :=
    ⟨(inv g).toFun, g.toFun, fun x ↦ congrArg (fun f : N ⟶ N ↦ f.toFun x) (IsIso.inv_hom_id g),
      fun x ↦ congrArg (fun f : M ⟶ M ↦ f.toFun x) (IsIso.hom_inv_id g)⟩
  refine ⟨fun j ↦ (FinitePointed.isInert_of_isIso g).comp (hi j), ⟨a.trans e.removeNone, fun s ↦ ?_⟩⟩
  have hs : some (e.removeNone (a s)) = e (some (a s)) := by
    apply Equiv.removeNone_some
    cases he : e (some (a s)) with
    | none => exact False.elim (Option.some_ne_none _ (e.injective (he.trans (inv g).map_point.symm)))
    | some x => exact ⟨x, rfl⟩
  change (f s.1).toFun (g.toFun (some (e.removeNone (a s)))) = some s.2
  rw [hs, show g.toFun (e (some (a s))) = some (a s) from e.left_inv _, ha]

set_option backward.isDefEq.respectTransparency false in
/-- Transport coCartesian projection data along an equivalence over the base.
Each prism has the image of the equivalence as its first edge. -/
theorem HasProjectionData.transport [X.Quasicategory] (hp : IsInfinityOperad p)
    {J : Type} {W W' : D ⟶ X} {b b' : D ⟶ FinitePointed.nerve.{u}}
    {a : J → (D ⟶ (actSub p : SSet.{u}))} {β : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})}
    (h : HasProjectionData p W b a β) (hb' : W' ≫ p = b')
    {k : D ⊗ coherentIso.{u} ⟶ X}
    (hk₀ : lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ k = W')
    (hk₁ : lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ k = W)
    (B : J → (D ⊗ Δ[2] ⟶ FinitePointed.nerve.{u}))
    (h₀₁ : ∀ i, (D ◁ SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ k ≫ p =
      (D ◁ stdSimplex.δ (2 : Fin 3)) ≫ B i)
    (h₁₂ : ∀ i, β i = (D ◁ stdSimplex.δ (0 : Fin 3)) ≫ B i) :
    HasProjectionData p W' b' a (fun i ↦ (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ B i) := by
  let _ : InnerFibration p := ((quasicategoryIsofibrations_iff p).1
    (categoricalFibrations_le_quasicategoryIsofibrations p hp.categoricalFibrations)).1
  let E := (D ◁ coherentEdge) ≫ k
  have e₀ : ι₀ ≫ E = W' := by
    change ι₀ ≫ (D ◁ coherentEdge) ≫ k = _
    have he := intervalEnd_comp (A := D) coherentIso.x₀ coherentEdge 1
      (coherentIso.hom.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    rw [← Category.assoc, show ι₀ ≫ (D ◁ coherentEdge) = _ from he, hk₀]
  have e₁ : ι₁ ≫ E = W := by
    change ι₁ ≫ (D ◁ coherentEdge) ≫ k = _
    have he := intervalEnd_comp (A := D) coherentIso.x₁ coherentEdge 0
      (coherentIso.hom.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    rw [← Category.assoc, show ι₁ ≫ (D ◁ coherentEdge) = _ from he, hk₁]
  have eCo (d : D _⦋0⦌) : IsCocartesianEdge p (lift (SSet.const d) (𝟙 Δ[1]) ≫ E) := by
    apply (isCocartesianEdge_iff_shared _ _).2
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct
    refine ⟨coherentIso.invStructOfEqMapHom (g := lift (SSet.const d) (𝟙 coherentIso.{u}) ≫ k) ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ E)) =
      coherentEdge ≫ lift (SSet.const d) (𝟙 coherentIso.{u}) ≫ k
    rw [Equiv.symm_apply_apply]
    change lift (SSet.const d) (𝟙 Δ[1]) ≫ (D ◁ coherentEdge) ≫ k =
      coherentEdge ≫ lift (SSet.const d) (𝟙 coherentIso.{u}) ≫ k
    rw [← reassoc_of% (slice_whiskerLeft d coherentEdge)]
  refine ⟨hb', ?_, fun i ↦ ?_⟩
  · intro d
    let ν := lift (SSet.const d) (𝟙 Δ[1]) ≫ E ≫ p
    obtain ⟨L, M, w, hw⟩ := NerveSimplices.edge_exists ν
    have hw' : nerveEdge w = ν := hw
    have hEnd (i : Fin 2) : stdSimplex.δ i ≫ ν =
        (SSet.const (X := Δ[0]) d) ≫ (if i = 1 then W' else W) ≫ p := by
      dsimp only [ν]
      rw [← Category.assoc, slice_whiskerLeft, Category.assoc]
      fin_cases i
      · change lift (SSet.const d) (𝟙 Δ[0]) ≫ (D ◁ stdSimplex.δ (0 : Fin 2)) ≫ E ≫ p =
          SSet.const d ≫ W ≫ p
        have he : D ◁ stdSimplex.δ (0 : Fin 2) = fst D Δ[0] ≫ ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [he, Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, reassoc_of% e₁]
      · change lift (SSet.const d) (𝟙 Δ[0]) ≫ (D ◁ stdSimplex.δ (1 : Fin 2)) ≫ E ≫ p =
          SSet.const d ≫ W' ≫ p
        have he : D ◁ stdSimplex.δ (1 : Fin 2) = fst D Δ[0] ≫ ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [he, Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, reassoc_of% e₀]
    have hSrc : b'.app _ d = ComposableArrows.mk₀ L := by
      have he := (hEnd 1).symm.trans ((congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hw'.symm).trans
        (NerveSimplices.edge_source w))
      change SSet.const d ≫ W' ≫ p = _ at he
      rw [hb', SSet.const_comp] at he
      exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv he).trans
        (SSet.yonedaEquiv.apply_symm_apply _))
    have hTgt : b.app _ d = ComposableArrows.mk₀ M := by
      have he := (hEnd 0).symm.trans ((congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) hw'.symm).trans
        (NerveSimplices.edge_target w))
      change SSet.const d ≫ W ≫ p = _ at he
      rw [h.1, SSet.const_comp] at he
      exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv he).trans
        (SSet.yonedaEquiv.apply_symm_apply _))
    have hwIso : IsIso w := by
      rw [← nerve.homEquiv_edgeMk w, ← isIso_homMk_nerve_iff]
      refine (isIso_homMk_iff_nonempty_invStruct _).2
        ⟨coherentIso.invStructOfEqMapHom (g := lift (SSet.const d) (𝟙 coherentIso.{u}) ≫ k ≫ p) ?_⟩
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp]
      change nerveEdge w = _
      rw [hw']
      change lift (SSet.const d) (𝟙 Δ[1]) ≫ (D ◁ coherentEdge) ≫ k ≫ p =
        coherentEdge ≫ lift (SSet.const d) (𝟙 coherentIso.{u}) ≫ k ≫ p
      rw [reassoc_of% (slice_whiskerLeft d coherentEdge)]
    obtain ⟨M', N, f, hb, hf, hlegs⟩ := h.2.1 d
    have hEq : M' = M := congrArg (fun y : FinitePointed.nerve.{u} _⦋0⦌ ↦ y.obj 0) (hb.symm.trans hTgt)
    subst M'
    refine ⟨L, N, fun i ↦ w ≫ f i, hSrc, precomposeDecomposition hf w, fun i ↦ ?_⟩
    let T := lift (SSet.const d) (𝟙 Δ[2]) ≫ B i
    have face (j : Fin 3) : stdSimplex.δ j ≫ T =
        lift (SSet.const d) (𝟙 Δ[1]) ≫ (D ◁ stdSimplex.δ j) ≫ B i := by
      dsimp only [T]
      rw [← Category.assoc, slice_whiskerLeft, Category.assoc]
    have hf₂ : stdSimplex.δ (2 : Fin 3) ≫ T = nerveEdge w := by
      rw [face, ← h₀₁ i, hw']; rfl
    have hf₀ : stdSimplex.δ (0 : Fin 3) ≫ T = nerveEdge (f i) := by rw [face, ← h₁₂ i, hlegs]
    exact (face 1).symm.trans (longFace_nerve hf₂ hf₀)
  · obtain ⟨H, H₀, H₁, Hp, Hco⟩ := h.2.2 i
    obtain ⟨G, G₀, G₁, Gp, Gco⟩ :=
      composeCylinders (B i) E H (e₁.trans H₀.symm) (h₀₁ i) (Hp.trans (h₁₂ i)) eCo Hco
    exact ⟨G, G₀.trans e₀, G₁.trans H₁, Gp, Gco⟩

set_option backward.isDefEq.respectTransparency false in
private theorem nestedDecomposition {J : Type} {I : J → Type}
    {M : FinitePointed.{u}} {N : J → FinitePointed.{u}} {P : ∀ j, I j → FinitePointed.{u}}
    {f : ∀ j, M ⟶ N j} {g : ∀ j i, N j ⟶ P j i}
    (hf : Decomposition (fun j : ULift.{u} J ↦ f j.down))
    (hg : ∀ j, Decomposition (fun i : ULift.{u} (I j) ↦ g j i.down)) :
    Decomposition (fun s : ULift.{u} (Σ j, I j) ↦ f s.down.1 ≫ g s.down.1 s.down.2) := by
  obtain ⟨hfi, e, he⟩ := hf
  choose hgi e' he' using hg
  let r :
      (Σ s : ULift.{u} (Σ j, I j), SmashPattern.ordinary (P s.down.1 s.down.2)) ≃
        (Σ j : ULift.{u} J, Σ i : ULift.{u} (I j.down), SmashPattern.ordinary (P j.down i.down)) :=
    ⟨fun s ↦ ⟨⟨s.1.down.1⟩, ⟨⟨s.1.down.2⟩, s.2⟩⟩,
      fun s ↦ ⟨⟨⟨s.1.down, s.2.1.down⟩⟩, s.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨fun s ↦ (hfi ⟨s.down.1⟩).comp (hgi s.down.1 ⟨s.down.2⟩), ?_⟩
  refine ⟨r.trans ((Equiv.sigmaCongrRight (fun j : ULift.{u} J ↦ e' j.down)).trans e), fun s ↦ ?_⟩
  change (g s.1.down.1 s.1.down.2).toFun ((f s.1.down.1).toFun
      (some (e ⟨⟨s.1.down.1⟩, e' s.1.down.1 ⟨⟨s.1.down.2⟩,s.2⟩⟩))) = some s.2
  rw [he ⟨⟨s.1.down.1⟩, e' s.1.down.1 ⟨⟨s.1.down.2⟩,s.2⟩⟩]
  exact he' s.1.down.1 ⟨⟨s.1.down.2⟩,s.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Compose two layers of coCartesian projections over the composites fixed by the base
prisms. The new blocks are indexed by the dependent sum of the inner index types. -/
theorem HasProjectionData.comp [X.Quasicategory] (hp : IsInfinityOperad p)
    {J : Type} {W : D ⟶ X} {b : D ⟶ FinitePointed.nerve.{u}}
    {a : J → (D ⟶ (actSub p : SSet.{u}))} {β : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})}
    (h : HasProjectionData p W b a β)
    {I : J → Type} (α : ∀ j, I j → (D ⟶ (actSub p : SSet.{u})))
    (γ : ∀ j, I j → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}))
    (hInner : ∀ j, HasProjectionData p (a j ≫ (actSub p).ι) (a j ≫ (actSub p).ι ≫ p)
      (α j) (γ j))
    (B : (Σ j, I j) → (D ⊗ Δ[2] ⟶ FinitePointed.nerve.{u}))
    (h₀₁ : ∀ s, β s.1 = (D ◁ stdSimplex.δ (2 : Fin 3)) ≫ B s)
    (h₁₂ : ∀ s, γ s.1 s.2 = (D ◁ stdSimplex.δ (0 : Fin 3)) ≫ B s) :
    HasProjectionData p W b (fun s : Σ j, I j ↦ α s.1 s.2)
      (fun s ↦ (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ B s) := by
  let _ : InnerFibration p := ((quasicategoryIsofibrations_iff p).1
    (categoricalFibrations_le_quasicategoryIsofibrations p hp.categoricalFibrations)).1
  refine ⟨h.1, ?_, fun s ↦ ?_⟩
  · intro d
    obtain ⟨M, N, f, hM, hf, hβ⟩ := h.2.1 d
    have hTarget (j : J) : (a j ≫ (actSub p).ι ≫ p).app _ d = ComposableArrows.mk₀ (N j) := by
      obtain ⟨H, _, H₁, Hp, _⟩ := h.2.2 j
      have hEnd : ι₁ ≫ β j = a j ≫ (actSub p).ι ≫ p := by
        rw [← Hp, reassoc_of% H₁]
      have he : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const d) (𝟙 Δ[1]) =
          (SSet.const (X := Δ[0]) d) ≫ ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, ι₁_fst, Category.comp_id,
            SSet.comp_const]
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, ι₁_snd, Category.comp_id,
            stdSimplex.δ_zero_eq_const, SSet.comp_const]
      have he' : (SSet.const (X := Δ[0]) d) ≫ a j ≫ (actSub p).ι ≫ p =
          NerveSimplices.point (N j) := by
        calc
          _ = (stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const d) (𝟙 Δ[1])) ≫ β j := by
            rw [he, Category.assoc, hEnd]
          _ = _ := (Category.assoc _ _ _).trans
            ((congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) (hβ j)).trans (NerveSimplices.edge_target (f j)))
      rw [SSet.const_comp] at he'
      exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv he').trans
        (SSet.yonedaEquiv.apply_symm_apply _))
    have inner (j : J) : ∃ (P : I j → FinitePointed.{u}) (g : ∀ i, N j ⟶ P i),
        Decomposition (fun i : ULift.{u} (I j) ↦ g i.down) ∧
          ∀ i, lift (SSet.const d) (𝟙 Δ[1]) ≫ γ j i = nerveEdge (g i) := by
      obtain ⟨M', P, g, hM', hg, hγ⟩ := (hInner j).2.1 d
      have hEq : M' = N j := congrArg (fun y : FinitePointed.nerve.{u} _⦋0⦌ ↦ y.obj 0)
        (hM'.symm.trans (hTarget j))
      subst M'
      exact ⟨P, g, hg, hγ⟩
    choose P g hg hγ using inner
    refine ⟨M, fun s ↦ P s.1 s.2, fun s ↦ f s.1 ≫ g s.1 s.2, hM,
      nestedDecomposition hf hg, fun s ↦ ?_⟩
    let T := lift (SSet.const d) (𝟙 Δ[2]) ≫ B s
    have face (j : Fin 3) : stdSimplex.δ j ≫ T =
        lift (SSet.const d) (𝟙 Δ[1]) ≫ (D ◁ stdSimplex.δ j) ≫ B s := by
      dsimp only [T]
      rw [← Category.assoc, slice_whiskerLeft, Category.assoc]
    have hf₂ : stdSimplex.δ (2 : Fin 3) ≫ T = nerveEdge (f s.1) := by
      rw [face, ← h₀₁ s, hβ]
    have hf₀ : stdSimplex.δ (0 : Fin 3) ≫ T = nerveEdge (g s.1 s.2) := by
      rw [face, ← h₁₂ s, hγ]
    exact (face 1).symm.trans (longFace_nerve hf₂ hf₀)
  · obtain ⟨F, F₀, F₁, Fp, Fco⟩ := h.2.2 s.1
    obtain ⟨G, G₀, G₁, Gp, Gco⟩ := (hInner s.1).2.2 s.2
    obtain ⟨H, H₀, H₁, Hp, Hco⟩ := composeCylinders (B s) F G (F₁.trans G₀.symm)
      (Fp.trans (h₀₁ s)) (Gp.trans (h₁₂ s)) Fco Gco
    exact ⟨H, H₀.trans F₀, H₁.trans G₁, Hp, Hco⟩

end

end HigherAlgebra.Operad.ConcatenationUniqueness
