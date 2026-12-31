module

public import HigherAlgebra.Operad.SmashPattern
import HigherAlgebra.ColoredOperad.SingleColor
import HigherAlgebra.Operad.NaturalPreoperad
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.NormalizedUnitCylinder

/-!
# Strict finite concatenation in an ∞-operad

The ordered inert block projections determine a coherent concatenation functor
on the active subcategory. This supplies the strict existence input for HA
Propositions 3.1.1.8 and 3.1.1.10.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open CategoryTheory.SemiCartesianMonoidalCategory (fst snd)
open CategoryTheory.CartesianMonoidalCategory (lift)
open HigherAlgebra.Operad.SmashPattern (Decomposition)
open HigherToposTheory (fullSubcategory range_le_fullSubcategory_of_vertices
  mem_fullSubcategory_obj_zero simplicialJoin simplicialJoinInr trivialKanFibrations
  trivialKanFibrations_iff exists_section_of_trivialKanFibrations)
open HigherToposTheory.LocalEquivalences (functionSpaceVertexEquiv_symm_app)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.SimplicialSet.JoinPrism (fill_cone boundaryLast)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Operad.StrictConcatenation

noncomputable section

/-- The ordered block projections used in the operadic colimit statements.
The indexing equivalence is the same one used in their base functor. -/
public abbrev orderedBlockProjection {n : ℕ} (M : Fin n → FinitePointed.{u}) (i : Fin n) :
    FinitePointed.obj (∑ j : Fin n, (M j).arity) ⟶ M i :=
  ⟨fun x ↦ match x with
    | none => none
    | some ⟨k⟩ =>
      let b := finSigmaFinEquiv.symm k
      if h : b.1 = i then some ⟨h ▸ b.2⟩ else none, rfl⟩

private theorem orderedBlockDecomposition {n : ℕ} (M : Fin n → FinitePointed.{u}) :
    Decomposition (fun i : ULift.{u} (Fin n) ↦ orderedBlockProjection M i.down) := by
  let α := ColoredOperad.finBlocks (fun i ↦ (M i).arity)
  let β : (Σ i : Fin n, Fin (M i).arity) ≃ Fin (∑ i, (M i).arity) := finSigmaFinEquiv
  have hα (i : ULift.{u} (Fin n)) (j : ULift.{u} (Fin (M i.down).arity)) :
      (orderedBlockProjection M i.down).toFun (some (α ⟨i, j⟩)) = some j := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    change (if h : (β.symm (β ⟨i, j⟩)).1 = i then
      some (ULift.up (h ▸ (β.symm (β ⟨i, j⟩)).2)) else none) =
        (some (ULift.up j) : Option (ULift.{u} (Fin (M i).arity)))
    rw [Equiv.symm_apply_apply]
    simp
  refine ⟨fun i j ↦ ⟨some (α ⟨i, j⟩), hα i j, ?_⟩, α, fun k ↦ hα k.1 k.2⟩
  rintro (_ | k) hk
  · exact (Option.some_ne_none j hk.symm).elim
  · rcases hσ : α.symm k with ⟨i', j'⟩
    have hk' : k = α ⟨i', j'⟩ := (α.apply_symm_apply k).symm.trans (congrArg α hσ)
    subst k
    obtain ⟨i⟩ := i
    obtain ⟨i'⟩ := i'
    obtain ⟨j'⟩ := j'
    change (if h : (β.symm (β ⟨i', j'⟩)).1 = i then
      some (ULift.up (h ▸ (β.symm (β ⟨i', j'⟩)).2)) else none) = some j at hk
    rw [Equiv.symm_apply_apply] at hk
    split_ifs at hk with h
    change i' = i at h
    subst i'
    obtain rfl := Option.some.inj hk
    rfl

/-- Coherent relative limit cones with prescribed base and legs. A chosen cone is
required at every vertex. The positive-dimensional lifting problems retain
all prescribed faces, so taking a section preserves the vertexwise condition. -/
private theorem exists_familyOfRelativeCones {D K X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (q : simplicialJoin Δ[0] D ⊗ K ⟶ S) (g : D ⊗ K ⟶ X)
    (hg : g ≫ p = (simplicialJoinInr Δ[0] D ▷ K) ≫ q)
    (good : (simplicialJoin Δ[0] D ⟶ X) → Prop)
    (hlim : ∀ c, good c → IsRelativeLimitDiagram p c)
    (h₀ : ∀ k : K _⦋0⦌, ∃ c : simplicialJoin Δ[0] D ⟶ X,
      c ≫ p = lift (𝟙 _) (SSet.const k) ≫ q ∧
      simplicialJoinInr Δ[0] D ≫ c = lift (𝟙 D) (SSet.const k) ≫ g ∧ good c) :
    ∃ l : simplicialJoin Δ[0] D ⊗ K ⟶ X,
      l ≫ p = q ∧ (simplicialJoinInr Δ[0] D ▷ K) ≫ l = g ∧
      ∀ k : K _⦋0⦌, good (lift (𝟙 _) (SSet.const k) ≫ l) := by
  let J := simplicialJoin (Δ[0] : SSet.{u}) D
  let j : D ⟶ J := simplicialJoinInr Δ[0] D
  let G : ObjectProperty ((ihom J).obj X).HomotopyCategory := fun v ↦
    good ((functionSpaceVertexEquiv J X).symm (HomotopyCategory.objEquiv v))
  let R := fullSubcategory ((ihom J).obj X) G
  let r := lift (R.ι ≫ (ihom J).map p) (R.ι ≫ (pre j).app X)
  let b₀ := lift (curry q) (curry g)
  let P := pullback r b₀
  let π : P ⟶ K := pullback.snd r b₀
  let ι : P ⟶ (ihom J).obj X := pullback.fst r b₀ ≫ R.ι
  have over : ι ≫ (ihom J).map p = π ≫ curry q := by
    change pullback.fst r b₀ ≫ R.ι ≫ (ihom J).map p = pullback.snd r b₀ ≫ curry q
    have w := (pullback.condition (f := r) (g := b₀)) =≫
      fst ((ihom J).obj S) ((ihom D).obj X)
    rw [Category.assoc, Category.assoc] at w
    change pullback.fst r b₀ ≫ lift _ _ ≫ fst _ _ =
      pullback.snd r b₀ ≫ lift _ _ ≫ fst _ _ at w
    simpa only [CartesianMonoidalCategory.lift_fst] using w
  have base : ι ≫ (pre j).app X = π ≫ curry g := by
    change pullback.fst r b₀ ≫ R.ι ≫ (pre j).app X = pullback.snd r b₀ ≫ curry g
    have w := (pullback.condition (f := r) (g := b₀)) =≫
      snd ((ihom J).obj S) ((ihom D).obj X)
    rw [Category.assoc, Category.assoc] at w
    change pullback.fst r b₀ ≫ lift _ _ ≫ snd _ _ =
      pullback.snd r b₀ ≫ lift _ _ ≫ snd _ _ at w
    simpa only [CartesianMonoidalCategory.lift_snd] using w
  have over_un {T : SSet.{u}} (a : T ⟶ P) :
      uncurry (a ≫ ι) ≫ p = (J ◁ (a ≫ π)) ≫ q := by
    rw [← uncurry_natural_right, Category.assoc, over, ← Category.assoc, uncurry_natural_left,
      uncurry_curry]
  have base_un {T : SSet.{u}} (a : T ⟶ P) :
      (j ▷ T) ≫ uncurry (a ≫ ι) = (D ◁ (a ≫ π)) ≫ g := by
    rw [← uncurry_pre_app, Category.assoc, base, ← Category.assoc, uncurry_natural_left,
      uncurry_curry]
  have ok {T : SSet.{u}} (a : T ⟶ P) (t : T _⦋0⦌) :
      good (lift (𝟙 J) (SSet.const t) ≫ uncurry (a ≫ ι)) := by
    rw [← functionSpaceVertexEquiv_symm_app]
    exact (mem_fullSubcategory_obj_zero G _).1
      ((a ≫ pullback.fst r b₀).app _ t).property
  have triv : trivialKanFibrations π := by
    apply (trivialKanFibrations_iff _).2
    intro n
    refine ⟨fun {a b} sq ↦ ?_⟩
    let f := uncurry (a ≫ ι)
    let q' := (J ◁ b) ≫ q
    let g' := (D ◁ b) ≫ g
    have hf : f ≫ p = (J ◁ (boundary n).ι) ≫ q' := by
      dsimp only [f, q']
      rw [over_un, sq.w, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hg' : g' ≫ p = (j ▷ Δ[n]) ≫ q' := by
      dsimp only [g', q']
      rw [Category.assoc, hg, whisker_exchange_assoc]
    have hfg : (j ▷ (∂Δ[n] : SSet.{u})) ≫ f = (D ◁ (boundary n).ι) ≫ g' := by
      dsimp only [f, g']
      rw [base_un, sq.w, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    obtain ⟨l, hlp, hlf, hlg, hlgood⟩ : ∃ l : J ⊗ Δ[n] ⟶ X,
        l ≫ p = q' ∧ (J ◁ (boundary n).ι) ≫ l = f ∧
        (j ▷ Δ[n]) ≫ l = g' ∧ ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
          good (lift (𝟙 J) (SSet.const v) ≫ l) := by
      by_cases hn : n = 0
      · subst n
        let v := SSet.yonedaEquiv b
        have hb : b = SSet.const v := by
          rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
        have hcst (A : SSet.{u}) : A ◁ b = lift (fst A Δ[0]) (SSet.const v) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · rw [CartesianMonoidalCategory.whiskerLeft_snd, hb, SSet.comp_const,
              CartesianMonoidalCategory.lift_snd]
        obtain ⟨c, hcp, hcg, hcg'⟩ := h₀ v
        refine ⟨fst J _ ≫ c, ?_, ?_, ?_, ?_⟩
        · dsimp only [q']
          rw [Category.assoc, hcp, hcst, ← Category.assoc]
          exact congrArg (· ≫ q) (show fst J Δ[0] ≫ lift (𝟙 J) (SSet.const v) =
            lift (fst J Δ[0]) (SSet.const v) by
              rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const])
        · have hinit : IsInitial (∂Δ[0] : SSet.{u}) := by
            rw [boundary_zero]
            exact Subcomplex.isInitialBot
          exact (hinit.isInitialObj (tensorLeft J)).hom_ext _ _
        · dsimp only [g']
          rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, show j ≫ c =
            lift (𝟙 D) (SSet.const v) ≫ g from hcg, hcst, ← Category.assoc]
          rfl
        · intro v'
          rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
          exact hcg'
      · have hn' := Nat.pos_of_ne_zero hn
        obtain ⟨l, hl, hlf, hlg⟩ := fill_cone D n hn' p q' f g' hf hg' hfg
          (hlim _ (ok a (boundaryLast hn')))
        refine ⟨l, hl, hlf, hlg, fun v ↦ ?_⟩
        let v₀ : (∂Δ[n] : SSet.{u}) _⦋0⦌ := ⟨v, by
          rw [boundary_obj_eq_univ 0 n hn']
          trivial⟩
        have hv : lift (𝟙 J) (SSet.const v) = lift (𝟙 J) (SSet.const v₀) ≫
            (J ◁ (boundary n).ι) := by
          rw [CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
          rfl
        rw [hv, Category.assoc, hlf]
        exact ok a v₀
    let L := Subcomplex.lift (curry l) (range_le_fullSubcategory_of_vertices G _ fun v ↦ by
      change good ((functionSpaceVertexEquiv J X).symm ((curry l).app _ v))
      rw [functionSpaceVertexEquiv_symm_app, uncurry_curry]
      exact hlgood v)
    have hL : L ≫ R.ι = curry l := Subcomplex.lift_ι _ _
    have hpb : L ≫ r = b ≫ b₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [r, b₀]
        rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
          hL, ← curry_natural_right, hlp, show q' = _ from rfl, curry_natural_left, Category.assoc,
          CartesianMonoidalCategory.lift_fst]
      · dsimp only [r, b₀]
        rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc, hL]
        apply uncurry_injective
        rw [uncurry_pre_app, uncurry_curry, hlg, show g' = _ from rfl, Category.assoc,
          CartesianMonoidalCategory.lift_snd, uncurry_natural_left, uncurry_curry]
    let w : (Δ[n] : SSet.{u}) ⟶ P := pullback.lift L b hpb
    refine CommSq.HasLift.mk' ⟨w, ?_, pullback.lift_snd _ _ _⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← cancel_mono R.ι, Category.assoc, hL]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, hlf]
      rfl
    · rw [Category.assoc, pullback.lift_snd]
      exact sq.w.symm
  obtain ⟨a, ha⟩ := exists_section_of_trivialKanFibrations triv
  refine ⟨uncurry (a ≫ ι), ?_, ?_, ok a⟩
  · rw [over_un, ha, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [base_un, ha, MonoidalCategory.whiskerLeft_id, Category.id_comp]


open HigherAlgebra.MarkedOver
open HigherAlgebra.Operad.SmashPattern (shape SpecifiedCone)
open HigherToposTheory (simplicialLeftConeDiagram)

/-- Assemble specified decomposition cones with inert legs over the given family of
finite pointed cones. -/
private theorem exists_familyOfInertCones {J : Type u} {K X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    (q : shape J ⊗ K ⟶ FinitePointed.nerve.{u}) (g : nerve (Discrete J) ⊗ K ⟶ X)
    (hg : g ≫ p = (simplicialLeftConeDiagram.app _ ▷ K) ≫ q)
    (hpart : ∀ k : K _⦋0⦌, SpecifiedCone (lift (𝟙 _) (SSet.const k) ≫ q)) :
    ∃ l : shape J ⊗ K ⟶ X, l ≫ p = q ∧ (simplicialLeftConeDiagram.app _ ▷ K) ≫ l = g ∧
      ∀ (k : K _⦋0⦌) (i : J), IsInertEdge p (lift (discreteConeLeg i) (SSet.const k) ≫ l) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  let D := nerve (Discrete J)
  let Z := naturalPreoperad p
  let f := (isTerminalBase const_mem_inertEdges).from Z
  have hf : f.hom.left.hom = p := hom_base _ _
  let good (c : shape J ⟶ X) := SpecifiedCone (c ≫ p) ∧
    ∀ i : J, IsInertEdge p (discreteConeLeg i ≫ c)
  have hlim (c : shape J ⟶ X) (hc : good c) : IsRelativeLimitDiagram p c := by
    rw [← hf]
    apply (hc.1.tests (isMarkedOperad_naturalPreoperad hp)).1 c
    exact ⟨rfl, fun i ↦ (marked_naturalPreoperad p).ge (hc.2 i)⟩
  obtain ⟨l, hlp, hlg, hgood⟩ := exists_familyOfRelativeCones (D := D) p q g hg good hlim
    (fun k ↦ by
      let γ : shape J ⟶ FinitePointed.nerve.{u} := lift (𝟙 _) (SSet.const k) ≫ q
      let z : D ⟶ X := lift (𝟙 D) (SSet.const k) ≫ g
      have hz : z ≫ f.hom.left.hom = simplicialLeftConeDiagram.app D ≫ γ := by
        refine (congrArg (z ≫ ·) hf).trans ?_
        change (lift (𝟙 D) (SSet.const k) ≫ g) ≫ p =
          simplicialLeftConeDiagram.app D ≫ (lift (𝟙 (shape J)) (SSet.const k) ≫ q)
        rw [Category.assoc, hg, ← Category.assoc, ← Category.assoc]
        apply congrArg (· ≫ q)
        apply CategoryTheory.CartesianMonoidalCategory.hom_ext
        · simp; exact (Category.comp_id _).symm
        · simp [SSet.comp_const]
      have hγ := hpart k
      have hmarked : IsMarkedCone γ (base const_mem_inertEdges) γ := by
        refine ⟨Category.comp_id _, ?_⟩
        obtain ⟨M, N, legs, hlegs, _, he⟩ := hγ
        intro i
        exact ⟨M, N i, legs i, he i, hlegs.1 i⟩
      obtain ⟨c, hc, hcz, hcp⟩ :=
        (hγ.tests (isMarkedOperad_naturalPreoperad hp)).2 z γ hmarked hz
      rw [hf] at hcp
      exact ⟨c, hcp, hcz, hcp.symm ▸ hγ, fun i ↦ (marked_naturalPreoperad p).le (hc.2 i)⟩)
  refine ⟨l, hlp, hlg, fun k i ↦ ?_⟩
  have h : discreteConeLeg i ≫ lift (𝟙 (shape J)) (SSet.const k) =
      lift (discreteConeLeg i) (SSet.const k) := by
    rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
  exact (congrArg (IsInertEdge p) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ l) h))).mp ((hgood k).2 i)


open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose)
open HigherToposTheory (IsCocartesianEdge nerveEdge simplicialLeftCone simplicialLeftConePoint)
open HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
  (uncurry_const_functionSpaceVertexEquiv)

/-- Cylinders with a common source form one cone of diagrams. -/
private theorem exists_coneOfCylinders {J : Type u} {K X : SSet.{u}}
    (F : K ⟶ X) (H : J → (K ⊗ Δ[1] ⟶ X))
    (h₀ : ∀ i, ι₀ ≫ H i = F) :
    ∃ l : simplicialLeftCone (nerve (Discrete J)) ⊗ K ⟶ X,
      (simplicialLeftConePoint.app _ ▷ K) ≫ l = snd _ _ ≫ F ∧
      ∀ i, (β_ K Δ[1]).hom ≫ (discreteConeLeg i ▷ K) ≫ l = H i := by
  let D := nerve (Discrete J)
  let W := simplicialLeftCone D
  let x := functionSpaceVertexEquiv K X F
  have hδ : K ◁ stdSimplex.δ (1 : Fin 2) = fst K Δ[0] ≫ ι₀ := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · simp
    · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₀_snd,
        stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]
  have hsrc (i : J) : stdSimplex.δ 1 ≫ curry (H i) = SSet.const x := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, hδ, Category.assoc, h₀,
      uncurry_const_functionSpaceVertexEquiv]
  obtain ⟨c, hc, hc'⟩ := (existsUnique_discreteCone x (fun i ↦ curry (H i)) hsrc).exists
  obtain ⟨l, hl⟩ : ∃ l : W ⊗ K ⟶ X, transpose l = c := transpose_bijective.surjective c
  refine ⟨l, ?_, fun i ↦ ?_⟩
  · apply transpose_bijective.injective
    rw [← comp_transpose, hl, hc]
    unfold transpose
    rw [← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, ←
      uncurry_const_functionSpaceVertexEquiv, curry_uncurry]
  · have eq : transpose (discreteConeLeg i ▷ K ≫ l) = curry (H i) := by
      rw [← comp_transpose, hl, hc']
    exact curry_injective eq


/-- A family of ordered block decompositions over a prescribed apex diagram
lifts coherently with both endpoints and the bases of all cylinders fixed. -/
private theorem exists_cylinders_over_decompositions {J : Type u} {K X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    (a : K ⟶ FinitePointed.nerve.{u}) (z : J → (K ⟶ X))
    (B : J → (K ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}))
    (h₀ : ∀ i, ι₀ ≫ B i = a) (h₁ : ∀ i, ι₁ ≫ B i = z i ≫ p)
    (hpart : ∀ k : K _⦋0⦌, ∃ (M : FinitePointed.{u}) (N : J → FinitePointed.{u})
        (f : ∀ i, M ⟶ N i), Decomposition f ∧
        a.app (op ⦋0⦌) k = ComposableArrows.mk₀ M ∧
        ∀ i, lift (SSet.const k) (𝟙 _) ≫ B i = nerveEdge (f i)) :
    ∃ A : K ⟶ X, A ≫ p = a ∧ ∀ i : J, ∃ H : K ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = A ∧ ι₁ ≫ H = z i ∧ H ≫ p = B i ∧
      ∀ k : K _⦋0⦌, IsCocartesianEdge p (lift (SSet.const k) (𝟙 _) ≫ H) := by
  let D := nerve (Discrete J)
  let W := shape J
  let j := simplicialLeftConeDiagram.app D
  let pt : (Δ[0] : SSet.{u}) ⟶ W := simplicialLeftConePoint.app D
  obtain ⟨q, hq₀, hqleg⟩ := exists_coneOfCylinders a B h₀
  have hq' (i : J) : (discreteConeLeg i ▷ K) ≫ q = (β_ Δ[1] K).hom ≫ B i := by
    have hw := congrArg ((β_ Δ[1] K).hom ≫ ·) (hqleg i)
    have hh : (β_ Δ[1] K).hom ≫ (β_ K Δ[1]).hom = 𝟙 _ := by
      apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;> simp
    simpa only [← Category.assoc, hh, Category.id_comp] using hw
  have end₀ : (stdSimplex.δ (1 : Fin 2) ▷ K) ≫ (β_ Δ[1] K).hom = snd _ _ ≫ ι₀ := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, ι₀_snd,
        stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]
  have end₁ : (stdSimplex.δ (0 : Fin 2) ▷ K) ≫ (β_ Δ[1] K).hom = snd _ _ ≫ ι₁ := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, ι₁_snd,
        stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]
  let χ := (nonempty_isColimit_discreteVertex J).some
  let G : D ⟶ (ihom K).obj X := χ.desc (Cofan.mk _ (fun i : J ↦
    SSet.const (functionSpaceVertexEquiv K X (z i))))
  obtain ⟨g, hg⟩ : ∃ g : D ⊗ K ⟶ X, transpose g = G := transpose_bijective.surjective G
  have hgleg (i : J) : (discreteVertex i ▷ K) ≫ g = snd _ _ ≫ z i := by
    apply transpose_bijective.injective
    rw [← comp_transpose, hg]
    have h : discreteVertex i ≫ G = SSet.const (functionSpaceVertexEquiv K X (z i)) :=
      χ.fac _ (Discrete.mk i)
    rw [h, transpose, ← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
      ← uncurry_const_functionSpaceVertexEquiv, curry_uncurry]
  have hqend (i : J) : (discreteVertex i ▷ K) ≫ (j ▷ K) ≫ q = snd _ _ ≫ z i ≫ p := by
    rw [← comp_whiskerRight_assoc, ← δ_zero_discreteConeLeg, comp_whiskerRight_assoc,
      hq', ← Category.assoc, end₁, Category.assoc, h₁]
  have hgp : g ≫ p = (j ▷ K) ≫ q := by
    apply transpose_bijective.injective
    apply Cofan.IsColimit.hom_ext χ
    intro i
    rw [comp_transpose, comp_transpose]
    apply congrArg transpose
    change (discreteVertex i ▷ K) ≫ g ≫ p = (discreteVertex i ▷ K) ≫ (j ▷ K) ≫ q
    rw [← Category.assoc (discreteVertex i ▷ K) g, hgleg, Category.assoc, hqend]
  have slice {A E : SSet.{u}} (f : A ⟶ E) (k : K _⦋0⦌) :
      f ≫ lift (𝟙 E) (SSet.const k) = lift (𝟙 A) (SSet.const k) ≫ (f ▷ K) := by
    rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const,
      CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp]
  have hspec (k : K _⦋0⦌) : SpecifiedCone (lift (𝟙 W) (SSet.const k) ≫ q) := by
    obtain ⟨M, N, f, hf, hm, hlegs⟩ := hpart k
    refine ⟨M, N, f, hf, ?_, fun i ↦ ?_⟩
    · change pt ≫ lift (𝟙 W) (SSet.const k) ≫ q = _
      rw [← Category.assoc, slice, Category.assoc, hq₀]
      change lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const k) ≫ snd Δ[0] K ≫ a = _
      refine ((Category.assoc _ _ _).symm.trans ?_).trans
        (congrArg (SSet.const (X := Δ[0]) (Y := FinitePointed.nerve.{u})) hm)
      rw [CartesianMonoidalCategory.lift_snd, SSet.const_comp]
    · rw [← Category.assoc, slice, Category.assoc, hq', ← Category.assoc]
      have hswap : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const k) ≫ (β_ Δ[1] K).hom =
          lift (SSet.const k) (𝟙 _) := by
        apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;> simp
      rw [hswap, hlegs]
  obtain ⟨l, hl, hlj, hlegs⟩ := exists_familyOfInertCones hp q g hgp hspec
  let t := lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K)
  have ht : t ≫ snd Δ[0] K = 𝟙 K := CartesianMonoidalCategory.lift_snd _ _
  have ht₀ : ι₀ ≫ (β_ K Δ[1]).hom = t ≫ (stdSimplex.δ (1 : Fin 2) ▷ K) := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, ι₀_snd,
        Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc t]
      dsimp only [t]
      rw [CartesianMonoidalCategory.lift_fst, stdSimplex.δ_one_eq_const, SSet.comp_const]
    · simp [t, Category.assoc]
  have ht₁ : ι₁ ≫ (β_ K Δ[1]).hom = t ≫ (stdSimplex.δ (0 : Fin 2) ▷ K) := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, ι₁_snd,
        Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc t]
      dsimp only [t]
      rw [CartesianMonoidalCategory.lift_fst, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · simp [t, Category.assoc]
  refine ⟨t ≫ (pt ▷ K) ≫ l, ?_, fun i ↦ ?_⟩
  · rw [Category.assoc, Category.assoc, hl, hq₀]
    change t ≫ snd Δ[0] K ≫ a = a
    rw [← Category.assoc, ht, Category.id_comp]
  refine ⟨(β_ K Δ[1]).hom ≫ (discreteConeLeg i ▷ K) ≫ l, ?_, ?_, ?_, fun k ↦ ?_⟩
  · rw [← Category.assoc ι₀, ht₀, Category.assoc, ← comp_whiskerRight_assoc, δ_one_discreteConeLeg]
  · rw [← Category.assoc ι₁, ht₁, Category.assoc, ← comp_whiskerRight_assoc,
      δ_zero_discreteConeLeg, comp_whiskerRight_assoc, hlj, hgleg, ← Category.assoc,
      ht, Category.id_comp]
  · rw [Category.assoc, Category.assoc, hl, hqleg]
  · have hswap : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ (β_ K Δ[1]).hom =
        lift (𝟙 _) (SSet.const k) := by
      apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hswap, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      Category.id_comp]
    exact (hlegs k i).2



private def active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}

private def activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f

/-- The subcomplex of simplices whose edges lie over active pointed maps. -/
@[expose] public def actSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex :=
    { obj n := {s | ∀ α : ⦋1⦌ ⟶ n.unop,
        ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
          SSet.yonedaEquiv.symm (X.map α.op s) ≫ p = nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}}
      map g s hs α := by
        rw [← ConcreteCategory.comp_apply, ← X.map_comp]
        exact hs (α ≫ g.unop) }

/-- The finite pointed set obtained by placing the ordinary elements in block order. -/
public abbrev finConcatObj {n : ℕ} (M : Fin n → FinitePointed.{u}) : FinitePointed.{u} :=
    FinitePointed.obj (∑ j : Fin n, (M j).arity)

/-- Apply each pointed map in its own block. -/
@[expose] public def finConcatMap {n : ℕ} {M N : Fin n → FinitePointed.{u}} (f : ∀ j : Fin n, M j ⟶ N j) :
      finConcatObj M ⟶ finConcatObj N :=
    ⟨fun x ↦ match x with
      | none => none
      | some ⟨k⟩ =>
        let p := finSigmaFinEquiv.symm k
        match (f p.1).toFun (some ⟨p.2⟩) with
        | none => none
        | some ⟨b⟩ => some ⟨finSigmaFinEquiv ⟨p.1, b⟩⟩, rfl⟩

/-- Ordered block concatenation of finite pointed sets and maps. -/
@[expose] public def finConcatFunctor (n : ℕ) : (Fin n → FinitePointed.{u}) ⥤ FinitePointed.{u} :=
    { obj := finConcatObj
      map := finConcatMap
      map_id M := by
        apply Pointed.Hom.ext; funext x; cases x with
        | none => rfl
        | some k =>
          rcases k with ⟨k⟩
          change (some ⟨finSigmaFinEquiv (finSigmaFinEquiv.symm k)⟩ :
            Option (ULift.{u} (Fin (finConcatObj M).arity))) = some ⟨k⟩
          rw [Equiv.apply_symm_apply]
      map_comp {M₁ M₂ M₃} f g := by
        apply Pointed.Hom.ext; funext x; cases x with
        | none => rfl
        | some k =>
          rcases k with ⟨k⟩
          change (finConcatMap (fun j ↦ f j ≫ g j)).toFun (some ⟨k⟩) =
            (finConcatMap g).toFun ((finConcatMap f).toFun (some ⟨k⟩))
          dsimp only [finConcatMap]
          have hfg : (f (finSigmaFinEquiv.symm k).1 ≫ g (finSigmaFinEquiv.symm k).1).toFun
              (some ⟨(finSigmaFinEquiv.symm k).2⟩) =
              (g (finSigmaFinEquiv.symm k).1).toFun
                ((f (finSigmaFinEquiv.symm k).1).toFun (some ⟨(finSigmaFinEquiv.symm k).2⟩)) := rfl
          rw [hfg]
          cases hf : (f (finSigmaFinEquiv.symm k).1).toFun
              (some ⟨(finSigmaFinEquiv.symm k).2⟩) with
          | none => dsimp only; rw [(g _).map_point]
          | some b =>
            rcases b with ⟨b⟩
            dsimp only
            rw [Equiv.symm_apply_apply]
            dsimp only
            cases (g (finSigmaFinEquiv.symm k).1).toFun (some ⟨b⟩) with
            | none => rfl
            | some c => rcases c with ⟨c⟩; rfl }

/-- The ordinary categorical cylinder from concatenation to the `i`th coordinate. -/
@[expose] public def finConcatHomotopy (n : ℕ) (i : Fin n) :
      ((Fin n → FinitePointed.{u}) × ULift.{u} (Fin 2)) ⥤ FinitePointed.{u} :=
    { obj p :=
        match p.2.down with
        | 0 => finConcatObj p.1
        | 1 => p.1 i
      map {p q} f :=
        match p, q, f with
        | ⟨_, ⟨0⟩⟩, ⟨_, ⟨0⟩⟩, f => finConcatMap f.1
        | ⟨M, ⟨0⟩⟩, ⟨_, ⟨1⟩⟩, f => orderedBlockProjection M i ≫ f.1 i
        | ⟨_, ⟨1⟩⟩, ⟨_, ⟨1⟩⟩, f => f.1 i
        | ⟨_, ⟨1⟩⟩, ⟨_, ⟨0⟩⟩, f =>
            absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
      map_id p := by
        rcases p with ⟨M, ⟨a⟩⟩
        fin_cases a <;> dsimp only
        · exact (finConcatFunctor n).map_id M
        · rfl
      map_comp {p q r} f g := by
        rcases p with ⟨M₁, ⟨a⟩⟩
        rcases q with ⟨M₂, ⟨b⟩⟩
        rcases r with ⟨M₃, ⟨c⟩⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;> dsimp only at f g ⊢
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from f.2.down.down) (by decide)
        all_goals try exact absurd (show (1 : ℕ) ≤ 0 from g.2.down.down) (by decide)
        all_goals try rfl
        · exact (finConcatFunctor n).map_comp f.1 g.1
        · apply Pointed.Hom.ext; funext x; cases x with
          | none =>
            exact ((orderedBlockProjection M₁ i ≫ (f ≫ g).1 i).map_point).trans
              ((finConcatMap f.1 ≫ orderedBlockProjection M₂ i ≫ g.1 i).map_point).symm
          | some k =>
            rcases k with ⟨k⟩
            change (g.1 i).toFun ((f.1 i).toFun ((orderedBlockProjection M₁ i).toFun (some ⟨k⟩))) =
              (g.1 i).toFun ((orderedBlockProjection M₂ i).toFun ((finConcatMap f.1).toFun (some ⟨k⟩)))
            dsimp only [finConcatMap, orderedBlockProjection]
            by_cases h : (finSigmaFinEquiv.symm k).1 = i
            · rw [dite_eq_left h]
              cases hf : (f.1 (finSigmaFinEquiv.symm k).1).toFun
                  (some ⟨(finSigmaFinEquiv.symm k).2⟩) with
              | none =>
                have hf' : (f.1 i).toFun (some ⟨h ▸ (finSigmaFinEquiv.symm k).2⟩) = none := by
                  subst h; exact hf
                rw [hf']
              | some b =>
                rcases b with ⟨b⟩
                have hf' : (f.1 i).toFun (some ⟨h ▸ (finSigmaFinEquiv.symm k).2⟩) = some ⟨h ▸ b⟩ := by
                  subst h; exact hf
                dsimp only
                rw [hf', Equiv.symm_apply_apply, dite_eq_left h]
            · rw [dite_eq_right h, (f.1 i).map_point]
              cases hf : (f.1 (finSigmaFinEquiv.symm k).1).toFun
                  (some ⟨(finSigmaFinEquiv.symm k).2⟩) with
              | none => rfl
              | some b =>
                rcases b with ⟨b⟩
                dsimp only
                rw [Equiv.symm_apply_apply, dite_eq_right h] }

/-- Ordered block concatenation on the nerve of finite pointed sets. -/
@[expose] public def finConcatNerve (n : ℕ) :
      (∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}) ⟶ FinitePointed.nerve.{u} :=
    { app m := TypeCat.ofHom fun x ↦
        Functor.pi' (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x) ⋙
          finConcatFunctor n
      naturality {m m'} g := by
        ext x
        have hnat : (fun j : Fin n ↦
            (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
              ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x)) =
            (fun j : Fin n ↦ FinitePointed.nerve.map g
              ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x)) :=
          funext fun j ↦ ConcreteCategory.congr_hom
            ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).naturality g) x
        change Functor.pi' (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
            ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x)) ⋙ finConcatFunctor n = _
        rw [hnat]
        rfl }

/-- The cylinder from ordered block concatenation to the projection onto block `i`. -/
@[expose] public def finProjNerve (n : ℕ) (i : Fin n) :
      (∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} :=
    { app m := TypeCat.ofHom fun x ↦
        let F := Functor.pi' (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x.1)
        let c : Fin (m.unop.len + 1) ⥤ ULift.{u} (Fin 2) :=
          Monotone.functor (f := fun k ↦ ULift.up ((stdSimplex.asOrderHom x.2) k))
            (fun _ _ h ↦ ULift.up_le.2 ((stdSimplex.asOrderHom x.2).monotone h))
        (F.prod' c) ⋙ finConcatHomotopy n i
      naturality {m m'} g := by
        ext x
        have hnat : (fun j : Fin n ↦
            (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
              ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x.1)) =
            (fun j : Fin n ↦ FinitePointed.nerve.map g
              ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m x.1)) :=
          funext fun j ↦ ConcreteCategory.congr_hom
            ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).naturality g) x.1
        change ((Functor.pi' (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m'
            ((∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u}).map g x.1))).prod' _) ⋙
            finConcatHomotopy n i = _
        rw [hnat]
        rfl }

/-- A strict concatenation lies over the ordered block concatenation map and admits
coCartesian projection cylinders over the specified base cylinders. -/
@[expose] public def IsConcat (n : ℕ) {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (F : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})) : Prop :=
    let pAct : (actSub p : SSet.{u}) ⟶ FinitePointed.nerve.{u} := (actSub p).ι ≫ p
    F ≫ pAct = Limits.Pi.map (fun _ : Fin n ↦ pAct) ≫ finConcatNerve n ∧
    ∀ i : Fin n,
      ∃ H : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⊗ Δ[1] ⟶ X,
        ι₀ ≫ H = F ≫ (actSub p).ι ∧
        ι₁ ≫ H = Pi.π _ i ≫ (actSub p).ι ∧
        H ≫ p = (Limits.Pi.map (fun _ : Fin n ↦ pAct) ⊗ₘ 𝟙 _) ≫ finProjNerve n i ∧
        ∀ x : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) _⦋0⦌,
          IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H)

private theorem ι₀_finProjNerve (n : ℕ) (i : Fin n) :
    ι₀ ≫ finProjNerve.{u} n i = finConcatNerve n := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply ComposableArrows.ext
  case h => intro k; rfl
  case w => intro k hk; rfl

private theorem ι₁_finProjNerve (n : ℕ) (i : Fin n) :
    ι₁ ≫ finProjNerve.{u} n i = Pi.π _ i := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply ComposableArrows.ext
  case h => intro k; rfl
  case w => intro k hk; rfl

private abbrev B := FinitePointed.nerve.{u}

private theorem finConcatNerve_vertex {n : ℕ} (x : (∏ᶜ fun _ : Fin n ↦ B.{u}) _⦋0⦌) :
    (finConcatNerve n).app (op ⦋0⦌) x = ComposableArrows.mk₀
      (finConcatObj (fun i ↦ ((Pi.π (fun _ : Fin n ↦ B.{u}) i).app _ x).obj 0)) :=
  ComposableArrows.ext₀ rfl

private theorem finProjNerve_slice {n : ℕ} (x : (∏ᶜ fun _ : Fin n ↦ B.{u}) _⦋0⦌)
    (i : Fin n) :
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ finProjNerve n i =
      nerveEdge (orderedBlockProjection (fun j ↦ ((Pi.π (fun _ : Fin n ↦ B.{u}) j).app _ x).obj 0) i) := by
  apply SSet.yonedaEquiv.injective
  rw [HigherToposTheory.yonedaEquiv_nerveEdge, SSet.yonedaEquiv_comp]
  let P := ∏ᶜ fun _ : Fin n ↦ B.{u}
  let π (j : Fin n) : P ⟶ B.{u} := Pi.π _ j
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


private theorem finConcatMap_active {n : ℕ} {M N : Fin n → FinitePointed.{u}}
    (f : ∀ j, M j ⟶ N j) (hf : ∀ j, active (f j)) : active (finConcatMap f) := by
  ext (_ | k)
  · simp [finConcatMap]
  · let t : Σ j, Fin (M j).arity := finSigmaFinEquiv.symm k.down
    have h : (f t.1).toFun (some ⟨t.2⟩) ≠ none := by
      intro e
      have w : some ⟨t.2⟩ ∈ (f t.1).toFun ⁻¹' {none} := e
      rw [hf t.1] at w
      exact Option.some_ne_none _ w
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h
    rcases b with ⟨b⟩
    let β : (Σ j : Fin n, Fin (N j).arity) ≃ Fin (∑ j, (N j).arity) := finSigmaFinEquiv
    change (match (f t.1).toFun (some ⟨t.2⟩) with
      | none => (none : Option (ULift.{u} (Fin (∑ j, (N j).arity))))
      | some ⟨b⟩ => some (ULift.up (β ⟨t.1, b⟩))) ∈ ({none} : Set (Option (ULift.{u}
          (Fin (∑ j, (N j).arity))))) ↔ _
    rw [hb]
    simp

private theorem activeEdge_iff {X : SSet.{u}} (p : X ⟶ B.{u}) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    activeEdge p e ↔ active (SSet.yonedaEquiv (e ≫ p)).hom := by
  constructor
  · rintro ⟨M, N, f, hf, ha⟩
    rw [hf, HigherToposTheory.yonedaEquiv_nerveEdge]
    exact ha
  · intro h
    let a : ComposableArrows FinitePointed.{u} 1 := SSet.yonedaEquiv (e ≫ p)
    refine ⟨_, _, a.hom, SSet.yonedaEquiv.injective ?_, h⟩
    exact (ComposableArrows.mk₁_hom a).symm.trans
      (HigherToposTheory.yonedaEquiv_nerveEdge a.hom).symm

/-- Every finite arity admits an ordered concatenation on the active subcategory.
The projection cylinders have prescribed endpoints and base maps. -/
public theorem exists_isConcat {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p) (n : ℕ) : ∃ F, IsConcat n p F := by
  let K := ∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})
  let P := ∏ᶜ fun _ : Fin n ↦ B.{u}
  let pAct := (actSub p).ι ≫ p
  let π : K ⟶ P := Limits.Pi.map (fun _ : Fin n ↦ pAct)
  let a := π ≫ finConcatNerve n
  let z (i : Fin n) := Pi.π (fun _ : Fin n ↦ (actSub p : SSet.{u})) i ≫ (actSub p).ι
  let b (i : ULift.{u} (Fin n)) := (π ▷ Δ[1]) ≫ finProjNerve n i.down
  have h₀ (i : ULift.{u} (Fin n)) : ι₀ ≫ b i = a := by
    change (π ≫ ι₀) ≫ finProjNerve n i.down = π ≫ finConcatNerve n
    rw [Category.assoc, ι₀_finProjNerve]
  have h₁ (i : ULift.{u} (Fin n)) : ι₁ ≫ b i = z i.down ≫ p := by
    change (π ≫ ι₁) ≫ finProjNerve n i.down = (Pi.π _ i.down ≫ (actSub p).ι) ≫ p
    rw [Category.assoc, show ι₁ ≫ finProjNerve n i.down = Pi.π (fun _ : Fin n ↦ B.{u}) i.down
        from ι₁_finProjNerve n i.down, Category.assoc]
    exact Limits.Pi.map_π _ _
  obtain ⟨A, hA, hH⟩ := exists_cylinders_over_decompositions hp a
    (fun i : ULift.{u} (Fin n) ↦ z i.down) b h₀ h₁ (fun k ↦ by
      let q := π.app (op ⦋0⦌) k
      let M (i : Fin n) := ((Pi.π (fun _ : Fin n ↦ B.{u}) i).app _ q).obj 0
      refine ⟨finConcatObj M, (fun i ↦ M i.down), (fun i ↦ orderedBlockProjection M i.down),
        orderedBlockDecomposition M, finConcatNerve_vertex q, fun i ↦ ?_⟩
      change lift (SSet.const k) (𝟙 _) ≫ (π ▷ Δ[1]) ≫ finProjNerve n i.down = _
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact finProjNerve_slice q i.down)
  have hr : Subcomplex.range A ≤ actSub p := by
    rintro m _ ⟨x, rfl⟩ e
    let k := K.map e.op x
    have ha (i : Fin n) : active
        ((Pi.π (fun _ : Fin n ↦ B.{u}) i).app (op ⦋1⦌) (π.app (op ⦋1⦌) k)).hom := by
      let y := (Pi.π (fun _ : Fin n ↦ (actSub p : SSet.{u})) i).app (op ⦋1⦌) k
      have hy := (activeEdge_iff p
        (SSet.yonedaEquiv.symm ((actSub p).ι.app (op ⦋1⦌) y))).mp
          (show activeEdge p _ by
            change activeEdge p (SSet.yonedaEquiv.symm y.val)
            exact (by simpa only [activeEdge, active, op_id, Functor.map_id_apply] using y.property (𝟙 _)))
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hy
      have hπ : π ≫ Pi.π (fun _ : Fin n ↦ B.{u}) i =
          Pi.π (fun _ : Fin n ↦ (actSub p : SSet.{u})) i ≫ pAct := Limits.Pi.map_π _ _
      have hπ' := ConcreteCategory.congr_hom (NatTrans.congr_app hπ (op ⦋1⦌)) k
      change active ((π ≫ Pi.π (fun _ : Fin n ↦ B.{u}) i).app (op ⦋1⦌) k).hom
      rw [hπ']
      exact hy
    change activeEdge p _
    apply (activeEdge_iff p _).mpr
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← NatTrans.naturality_apply]
    change active ((A ≫ p).app (op ⦋1⦌) k).hom
    rw [hA]
    change active (finConcatMap (fun i ↦
      ((Pi.π (fun _ : Fin n ↦ B.{u}) i).app (op ⦋1⦌) (π.app (op ⦋1⦌) k)).hom))
    exact finConcatMap_active _ ha
  let F := Subcomplex.lift A hr
  have hF : F ≫ (actSub p).ι = A := Subcomplex.lift_ι _ _
  refine ⟨F, ?_, fun i ↦ ?_⟩
  · change F ≫ (actSub p).ι ≫ p = a
    rw [← Category.assoc, hF, hA]
  · obtain ⟨H, hH₀, hH₁, hHp, hHco⟩ := hH (ULift.up i)
    exact ⟨H, hH₀.trans hF.symm, hH₁, hHp, hHco⟩

end

end HigherAlgebra.Operad.StrictConcatenation
