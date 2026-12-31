module

public import HASpec.Ch04.S04.S02.I007
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter5.AdjointFunctorCategories.InitialRowPrism
import HigherToposTheory.Chapter5.FixedSourceComma
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

import LeanFormalizations.Quasicategories.TriangleSectionFamilies
-- The public section-space naturality lemma uses this equivalence's underlying definition.
import all HigherToposTheory.Chapter1.MappingSpaces

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory hiding nerveJoinIso simplicialJoinInr simplicialJoinBifunctor
open LeanFormalizations.Quasicategories (boundaryFirstVertex nerveJoinIso
  simplicialJoinInr simplicialJoinBifunctor)
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u
namespace HABook

/-- Exchange the time coordinate and the simplex parameter of a family of cylinders. -/
private def swapTime (K P : SSet.{u}) : K ⊗ (P ⊗ Δ[1]) ⟶ (K ⊗ Δ[1]) ⊗ P :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)

private def unswapTime (K P : SSet.{u}) : (K ⊗ Δ[1]) ⊗ P ⟶ K ⊗ (P ⊗ Δ[1]) :=
  lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _))

private theorem unswapTime_swapTime (K P : SSet.{u}) :
    unswapTime K P ≫ swapTime K P = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTime, unswapTime]
  · simp [swapTime, unswapTime]

private theorem swapTime_natural {K P R : SSet.{u}} (i : P ⟶ R) :
    K ◁ (i ▷ Δ[1]) ≫ swapTime K R = swapTime K P ≫ ((K ⊗ Δ[1]) ◁ i) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTime]
  · simp [swapTime]

private theorem swapTime_source (K P : SSet.{u}) :
    K ◁ (ι₀ : P ⟶ P ⊗ Δ[1]) ≫ swapTime K P = (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ P := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTime, SSet.comp_const, ι₀_snd]
  · simp [swapTime]

private theorem swapTime_vertical {K P : SSet.{u}} (x : K _⦋0⦌) (v : P _⦋0⦌) :
    lift (SSet.const x) (lift (SSet.const v) (𝟙 Δ[1])) ≫ swapTime K P =
      lift (lift (SSet.const x) (𝟙 Δ[1])) (SSet.const v) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTime]
  · simp [swapTime]

/-- Fill a positive-dimensional boundary of lifts using the coCartesian edge at its first vertex. -/
private theorem extendLiftBoundary {K C O : SSet.{u}} {q : C ⟶ O}
    (hq : IsCocartesianFibration q) (a : K ⟶ C) (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ O)
    (h : ι₀ ≫ b = a ≫ q) (n : ℕ)
    (F : (K ⊗ Δ[1]) ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (F₀ : (ι₀ ▷ (∂Δ[n + 1] : SSet.{u})) ≫ F = fst _ _ ≫ a)
    (Fq : F ≫ q = fst _ _ ≫ b)
    (Fc : ∀ x : K _⦋0⦌, IsCocartesianEdge q
      (lift (lift (SSet.const x) (𝟙 Δ[1])) (SSet.const (boundaryFirstVertex n)) ≫ F)) :
    ∃ G : (K ⊗ Δ[1]) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ C,
      (ι₀ ▷ (Δ[n + 1] : SSet.{u})) ≫ G = fst _ _ ≫ a ∧ G ≫ q = fst _ _ ≫ b ∧
        ((K ⊗ Δ[1]) ◁ (boundary (n + 1)).ι) ≫ G = F := by
  let P : SSet.{u} := Δ[n + 1]
  let R : SSet.{u} := ∂Δ[n + 1]
  let i : R ⟶ P := (boundary (n + 1)).ι
  let side := curry (swapTime K R ≫ F)
  let start := curry (fst K P ≫ a)
  let base := curry (swapTime K P ≫ fst _ _ ≫ b)
  let p := (ihom K).map q
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : InnerFibration p := inferInstance
  have hs : ι₀ ≫ side = i ≫ start := by
    dsimp only [side, start]
    rw [← curry_natural_left, ← curry_natural_left,
      ← Category.assoc, swapTime_source, F₀]
    rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have hsq : side ≫ p = i ▷ Δ[1] ≫ base := by
    dsimp only [side, base, p]
    rw [← curry_natural_right, ← curry_natural_left,
      Category.assoc, Fq, ← Category.assoc (K ◁ (i ▷ Δ[1])), swapTime_natural]
    rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have hb : ι₀ ≫ base = start ≫ p := by
    dsimp only [base, start, p]
    rw [← curry_natural_left, ← curry_natural_right,
      ← Category.assoc, swapTime_source, CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, h]
  obtain ⟨g, hgi, hg₀, hgq⟩ := exists_prismExtension side start base hs hsq hb fun top sq hside ↦ by
    let e := initialPrismVerticalEdge n ≫ top
    have hvert : initialPrismVerticalEdge.{u} n =
        lift (SSet.const (boundaryFirstVertex n)) (𝟙 Δ[1]) ≫ Subcomplex.unionProd.ι₂ _ _ := by
      apply (cancel_mono (initialPrism (n + 1)).ι).1
      rw [initialPrismVerticalEdge_ι]
      rfl
    have he : ∀ x : K _⦋0⦌, IsCocartesianEdge q (e ≫ evalAtVertex x C) := by
      intro x
      have heq : e = lift (SSet.const (boundaryFirstVertex n)) (𝟙 Δ[1]) ≫ side := by
        dsimp only [e]
        rw [hvert]
        exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hside)
      rw [heq, comp_evalAtVertex, uncurry_natural_left, ← Category.assoc,
        CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
      dsimp only [side]
      rw [uncurry_curry, ← Category.assoc, swapTime_vertical]
      exact Fc x
    exact (isPCocartesianEdge_iff_hasLift_initialPrism p e).1
      ((isPCocartesianEdge_iff_shared p e).2 ((isCocartesianEdge_iff_shared p e).1
        (AdjointFunctorCategories.isCocartesianEdge_ihom_of_pointwise hq e he))) n sq rfl
  refine ⟨unswapTime K P ≫ uncurry g, ?_, ?_, ?_⟩
  · have e := congrArg uncurry hg₀
    dsimp only [start] at e
    rw [uncurry_natural_left, uncurry_curry] at e
    have hr : (ι₀ ▷ P) ≫ unswapTime K P = K ◁ ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [unswapTime]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [unswapTime, ι₀_snd, SSet.comp_const]
    rw [← Category.assoc, hr, e]
  · have e := congrArg uncurry hgq
    dsimp only [p, base] at e
    rw [uncurry_natural_right, uncurry_curry] at e
    rw [Category.assoc, e, ← Category.assoc, unswapTime_swapTime, Category.id_comp]
  · have e := congrArg uncurry hgi
    dsimp only [side] at e
    rw [uncurry_natural_left, uncurry_curry] at e
    have hr : ((K ⊗ Δ[1]) ◁ i) ≫ unswapTime K P =
        unswapTime K R ≫ (K ◁ (i ▷ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [unswapTime]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [unswapTime]
    rw [← Category.assoc, hr, Category.assoc, e, ← Category.assoc, unswapTime_swapTime, Category.id_comp]


private noncomputable abbrev overFamily {B C O T : SSet.{u}} (b : B ⟶ O) (q : C ⟶ O)
    (v : T ⟶ overMappingSpace (Over.mk b) (Over.mk q)) : B ⊗ T ⟶ C :=
  (overMappingSpaceHomEquiv (Over.mk b) (Over.mk q) T v).val

private theorem overFamily_comp {B C O T P : SSet.{u}} (b : B ⟶ O) (q : C ⟶ O)
    (v : P ⟶ overMappingSpace (Over.mk b) (Over.mk q)) (i : T ⟶ P) :
    overFamily b q (i ≫ v) = (B ◁ i) ≫ overFamily b q v :=
  LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter q b v i

private theorem overFamily_vertex {B C O T : SSet.{u}} (b : B ⟶ O) (q : C ⟶ O)
    (v : T ⟶ overMappingSpace (Over.mk b) (Over.mk q)) (x : T _⦋0⦌) :
    lift (𝟙 B) (SSet.const x) ≫ overFamily b q v =
      (overMappingSpaceVertexEquiv _ _ (v.app _ x)).left := by
  let c : (Δ[0] : SSet.{u}) ⟶ T := SSet.const x
  let j : B ⟶ B ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B)
  let V := overMappingSpaceVertexEquiv (Over.mk b) (Over.mk q) (v.app _ x)
  have eq₁ : c ≫ v = SSet.yonedaEquiv.symm ((overMappingSpaceVertexEquiv _ _).symm V) := by
    rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have eq₂ : j ≫ (B ◁ c) = lift (𝟙 B) (SSet.const x) := by
    simp [j, c, CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const]
  have eq₃ := overMappingSpaceVertexEquiv_symm_apply (Over.mk b) (Over.mk q) V
  change overFamily b q _ = _ at eq₃
  rw [← eq₂, Category.assoc, ← overFamily_comp, eq₁, eq₃]
  change lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ fst B Δ[0] ≫ V.left = V.left
  rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem liftSpace_weaklyContractible {K C O : SSet.{u}} {q : C ⟶ O}
    (hq : IsCocartesianFibration q) (a : K ⟶ C) (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ O)
    (h : ι₀ ≫ b = a ≫ q)
    (ev : overMappingSpace (Over.mk b) (Over.mk q) ⟶
      overMappingSpace (Over.mk (a ≫ q)) (Over.mk q))
    (hev : overFamily (a ≫ q) q ev = ι₀ ▷ _ ≫ overFamily b q (𝟙 _))
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (hH₀ : ι₀ ≫ H = a) (hHq : H ≫ q = b)
    (hHc : ∀ x : K _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) :
    let v := (overMappingSpaceVertexEquiv (Over.mk (a ≫ q)) (Over.mk q)).symm (Over.homMk a rfl)
    let Fib := pullback ev (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)
    let Q : ObjectProperty Fib.HomotopyCategory := fun t ↦
      let F := (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk q)
        ((pullback.fst ev (SSet.const v)).app (op ⦋0⦌) (HomotopyCategory.objEquiv t))).left
      ι₀ ≫ F = a ∧ F ≫ q = b ∧
        ∀ x : K _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫ F)
    LeanFormalizations.Quasicategories.IsWeaklyContractible (fullSubcategory Fib Q : SSet.{u}) := by
  intro v Fib Q
  let B := K ⊗ (Δ[1] : SSet.{u})
  let pt : (Δ[0] : SSet.{u}) ⟶ overMappingSpace (Over.mk (a ≫ q)) (Over.mk q) := SSet.const v
  let π : Fib ⟶ _ := pullback.fst ev pt
  let L : SSet.{u} := fullSubcategory Fib Q
  let j : L ⟶ Fib := (fullSubcategory Fib Q).ι
  have ht (T : SSet.{u}) : overFamily (a ≫ q) q (stdSimplex.isTerminalObj₀.from T ≫ pt) =
      fst _ _ ≫ a := by
    have hpt : pt = SSet.yonedaEquiv.symm v := (SSet.yonedaEquiv_symm_zero _).symm
    have e := overMappingSpaceVertexEquiv_symm_apply (Over.mk (a ≫ q)) (Over.mk q)
      (Over.homMk a rfl)
    change overFamily (a ≫ q) q (SSet.yonedaEquiv.symm v) = fst _ _ ≫ a at e
    rw [overFamily_comp, hpt, e, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have he {T : SSet.{u}} (w : T ⟶ overMappingSpace (Over.mk b) (Over.mk q)) :
      overFamily (a ≫ q) q (w ≫ ev) = (ι₀ ▷ T) ≫ overFamily b q w := by
    rw [overFamily_comp, hev, ← Category.assoc,
      whisker_exchange ι₀ w, Category.assoc, ← overFamily_comp, Category.comp_id]
  have make {T : SSet.{u}} (G : B ⊗ T ⟶ C) (Gq : G ≫ q = fst _ _ ≫ b)
      (G₀ : (ι₀ ▷ T) ≫ G = fst _ _ ≫ a)
      (Gc : ∀ t : T _⦋0⦌, ∀ x : K _⦋0⦌, IsCocartesianEdge q
        (lift (lift (SSet.const x) (𝟙 Δ[1])) (SSet.const t) ≫ G)) :
      ∃ g : T ⟶ L, overFamily b q (g ≫ j ≫ π) = G := by
    let eq := overMappingSpaceHomEquiv (Over.mk b) (Over.mk q) T
    let w := eq.symm ⟨G, Gq⟩
    have hw : overFamily b q w = G := congrArg Subtype.val (eq.apply_symm_apply _)
    have hwe : w ≫ ev = stdSimplex.isTerminalObj₀.from T ≫ pt := by
      apply (overMappingSpaceHomEquiv (Over.mk (a ≫ q)) (Over.mk q) T).injective
      apply Subtype.ext
      change overFamily (a ≫ q) q (w ≫ ev) = overFamily (a ≫ q) q (_ ≫ pt)
      rw [he, hw, G₀, ht]
    let g := pullback.lift w (stdSimplex.isTerminalObj₀.from T) hwe
    have hg : g ≫ π = w := pullback.lift_fst _ _ _
    have hverts : ∀ t : T _⦋0⦌, Q (HomotopyCategory.mk (g.app _ t)) := by
      intro t
      have hv : (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk q)
          ((g ≫ π).app _ t)).left = lift (𝟙 B) (SSet.const t) ≫ G := by
        rw [hg, ← overFamily_vertex, hw]
      change (let F := (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk q)
        ((g ≫ π).app _ t)).left; ι₀ ≫ F = a ∧ F ≫ q = b ∧
          ∀ x : K _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫ F))
      rw [hv]
      refine ⟨?_, ?_, fun x ↦ ?_⟩
      · have e : ι₀ ≫ lift (𝟙 B) (SSet.const t) =
            lift (𝟙 K) (SSet.const t) ≫ (ι₀ ▷ T) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id,
              Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
          · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const,
              Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.lift_snd]
        rw [← Category.assoc, e, Category.assoc, G₀,
          CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      · rw [Category.assoc, Gq]
        change lift (𝟙 B) (SSet.const t) ≫ fst B T ≫ b = b
        rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
        exact Gc t x
    refine ⟨Subcomplex.lift g (range_le_fullSubcategory_of_vertices Q g hverts), ?_⟩
    rw [← Category.assoc, Subcomplex.lift_ι, hg, hw]
  have htriv : trivialKanFibrations (terminal.from L) := by
    apply (trivialKanFibrations_iff _).2
    intro n
    constructor
    intro f g sq
    cases n with
    | zero =>
      obtain ⟨w, _⟩ := make (fst (K ⊗ Δ[1]) (Δ[0] : SSet.{u}) ≫ H)
        (by rw [Category.assoc, hHq])
        (by rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hH₀])
        (fun t x ↦ by rw [CartesianMonoidalCategory.lift_fst_assoc]; exact hHc x)
      have hf : (boundary 0).ι ≫ w = f := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        have empty : (boundary.{u} 0).obj d = ∅ :=
          congrArg (fun S : (Δ[0] : SSet.{u}).Subcomplex ↦ S.obj d) boundary_zero
        have hx : x.val ∈ (∅ : Set ((Δ[0] : SSet.{u}).obj d)) := by
          simpa only [← empty] using x.property
        exact False.elim hx
      exact ⟨⟨w, hf, terminal.hom_ext _ _⟩⟩
    | succ n =>
      -- Every vertex of a positive-dimensional simplex is already in its boundary.
      let F := overFamily b q (f ≫ j ≫ π)
      have Fq : F ≫ q = fst _ _ ≫ b :=
        (overMappingSpaceHomEquiv (Over.mk b) (Over.mk q) _ (f ≫ j ≫ π)).property
      have F₀ : (ι₀ ▷ _) ≫ F = fst _ _ ≫ a := by
        rw [← he, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
          ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
            ((f ≫ j) ≫ pullback.snd ev pt) (stdSimplex.isTerminalObj₀.from _), ht]
      have Fc (t : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) (x : K _⦋0⦌) :
          IsCocartesianEdge q (lift (lift (SSet.const x) (𝟙 Δ[1])) (SSet.const t) ≫ F) := by
        have hh := (mem_fullSubcategory_obj_zero Q _).1 (f.app _ t).property
        change Q (HomotopyCategory.mk ((f ≫ j).app _ t)) at hh
        have hh' : IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫
            (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk q) ((f ≫ j ≫ π).app _ t)).left) :=
          hh.2.2 x
        rw [← overFamily_vertex] at hh'
        simpa only [F, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
          CartesianMonoidalCategory.lift_fst, Category.comp_id, SSet.comp_const] using hh'
      obtain ⟨G, G₀, Gq, Gi⟩ := extendLiftBoundary hq a b h n F F₀ Fq (Fc (boundaryFirstVertex n))
      obtain ⟨w, hw⟩ := make G Gq G₀ fun t x ↦ by
        let v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨t, by
          rw [boundary_obj_eq_univ 0 (n + 1)]
          trivial⟩
        have e : lift (lift (SSet.const x) (𝟙 Δ[1])) (SSet.const v) ≫ (B ◁ (boundary (n+1)).ι) =
            lift (lift (SSet.const x) (𝟙 Δ[1])) (SSet.const t) := by
          rw [CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
          rfl
        rw [← e, Category.assoc, Gi]
        exact Fc v x
      refine ⟨⟨w, ?_, terminal.hom_ext _ _⟩⟩
      apply (cancel_mono j).1
      apply pullback.hom_ext
      · apply (overMappingSpaceHomEquiv (Over.mk b) (Over.mk q) _).injective
        apply Subtype.ext
        change overFamily b q (((boundary (n + 1)).ι ≫ w ≫ j) ≫ π) = F
        rw [Category.assoc, Category.assoc, overFamily_comp, hw, Gi]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  let : L.KanComplex := by
    change Fibration (terminal.from L)
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro A B i hi
    exact htriv i (SSet.modelCategoryQuillen.J_le_monomorphisms i hi)
  exact (LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms L).2 htriv

set_option maxHeartbeats 2000000 in
/-- Higher Algebra, Construction 4.4.2.7. The coCartesian lift of the bar transformation
lands at time one in the fiber over the bimodule color and has a weakly contractible space
of choices. -/
theorem twoSidedBarConstruction : HASpec.twoSidedBarConstruction.{u} := by
  unfold HASpec.twoSidedBarConstruction
  intros
  rename_i Tens tensCategory eObj eHom hid hcomp tensProjFin tensProjDelta tens tensToFin
    deltaOpU tensToDelta d1Edge tensSucc tensSuccToTens tensSuccToDelta1 tensSuccToFin
    delta1Vertex tensFiber tensFiberIncl isTensSuccInert isGenOperadMapToOperad tensOneVertex
    nerveProdIso star coneF coneProj homEq isBarU isBarUPlus O C hO hC r q hOp hq hCp
    f F₀ hF₀q hf hF₀ U UPlus hU hUPlus β mVertex Cm isBarLift overH overU ι₀Cone
    ev₀ uF₀Vert fiberH liftSpace
  have hbase : ι₀ ≫ (β ≫ f) = (U ≫ F₀) ≫ q := by
    rw [← Category.assoc, ι₀Cone, Category.assoc, Category.assoc, hF₀q]
  obtain ⟨H, hH₀, hHq, hHc⟩ : ∃ H, isBarLift H := by
    let σ : (Δ[1] : SSet.{u}) ⊗ deltaOpU ≅ deltaOpU ⊗ (Δ[1] : SSet.{u}) :=
      β_ Δ[1] deltaOpU
    have h₀ : lift (stdSimplex.isTerminalObj₀.from deltaOpU ≫ stdSimplex.δ (1 : Fin 2))
        (𝟙 deltaOpU) ≫ σ.hom = ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [σ]
      · simp [σ, stdSimplex.δ_one_eq_const, SSet.comp_const, ι₀_snd]
    have w : (U ≫ F₀) ≫ q = lift (stdSimplex.isTerminalObj₀.from deltaOpU ≫
        stdSimplex.δ (1 : Fin 2)) (𝟙 deltaOpU) ≫ σ.hom ≫ β ≫ f := by
      rw [← Category.assoc, h₀, hbase]
    obtain ⟨H, hH₀, hHq, hH⟩ :=
      MarkedSSet.exists_cocartesian_lift_leftCylinder hq (U ≫ F₀) (σ.hom ≫ β ≫ f) w
    refine ⟨σ.inv ≫ H, ?_, ?_, fun x ↦ ?_⟩
    · rw [← h₀, Category.assoc, Iso.hom_inv_id_assoc, hH₀]
    · rw [Category.assoc, hHq, Iso.inv_hom_id_assoc]
    · convert hH x using 1
      rw [← Category.assoc]
      congr 1
  constructor
  · have hcone : ι₁ ≫ coneProj =
        stdSimplex.isTerminalObj₀.from deltaOpU ≫ simplicialJoinInr deltaOpU (Δ[0] : SSet.{u}) := by
      let terminalFunctor : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ ULift.{u} (Fin 1) :=
        (Functor.const _).obj star
      let inr := Join.inclRight (AsSmall.{u} SimplexCategoryᵒᵖ) (ULift.{u} (Fin 1))
      have hstep : ι₁ ≫ (𝟙 deltaOpU ⊗ₘ (stdSimplex.isoNerve.{u} 1).hom) ≫
          (nerveProdIso _ _).inv ≫ nerveMap coneF = nerveMap terminalFunctor ≫ nerveMap inr := by
        ext d x
        refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
        exact ((Join.inclRightFullyFaithful (AsSmall.{u} SimplexCategoryᵒᵖ)
          (ULift.{u} (Fin 1))).homEquiv (X := star) (Y := star)).symm.injective
            (Subsingleton.elim _ _)
      have hinr : nerveMap inr ≫ (nerveJoinIso _ _).hom =
          simplicialJoinInr deltaOpU (nerve (ULift.{u} (Fin 1))) := by
        rw [← LeanFormalizations.Quasicategories.nerveJoinIso_inr, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      have hnatural :
          simplicialJoinInr deltaOpU (nerve (ULift.{u} (Fin 1))) ≫
              simplicialJoinBifunctor.map (𝟙 deltaOpU ×ₘ (stdSimplex.isoNerve.{u} 0).inv) =
            (stdSimplex.isoNerve.{u} 0).inv ≫ simplicialJoinInr deltaOpU (Δ[0] : SSet.{u}) :=
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality _ _
      dsimp only [coneProj]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      rw [show (((ι₁ ≫ (𝟙 deltaOpU ⊗ₘ (stdSimplex.isoNerve.{u} 1).hom)) ≫
          (nerveProdIso _ _).inv) ≫ nerveMap coneF) = nerveMap terminalFunctor ≫ nerveMap inr from
        by simpa only [Category.assoc] using hstep]
      rw [Category.assoc (nerveMap terminalFunctor), hinr, Category.assoc, hnatural,
        ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (nerveMap terminalFunctor ≫ (stdSimplex.isoNerve.{u} 0).inv) _]
    have htarget : (ι₁ ≫ H) ≫ q = SSet.const mVertex := by
      calc
        (ι₁ ≫ H) ≫ q = (ι₁ ≫ coneProj) ≫ UPlus ≫ f := by
          simp only [Category.assoc, hHq, show β = coneProj ≫ UPlus from rfl]
        _ = stdSimplex.isTerminalObj₀.from deltaOpU ≫
            (simplicialJoinInr deltaOpU (Δ[0] : SSet.{u}) ≫ UPlus) ≫ f := by
          rw [hcone]
          simp only [Category.assoc]
        _ = SSet.const mVertex := by
          rw [hUPlus.2.1, SSet.const_comp, SSet.comp_const]
    refine ⟨H, pullback.lift (ι₁ ≫ H) (stdSimplex.isTerminalObj₀.from _) ?_,
      ⟨hH₀, hHq, hHc⟩, pullback.lift_fst _ _ _⟩
    rwa [SSet.comp_const]
  · refine liftSpace_weaklyContractible hq (U ≫ F₀) (β ≫ f) hbase ev₀ ?_ H hH₀ hHq hHc
    change (overMappingSpaceHomEquiv (Over.mk (U ≫ F₀ ≫ q)) (Over.mk q) overH ev₀).val =
      (ι₀ ▷ overH) ≫ overFamily (β ≫ f) q (𝟙 overH)
    exact congrArg Subtype.val
      ((overMappingSpaceHomEquiv (Over.mk (U ≫ F₀ ≫ q)) (Over.mk q) overH).apply_symm_apply _)

end HABook
