module

public import HigherAlgebra.Operad.Approximation
public import HigherAlgebra.Operad.InertFactorizations
public import HigherAlgebra.Operad.Tuples
import HigherAlgebra.FactorizationSystems.FinalFactorization
import HigherAlgebra.Fibrations.RightFibrationCriteria
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Operad.TupleFibers
import HigherAlgebra.Quasicategory.KanFiberRestriction
import HigherAlgebra.Quasicategory.OvercategoryBaseChange
import HigherAlgebra.Quasicategory.OvercategoryPullback
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Active Cartesian lifts for approximations with Kan unary fibers

Let `p : O ⟶ N(Fin∗)` be an ∞-operad with Kan unary fiber, and let `g : D ⟶ O` be a categorical
fibration with compatible inert lifts and Kan arity fibers over `N(Fin∗)`. We show that if `g`
satisfies the tuple equivalence criterion (`Tuples.IsTupleEquivalence p g`), then every active
arrow in `O` with target `g d` admits a `g`-Cartesian lift ending at `d`
(`hasActiveCartesianLifts_of_tupleEquivalence`).

We also record that a categorical equivalence over `N(Fin∗)` from an ∞-operad with Kan unary fiber
to a categorical fibration transfers the Kan property to every arity fiber
(`kanComplex_nerveFiber_of_equivalence`).
-/

open CategoryTheory Limits Opposite SSet HigherAlgebra HigherToposTheory
open HigherAlgebra.Operad HigherAlgebra.Operad.Tuples HigherAlgebra.Quasicategory
open HigherAlgebra.Fibrations HigherAlgebra.FactorizationSystems
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Operad

/-- A categorical equivalence over `N(Fin∗)` from an ∞-operad with Kan unary fiber
to a categorical fibration transfers the Kan property to every arity fiber. -/
public theorem kanComplex_nerveFiber_of_equivalence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {q : C ⟶ FinitePointed.nerve.{u}} {r : D ⟶ FinitePointed.nerve.{u}}
    (i : C ⟶ D) (w : i ≫ r = q)
    (hq : IsInfinityOperad q) (huq : (nerveFiber q (FinitePointed.obj 1)).KanComplex)
    (hi : categoricalEquivalences i) (hr : categoricalFibrations r)
    (N : FinitePointed.{u}) :
    (nerveFiber r N).KanComplex := by
  have hfq : categoricalFibrations q := hq.categoricalFibrations
  have heq : categoricalEquivalences
      (baseChangeMap w (SSet.const (ComposableArrows.mk₀ N) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})) :=
    categoricalEquivalences_baseChangeMap w hfq hr hi _
  have hC : (nerveFiber q N).KanComplex := hq.kanComplex_nerveFiber huq N
  have : InnerFibration (pullback.snd r (SSet.const (ComposableArrows.mk₀ N) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})) := by
    have : InnerFibration r := ((quasicategoryIsofibrations_iff r).1
      (categoricalFibrations_le_quasicategoryIsofibrations r hr)).1
    exact ⟨innerFibrations.pullback_snd r _ InnerFibration.mem⟩
  have : (nerveFiber r N).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd r _)
  exact (SSet.kanComplex_iff_of_categoricalEquivalences heq).1 hC

private theorem kanComplex_overcategoryPullback_of_kanArityFibers
    {D : SSet.{u}} {r : D ⟶ FinitePointed.nerve.{u}}
    (hr : categoricalFibrations r)
    (hfib : ∀ N : FinitePointed.{u}, (nerveFiber r N).KanComplex)
    {I K : SSet.{u}} [K.KanComplex]
    {d : I ⟶ D} {d' : I ⟶ FinitePointed.nerve.{u}} (w : d ≫ r = d')
    (t : K ⟶ simplicialOvercategory d') :
    (pullback (overcategoryMap w) t).KanComplex := by
  subst d'
  rw [overcategoryMap_eq_postcomp]
  refine kanComplex_overcategoryPullback_of_kanFibers hr (fun s ↦ ?_) d t
  obtain ⟨N, rfl⟩ := ComposableArrows.mk₀_surjective s
  exact hfib N

private theorem trivialKanFibrations_of_kan_categoricalFibration_weakEquiv
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y}
    (hf : categoricalFibrations f) (hw : simplicialGeometricWeakEquivalences f) :
    trivialKanFibrations f := by
  have he : categoricalEquivalences f :=
    (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_kanComplex_and_isIso f).2
      ⟨inferInstance,
        (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hw⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨hf, he⟩

private theorem rightEndpoint :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (HigherToposTheory.simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem leftEndpoint :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (HigherToposTheory.simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem joinStdIso_inv_eq :
    (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
  let j := HigherToposTheory.simplicialJoinStdIso.{u} 0 0
  let k := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let e : (Δ[1] : SSet.{u}) ≅ Δ[1] := j.symm ≪≫ k
  let ff := SSet.stdSimplex.fullyFaithful.{u}
  have h := SimplexCategory.eq_id_of_isIso (ff.preimageIso e).hom
  have he : e.hom = 𝟙 _ := by
    rw [← ff.map_preimage e.hom]
    change SSet.stdSimplex.map (ff.preimageIso e).hom = _
    rw [h, CategoryTheory.Functor.map_id]
  apply (cancel_mono k.hom).mp
  exact he.trans k.inv_hom_id.symm

private noncomputable def edgeToOverVertex {X : SSet.{u}} {x : X _⦋0⦌}
    (α : (Δ[1] : SSet.{u}) ⟶ X) (hα : stdSimplex.δ (0 : Fin 2) ≫ α = SSet.const x) :
    (Tuples.sliceAt x) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).symm
    ⟨(HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ α, by
      rw [← Category.assoc, rightEndpoint]
      exact hα⟩

private def IsActiveEdge {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
    (α : (Δ[1] : SSet.{u}) ⟶ O) : Prop :=
  ∃ (M N : FinitePointed.{u}) (β : M ⟶ N),
    α ≫ p = nerveEdge β ∧ β.toFun ⁻¹' {none} = {none}

private theorem exists_active_lift {D O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (g : D ⟶ O)
    (hp : IsInfinityOperad p) (hup : (nerveFiber p (FinitePointed.obj 1)).KanComplex)
    (hg : categoricalFibrations g)
    (hfibD : ∀ N : FinitePointed.{u}, (nerveFiber (g ≫ p) N).KanComplex)
    (d : D _⦋0⦌) (α : (Δ[1] : SSet.{u}) ⟶ O)
    (hαt : stdSimplex.δ (0 : Fin 2) ≫ α = SSet.const (g.app (op ⦋0⦌) d))
    (hαact : IsActiveEdge p α)
    (hcomp : ∀ a : (Tuples.sliceAt ((g ≫ p).app (op ⦋0⦌) d)) _⦋0⦌,
      Tuples.isActiveVertex a →
      simplicialGeometricWeakEquivalences
        (Tuples.comparison p g d (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _))) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ D,
      stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const d ∧ e ≫ g = α := by
  let x := g.app (op ⦋0⦌) d
  let aO : (Tuples.sliceAt x) _⦋0⦌ := edgeToOverVertex α hαt
  have haO_val : (simplicialOvercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ O) aO).val =
      (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ α :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  let aB : (Tuples.sliceAt ((g ≫ p).app (op ⦋0⦌) d)) _⦋0⦌ :=
    (Tuples.onSlice p x).app (op ⦋0⦌) aO
  have haB_act : Tuples.isActiveVertex aB := by
    have hval : (simplicialOvercategoryVertexEquiv
        (SSet.const ((g ≫ p).app (op ⦋0⦌) d) : (Δ[0] : SSet.{u}) ⟶ _) aB).val =
        (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ α ≫ p := by
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        show SSet.yonedaEquiv.symm aO ≫ Tuples.onSlice p x =
          SSet.yonedaEquiv.symm aO ≫ overcategoryMap (SSet.const_comp x p) from rfl,
        overcategoryMap_extension, ← simplicialOvercategoryVertexEquiv_apply_val, haO_val,
        Category.assoc]
    have heq : (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv ≫
        (simplicialOvercategoryVertexEquiv
          (SSet.const ((g ≫ p).app (op ⦋0⦌) d) : (Δ[0] : SSet.{u}) ⟶ _) aB).val = α ≫ p := by
      rw [hval, Iso.inv_hom_id_assoc]
    unfold Tuples.isActiveVertex
    rw [← joinStdIso_inv_eq]
    erw [heq]
    exact hαact
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hKsrc : (pullback (Tuples.onSlice g d ≫ Tuples.onSlice p x)
      (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)).KanComplex :=
    kanComplex_overcategoryPullback_of_kanArityFibers
      (categoricalFibrations.comp_mem _ _ hg hp.categoricalFibrations) hfibD
      (SSet.const_comp d (g ≫ p)) (SSet.const aB)
  have hKtgt : (pullback (Tuples.onSlice p x)
      (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)).KanComplex :=
    kanComplex_overcategoryPullback_of_kanArityFibers hp.categoricalFibrations
      (fun N ↦ hp.kanComplex_nerveFiber hup N) (SSet.const_comp x p) (SSet.const aB)
  have hθfib : categoricalFibrations
      (Tuples.comparison p g d (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)) :=
    categoricalFibrations_restrictOvercategoryMap (SSet.const_comp d g) (SSet.const_comp x p) hg _
  have hθtriv : trivialKanFibrations
      (Tuples.comparison p g d (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)) :=
    trivialKanFibrations_of_kan_categoricalFibration_weakEquiv hθfib (hcomp aB haB_act)
  obtain ⟨sec, hsec⟩ := exists_section_of_trivialKanFibrations hθtriv
  let yT : (pullback (Tuples.onSlice p x) (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const aO) (𝟙 (Δ[0] : SSet.{u})) (by
      rw [Category.id_comp, SSet.const_comp]))
  let yS := sec.app (op ⦋0⦌) yT
  have hyS : (Tuples.comparison p g d (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋0⦌) yS =
      yT :=
    congrFun (congrArg (fun m ↦ m.hom) (NatTrans.congr_app hsec (op ⦋0⦌))) yT
  let uD : (Tuples.sliceAt d) _⦋0⦌ :=
    (pullback.fst (Tuples.onSlice g d ≫ Tuples.onSlice p x)
      (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋0⦌) yS
  let e : (Δ[1] : SSet.{u}) ⟶ D :=
    (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) uD).val
  refine ⟨e, ?_, ?_⟩
  · dsimp only [e]
    rw [← Category.assoc,
      show stdSimplex.δ (0 : Fin 2) ≫
        (HigherToposTheory.simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] from
        (Iso.comp_inv_eq _).2 rightEndpoint.symm]
    exact (simplicialOvercategoryVertexEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) uD).property
  · have huDg : (Tuples.onSlice g d).app (op ⦋0⦌) uD = aO := by
      have h1 : (pullback.fst (Tuples.onSlice p x) (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)).app
          (op ⦋0⦌) yT = aO := by
        dsimp only [yT]
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
      have h2 : Tuples.comparison p g d (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _) ≫
          pullback.fst (Tuples.onSlice p x) (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _) =
          pullback.fst (Tuples.onSlice g d ≫ Tuples.onSlice p x)
            (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _) ≫ Tuples.onSlice g d :=
        pullback.lift_fst _ _ _
      have h3 := congrFun (congrArg (fun m ↦ m.hom) (NatTrans.congr_app h2 (op ⦋0⦌))) yS
      dsimp only [NatTrans.comp_app, types_comp_apply] at h3
      exact h3.symm.trans ((congrArg _ hyS).trans h1)
    have hval : (simplicialOvercategoryVertexEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) uD).val ≫
        g = (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ α := by
      rw [← haO_val, ← huDg, simplicialOvercategoryVertexEquiv_apply_val,
        simplicialOvercategoryVertexEquiv_apply_val]
      have hcomp' : SSet.yonedaEquiv.symm ((Tuples.onSlice g d).app (op ⦋0⦌) uD) =
          SSet.yonedaEquiv.symm uD ≫ overcategoryMap (SSet.const_comp d g) :=
        (SSet.yonedaEquiv_symm_comp uD (Tuples.onSlice g d)).symm
      rw [hcomp', overcategoryMap_extension]
    dsimp only [e]
    rw [Category.assoc, hval, Iso.inv_hom_id_assoc]

private theorem activeEdgeOfMk {M N : FinitePointed.{u}} {f : M ⟶ N}
    {e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    (he : SSet.yonedaEquiv e = ComposableArrows.mk₁ f)
    (h : ∃ (A B : FinitePointed.{u}) (g : A ⟶ B), e = nerveEdge g ∧ g.toFun ⁻¹' {none} = {none}) :
    f.toFun ⁻¹' {none} = {none} := by
  obtain ⟨A, B, g, rfl, hg⟩ := h
  erw [nerveEdge, Equiv.apply_symm_apply] at he
  have h' : Arrow.mk g = Arrow.mk f := ComposableArrows.arrowEquiv.symm.injective he
  cases h'
  exact hg

private theorem activeTriangle {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
    (σ : (Δ[2] : SSet.{u}) ⟶ O)
    (h₂ : IsActiveEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (h₀ : IsActiveEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsActiveEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  obtain ⟨M, N, U, f₁, f₂, h⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv (σ ≫ p))
  have hf₁ : f₁.toFun ⁻¹' {none} = {none} := by
    refine activeEdgeOfMk ?_ h₂
    rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, h, CategoryTheory.nerve.δ₂_mk₂_eq]
  have hf₂ : f₂.toFun ⁻¹' {none} = {none} := by
    refine activeEdgeOfMk ?_ h₀
    rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, h, CategoryTheory.nerve.δ₀_mk₂_eq]
  refine ⟨M, U, f₁ ≫ f₂, ?_, FinitePointed.active_comp M N U f₁ f₂ hf₁ hf₂⟩
  apply SSet.yonedaEquiv.injective
  rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, h, CategoryTheory.nerve.δ₁_mk₂_eq]
  erw [nerveEdge, Equiv.apply_symm_apply]

private theorem joinFaceRight (i : Fin 2) :
    simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom
      (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫
      (HigherToposTheory.simplicialJoinStdIso 0 1).hom =
    (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.succ := by
  have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [CategoryTheory.Functor.map_id] at h
  refine h.trans ?_
  congr 2
  ext j
  fin_cases i <;> fin_cases j <;> rfl

private theorem joinRightEdge :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫
      (HigherToposTheory.simplicialJoinStdIso 0 1).hom = stdSimplex.δ (0 : Fin 3) := by
  rw [simplicialJoinStdIso_inr]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem overVertexEdge_restrict {O : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ O)
    (i : Fin 2) (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory e) :
    (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryHomEquiv (stdSimplex.δ i ≫ e) Δ[0]
          (v ≫ simplicialOvercategoryRestrict (p := e) (r := stdSimplex.δ i ≫ e)
            (stdSimplex.δ i) rfl)).val =
      stdSimplex.δ i.succ ≫ (HigherToposTheory.simplicialJoinStdIso 0 1).inv ≫
        (simplicialOvercategoryHomEquiv e Δ[0] v).val := by
  rw [simplicialOvercategoryHomEquiv_restrict]
  apply (cancel_epi (HigherToposTheory.simplicialJoinStdIso 0 0).hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← joinFaceRight i, Category.assoc,
    Iso.hom_inv_id_assoc]

private theorem isActiveEdge_restrict_zero {O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ O) (he : IsActiveEdge p e)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory e)
    (hv₁ : IsActiveEdge p ((HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) Δ[0]
        (v ≫ simplicialOvercategoryRestrict (p := e) (r := stdSimplex.δ (1 : Fin 2) ≫ e)
          (stdSimplex.δ (1 : Fin 2)) rfl)).val)) :
    IsActiveEdge p ((HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) Δ[0]
        (v ≫ simplicialOvercategoryRestrict (p := e) (r := stdSimplex.δ (0 : Fin 2) ≫ e)
          (stdSimplex.δ (0 : Fin 2)) rfl)).val) := by
  let σ : (Δ[2] : SSet.{u}) ⟶ O :=
    (HigherToposTheory.simplicialJoinStdIso 0 1).inv ≫ (simplicialOvercategoryHomEquiv e Δ[0] v).val
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = e := by
    dsimp only [σ]
    rw [← joinRightEdge, Category.assoc, Iso.hom_inv_id_assoc]
    exact (simplicialOvercategoryHomEquiv e Δ[0] v).property
  rw [overVertexEdge_restrict e 0 v]
  rw [overVertexEdge_restrict e 1 v] at hv₁
  exact activeTriangle p σ hv₁ (h₀.symm ▸ he)

private theorem isInertEdge_const {O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (x : O _⦋0⦌) :
    IsInertEdge p (SSet.const x : (Δ[1] : SSet.{u}) ⟶ O) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) x)
  refine ⟨⟨M, M, 𝟙 M, ?_, fun i ↦ ⟨some i, rfl, fun y hy ↦ hy⟩⟩,
    (isCocartesianEdge_iff_shared p _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const p x)⟩
  rw [SSet.const_comp, hM]
  exact (SSet.yonedaEquiv.symm_apply_eq.2 (CategoryTheory.nerve.σ₀_mk₀_eq M).symm).symm

private theorem isInertEdge_precomp_interval {O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (e : (Δ[1] : SSet.{u}) ⟶ O)
    (he : IsInertEdge p e) (a : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    IsInertEdge p (a ≫ e) := by
  let f : Fin 2 →o Fin 2 := stdSimplex.asOrderHom (SSet.yonedaEquiv a)
  have hf0 : f 0 = 0 ∨ f 0 = 1 := by omega
  have hf1 : f 1 = 0 ∨ f 1 = 1 := by omega
  have hconst (v : Fin 2) (h0 : f 0 = v) (h1 : f 1 = v) :
      a = SSet.const (stdSimplex.obj₀Equiv.symm v) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j
    · exact h0
    · exact h1
  rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1
  · rw [hconst 0 h0 h1, SSet.const_comp]
    exact isInertEdge_const p _
  · have ha : a = 𝟙 Δ[1] := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro j
      fin_cases j
      · exact h0
      · exact h1
    rw [ha, Category.id_comp]
    exact he
  · have hle := f.monotone (show (0 : Fin 2) ≤ 1 by decide)
    rw [h0, h1] at hle
    exact absurd hle (by decide)
  · rw [hconst 1 h0 h1, SSet.const_comp]
    exact isInertEdge_const p _

/-- Strict fiber of the slice map at an active arrow into `g d` is a contractible Kan complex. -/
private theorem trivialKanFibrations_active_sliceFiber {D O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (g : D ⟶ O)
    (hp : IsInfinityOperad p) (hup : (nerveFiber p (FinitePointed.obj 1)).KanComplex)
    (hg : categoricalFibrations g)
    (hfibD : ∀ N : FinitePointed.{u}, (nerveFiber (g ≫ p) N).KanComplex)
    (hcomp : ∀ (c : D _⦋0⦌) (a : (Tuples.sliceAt ((g ≫ p).app (op ⦋0⦌) c)) _⦋0⦌),
      Tuples.isActiveVertex a →
      simplicialGeometricWeakEquivalences
        (Tuples.comparison p g c (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)))
    (d : (Δ[0] : SSet.{u}) ⟶ D) {y : (Δ[0] : SSet.{u}) ⟶ O} (w : d ≫ g = y)
    (aO : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory y)
    (haO : IsActiveEdge p ((HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryHomEquiv y Δ[0] aO).val)) :
    trivialKanFibrations (pullback.snd (overcategoryMap w) aO) := by
  obtain ⟨c, rfl⟩ : ∃ c, d = SSet.const c :=
    ⟨SSet.yonedaEquiv d, ((SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)).symm⟩
  obtain rfl : y = SSet.const (g.app (op ⦋0⦌) c) := w.symm.trans (SSet.const_comp c g)
  let x := g.app (op ⦋0⦌) c
  let aB : (Tuples.sliceAt ((g ≫ p).app (op ⦋0⦌) c)) _⦋0⦌ :=
    SSet.yonedaEquiv (aO ≫ Tuples.onSlice p x)
  have haB_const : SSet.const aB = aO ≫ Tuples.onSlice p x := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have haB_act : Tuples.isActiveVertex aB := by
    have hval : (simplicialOvercategoryVertexEquiv
        (SSet.const ((g ≫ p).app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ _) aB).val =
        (simplicialOvercategoryHomEquiv (SSet.const x) Δ[0] aO).val ≫ p := by
      rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero, haB_const]
      exact overcategoryMap_extension (SSet.const_comp x p) aO
    have heq : (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv ≫
        (simplicialOvercategoryVertexEquiv
          (SSet.const ((g ≫ p).app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ _) aB).val =
        ((HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
          (simplicialOvercategoryHomEquiv (SSet.const x) Δ[0] aO).val) ≫ p := by
      rw [hval, Category.assoc]
    unfold Tuples.isActiveVertex
    rw [← joinStdIso_inv_eq]
    erw [heq]
    exact haO
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hKsrc : (pullback (Tuples.onSlice g c ≫ Tuples.onSlice p x)
      (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)).KanComplex :=
    kanComplex_overcategoryPullback_of_kanArityFibers
      (categoricalFibrations.comp_mem _ _ hg hp.categoricalFibrations) hfibD
      (SSet.const_comp c (g ≫ p)) (SSet.const aB)
  have hKtgt : (pullback (Tuples.onSlice p x)
      (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)).KanComplex :=
    kanComplex_overcategoryPullback_of_kanArityFibers hp.categoricalFibrations
      (fun N ↦ hp.kanComplex_nerveFiber hup N) (SSet.const_comp x p) (SSet.const aB)
  have hθfib : categoricalFibrations
      (Tuples.comparison p g c (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)) :=
    categoricalFibrations_restrictOvercategoryMap (SSet.const_comp c g) (SSet.const_comp x p) hg _
  have hθtriv : trivialKanFibrations
      (Tuples.comparison p g c (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)) :=
    trivialKanFibrations_of_kan_categoricalFibration_weakEquiv hθfib (hcomp c aB haB_act)
  let yT : (Δ[0] : SSet.{u}) ⟶
      pullback (Tuples.onSlice p x) (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _) :=
    pullback.lift aO (𝟙 Δ[0]) (by rw [Category.id_comp, haB_const])
  have sq := (IsPullback.of_hasPullback
    (Tuples.comparison p g c (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _)) yT).paste_horiz
    (isPullback_baseChangeMap (p := Tuples.onSlice g c ≫ Tuples.onSlice p x)
      (q := Tuples.onSlice p x) (r := Tuples.onSlice g c) rfl
      (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _))
  rw [show yT ≫ pullback.fst (Tuples.onSlice p x) (SSet.const aB : (Δ[0] : SSet.{u}) ⟶ _) = aO
    from pullback.lift_fst _ _ _] at sq
  exact (trivialKanFibrations_iff_pullback_snd sq).mp (trivialKanFibrations.pullback_snd _ _ hθtriv)

/-- Strict fiber of `simplicialOvercategoryPostcomp e g` at a triangle whose initial edge is active
is a contractible Kan complex. -/
private theorem trivialKanFibrations_active_postcomp_edge {D O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (g : D ⟶ O) [InnerFibration g]
    (hp : IsInfinityOperad p) (hup : (nerveFiber p (FinitePointed.obj 1)).KanComplex)
    (hg : categoricalFibrations g)
    (hfibD : ∀ N : FinitePointed.{u}, (nerveFiber (g ≫ p) N).KanComplex)
    (hcomp : ∀ (c : D _⦋0⦌) (a : (Tuples.sliceAt ((g ≫ p).app (op ⦋0⦌) c)) _⦋0⦌),
      Tuples.isActiveVertex a →
      simplicialGeometricWeakEquivalences
        (Tuples.comparison p g c (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)))
    (e : (Δ[1] : SSet.{u}) ⟶ D) (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (e ≫ g))
    (hv₁ : IsActiveEdge p ((HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ e ≫ g) Δ[0]
        (v ≫ simplicialOvercategoryRestrict (p := e ≫ g) (r := stdSimplex.δ (1 : Fin 2) ≫ e ≫ g)
          (stdSimplex.δ (1 : Fin 2)) rfl)).val)) :
    trivialKanFibrations (pullback.snd (simplicialOvercategoryPostcomp e g) v) := by
  let k := stdSimplex.δ.{u} (1 : Fin 2)
  let cmp := simplicialOvercategoryRelativeComparison k e g
  have hcmp : trivialKanFibrations cmp :=
    trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne
      k isLeftAnodyne_stdSimplex_δ_one e g
  let res := simplicialOvercategoryRestrict (p := e ≫ g) (r := k ≫ e ≫ g) k rfl
  let post := simplicialOvercategoryChange (k ≫ e) (𝟙 _) g (by rw [Category.id_comp, Category.assoc])
  have hpost_eq : post = overcategoryMap (Category.assoc k e g) := by
    have : ∀ {y : (Δ[0] : SSet.{u}) ⟶ O} (w : (k ≫ e) ≫ g = y),
        simplicialOvercategoryChange (k ≫ e) (𝟙 _) g (by rw [Category.id_comp, w]) =
          overcategoryMap w := by
      intro y w; subst y; exact (overcategoryMap_eq_postcomp (k ≫ e) g).symm
    exact this (Category.assoc k e g)
  have hfib : trivialKanFibrations (pullback.snd post (v ≫ res)) := by
    rw [hpost_eq]
    exact trivialKanFibrations_active_sliceFiber p g hp hup hg hfibD hcomp
      (k ≫ e) (Category.assoc k e g) (v ≫ res) hv₁
  have hmid : trivialKanFibrations (pullback.snd (pullback.snd post res) v) :=
    (trivialKanFibrations_iff_pullback_snd
      ((IsPullback.of_hasPullback (pullback.snd post res) v).paste_horiz
        (IsPullback.of_hasPullback post res))).mpr hfib
  have hw : cmp ≫ pullback.snd post res = simplicialOvercategoryPostcomp e g :=
    simplicialOvercategoryRelativeComparison_snd k e g
  rw [← baseChangeMap_snd hw v]
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations.of_isPullback (isPullback_baseChangeMap hw v) hcmp) hmid

/-- Given any vertex `v` of `O_{/eO}`, move along an inert edge in `O_{/eO}` to a vertex
whose initial edge is active. -/
private theorem exists_inert_move {O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (hp : HasInertLifts p)
    (eO : (Δ[1] : SSet.{u}) ⟶ O) (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory eO) :
    ∃ t : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory eO,
      stdSimplex.δ (1 : Fin 2) ≫ t = v ∧
      IsInertEdge p (t ≫ simplicialOvercategoryProjection eO) ∧
      IsActiveEdge p ((HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ eO) Δ[0]
          ((stdSimplex.δ (0 : Fin 2) ≫ t) ≫
            simplicialOvercategoryRestrict (p := eO) (r := stdSimplex.δ (1 : Fin 2) ≫ eO)
              (stdSimplex.δ (1 : Fin 2)) rfl)).val) := by
  let k := stdSimplex.δ.{u} (1 : Fin 2)
  let yO := k ≫ eO
  let res₁ := simplicialOvercategoryRestrict (p := eO) (r := yO) k rfl
  have hres₁ : trivialKanFibrations res₁ :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      k ((isLeftAnodyne_iff_leftAnodyneExtensions k).1 isLeftAnodyne_stdSimplex_δ_one)
      (p := eO) (r := yO) rfl
  obtain ⟨z, hz, _⟩ := exists_finalFactorization yO (v ≫ res₁) hp.isFactorizationSystem
  let ty : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory yO :=
    (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv (v ≫ res₁) z.val).val
  have hty_src : stdSimplex.δ (1 : Fin 2) ≫ ty = v ≫ res₁ := by
    dsimp only [ty]
    rw [← Category.assoc,
      show stdSimplex.δ (1 : Fin 2) ≫ (HigherToposTheory.simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] from
        (Iso.comp_inv_eq _).2 leftEndpoint.symm]
    exact (simplicialUndercategoryVertexEquiv (v ≫ res₁) z.val).property
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp res₁ := by
    rwa [← trivialKanFibrations_eq_rlp_monomorphisms]
  have : HasLiftingProperty (stdSimplex.δ (1 : Fin 2)) res₁ := hrlp _ (by infer_instance)
  have sq : CommSq v (stdSimplex.δ (1 : Fin 2)) res₁ ty := ⟨hty_src.symm⟩
  refine ⟨sq.lift, sq.fac_left, ?_, ?_⟩
  · have hproj : sq.lift ≫ simplicialOvercategoryProjection eO =
        ty ≫ simplicialOvercategoryProjection yO := by
      rw [← simplicialOvercategoryRestrict_projection (p := eO) (r := yO) k rfl,
        ← Category.assoc, sq.fac_right]
    rw [hproj]
    exact (mem_fullSubcategory_obj_zero _ z.val).1 z.property
  · have htg : (stdSimplex.δ (0 : Fin 2) ≫ sq.lift) ≫ res₁ =
        SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection (v ≫ res₁)).app (op ⦋0⦌) z.val) := by
      rw [Category.assoc, sq.fac_right, ← SSet.yonedaEquiv_symm_comp,
        simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
      dsimp only [ty]
      rw [← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ (HigherToposTheory.simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] from
          (Iso.comp_inv_eq _).2 rightEndpoint.symm]
    rw [htg, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact hz

/-- Every active edge in `D` is `g`-Cartesian when `g` is a categorical fibration with
compatible inert lifts, Kan arity fibers on both sides, and active fiber weak equivalences. -/
private theorem isCartesianEdge_of_active {D O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (g : D ⟶ O)
    (hp : IsInfinityOperad p) (hup : (nerveFiber p (FinitePointed.obj 1)).KanComplex)
    (hg : categoricalFibrations g) (hl : HasCompatibleInertLifts p g)
    (hfibD : ∀ N : FinitePointed.{u}, (nerveFiber (g ≫ p) N).KanComplex)
    (hcomp : ∀ (c : D _⦋0⦌) (a : (Tuples.sliceAt ((g ≫ p).app (op ⦋0⦌) c)) _⦋0⦌),
      Tuples.isActiveVertex a →
      simplicialGeometricWeakEquivalences
        (Tuples.comparison p g c (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)))
    (e : (Δ[1] : SSet.{u}) ⟶ D) (he : IsActiveEdge (g ≫ p) e) :
    IsCartesianEdge g e := by
  have hgf : SimplicialMap.IsCategoricalFibration g :=
    (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations g).2 hg
  have : InnerFibration g := hgf.innerFibration
  let k₀ := stdSimplex.δ.{u} (0 : Fin 2)
  let r := simplicialOvercategoryRelativeComparison k₀ e g
  let res₀ := simplicialOvercategoryRestrict (p := e ≫ g) (r := k₀ ≫ e ≫ g) k₀ rfl
  let post₀ := simplicialOvercategoryChange (k₀ ≫ e) (𝟙 _) g (by rw [Category.id_comp, Category.assoc])
  have hpost₀_eq : post₀ = overcategoryMap (Category.assoc k₀ e g) := by
    have : ∀ {y : (Δ[0] : SSet.{u}) ⟶ O} (w : (k₀ ≫ e) ≫ g = y),
        simplicialOvercategoryChange (k₀ ≫ e) (𝟙 _) g (by rw [Category.id_comp, w]) =
          overcategoryMap w := by
      intro y w; subst y; exact (overcategoryMap_eq_postcomp (k₀ ≫ e) g).symm
    exact this (Category.assoc k₀ e g)
  have hr : IsRightFibration r := isRightFibration_simplicialOvercategoryRelativeComparison k₀ e g
  have hw : r ≫ pullback.snd post₀ res₀ = simplicialOvercategoryPostcomp e g :=
    simplicialOvercategoryRelativeComparison_snd k₀ e g
  refine trivialKanFibrations_of_finalFibers hw hr fun v ↦ ?_
  obtain ⟨t, ht_src, ht_inert, ht_act₁⟩ := exists_inert_move p hp.1 (e ≫ g) v
  refine ⟨t, ht_src, ?_, ?_, ?_, ?_⟩
  · rw [← overcategoryMap_eq_postcomp]
    exact hl.sliceRestriction p g hgf e (e ≫ g) rfl t
      fun a ↦ isInertEdge_precomp_interval p _ ht_inert a
  · have hcoc : IsCocartesianFibration (pullback.snd post₀ (t ≫ res₀)) := by
      rw [hpost₀_eq]
      refine hl.sliceRestriction p g hgf (k₀ ≫ e) (k₀ ≫ e ≫ g) (Category.assoc k₀ e g)
        (t ≫ res₀) fun a ↦ ?_
      rw [Category.assoc,
        simplicialOvercategoryRestrict_projection (p := e ≫ g) (r := k₀ ≫ e ≫ g) k₀ rfl]
      exact isInertEdge_precomp_interval p _ ht_inert a
    have sq := (IsPullback.of_hasPullback (pullback.snd post₀ res₀) t).paste_horiz
      (IsPullback.of_hasPullback post₀ res₀)
    have hsq : IsPullback sq.isoPullback.hom (pullback.snd (pullback.snd post₀ res₀) t)
        (pullback.snd post₀ (t ≫ res₀)) (𝟙 Δ[1]) := by
      refine IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, sq.isoPullback_hom_snd]⟩
    exact isCocartesianFibration_of_isPullback hsq hcoc
  · exact trivialKanFibrations_active_postcomp_edge p g hp hup hg hfibD hcomp e (k₀ ≫ t) ht_act₁
  · have ht_act₀ := isActiveEdge_restrict_zero p (e ≫ g)
      (by simpa only [IsActiveEdge, Category.assoc] using he) (k₀ ≫ t) ht_act₁
    refine (trivialKanFibrations_iff_pullback_snd
      ((IsPullback.of_hasPullback (pullback.snd post₀ res₀) (k₀ ≫ t)).paste_horiz
        (IsPullback.of_hasPullback post₀ res₀))).mpr ?_
    rw [hpost₀_eq]
    exact trivialKanFibrations_active_sliceFiber p g hp hup hg hfibD hcomp
      (k₀ ≫ e) (Category.assoc k₀ e g) ((k₀ ≫ t) ≫ res₀) ht_act₀

/-- For a categorical fibration `g : D ⟶ O` into an ∞-operad with Kan unary fiber, if `g` has
compatible inert lifts, Kan arity fibers over `N(Fin∗)`, and satisfies the tuple equivalence
criterion, then every active arrow in `O` with target `g d` admits a `g`-Cartesian lift at `d`. -/
public theorem hasActiveCartesianLifts_of_tupleEquivalence
    {D O : SSet.{u}} [O.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (g : D ⟶ O)
    (hp : IsInfinityOperad p) (hup : (nerveFiber p (FinitePointed.obj 1)).KanComplex)
    (hg : categoricalFibrations g) (hl : HasCompatibleInertLifts p g)
    (hfibD : ∀ N : FinitePointed.{u}, (nerveFiber (g ≫ p) N).KanComplex)
    (htg : Tuples.IsTupleEquivalence p g) :
    HasActiveCartesianLifts p g := by
  have hpg : categoricalFibrations (g ≫ p) :=
    categoricalFibrations.comp_mem _ _ hg hp.categoricalFibrations
  have hcomp : ∀ (c : D _⦋0⦌) (a : (Tuples.sliceAt ((g ≫ p).app (op ⦋0⦌) c)) _⦋0⦌),
      Tuples.isActiveVertex a →
      simplicialGeometricWeakEquivalences
        (Tuples.comparison p g c (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)) :=
    fun c ↦ (Tuples.comparison_iff_active p g c hp.categoricalFibrations hpg).1 (htg c)
  intro d α hαt hαact
  obtain ⟨e, het, heg⟩ := exists_active_lift p g hp hup hg hfibD d α hαt hαact (hcomp d)
  refine ⟨e, het, heg, isCartesianEdge_of_active p g hp hup hg hl hfibD hcomp e ?_⟩
  simpa only [IsActiveEdge, ← Category.assoc, heg] using hαact

end HigherAlgebra.Operad
