module

public import HASpec.Ch04.S02.S04.I001
import HigherAlgebra.Operad.DirectSum
import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.HomotopyCategoryOver
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Quasicategory
  Limits MonoidalCategory Opposite SSet
open HASpec.FreeLeftModules
open HigherAlgebra.Operad (HasSegalMappingSpaces IsDirectSum)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge nerveEdge overMappingSpaceHomEquiv)
open scoped Simplicial

universe u v

namespace HABook

private theorem edgeOver_of_comp_eq {C : Type u} [SmallCategory C] {O : SSet.{u}}
    {p : O ⟶ nerve C} {v : (Δ[1] : SSet.{u}) ⟶ O} {x y : O _⦋0⦌} (e : Edge x y)
    (hv : SSet.yonedaEquiv.symm e.edge = v) {X Y : C} {g : X ⟶ Y}
    (he : v ≫ p = nerveEdge g) : EdgeOver p e g := by
  apply (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm.injective
  exact (SSet.yonedaEquiv_symm_comp e.edge p).symm.trans
    ((congrArg (· ≫ p) hv).trans he)

private theorem exists_actionTriangle {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ LM.{u}}
    {mbar : LM.{u} ⟶ O} (hmbar : mbar ≫ q = 𝟙 _)
    (v : (Δ[1] : SSet.{u}) ⟶ O) (hv : v ≫ q = nerveEdge (𝟙 objAM))
    (h : stdSimplex.δ 0 ≫ v = stdSimplex.δ 1 ≫ nerveEdge actMor ≫ mbar) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ O, σ ≫ q = nerveTwoSimplex (𝟙 objAM) actMor ∧
      stdSimplex.δ 2 ≫ σ = v ∧ stdSimplex.δ 0 ≫ σ = nerveEdge actMor ≫ mbar := by
  let a := Edge.mk' (SSet.yonedaEquiv (nerveEdge actMor ≫ mbar))
  have h₀ : O.δ 0 (SSet.yonedaEquiv v) =
      O.δ 1 (SSet.yonedaEquiv (nerveEdge actMor ≫ mbar)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h]
  let e := Edge.mk (SSet.yonedaEquiv v) rfl h₀
  have he : EdgeOver q e (𝟙 objAM) :=
    edgeOver_of_comp_eq e (Equiv.symm_apply_apply _ _) hv
  have ha : EdgeOver q a actMor :=
    edgeOver_of_comp_eq a (Equiv.symm_apply_apply _ _) (by
      rw [Category.assoc, hmbar, Category.comp_id])
  obtain ⟨_, ⟨σ⟩⟩ := exists_compStruct e a
  refine ⟨SSet.yonedaEquiv.symm σ.simplex, ?_, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (he.app_simplex ha σ))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm σ.d₂).trans (Equiv.symm_apply_apply _ _))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm σ.d₀).trans (Equiv.symm_apply_apply _ _))

private theorem isCocartesianEdge_action_iff_isEquivalenceEdge {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ LM.{u}} [InnerFibration q]
    (τ : (Δ[2] : SSet.{u}) ⟶ O)
    (hτ : τ ≫ q = nerveTwoSimplex actMor (𝟙 objM))
    (hc : IsCocartesianEdge q (stdSimplex.δ 2 ≫ τ)) :
    IsCocartesianEdge q (stdSimplex.δ 1 ≫ τ) ↔
      IsEquivalenceEdge (stdSimplex.δ 0 ≫ τ) := by
  have hlast : (stdSimplex.δ (0 : Fin 3) ≫ τ) ≫ q = nerveEdge (𝟙 objM) := by
    rw [Category.assoc, hτ]
    change stdSimplex.δ (0 : Fin 3) ≫
      (SSet.yonedaEquiv (X := nerve LMObj)).symm (ComposableArrows.mk₂ actMor (𝟙 objM)) = _
    erw [stdSimplex.δ_comp_yonedaEquiv_symm, nerve.δ₀_mk₂_eq]
    rfl
  let f := stdSimplex.δ (0 : Fin 3) ≫ τ
  let e := Edge.mk' (SSet.yonedaEquiv f)
  have heq : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply _ _
  have hvert : EdgeOver q e (𝟙 objM) := edgeOver_of_comp_eq e heq hlast
  let x := O.δ 1 (SSet.yonedaEquiv f)
  have hdeg : (e.map q).edge = LM.σ 0 (q.app (op ⦋0⦌) x) :=
    hvert.trans ((nerve.σ₀_mk₀_eq objM).symm.trans (congrArg (LM.σ 0) hvert.source.symm))
  have hf : IsCocartesianEdge q f ↔ IsEquivalenceEdge f := by
    constructor
    · intro hf
      exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct e).2
        (nonempty_invStruct_of_isCocartesianEdge e (heq.symm ▸ hf)
          ⟨(Edge.InvStruct.invStructId (q.app (op ⦋0⦌) x)).ofEq hdeg.symm⟩)
    · intro hf
      have : IsIso (HomotopyCategory.homMk e) := hf
      simpa only [heq] using isCocartesianEdge_of_isIso_homMk q e
  apply Iff.trans _ hf
  simp only [HigherToposTheory.isCocartesianEdge_iff_shared] at hc ⊢
  exact (LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
    q τ hc).symm

private theorem actionTriangle_of_algebraProjection {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} {mbar : LM.{u} ⟶ O} (hmbar : mbar ≫ q = 𝟙 _)
    (σA : (Δ[2] : SSet.{u}) ⟶ O) (hA : σA ≫ q = nerveTwoSimplex (𝟙 objAM) ρA)
    (hA₀ : stdSimplex.δ 0 ≫ σA = nerveEdge ρA ≫ mbar) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ O, σ ≫ q = nerveTwoSimplex (𝟙 objAM) actMor ∧
      stdSimplex.δ 2 ≫ σ = stdSimplex.δ 2 ≫ σA ∧
      stdSimplex.δ 0 ≫ σ = nerveEdge actMor ≫ mbar := by
  apply exists_actionTriangle hmbar
  · rw [Category.assoc, hA]
    change stdSimplex.δ (2 : Fin 3) ≫
      (SSet.yonedaEquiv (X := nerve LMObj)).symm (ComposableArrows.mk₂ (𝟙 objAM) ρA) = _
    erw [stdSimplex.δ_comp_yonedaEquiv_symm, nerve.δ₂_mk₂_eq]
    rfl
  · have h₁ :
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
      CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 1) (by decide)
    rw [← Category.assoc, h₁, Category.assoc, hA₀, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (nerve.edgeMk ρA).δ_one_yonedaEquiv_symm.trans
      (nerve.edgeMk actMor).δ_one_yonedaEquiv_symm.symm

private theorem exists_actionFactorization {O : SSet.{u}} {q : O ⟶ LM.{u}}
    (hq : IsCocartesianFibration q) {v : (Δ[1] : SSet.{u}) ⟶ O}
    (hv : v ≫ q = nerveEdge actMor) :
    ∃ (c f : (Δ[1] : SSet.{u}) ⟶ O) (τ : (Δ[2] : SSet.{u}) ⟶ O),
      c ≫ q = nerveEdge actMor ∧ IsCocartesianEdge q c ∧
      τ ≫ q = nerveTwoSimplex actMor (𝟙 objM) ∧
      stdSimplex.δ 2 ≫ τ = c ∧ stdSimplex.δ 1 ≫ τ = v ∧ stdSimplex.δ 0 ≫ τ = f := by
  let g := Edge.mk' (SSet.yonedaEquiv v)
  have hg : EdgeOver q g actMor := edgeOver_of_comp_eq g (Equiv.symm_apply_apply _ _) hv
  obtain ⟨_, c, hc, hc'⟩ := exists_cocartesian_edge hq (nerve.edgeMk actMor) hg.source
  have hcOver : EdgeOver q c actMor := hc
  obtain ⟨base⟩ := (nerve.nonempty_compStruct_iff actMor (𝟙 objM) actMor).2 (Category.comp_id _)
  obtain ⟨f, hf, ⟨τ⟩⟩ := exists_edge_of_compStruct hc' g base hc hg
  have hfOver : EdgeOver q f (𝟙 objM) := hf
  refine ⟨SSet.yonedaEquiv.symm c.edge, SSet.yonedaEquiv.symm f.edge,
    SSet.yonedaEquiv.symm τ.simplex, ?_, hc', ?_, ?_, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ hcOver)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg _ (hcOver.app_simplex hfOver τ))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ τ.d₂)
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg _ τ.d₁).trans (Equiv.symm_apply_apply _ _))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ τ.d₀)

private theorem isCocartesianEdge_projection_iff {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} (hq : IsCocartesianFibration q)
    {Z : LMObj.{u}} (r : objAM ⟶ Z) (hr : IsCocartesianEdge lmMap (nerveEdge r))
    {e : (Δ[1] : SSet.{u}) ⟶ O} (he : e ≫ q = nerveEdge r) :
    IsCocartesianEdge q e ↔ IsCocartesianEdge (q ≫ lmMap) e := by
  constructor
  · intro hc
    exact Operads.isCocartesianEdge_comp _ _ _ hc (he.symm ▸ hr)
  · intro hc
    have : InnerFibration (q ≫ lmMap) :=
      (HigherToposTheory.innerFibration_nerve_iff_quasicategory (q ≫ lmMap)).2 ‹_›
    refine Operads.isCocartesianEdge_of_comp_of_exists_lift q lmMap hq e hc
      ⟨nerveEdge r, ?_, ?_, hr⟩
    · rw [he]
    · rw [← Category.assoc, he]

private theorem moduleSection_isOperadMap {O : SSet.{u}} (q : O ⟶ LM.{u})
    (Mbar : (LMod q : SSet.{u}) _⦋0⦌) :
    isOperadMap (𝟙 LM ≫ lmMap) (q ≫ lmMap) (overMap ((LMod q).ι.app (op ⦋0⦌) Mbar)) :=
  (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 Mbar.property

private theorem moduleSection_cocartesian_projection {O : SSet.{u}}
    {q : O ⟶ LM.{u}} {Z : LMObj.{u}} (r : objAM ⟶ Z)
    (hr : IsCocartesianEdge lmMap (nerveEdge r))
    (hi : FinitePointed.IsInert (lmForget.map r))
    (Mbar : (LMod q : SSet.{u}) _⦋0⦌) :
    IsCocartesianEdge (q ≫ lmMap)
      (nerveEdge r ≫ overMap ((LMod q).ι.app (op ⦋0⦌) Mbar)) := by
  refine ((moduleSection_isOperadMap q Mbar).2 (nerveEdge r) ?_).2
  refine ⟨⟨objAM.base, Z.base, lmForget.map r, ?_, hi⟩, ?_⟩
  · rw [Category.id_comp]
    exact (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (nerveMap_app_mk₁ _ _))
  · rwa [Category.id_comp]

private theorem isCocartesianEdge_action_congr {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} [InnerFibration q]
    (h₂ : HasSegalMappingSpaces (q ≫ lmMap))
    {N : HigherAlgebra.FinitePointed.{u}} {x x' y z : O _⦋0⦌}
    {s t : ULift.{u} (Fin N.arity) → O _⦋0⦌}
    {p : ∀ i, Edge x (s i)} {p' : ∀ i, Edge x' (s i)} {r : ∀ i, Edge y (t i)}
    (hx : IsDirectSum (q ≫ lmMap) s x p) (hx' : IsDirectSum (q ≫ lmMap) s x' p')
    (hy : IsDirectSum (q ≫ lmMap) t y r)
    {e : Edge x y} {e' : Edge x' y} (he : EdgeOver (q ≫ lmMap) e (𝟙 N))
    (he' : EdgeOver (q ≫ lmMap) e' (𝟙 N))
    {d d' : ∀ i, Edge (s i) (t i)} (hd : ∀ i, homMk (d i) = homMk (d' i))
    (h : ∀ i, homMk e ≫ homMk (r i) = homMk (p i) ≫ homMk (d i))
    (h' : ∀ i, homMk e' ≫ homMk (r i) = homMk (p' i) ≫ homMk (d' i))
    {μ : Edge y z} {a : Edge x z} {a' : Edge x' z}
    (σ : Edge.CompStruct e μ a) (σ' : Edge.CompStruct e' μ a') :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm a.edge) ↔
      IsCocartesianEdge q (SSet.yonedaEquiv.symm a'.edge) := by
  obtain ⟨k, hk, hkp, hlegs, -⟩ := hx.exists_invStruct h₂ hx'
  obtain ⟨v, ⟨τ⟩⟩ := exists_compStruct k e'
  have hv := hkp.comp τ he'
  rw [Category.id_comp] at hv
  have hv' : homMk v = homMk e := by
    apply (h₂ N N (𝟙 N) x y hx.1 hy.1 t r hy.2).homMk_eq hv he
    intro i
    rw [← homMk_comp_homMk τ, Category.assoc, h' i, ← Category.assoc,
      homMk_comp_homMk (hlegs i).some, ← hd i, h i]
  have ha : homMk k ≫ homMk a' = homMk a := by
    rw [← homMk_comp_homMk σ', ← Category.assoc, homMk_comp_homMk τ, hv',
      homMk_comp_homMk σ]
  have : IsIso (homMk k) :=
    (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 hk
  exact (isCocartesianEdge_iff_of_compStruct (nonempty_compStruct_iff.2 ha).some
    (isCocartesianEdge_of_isIso_homMk q k)).symm

private theorem forgetToFiberM_vertex {O : SSet.{u}} (q : O ⟶ LM.{u})
    (Mbar : (LMod q : SSet.{u}) _⦋0⦌) :
    (fiberMProj q).app (op ⦋0⦌) ((forgetToFiberM q).app (op ⦋0⦌) Mbar) =
      (overMap ((LMod q).ι.app (op ⦋0⦌) Mbar)).app (op ⦋0⦌) (nerveEquiv.symm objM) := by
  let K : SSet.{u} := LMod q
  let pt : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
  let a : (Δ[0] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm Mbar
  let U := (LMod q).ι
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
  have hr : SSet.yonedaEquiv.symm
      ((overMap (U.app (op ⦋0⦌) Mbar)).app (op ⦋0⦌) (nerveEquiv.symm objM)) =
        pt ≫ overMap (U.app (op ⦋0⦌) Mbar) := by
    let m : LM.{u} _⦋0⦌ := nerveEquiv.symm objM
    refine (SSet.yonedaEquiv_symm_comp m _).symm.trans ?_
    exact congrArg (· ≫ overMap (U.app (op ⦋0⦌) Mbar)) (SSet.yonedaEquiv_symm_zero m)
  rw [hr]
  have hU : a ≫ U = SSet.yonedaEquiv.symm (U.app (op ⦋0⦌) Mbar) :=
    SSet.yonedaEquiv_symm_comp _ _
  unfold overMap forgetToFiberM
  rw [Category.assoc, pullback.lift_fst, ← hU]
  change _ = pt ≫ lift (𝟙 LM) (SSet.stdSimplex.isTerminalObj₀.from LM) ≫
      (sectionSpaceHomEquiv q (𝟙 LM) Δ[0] (a ≫ U)).val
  rw [sectionSpaceHomEquiv_comp_parameter]
  let e0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  have hp : a ≫ (λ_ K).inv ≫ (e0.inv ▷ K) ≫ (pt ▷ K) =
      pt ≫ lift (𝟙 LM) (SSet.stdSimplex.isTerminalObj₀.from LM) ≫ (LM ◁ a) := by
    have hL : a ≫ (λ_ K).inv ≫ fst _ _ ≫ e0.inv = 𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have hR : pt ≫ SSet.stdSimplex.isTerminalObj₀.from LM = 𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, lift_fst, Category.comp_id]
      rw [whiskerRight_fst pt K, whiskerRight_fst_assoc e0.inv K]
      simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ pt) hL
    · simp only [Category.assoc, whiskerRight_snd, whiskerLeft_snd, leftUnitor_inv_snd,
        lift_snd_assoc, Category.comp_id]
      simpa only [Category.assoc, Category.id_comp] using (congrArg (· ≫ a) hR).symm
  unfold overMappingSpaceHomEquiv
  have hp' := congrArg (· ≫ (sectionSpaceHomEquiv q (𝟙 LM) K U).val) hp
  simp only [Category.assoc] at hp'
  exact hp'

private def two {P : Fin 2 → Sort v} (a : P 0) (b : P 1) (i : ULift.{u} (Fin 2)) :
    P i.down :=
  Fin.cases a (fun j ↦ (congrArg Fin.succ (Subsingleton.elim (0 : Fin 1) j)) ▸ b) i.down

private abbrev vertexPair {O : SSet.{u}} (y z : O _⦋0⦌) :=
  two (P := fun _ ↦ O _⦋0⦌) y z

private def edgePair {O : SSet.{u}} {x y z : O _⦋0⦌} (e : Edge x y) (f : Edge x z)
    (i : ULift.{u} (Fin 2)) : Edge x (vertexPair y z i) :=
  two (P := fun j ↦ Edge x (vertexPair y z ⟨j⟩)) e f i

private theorem exists_actionPair {O : SSet.{u}} [O.Quasicategory] {p : O ⟶ FinitePointed.nerve.{u}}
    (h₂ : HasSegalMappingSpaces p) {x y A M₀ M : O _⦋0⦌}
    {pA : Edge x A} {pM : Edge x M₀} {rA : Edge y A} {rM : Edge y M}
    (hx : IsDirectSum (N := FinitePointed.obj 2) p (vertexPair A M₀) x (edgePair pA pM))
    (hy : IsDirectSum (N := FinitePointed.obj 2) p (vertexPair A M) y (edgePair rA rM))
    {lam : Edge M₀ M} (hlam : EdgeOver p lam (𝟙 (FinitePointed.obj 1))) :
    ∃ (e : Edge x y) (dM : Edge x M), EdgeOver p e (𝟙 (FinitePointed.obj 2)) ∧
      Nonempty (Edge.CompStruct e rA pA) ∧ Nonempty (Edge.CompStruct e rM dM) ∧
      Nonempty (Edge.CompStruct pM lam dM) := by
  obtain ⟨dM, ⟨σ⟩⟩ := exists_compStruct pM lam
  have hpM : EdgeOver p pM (FinitePointed.ρ (FinitePointed.obj 2) ⟨1⟩) := (hx.2 ⟨1⟩).1
  have hpA : EdgeOver p pA (FinitePointed.ρ (FinitePointed.obj 2) ⟨0⟩) := (hx.2 ⟨0⟩).1
  have hdM : EdgeOver p dM (FinitePointed.ρ (FinitePointed.obj 2) ⟨1⟩) := by
    simpa only [Category.comp_id] using hpM.comp σ hlam
  have hprod := h₂ (FinitePointed.obj 2) (FinitePointed.obj 2) (𝟙 _) x y
    hx.1 hy.1 (vertexPair A M) (edgePair rA rM) hy.2
  have hLegs (i : ULift.{u} (Fin 2)) :
      EdgeOver p (edgePair pA dM i) (𝟙 _ ≫ FinitePointed.ρ (FinitePointed.obj 2) i) := by
    rcases i with ⟨i⟩
    fin_cases i
    · change EdgeOver p pA (𝟙 _ ≫ FinitePointed.ρ (FinitePointed.obj 2) ⟨0⟩)
      simpa only [Category.id_comp] using hpA
    · change EdgeOver p dM (𝟙 _ ≫ FinitePointed.ρ (FinitePointed.obj 2) ⟨1⟩)
      simpa only [Category.id_comp] using hdM
  obtain ⟨e, he, hσ⟩ := hprod.exists_edge (edgePair pA dM) hLegs
  exact ⟨e, dM, he, hσ ⟨0⟩, hσ ⟨1⟩, ⟨σ⟩⟩

private theorem moduleFiber_edgeOver {O : SSet.{u}} {q : O ⟶ LM.{u}}
    {x y : (fiberM q) _⦋0⦌} (f : Edge x y) :
    EdgeOver q (f.map (fiberMProj q)) (𝟙 objM) := by
  apply edgeOver_of_comp_eq (f.map (fiberMProj q)) (v := SSet.yonedaEquiv.symm f.edge ≫ fiberMProj q)
    (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  let m : LM.{u} _⦋0⦌ := nerveEquiv.symm objM
  change (SSet.yonedaEquiv.symm f.edge ≫ pullback.snd q (SSet.const m)) ≫ SSet.const m = _
  rw [SSet.comp_const]
  apply (SSet.yonedaEquiv (X := LM.{u}) (n := ⦋1⦌)).injective
  change SSet.yonedaEquiv (SSet.const m : Δ[1] ⟶ LM) = SSet.yonedaEquiv (nerveEdge (𝟙 objM))
  have hconst : (SSet.const m : Δ[1] ⟶ LM) = stdSimplex.σ 0 ≫ SSet.const m :=
    (SSet.comp_const _ _).symm
  rw [hconst, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  exact (nerve.σ₀_mk₀_eq objM).trans (Equiv.apply_symm_apply
    (SSet.yonedaEquiv (X := LM.{u}) (n := ⦋1⦌)) (ComposableArrows.mk₁ (𝟙 objM))).symm

private theorem replace_moduleFiber_face {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} {x y : (fiberM q) _⦋0⦌} {f f' : Edge x y}
    (h : homMk f = homMk f') (σ : (Δ[2] : SSet.{u}) ⟶ O)
    (hσ : σ ≫ q = nerveTwoSimplex ρM (𝟙 objM))
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm f.edge ≫ fiberMProj q) :
    ∃ σ' : (Δ[2] : SSet.{u}) ⟶ O,
      σ' ≫ q = nerveTwoSimplex ρM (𝟙 objM) ∧
      stdSimplex.δ (2 : Fin 3) ≫ σ' = stdSimplex.δ (2 : Fin 3) ≫ σ ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ' = stdSimplex.δ (1 : Fin 3) ≫ σ ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ' = SSet.yonedaEquiv.symm f'.edge ≫ fiberMProj q := by
  let j := fiberMProj q
  let t := SSet.yonedaEquiv σ
  let k := f.map j
  let k' := f'.map j
  have hk : O.δ (0 : Fin 3) t = k.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀]
    exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
  let a : Edge (O.δ (1 : Fin 2) (O.δ (2 : Fin 3) t)) (j.app (op ⦋0⦌) x) :=
    Edge.mk (O.δ (2 : Fin 3) t) rfl
      ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) t).trans
        ((congrArg (O.δ (1 : Fin 2)) hk).trans k.src_eq))
  let b : Edge (O.δ (1 : Fin 2) (O.δ (2 : Fin 3) t)) (j.app (op ⦋0⦌) y) :=
    Edge.mk (O.δ (1 : Fin 3) t)
      (O.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) t).symm
      ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) t).trans
        ((congrArg (O.δ (0 : Fin 2)) hk).trans k.tgt_eq))
  have ht : Edge.CompStruct a k b := Edge.CompStruct.mk t rfl hk rfl
  have hm : homMk k = homMk k' := by
    change homMk (f.map j) = homMk (f'.map j)
    rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk, h]
  obtain ⟨t'⟩ := nonempty_compStruct_iff.2
    (show homMk a ≫ homMk k' = homMk b by rw [← hm, homMk_comp_homMk ht])
  have haMap : SSet.yonedaEquiv.symm a.edge = stdSimplex.δ (2 : Fin 3) ≫ σ := by
    change SSet.yonedaEquiv.symm (O.δ (2 : Fin 3) t) = _
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have hbMap : SSet.yonedaEquiv.symm b.edge = stdSimplex.δ (1 : Fin 3) ≫ σ := by
    change SSet.yonedaEquiv.symm (O.δ (1 : Fin 3) t) = _
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have ha : EdgeOver q a ρM := by
    apply edgeOver_of_comp_eq a haMap
    rw [Category.assoc, hσ]
    change stdSimplex.δ (2 : Fin 3) ≫
      (SSet.yonedaEquiv (X := nerve LMObj)).symm (ComposableArrows.mk₂ ρM (𝟙 objM)) = _
    erw [stdSimplex.δ_comp_yonedaEquiv_symm, nerve.δ₂_mk₂_eq]
    rfl
  refine ⟨SSet.yonedaEquiv.symm t'.simplex, ?_, ?_, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg _ (ha.app_simplex (moduleFiber_edgeOver f') t'))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm t'.d₂).trans haMap)
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm t'.d₁).trans hbMap)
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm t'.d₀).trans (SSet.yonedaEquiv_symm_comp _ _).symm)

private theorem freeLeftModule_homotopy_invariant {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} {Mbar : (LMod q : SSet.{u}) _⦋0⦌} {M₀ : (fiberM q) _⦋0⦌}
    {lam lam' : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)}
    (h : homMk lam = homMk lam') :
    IsFreeLeftModule q Mbar M₀ lam ↔ IsFreeLeftModule q Mbar M₀ lam' := by
  suffices step : ∀ {f g : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)},
      homMk f = homMk g → IsFreeLeftModule q Mbar M₀ f → IsFreeLeftModule q Mbar M₀ g from
    ⟨step h, step h.symm⟩
  rintro f g heq ⟨v, pM, dM, σA, σM, σF, σact, ht, hc⟩
  obtain ⟨hA, hA₂, hA₀, hA₁, hM, hM₂, hM₀, hM₁, hF, hF₂, hpM, hF₀, hF₁, hact, hact₂, hact₀⟩ := ht
  obtain ⟨σF', hF', hF₂', hF₁', hF₀'⟩ := replace_moduleFiber_face heq σF hF hF₀
  exact ⟨v, pM, dM, σA, σM, σF', σact,
    ⟨hA, hA₂, hA₀, hA₁, hM, hM₂, hM₀, hM₁, hF', hF₂'.trans hF₂,
      hpM, hF₀', hF₁'.trans hF₁, hact, hact₂, hact₀⟩, hc⟩

private theorem edgeOver_comp_lmMap {O : SSet.{u}} {q : O ⟶ LM.{u}}
    {x y : O _⦋0⦌} {e : Edge x y} {X Y : LMObj.{u}} {f : X ⟶ Y}
    (hf : EdgeOver q e f) :
    EdgeOver (q ≫ lmMap) e (lmForget.map f) := by
  change lmMap.app (op ⦋1⦌) (q.app (op ⦋1⦌) e.edge) = _
  exact (congrArg (fun t : LM _⦋1⦌ ↦ lmMap.app (op ⦋1⦌) t) hf).trans (nerveMap_app_mk₁ _ _)

private theorem lmMor_eq_of_singletonFibers {X Y : LMObj.{u}} {f g : X ⟶ Y}
    (hf : FinitePointed.IsInert (lmForget.map f))
    (h : lmForget.map f = lmForget.map g) : f = g := by
  change f.1.1.1 = g.1.1.1 at h
  refine Subtype.ext (Subtype.ext (Prod.ext h (funext fun j ↦ ?_)))
  have hj : ∃! a : Option (ULift.{u} (Fin X.base.arity)), f.1.1.1.toFun a = some j :=
    hf j
  obtain ⟨a, ha, huniq⟩ := hj
  cases a with
  | none => exact False.elim (by
      change f.1.1.1.toFun none = some j at ha
      rw [f.1.1.1.map_point] at ha
      contradiction)
  | some a =>
    have order (l : List (ULift.{u} (Fin X.base.arity))) (hl : l.Nodup)
        (hm : ∀ i, i ∈ l ↔ f.1.1.1.toFun (some i) = some j) : l = [a] := by
      have ha_mem := (hm a).2 ha
      cases l with
      | nil => cases ha_mem
      | cons b bs =>
        have hba : b = a := Option.some.inj (huniq (some b) ((hm b).1 (by simp)))
        subst b
        have hnil : bs = [] := by
          cases bs with
          | nil => rfl
          | cons i is =>
            have hia : i = a := Option.some.inj (huniq (some i) ((hm i).1 (by simp)))
            subst i
            exact False.elim ((List.nodup_cons.mp hl).1 (by simp))
        rw [hnil]
    exact (order _ (f.1.2.1 j) (f.1.2.2 j)).trans
      (order _ (g.1.2.1 j) (fun i ↦ h.symm ▸ g.1.2.2 j i)).symm

private theorem edgeOver_lm_of_edgeOver_forget {O : SSet.{u}} {q : O ⟶ LM.{u}}
    {x y : O _⦋0⦌} {e : Edge x y} {X Y : LMObj.{u}} {g : X ⟶ Y}
    (hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ X)
    (hy : q.app (op ⦋0⦌) y = ComposableArrows.mk₀ Y)
    (hg : FinitePointed.IsInert (lmForget.map g))
    (he : EdgeOver (q ≫ lmMap) e (lmForget.map g)) : EdgeOver q e g := by
  obtain ⟨f, hf⟩ := exists_edgeOver e hx hy
  have hfg := lmMor_eq_of_singletonFibers hg (he.unique (edgeOver_comp_lmMap hf))
  exact hfg.symm ▸ hf

private theorem forget_lm_projA :
    lmForget.map ρA.{u} = FinitePointed.ρ (FinitePointed.obj 2) ⟨0⟩ := rfl

private theorem forget_lm_projM :
    lmForget.map ρM.{u} = FinitePointed.ρ (FinitePointed.obj 2) ⟨1⟩ := rfl

private theorem section_edgeOver {O : SSet.{u}} {q : O ⟶ LM.{u}} {S T : LMObj.{u}}
    (f : S ⟶ T) {mbar : LM.{u} ⟶ O} (h : mbar ≫ q = 𝟙 _) :
    EdgeOver q ((nerve.edgeMk f).map mbar) f :=
  edgeOver_of_comp_eq _ (SSet.yonedaEquiv_symm_comp (nerve.edgeMk f).edge mbar).symm (by
    rw [Category.assoc, h, Category.comp_id]
    rfl)

private noncomputable def moduleEdge {O : SSet.{u}} {q : O ⟶ LM.{u}} (Mbar : (LMod q : SSet.{u}) _⦋0⦌)
    {M₀ : (fiberM q) _⦋0⦌} (lam : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)) :
    Edge ((fiberMProj q).app (op ⦋0⦌) M₀)
      ((overMap ((LMod q).ι.app (op ⦋0⦌) Mbar)).app (op ⦋0⦌) (nerveEquiv.symm objM)) :=
  Edge.mk (lam.map (fiberMProj q)).edge (lam.map (fiberMProj q)).src_eq
    ((lam.map (fiberMProj q)).tgt_eq.trans (forgetToFiberM_vertex q Mbar))

private theorem exists_actionTuple_of_projections {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} (hq : isOperadCocartesianFibration lmMap q)
    (hrA : IsCocartesianEdge lmMap.{u} (nerveEdge ρA)) (hrM : IsCocartesianEdge lmMap.{u} (nerveEdge ρM))
    (Mbar : (LMod q : SSet.{u}) _⦋0⦌) {M₀ : (fiberM q) _⦋0⦌}
    (lam : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)) :
    let mbar : LM ⟶ O := overMap ((LMod q).ι.app (op ⦋0⦌) Mbar)
    ∀ {x : O _⦋0⦌} (pA : Edge x (mbar.app (op ⦋0⦌) (nerveEquiv.symm objA)))
      (pM : Edge x ((fiberMProj q).app (op ⦋0⦌) M₀)),
      IsCocartesianLift q pA ρA → IsCocartesianLift q pM ρM →
      ∃ (v c d : (Δ[1] : SSet.{u}) ⟶ O) (σA σM σF σact : (Δ[2] : SSet.{u}) ⟶ O),
        IsActionCompositeTuple q Mbar M₀ lam v c d σA σM σF σact := by
  intro mbar x pA pM hpA hpM
  have hmbar : mbar ≫ q = 𝟙 _ := overMap_over _
  have hp : HigherAlgebra.Operad.IsInfinityOperad (q ≫ lmMap) := hq.2
  let a := (nerve.edgeMk ρA).map mbar
  let m := (nerve.edgeMk ρM).map mbar
  have ha : EdgeOver q a ρA := section_edgeOver ρA hmbar
  have hm : EdgeOver q m ρM := section_edgeOver ρM hmbar
  have inertA : FinitePointed.IsInert (lmForget.map ρA.{u}) :=
    forget_lm_projA.symm ▸ FinitePointed.isInert_ρ (FinitePointed.obj 2) ⟨0⟩
  have inertM : FinitePointed.IsInert (lmForget.map ρM.{u}) :=
    forget_lm_projM.symm ▸ FinitePointed.isInert_ρ (FinitePointed.obj 2) ⟨1⟩
  have hPa : IsCocartesianEdge (q ≫ lmMap) (SSet.yonedaEquiv.symm pA.edge) :=
    (isCocartesianEdge_projection_iff hq.1 ρA hrA
      ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ hpA.1))).1 hpA.2
  have hPm : IsCocartesianEdge (q ≫ lmMap) (SSet.yonedaEquiv.symm pM.edge) :=
    (isCocartesianEdge_projection_iff hq.1 ρM hrM
      ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ hpM.1))).1 hpM.2
  have haC : IsCocartesianEdge (q ≫ lmMap) (SSet.yonedaEquiv.symm a.edge) :=
    (SSet.yonedaEquiv_symm_comp _ _).symm ▸ moduleSection_cocartesian_projection ρA hrA inertA Mbar
  have hmC : IsCocartesianEdge (q ≫ lmMap) (SSet.yonedaEquiv.symm m.edge) :=
    (SSet.yonedaEquiv_symm_comp _ _).symm ▸ moduleSection_cocartesian_projection ρM hrM inertM Mbar
  have hx : IsDirectSum (N := FinitePointed.obj 2) (q ≫ lmMap) _ _ (edgePair pA pM) := by
    refine ⟨(edgeOver_comp_lmMap hpA.1).source, fun i ↦ ?_⟩
    rcases i with ⟨i⟩
    fin_cases i
    · exact ⟨edgeOver_comp_lmMap hpA.1, hPa⟩
    · exact ⟨edgeOver_comp_lmMap hpM.1, hPm⟩
  have hy : IsDirectSum (N := FinitePointed.obj 2) (q ≫ lmMap) _ _ (edgePair a m) := by
    refine ⟨(edgeOver_comp_lmMap ha).source, fun i ↦ ?_⟩
    rcases i with ⟨i⟩
    fin_cases i
    · exact ⟨edgeOver_comp_lmMap ha, haC⟩
    · exact ⟨edgeOver_comp_lmMap hm, hmC⟩
  let l := moduleEdge Mbar lam
  have hl : EdgeOver q l (𝟙 objM) := moduleFiber_edgeOver lam
  have hlf : EdgeOver (q ≫ lmMap) l (𝟙 (FinitePointed.obj 1)) := by
    exact (lmForget.map_id objM) ▸ edgeOver_comp_lmMap hl
  obtain ⟨e, d, he, ⟨tA⟩, ⟨tM⟩, ⟨tF⟩⟩ := exists_actionPair hp.2.1 hx hy hlf
  have heQ : EdgeOver q e (𝟙 objAM) := by
    apply edgeOver_lm_of_edgeOver_forget hpA.1.source ha.source
    · exact (lmForget.map_id objAM).symm ▸ (show FinitePointed.IsInert (𝟙 objAM.base) from
        fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩)
    · exact (lmForget.map_id objAM).symm ▸ he
  have htA : (SSet.yonedaEquiv.symm tA.simplex) ≫ q = nerveTwoSimplex (𝟙 objAM) ρA :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (heQ.app_simplex ha tA))
  have ha₂ : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm tA.simplex =
      SSet.yonedaEquiv.symm e.edge :=
    (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ tA.d₂)
  have ha₀ : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm tA.simplex = nerveEdge ρA ≫ mbar :=
    (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm tA.d₀).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  obtain ⟨σact, hact, hact₂, hact₀⟩ := actionTriangle_of_algebraProjection hmbar _ htA ha₀
  refine ⟨SSet.yonedaEquiv.symm e.edge, SSet.yonedaEquiv.symm pM.edge, SSet.yonedaEquiv.symm d.edge,
    SSet.yonedaEquiv.symm tA.simplex, SSet.yonedaEquiv.symm tM.simplex,
    SSet.yonedaEquiv.symm tF.simplex, σact, htA, ha₂, ha₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hpM.2, ?_, ?_, hact, hact₂.trans ha₂, hact₀⟩
  · exact ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      (congrArg SSet.yonedaEquiv.symm tA.d₁)).symm ▸ hpA.2
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (heQ.app_simplex hm tM))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ tM.d₂)
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm tM.d₀).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ tM.d₁)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (hpM.1.app_simplex hl tF))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ tF.d₂)
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm tF.d₀).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ tF.d₁)

private theorem lm_source_of_projections {X : LMObj.{u}} (f : X ⟶ objA) (g : X ⟶ objM)
    (hX : X.base = FinitePointed.obj 2)
    (hf : ComposableArrows.mk₁ (lmForget.map f) = ComposableArrows.mk₁ (lmForget.map ρA))
    (hg : ComposableArrows.mk₁ (lmForget.map g) = ComposableArrows.mk₁ (lmForget.map ρM)) :
    X = objAM := by
  rcases X with ⟨base, color⟩
  change base = _ at hX
  subst base
  have hfa : lmForget.map f = lmForget.map ρA := mk₁_injective hf
  have hgm : lmForget.map g = lmForget.map ρM := mk₁_injective hg
  have hcA : color ⟨0⟩ = false := by
    cases h : color ⟨0⟩
    · rfl
    · have hmap : f.1.1.1.toFun (some ⟨0⟩) = some ⟨0⟩ :=
        (congrArg (fun k : FinitePointed.obj 2 ⟶ FinitePointed.obj 1 ↦ k.toFun (some ⟨0⟩))
          hfa).trans (by rfl)
      exact Bool.noConfusion (f.2.1 ⟨0⟩ ⟨0⟩ h hmap)
  have hcM : color ⟨1⟩ = true := by
    obtain ⟨es, j, hj, _, hc⟩ := g.2.2 ⟨0⟩ rfl
    have hmap : (lmForget.map ρM).toFun (some j) = some (⟨0⟩ : ULift.{u} (Fin 1)) := by
      rw [← hgm]
      exact (g.1.2.2 _ _).1 (by rw [hj]; simp)
    have hj' : j = ⟨1⟩ := by
      change (FinitePointed.ρ (FinitePointed.obj 2) ⟨1⟩).toFun (some j) = _ at hmap
      obtain ⟨a, ha, hu⟩ := FinitePointed.isInert_ρ (FinitePointed.obj 2) ⟨1⟩ ⟨0⟩
      exact Option.some.inj ((hu _ hmap).trans ((hu (some ⟨1⟩) (by rfl)).symm))
    exact hj' ▸ hc
  have hcolor : color = fun i ↦ decide (i.down = 1) := by
    funext i
    rcases i with ⟨i⟩
    fin_cases i
    · exact hcA
    · exact hcM
  exact congrArg (LMObj.mk (FinitePointed.obj 2)) hcolor

private theorem exists_actionTuple {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} (hq : isOperadCocartesianFibration lmMap q)
    (hrA : IsCocartesianEdge lmMap.{u} (nerveEdge ρA)) (hrM : IsCocartesianEdge lmMap.{u} (nerveEdge ρM))
    (Mbar : (LMod q : SSet.{u}) _⦋0⦌) {M₀ : (fiberM q) _⦋0⦌}
    (lam : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)) :
    ∃ (v c d : (Δ[1] : SSet.{u}) ⟶ O) (σA σM σF σact : (Δ[2] : SSet.{u}) ⟶ O),
      IsActionCompositeTuple q Mbar M₀ lam v c d σA σM σF σact := by
  let mbar : LM ⟶ O := overMap ((LMod q).ι.app (op ⦋0⦌) Mbar)
  have hmbar : mbar ≫ q = 𝟙 _ := overMap_over _
  have hp : HigherAlgebra.Operad.IsInfinityOperad (q ≫ lmMap) := hq.2
  have hA : EdgeOver q ((nerve.edgeMk ρA).map mbar) ρA := section_edgeOver ρA hmbar
  have hM := moduleFiber_edgeOver lam
  let A := mbar.app (op ⦋0⦌) (nerveEquiv.symm objA)
  let M := (fiberMProj q).app (op ⦋0⦌) M₀
  obtain ⟨x, e, _, he⟩ := hp.2.2 (FinitePointed.obj 2) (vertexPair A M) (by
    rintro ⟨i⟩
    fin_cases i
    · exact (edgeOver_comp_lmMap hA).target
    · exact (edgeOver_comp_lmMap hM).source)
  let pA : Edge x A := e ⟨0⟩
  let pM : Edge x M := e ⟨1⟩
  have hpA : IsCocartesianLift (q ≫ lmMap) pA (lmForget.map ρA) := he ⟨0⟩
  have hpM : IsCocartesianLift (q ≫ lmMap) pM (lmForget.map ρM) := he ⟨1⟩
  let X := nerveEquiv (q.app (op ⦋0⦌) x)
  have hx : q.app (op ⦋0⦌) x = ComposableArrows.mk₀ X :=
    (Equiv.symm_apply_apply nerveEquiv _).symm
  obtain ⟨f, hf⟩ := exists_edgeOver pA hx hA.target
  obtain ⟨g, hg⟩ := exists_edgeOver pM hx hM.source
  have hbase : X.base = FinitePointed.obj 2 :=
    congrArg nerveEquiv ((edgeOver_comp_lmMap hf).source.symm.trans hpA.1.source)
  have hx' := hx.trans (congrArg ComposableArrows.mk₀
    (lm_source_of_projections f g hbase ((edgeOver_comp_lmMap hf).symm.trans hpA.1)
      ((edgeOver_comp_lmMap hg).symm.trans hpM.1)))
  have hpa : EdgeOver q pA ρA :=
    edgeOver_lm_of_edgeOver_forget hx' hA.target
      (forget_lm_projA.symm ▸ FinitePointed.isInert_ρ (FinitePointed.obj 2) ⟨0⟩) hpA.1
  have hpm : EdgeOver q pM ρM :=
    edgeOver_lm_of_edgeOver_forget hx' hM.source
      (forget_lm_projM.symm ▸ FinitePointed.isInert_ρ (FinitePointed.obj 2) ⟨1⟩) hpM.1
  have hpa' : IsCocartesianEdge q (SSet.yonedaEquiv.symm pA.edge) :=
    (isCocartesianEdge_projection_iff hq.1 ρA hrA
      ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ hpa))).2 hpA.2
  have hpm' : IsCocartesianEdge q (SSet.yonedaEquiv.symm pM.edge) :=
    (isCocartesianEdge_projection_iff hq.1 ρM hrM
      ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ hpm))).2 hpM.2
  exact exists_actionTuple_of_projections hq hrA hrM Mbar lam pA pM ⟨hpa, hpa'⟩ ⟨hpm, hpm'⟩

private theorem faceOfTriangle {O : SSet.{u}} {σ : (Δ[2] : SSet.{u}) ⟶ O}
    (i : Fin 3) {v : (Δ[1] : SSet.{u}) ⟶ O} (h : stdSimplex.δ i ≫ σ = v) :
    O.δ i (SSet.yonedaEquiv σ) = SSet.yonedaEquiv v :=
  (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg _ h)

private theorem map_faceOfTriangle {O : SSet.{u}} {q : O ⟶ LM.{u}} {σ : (Δ[2] : SSet.{u}) ⟶ O}
    {X Y Z : LMObj.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} (hσ : σ ≫ q = nerveTwoSimplex f g)
    (i : Fin 3) {x y : O _⦋0⦌} {v : Edge x y} (hv : O.δ i (SSet.yonedaEquiv σ) = v.edge) :
    q.app (op ⦋1⦌) v.edge = LM.δ i (ComposableArrows.mk₂ f g) := by
  have h : q.app (op ⦋2⦌) (SSet.yonedaEquiv σ) = ComposableArrows.mk₂ f g :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg (SSet.yonedaEquiv (X := LM.{u})) hσ).trans (Equiv.apply_symm_apply _ _))
  exact (congrArg (fun w ↦ q.app (op ⦋1⦌) w) hv.symm).trans
    ((SSet.δ_naturality_apply q i _).trans (congrArg (LM.δ i) h))

private theorem edgeMap_faceOfTriangle {O : SSet.{u}} {σ : (Δ[2] : SSet.{u}) ⟶ O} (i : Fin 3)
    {x y : O _⦋0⦌} (v : Edge x y) (hv : O.δ i (SSet.yonedaEquiv σ) = v.edge) :
    SSet.yonedaEquiv.symm v.edge = stdSimplex.δ i ≫ σ :=
  (congrArg SSet.yonedaEquiv.symm hv.symm).trans
    ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm.trans
      (congrArg (stdSimplex.δ i ≫ ·) (Equiv.symm_apply_apply _ _)))

private structure ActionView {O : SSet.{u}} (q : O ⟶ LM.{u}) {Y A M₀ M : O _⦋0⦌}
    (a : Edge Y A) (m μ : Edge Y M) (l : Edge M₀ M) (act : (Δ[1] : SSet.{u}) ⟶ O) where
  x : O _⦋0⦌
  pA : Edge x A
  pM : Edge x M₀
  e : Edge x Y
  g : Edge x M
  hx : IsDirectSum (N := FinitePointed.obj 2) (q ≫ lmMap) (vertexPair A M₀) x (edgePair pA pM)
  hy : IsDirectSum (N := FinitePointed.obj 2) (q ≫ lmMap) (vertexPair A M) Y (edgePair a m)
  he : EdgeOver (q ≫ lmMap) e (𝟙 (FinitePointed.obj 2))
  ha : homMk e ≫ homMk a = homMk pA
  hm : homMk e ≫ homMk m = homMk pM ≫ homMk l
  hg : Edge.CompStruct e μ g
  hact : SSet.yonedaEquiv.symm g.edge = act

private theorem exists_actionView {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} (hq : isOperadCocartesianFibration lmMap q)
    (hrA : IsCocartesianEdge lmMap.{u} (nerveEdge ρA)) (hrM : IsCocartesianEdge lmMap.{u} (nerveEdge ρM))
    {Mbar : (LMod q : SSet.{u}) _⦋0⦌} {M₀ : (fiberM q) _⦋0⦌}
    {lam : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)}
    {v c d : (Δ[1] : SSet.{u}) ⟶ O} {σA σM σF σact : (Δ[2] : SSet.{u}) ⟶ O}
    (ht : IsActionCompositeTuple q Mbar M₀ lam v c d σA σM σF σact) :
    let mbar : LM ⟶ O := overMap ((LMod q).ι.app (op ⦋0⦌) Mbar)
    Nonempty (ActionView q ((nerve.edgeMk ρA).map mbar) ((nerve.edgeMk ρM).map mbar)
      ((nerve.edgeMk actMor).map mbar) (moduleEdge Mbar lam) (stdSimplex.δ 1 ≫ σact)) := by
  intro mbar
  obtain ⟨hA, hA₂, hA₀, hA₁, hM, hM₂, hM₀, hM₁, hF, hF₂, hpM, hF₀, hF₁, hact, hact₂, hact₀⟩ := ht
  let tA := SSet.yonedaEquiv σA
  let tM := SSet.yonedaEquiv σM
  let tF := SSet.yonedaEquiv σF
  let tG := SSet.yonedaEquiv σact
  let X := O.δ 1 (SSet.yonedaEquiv v)
  let a := (nerve.edgeMk ρA).map mbar
  let m := (nerve.edgeMk ρM).map mbar
  let μ := (nerve.edgeMk actMor).map mbar
  let l := moduleEdge Mbar lam
  have ha₂ := faceOfTriangle 2 hA₂
  have hm₂ := faceOfTriangle 2 hM₂
  have hf₂ := faceOfTriangle 2 hF₂
  have hg₂ := faceOfTriangle 2 hact₂
  have ha₀ : O.δ (0 : Fin 3) tA = a.edge := (faceOfTriangle 0 hA₀).trans
    ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))
  have hm₀ : O.δ (0 : Fin 3) tM = m.edge := (faceOfTriangle 0 hM₀).trans
    ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))
  have hf₀ : O.δ (0 : Fin 3) tF = l.edge := (faceOfTriangle 0 hF₀).trans
    ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))
  have hg₀ : O.δ (0 : Fin 3) tG = μ.edge := (faceOfTriangle 0 hact₀).trans
    ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))
  have hFD : O.δ (1 : Fin 3) tF = O.δ (1 : Fin 3) tM :=
    (faceOfTriangle 1 hF₁).trans (faceOfTriangle 1 hM₁).symm
  let e : Edge X (mbar.app (op ⦋0⦌) (nerveEquiv.symm objAM)) := Edge.mk (SSet.yonedaEquiv v) rfl
    ((congrArg (O.δ 0) ha₂.symm).trans
      ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) tA).trans
        ((congrArg (O.δ 1) ha₀).trans a.src_eq)))
  let pA : Edge X (mbar.app (op ⦋0⦌) (nerveEquiv.symm objA)) := Edge.mk (O.δ 1 tA)
    ((O.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) tA).symm.trans (congrArg (O.δ 1) ha₂))
    ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) tA).trans
      ((congrArg (O.δ 0) ha₀).trans a.tgt_eq))
  let pM : Edge X ((fiberMProj q).app (op ⦋0⦌) M₀) := Edge.mk (O.δ 2 tF)
    ((O.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) tF).trans
      ((congrArg (O.δ 1) hFD).trans
        ((O.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) tM).symm.trans
          (congrArg (O.δ 1) hm₂))))
    ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) tF).trans
      ((congrArg (O.δ 1) hf₀).trans l.src_eq))
  let diag : Edge X (mbar.app (op ⦋0⦌) (nerveEquiv.symm objM)) := Edge.mk (O.δ 1 tM)
    ((O.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) tM).symm.trans (congrArg (O.δ 1) hm₂))
    ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) tM).trans
      ((congrArg (O.δ 0) hm₀).trans m.tgt_eq))
  let g : Edge X (mbar.app (op ⦋0⦌) (nerveEquiv.symm objM)) := Edge.mk (O.δ 1 tG)
    ((O.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) tG).symm.trans (congrArg (O.δ 1) hg₂))
    ((O.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) tG).trans
      ((congrArg (O.δ 0) hg₀).trans μ.tgt_eq))
  have τA : Edge.CompStruct e a pA := Edge.CompStruct.mk tA ha₂ ha₀ rfl
  have τM : Edge.CompStruct e m diag := Edge.CompStruct.mk tM hm₂ hm₀ rfl
  have τF : Edge.CompStruct pM l diag := Edge.CompStruct.mk tF rfl hf₀ hFD
  have τG : Edge.CompStruct e μ g := Edge.CompStruct.mk tG hg₂ hg₀ rfl
  have eQ : EdgeOver q e (𝟙 objAM) := (map_faceOfTriangle hA 2 (v := e) ha₂).trans (nerve.δ₂_mk₂_eq _ _)
  have pAQ : EdgeOver q pA ρA :=
    (map_faceOfTriangle hA 1 (v := pA) rfl).trans ((nerve.δ₁_mk₂_eq _ _).trans (congrArg _ (Category.id_comp _)))
  have pMQ : EdgeOver q pM ρM := (map_faceOfTriangle hF 2 (v := pM) rfl).trans (nerve.δ₂_mk₂_eq _ _)
  have pAc : IsCocartesianEdge (q ≫ lmMap) (SSet.yonedaEquiv.symm pA.edge) :=
    (isCocartesianEdge_projection_iff hq.1 ρA hrA
      ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ pAQ))).1
        ((edgeMap_faceOfTriangle (σ := σA) 1 pA rfl).symm ▸ hA₁)
  have pMc : IsCocartesianEdge (q ≫ lmMap) (SSet.yonedaEquiv.symm pM.edge) :=
    (isCocartesianEdge_projection_iff hq.1 ρM hrM
      ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ pMQ))).1
        (((edgeMap_faceOfTriangle (σ := σF) 2 pM rfl).trans hF₂).symm ▸ hpM)
  have aQ : EdgeOver q a ρA := section_edgeOver _ (overMap_over _)
  have mQ : EdgeOver q m ρM := section_edgeOver _ (overMap_over _)
  have ac : IsCocartesianEdge (q ≫ lmMap) (SSet.yonedaEquiv.symm a.edge) :=
    (SSet.yonedaEquiv_symm_comp _ _).symm ▸ moduleSection_cocartesian_projection ρA hrA
      (forget_lm_projA.symm ▸ FinitePointed.isInert_ρ (FinitePointed.obj 2) ⟨0⟩) Mbar
  have mc : IsCocartesianEdge (q ≫ lmMap) (SSet.yonedaEquiv.symm m.edge) :=
    (SSet.yonedaEquiv_symm_comp _ _).symm ▸ moduleSection_cocartesian_projection ρM hrM
      (forget_lm_projM.symm ▸ FinitePointed.isInert_ρ (FinitePointed.obj 2) ⟨1⟩) Mbar
  refine ⟨⟨X, pA, pM, e, g, ?_, ?_, ?_, homMk_comp_homMk τA,
    (homMk_comp_homMk τM).trans (homMk_comp_homMk τF).symm, τG,
    edgeMap_faceOfTriangle (σ := σact) 1 g rfl⟩⟩
  · refine ⟨(edgeOver_comp_lmMap pAQ).source, fun i ↦ ?_⟩
    rcases i with ⟨i⟩
    fin_cases i
    · exact ⟨edgeOver_comp_lmMap pAQ, pAc⟩
    · exact ⟨edgeOver_comp_lmMap pMQ, pMc⟩
  · refine ⟨(edgeOver_comp_lmMap aQ).source, fun i ↦ ?_⟩
    rcases i with ⟨i⟩
    fin_cases i
    · exact ⟨edgeOver_comp_lmMap aQ, ac⟩
    · exact ⟨edgeOver_comp_lmMap mQ, mc⟩
  · exact (lmForget.map_id objAM) ▸ edgeOver_comp_lmMap eQ

private theorem actionView_component_classes {O : SSet.{u}} {q : O ⟶ LM.{u}} {Y A M₀ M : O _⦋0⦌}
    {a : Edge Y A} {m μ : Edge Y M} {l : Edge M₀ M} {act : (Δ[1] : SSet.{u}) ⟶ O}
    (w : ActionView q a m μ l act) (i : ULift.{u} (Fin 2)) :
    homMk w.e ≫ homMk (edgePair a m i) =
      homMk (edgePair w.pA w.pM i) ≫ homMk
        (two (P := fun j ↦ Edge (vertexPair A M₀ ⟨j⟩) (vertexPair A M ⟨j⟩)) (Edge.id A) l i) := by
  rcases i with ⟨i⟩
  fin_cases i
  · change homMk w.e ≫ homMk a = homMk w.pA ≫ homMk (Edge.id A)
    rw [homMk_id, Category.comp_id]
    exact w.ha
  · exact w.hm

/-- The coCartesian inert projections in the chosen model of the left-module operad supply
all three well-definedness clauses of the free left-module action. -/
private theorem freeLeftModule_of_projections
    (hrA : IsCocartesianEdge lmMap.{u} (nerveEdge ρA))
    (hrM : IsCocartesianEdge lmMap.{u} (nerveEdge ρM)) :
    HASpec.freeLeftModule.{u} := by
  intro O _ q hq Mbar M₀ lam
  have : InnerFibration q := (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq.1 |>.1
  have hp : HigherAlgebra.Operad.IsInfinityOperad (q ≫ lmMap) := hq.2
  refine ⟨exists_actionTuple hq hrA hrM Mbar lam, ?_,
    fun _ h ↦ freeLeftModule_homotopy_invariant h⟩
  intro v c d σA σM σF σact ht
  have hfree : IsFreeLeftModule q Mbar M₀ lam ↔ IsCocartesianEdge q (stdSimplex.δ 1 ≫ σact) := by
    refine ⟨?_, fun h ↦ ⟨v, c, d, σA, σM, σF, σact, ht, h⟩⟩
    rintro ⟨v', c', d', σA', σM', σF', σact', ht', h⟩
    obtain ⟨w⟩ := exists_actionView hq hrA hrM ht
    obtain ⟨w'⟩ := exists_actionView hq hrA hrM ht'
    have hc := isCocartesianEdge_action_congr hp.2.1 w.hx w'.hx w.hy w.he w'.he
      (fun _ ↦ rfl) (actionView_component_classes w) (actionView_component_classes w') w.hg w'.hg
    rw [w.hact, w'.hact] at hc
    exact hc.2 h
  refine ⟨hfree, ?_⟩
  intro c₀ f τ hτ hfirst hc hlong hlast
  rw [hfree, ← hlong, ← hlast]
  exact isCocartesianEdge_action_iff_isEquivalenceEdge τ hτ (hfirst.symm ▸ hc)

private theorem projection_fiber {α : Type u} (l : List α) (a : α) (P : Prop) [Decidable P]
    (hn : l.Nodup) (hm : ∀ i, i ∈ l ↔ i = a ∧ P) :
    l = if P then [a] else [] := by
  split
  · rename_i hp
    have ha := (hm a).2 ⟨rfl, hp⟩
    cases l with
    | nil => cases ha
    | cons b t =>
      obtain rfl := ((hm b).1 List.mem_cons_self).1
      have ht : t = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi ↦ by
        have h := ((hm i).1 (List.mem_cons_of_mem _ hi)).1
        exact (List.nodup_cons.1 hn).1 (h ▸ hi)
      rw [ht]
  · rename_i hp
    exact List.eq_nil_iff_forall_not_mem.2 fun i hi ↦ hp ((hm i).1 hi).2

private theorem strong_projection (a : ULift.{u} (Fin 2)) (c : Bool)
    (p : objAM.{u} ⟶ (⟨FinitePointed.obj 1, fun _ ↦ c⟩ : LMObj.{u}))
    (hc : objAM.isModule a = c)
    (hp : ∀ i : ULift.{u} (Fin 2), p.1.1.1.toFun (some i) = if i = a then some (⟨0⟩ : ULift.{u} (Fin 1)) else none)
    (hl : ∀ i, p.1.1.2 i = [a]) :
    lmForget.IsStronglyCocartesian (lmForget.map p) p where
  universal_property' {Z} g φ _ := by
    classical
    have he : lmForget.map p ≫ g = lmForget.map φ := IsHomLift.eq_of_isHomLift lmForget _ φ
    let z : ULift.{u} (Fin 1) := ⟨0⟩
    let hit (j : ULift.{u} (Fin Z.base.arity)) := g.toFun (some z) = some j
    have hm (j) (i) : i ∈ φ.1.1.2 j ↔ i = a ∧ hit j := by
      rw [φ.1.2.2]
      change (lmForget.map φ).toFun (some i) = some j ↔ _
      rw [← he]
      change g.toFun (p.1.1.1.toFun (some i)) = some j ↔ _
      rw [hp]
      by_cases h : i = a
      · simp only [h, ↓reduceIte, true_and]; rfl
      · simp only [h, ↓reduceIte, false_and]
        change g.toFun none = some j ↔ False
        rw [g.map_point]
        simp
    have hf (j) := projection_fiber _ a (hit j) (φ.1.2.1 j) (hm j)
    let χ : (⟨FinitePointed.obj 1, fun _ ↦ c⟩ : LMObj.{u}) ⟶ Z :=
      ⟨⟨(g, fun j ↦ if hit j then [z] else []), fun j ↦ by by_cases h : hit j <;> simp [h],
        fun j i ↦ by
          have hi : i = z := ULift.ext (Subsingleton.elim _ _)
          subst i
          change z ∈ (if hit j then [z] else []) ↔ hit j
          by_cases h : hit j <;> simp [h]⟩,
        fun i j hi hij ↦ by
          have ei : i = z := ULift.ext (Subsingleton.elim _ _)
          subst i
          exact φ.2.1 a j (hc.trans hi) ((φ.1.2.2 j a).1 ((hm j a).2 ⟨rfl, hij⟩)),
        fun j hj ↦ by
          obtain ⟨es, m, hem, _, hmc⟩ := φ.2.2 j hj
          have hmem : m ∈ φ.1.1.2 j := by simp [hem]
          obtain ⟨rfl, hh⟩ := (hm j m).1 hmem
          exact ⟨[], z, (by simp [hh]), (fun _ h ↦ by cases h), hc.symm.trans hmc⟩⟩
    refine ⟨χ, ⟨IsHomLift.map (p := lmForget) χ, ?_⟩, fun ψ ⟨hψ, _⟩ ↦ ?_⟩
    · refine Subtype.ext (Subtype.ext (Prod.ext he (funext fun j ↦ ?_)))
      change (if hit j then [z] else []).flatMap p.1.1.2 = φ.1.1.2 j
      rw [hf]
      split <;> simp [hl]
    · have e : g = lmForget.map ψ := IsHomLift.eq_of_isHomLift lmForget g ψ
      refine Subtype.ext (Subtype.ext (Prod.ext e.symm (funext fun j ↦ ?_)))
      apply projection_fiber _ z (hit j) (ψ.1.2.1 j)
      intro i
      have hi : i = z := ULift.ext (Subsingleton.elim _ _)
      subst i
      rw [ψ.1.2.2]
      change (lmForget.map ψ).toFun (some z) = some j ↔ _
      rw [← e, and_iff_right rfl]

private theorem strong_ρA :
    lmForget.IsStronglyCocartesian (lmForget.map ρA.{u}) ρA :=
  strong_projection ⟨0⟩ false ρA rfl (fun ⟨i⟩ ↦ by fin_cases i <;> rfl) (fun _ ↦ rfl)

private theorem strong_ρM :
    lmForget.IsStronglyCocartesian (lmForget.map ρM.{u}) ρM :=
  strong_projection ⟨1⟩ true ρM rfl (fun ⟨i⟩ ↦ by fin_cases i <;> rfl) (fun _ ↦ rfl)

/-- HA 4.2.4.1. The free left-module criterion for the induced action composite. -/
public theorem freeLeftModule : HASpec.freeLeftModule.{u} :=
  freeLeftModule_of_projections
    (isCocartesianLift_nerveMap (F := lmForget) ρA _ (h := strong_ρA)).2
    (isCocartesianLift_nerveMap (F := lmForget) ρM _ (h := strong_ρM)).2

end HABook
