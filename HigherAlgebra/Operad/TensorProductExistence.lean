module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Operad.PreoperadSmash
public import HigherAlgebra.Quasicategory.FiberwiseDiagrams
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherAlgebra.MarkedSimplicialSet.CotensorLifting
import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyne
import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyneOver
import HigherAlgebra.MarkedSimplicialSet.MappingSpaceInclusion
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Operad.NaturalPreoperad
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.MapsOverRestrictionTests
import HigherAlgebra.Quasicategory.PointwiseRelativeLimits
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter3.SharpSliceEnrichment
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter6.FiniteLimitCompletionSelectedFibers
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences

/-!
# Existence of tensor products of ∞-operads

For any ∞-operad `s : X ⟶ N(Fin∗)` and any simplicial set `K`, the simplicial set
`fiberwiseDiagrams K s` of `K`-indexed diagrams in the fibers of `s` is again an ∞-operad whose
inert edges are detected pointwise at the vertices of `K`
(`IsInfinityOperad.fiberwiseDiagrams_inert`).

Combining this with the marked operadic replacement `exists_markedOperad_replacement` of the marked
product `preoperadProductOver F hF (naturalPreoperad p) (naturalPreoperad q)` yields a tensor
product of any pair of ∞-operads `p` and `q` over any bifunctor `F` on `Fin∗` preserving pairs of
inert morphisms (`exists_operadTensorProduct`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
open Opposite SSet
open HigherToposTheory (IsCocartesianEdge MarkedSSet MarkedSSetOver comp_evalAtVertex evalAtVertex
  leftFibrationCotensorFibreIso leftFibrationCotensorFibreIso_hom_fst nerveEdge nerveProdComparison
  simplicialGeometricWeakEquivalences)
open HigherToposTheory.FiniteLimitColimit (homotopyInverse_iff_geometricWeakEquivalence)
open HigherToposTheory.MarkedSSet (flat sharpMapOverPrecomp sharpSliceEnrichment_whiskerRight)
open LeanFormalizations.Quasicategories (kanComplex_equivalenceCore)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

/-! ### Diagrams in the fibers of an ∞-operad -/

section FiberwiseDiagrams

private theorem categoricalEquivalences_lift_ihom {ι : Type u} {A : SSet.{u}} {B : ι → SSet.{u}}
    [A.Quasicategory] [∀ i, (B i).Quasicategory] (K : SSet.{u}) {F : ∀ i, A ⟶ B i}
    (hF : categoricalEquivalences (Pi.lift F)) {A' : SSet.{u}} {B' : ι → SSet.{u}}
    (e : A' ≅ (ihom K).obj A) (e' : ∀ i, B' i ≅ (ihom K).obj (B i)) :
    categoricalEquivalences (Pi.lift fun i ↦ e.hom ≫ (ihom K).map (F i) ≫ (e' i).inv) := by
  have : (∏ᶜ B).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors inferInstance
  have h : Pi.lift (fun i ↦ e.hom ≫ (ihom K).map (F i) ≫ (e' i).inv) =
      e.hom ≫ (ihom K).map (Pi.lift F) ≫ piComparison (ihom K) _ ≫
        Limits.Pi.map fun i ↦ (e' i).inv := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp only [Limits.Pi.lift_comp_π, Category.assoc, Limits.Pi.map_π, piComparison_comp_π_assoc]
    rw [← Functor.map_comp_assoc, Limits.Pi.lift_comp_π]
  rw [h]
  have : IsIso (Limits.Pi.map fun i ↦ (e' i).inv) := inferInstance
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (hF.ihom_map K) (categoricalEquivalences.of_isIso _))

@[reassoc]
private theorem whiskerLeft_ι₀_associator_inv (K A : SSet.{u}) :
    K ◁ (ι₀ : A ⟶ _) ≫ (α_ K A Δ[1]).inv = ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp [SSet.comp_const]

@[reassoc]
private theorem whiskerLeft_ι₁_associator_inv (K A : SSet.{u}) :
    K ◁ (ι₁ : A ⟶ _) ≫ (α_ K A Δ[1]).inv = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp [SSet.comp_const]

@[reassoc]
private theorem lift_const_associator_inv {K A B : SSet.{u}} (k : K _⦋0⦌) (a : A _⦋0⦌) :
    lift (SSet.const a) (𝟙 B) ≫ lift (SSet.const k) (𝟙 _) ≫ (α_ K A B).inv =
      lift (SSet.const a ≫ lift (SSet.const k) (𝟙 _)) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  · simp

private theorem const_comp_nerveEdge {A : SSet.{u}} {M N : FinitePointed.{u}} (f : M ⟶ N) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ nerveEdge f : A ⟶ FinitePointed.nerve.{u}) =
      SSet.const (ComposableArrows.mk₀ M) ∧
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ nerveEdge f : A ⟶ FinitePointed.nerve.{u}) =
      SSet.const (ComposableArrows.mk₀ N) := by
  let g := nerve.edgeMk f
  have h (i : Fin 2) : (SSet.const (stdSimplex.obj₀Equiv.symm i) : A ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from A ≫ SSet.const (stdSimplex.obj₀Equiv.symm i) :=
    (SSet.comp_const _ _).symm
  constructor
  · rw [h, ← stdSimplex.δ_one_eq_const, Category.assoc]
    exact (congrArg _ g.δ_one_yonedaEquiv_symm).trans
      ((congrArg _ (SSet.yonedaEquiv_symm_zero _)).trans (SSet.comp_const _ _))
  · rw [h, ← stdSimplex.δ_zero_eq_const, Category.assoc]
    exact (congrArg _ g.δ_zero_yonedaEquiv_symm).trans
      ((congrArg _ (SSet.yonedaEquiv_symm_zero _)).trans (SSet.comp_const _ _))

/-- If `s : X ⟶ N(Fin∗)` is an ∞-operad and `K` is any simplicial set, then the simplicial set
`fiberwiseDiagrams K s` of `K`-indexed diagrams in the fibers of `s` is an ∞-operad whose inert
edges are those lying over inert morphisms of `Fin∗` that evaluate to inert edges of `X` at every
vertex of `K`. -/
theorem IsInfinityOperad.fiberwiseDiagrams_inert {X : SSet.{u}} [X.Quasicategory]
    {s : X ⟶ FinitePointed.nerve.{u}} (hs : IsInfinityOperad s) (K : SSet.{u}) :
    ∃ _ : (fiberwiseDiagrams K s).Quasicategory,
      IsInfinityOperad (fiberwiseDiagrams.proj K s) ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ fiberwiseDiagrams K s,
          IsInertEdge (fiberwiseDiagrams.proj K s) e ↔
            e ≫ fiberwiseDiagrams.proj K s ∈ inertEdges.{u} ∧
              ∀ k : K _⦋0⦌, IsInertEdge s (e ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X) := by
  have : HasTerminal (MarkedOver inertEdges.{u}) :=
    (isTerminalBase const_mem_inertEdges).hasTerminal
  have : InnerFibration s := (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 ‹_›
  -- The marked simplicial set on `fiberwiseDiagrams K s` with pointwise inert edges marked.
  let M : MarkedSSet.{u} :=
    { obj := fiberwiseDiagrams K s
      marked := {e | e ≫ fiberwiseDiagrams.proj K s ∈ inertEdges.{u} ∧
        ∀ k : K _⦋0⦌, IsInertEdge s (e ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X)}
      const_mem := fun x ↦ ⟨by
          rw [SSet.const_comp]
          exact const_mem_inertEdges _,
        fun k ↦ by
          rw [SSet.const_comp]
          exact (marked_naturalPreoperad s).le (MarkedSSet.const_mem _ _)⟩ }
  let Z_K : MarkedOver inertEdges.{u} :=
    ⟨MarkedSSetOver.mk M (fiberwiseDiagrams.proj K s), fun _ he ↦ he.1⟩
  let B : MarkedSSet.{u} := (base const_mem_inertEdges.{u}).obj.left
  let pZ : (naturalPreoperad s).obj.left ⟶ B :=
    ((isTerminalBase const_mem_inertEdges).from (naturalPreoperad s)).hom.left
  have hpZ : leftMarkedAnodyne.rlp pZ := by
    have : InnerFibration (naturalPreoperad s).obj.hom.hom := ‹InnerFibration s›
    have hl : IsLocal (leftMarkedAnodyneOver inertEdges) (naturalPreoperad s) :=
      isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.2
        ⟨inferInstance, marked_naturalPreoperad s, hs.1⟩
    exact (leftMarkedAnodyneOver_rlp_iff _).1
      ((isLocal_leftMarkedAnodyneOver_iff const_mem_inertEdges _).1 hl)
  -- `Z_K` is local for left marked anodyne maps over `inertEdges`.
  have hloc : IsLocal (leftMarkedAnodyneOver inertEdges) Z_K := by
    rw [isLocal_leftMarkedAnodyneOver_iff const_mem_inertEdges
      ((isTerminalBase const_mem_inertEdges).from Z_K), leftMarkedAnodyneOver_rlp_iff]
    intro U V i hi
    refine ⟨fun {a b} sq ↦ ?_⟩
    have ha_mem : ∀ {γ : (Δ[1] : SSet.{u}) ⟶ K ⊗ U.obj},
        γ ∈ (flat.obj K ⊗ U).marked →
          γ ≫ uncurry (a.hom ≫ fiberwiseDiagrams.ι K s) ∈ (naturalPreoperad s).obj.left.marked := by
      intro γ hγ
      obtain ⟨hγ₁, hγ₂⟩ := (MarkedSSet.mem_tensorObj_marked_iff (flat.obj K) U γ).1 hγ
      obtain ⟨k, hk⟩ := hγ₁
      have hγ_eq : γ = lift (SSet.const k) (γ ≫ snd K U.obj) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst]
          exact hk.symm
        · rw [lift_snd]
      have hcomp : γ ≫ uncurry (a.hom ≫ fiberwiseDiagrams.ι K s) =
          (γ ≫ snd K U.obj ≫ a.hom) ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X := by
        rw [comp_evalAtVertex, ← Category.assoc (γ ≫ snd K U.obj ≫ a.hom), ← Category.assoc,
          comp_lift, SSet.comp_const, Category.comp_id]
        conv_lhs => rw [hγ_eq]
        rw [uncurry_natural_left, lift_whiskerLeft_assoc, Category.assoc]
      rw [hcomp, marked_naturalPreoperad s]
      exact (a.map_mem hγ₂).2 k
    let a' : flat.obj K ⊗ U ⟶ (naturalPreoperad s).obj.left :=
      ⟨uncurry (a.hom ≫ fiberwiseDiagrams.ι K s), ha_mem⟩
    have hsq : CommSq a' (flat.obj K ◁ i) pZ (snd (flat.obj K) V ≫ b) := ⟨by
      apply MarkedSSet.hom_ext
      change uncurry (a.hom ≫ fiberwiseDiagrams.ι K s) ≫ s = (K ◁ i.hom) ≫ snd K V.obj ≫ b.hom
      rw [fiberwiseDiagrams.uncurry_comp, whiskerLeft_snd_assoc]
      exact congrArg (snd K U.obj ≫ ·) (congrArg MarkedSSet.Hom.hom sq.w)⟩
    have hi' : leftMarkedAnodyne (flat.obj K ◁ i) := by
      have e : Arrow.mk (flat.obj K ◁ i) ≅ Arrow.mk (i ▷ flat.obj K) :=
        Arrow.isoMk (β_ (flat.obj K) U) (β_ (flat.obj K) V)
          (BraidedCategory.braiding_naturality_right (flat.obj K) i).symm
      exact (leftMarkedAnodyne.arrow_mk_iso_iff e).2 (leftMarkedAnodyne_whiskerRight hi (flat.obj K))
    have : HasLiftingProperty (flat.obj K ◁ i) pZ := hpZ _ hi'
    let h := hsq.lift
    let h₀ : K ⊗ V.obj ⟶ X := h.hom
    have hw : h₀ ≫ s = snd K V.obj ≫ b.hom :=
      congrArg MarkedSSet.Hom.hom hsq.fac_right
    obtain ⟨l₀, hl₁, hl₂⟩ :=
      fiberwiseDiagrams.exists_lift (K := K) (p := s) (A := V.obj) h₀ b.hom hw
    have hl_mem : ∀ {e : (Δ[1] : SSet.{u}) ⟶ V.obj}, e ∈ V.marked → e ≫ l₀ ∈ M.marked := by
      intro e he
      refine ⟨by rw [Category.assoc, hl₂]; exact b.map_mem he, fun k ↦ ?_⟩
      have hcomp : (e ≫ l₀) ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X =
          lift (SSet.const k) e ≫ h₀ := by
        rw [Category.assoc, ← Category.assoc l₀, hl₁, comp_evalAtVertex, uncurry_curry,
          ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
      rw [hcomp]
      have hmem : (lift (SSet.const k) e : (Δ[1] : SSet.{u}) ⟶ (flat.obj K ⊗ V).obj) ∈
          (flat.obj K ⊗ V).marked :=
        (MarkedSSet.mem_tensorObj_marked_iff (flat.obj K) V _).2
          ⟨⟨k, (lift_fst (X := (flat.obj K).obj) (Y := V.obj) (SSet.const k) e).symm⟩,
           (lift_snd (X := (flat.obj K).obj) (Y := V.obj) (SSet.const k) e).symm ▸ he⟩
      exact (marked_naturalPreoperad s).le (h.map_mem hmem)
    let l : V ⟶ M := ⟨l₀, hl_mem⟩
    refine ⟨⟨⟨l, MarkedSSet.hom_ext ?_, MarkedSSet.hom_ext hl₂⟩⟩⟩
    apply pullback.hom_ext
    · change (i.hom ≫ l₀) ≫ fiberwiseDiagrams.ι K s = a.hom ≫ fiberwiseDiagrams.ι K s
      rw [Category.assoc, hl₁, ← curry_natural_left]
      exact (congrArg curry (congrArg MarkedSSet.Hom.hom hsq.fac_left)).trans (curry_uncurry _)
    · change (i.hom ≫ l₀) ≫ fiberwiseDiagrams.proj K s = a.hom ≫ fiberwiseDiagrams.proj K s
      rw [Category.assoc, hl₂]
      exact congrArg MarkedSSet.Hom.hom sq.w.symm
  -- From locality we immediately obtain inner fibrancy, quasicategory, marked = inert, HasInertLifts.
  obtain ⟨hiK, hmK, h₁⟩ := isLocal_leftMarkedAnodyneOver_iff_hasInertLifts.1 hloc
  have : InnerFibration (fiberwiseDiagrams.proj K s) := hiK
  have : (fiberwiseDiagrams K s).Quasicategory :=
    quasicategory_of_innerFibration (fiberwiseDiagrams.proj K s)
  have : Z_K.obj.left.obj.Quasicategory := ‹(fiberwiseDiagrams K s).Quasicategory›
  have : (naturalPreoperad s).obj.left.obj.Quasicategory := ‹X.Quasicategory›
  have h₁' : HasInertLifts (fiberwiseDiagrams.proj K s) := h₁
  have hInert : ∀ e : (Δ[1] : SSet.{u}) ⟶ fiberwiseDiagrams K s,
      IsInertEdge (fiberwiseDiagrams.proj K s) e ↔
        e ≫ fiberwiseDiagrams.proj K s ∈ inertEdges.{u} ∧
          ∀ k : K _⦋0⦌, IsInertEdge s (e ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X) :=
    fun e ↦ (Set.ext_iff.1 hmK e).symm
  -- HasSegalMappingSpaces follows from pointwise relative limits.
  have h₂ : HasSegalMappingSpaces (fiberwiseDiagrams.proj K s) := by
    refine (hasMarkedLimits_inertCone_iff hmK).1 fun N c hc ↦ ?_
    refine isRelativeLimitDiagram_fiberwiseDiagrams_of_pointwise s c fun k ↦ ?_
    have hck : IsMarkedCone (inertCone N) (naturalPreoperad s)
        (c ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X) := by
      refine ⟨?_, fun i ↦ ?_⟩
      · change (c ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X) ≫ s = inertCone N
        rw [Category.assoc, fiberwiseDiagrams.ι_evalAtVertex_comp]
        exact hc.1
      · rw [marked_naturalPreoperad s, ← Category.assoc]
        exact (hc.2 i).2 k
    exact (hasMarkedLimits_inertCone_iff (marked_naturalPreoperad s)).2 hs.2.1 N _ hck
  -- HasSegalObjects follows from categorical equivalences of fibers.
  have h₃ : HasSegalObjects (fiberwiseDiagrams.proj K s) := by
    refine (hasSegalObjects_iff_exists_categoricalEquivalences h₁' h₂).2 fun N ↦ ?_
    obtain ⟨F, hF, hF'⟩ := (hasSegalObjects_iff_exists_categoricalEquivalences hs.1 hs.2.1).1 hs.2.2 N
    let e (M : FinitePointed.{u}) :
        nerveFiber (fiberwiseDiagrams.proj K s) M ≅ (ihom K).obj (nerveFiber s M) :=
      leftFibrationCotensorFibreIso s K (SSet.const (ComposableArrows.mk₀ M))
    let FK (i : ULift.{u} (Fin N.arity)) :
        nerveFiber (fiberwiseDiagrams.proj K s) N ⟶
          nerveFiber (fiberwiseDiagrams.proj K s) (FinitePointed.obj 1) :=
      (e N).hom ≫ (ihom K).map (F i) ≫ (e (FinitePointed.obj 1)).inv
    refine ⟨FK, fun i ↦ ?_, categoricalEquivalences_lift_ihom K hF' (e N) fun _ ↦ e _⟩
    obtain ⟨H, h₀, h₁'', hp, hc⟩ := hF i
    let Y := nerveFiber (fiberwiseDiagrams.proj K s) N
    let h : K ⊗ (Y ⊗ Δ[1]) ⟶ X := (α_ K Y Δ[1]).inv ≫ (uncurry (e N).hom ▷ Δ[1]) ≫ H
    obtain ⟨L, hL, hL'⟩ := fiberwiseDiagrams.exists_lift (K := K) (p := s) h
      (snd _ _ ≫ nerveEdge (ρ N i)) (by
        simp only [h, Category.assoc]
        rw [hp, whiskerRight_snd_assoc, associator_inv_snd_assoc]
        rfl)
    have heN : (e N).hom ≫ (ihom K).map (nerveFiberι s N) =
        nerveFiberι (fiberwiseDiagrams.proj K s) N ≫ fiberwiseDiagrams.ι K s :=
      leftFibrationCotensorFibreIso_hom_fst s K (SSet.const (ComposableArrows.mk₀ N))
    have he1 : (e (FinitePointed.obj 1)).inv ≫
        nerveFiberι (fiberwiseDiagrams.proj K s) (FinitePointed.obj 1) ≫
          fiberwiseDiagrams.ι K s = (ihom K).map (nerveFiberι s (FinitePointed.obj 1)) := by
      rw [← leftFibrationCotensorFibreIso_hom_fst s K
        (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))), Iso.inv_hom_id_assoc]
    have hfst (M : FinitePointed.{u}) :
        nerveFiberι (fiberwiseDiagrams.proj K s) M ≫ fiberwiseDiagrams.proj K s =
          SSet.const (ComposableArrows.mk₀ M) :=
      pullback.condition.trans (SSet.comp_const _ _)
    refine ⟨L, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, hL', fun c ↦ ?_⟩
    · rw [Category.assoc, hL, ← curry_natural_left, whiskerLeft_ι₀_associator_inv_assoc,
        ι₀_comp_assoc, h₀, ← uncurry_natural_right, curry_uncurry, heN]
    · rw [Category.assoc, hL', ← Category.assoc, ι₀_snd, (const_comp_nerveEdge (ρ N i)).1, hfst]
    · rw [Category.assoc, hL, ← curry_natural_left, whiskerLeft_ι₁_associator_inv_assoc,
        ι₁_comp_assoc, h₁'', ← Category.assoc, curry_natural_right, ← uncurry_natural_right,
        curry_uncurry]
      simp only [FK, Category.assoc]
      rw [he1]
    · rw [Category.assoc, hL', ← Category.assoc, ι₁_snd, (const_comp_nerveEdge (ρ N i)).2,
        Category.assoc, hfst]
      exact (SSet.comp_const _ _).symm
    · refine ((hInert _).2 ⟨?_, fun k ↦ ?_⟩).2
      · rw [Category.assoc, hL', lift_snd_assoc, Category.id_comp]
        exact ⟨_, _, ρ N i, rfl, FinitePointed.isInert_ρ N i⟩
      · have hk : (lift (SSet.const c) (𝟙 _) ≫ L) ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X =
            lift (SSet.const ((lift (SSet.const k) (𝟙 _) ≫ uncurry (e N).hom).app (op ⦋0⦌) c))
              (𝟙 _) ≫ H := by
          rw [Category.assoc, reassoc_of% hL, comp_evalAtVertex, uncurry_curry]
          simp only [h]
          rw [lift_const_associator_inv_assoc, lift_whiskerRight_assoc, Category.assoc,
            SSet.const_comp]
        rw [hk]
        refine ⟨⟨_, _, ρ N i, ?_, FinitePointed.isInert_ρ N i⟩, hc _⟩
        rw [Category.assoc, hp, lift_snd_assoc, Category.id_comp]
        rfl
  exact ⟨inferInstance, ⟨h₁', h₂, h₃⟩, hInert⟩

end FiberwiseDiagrams

/-! ### Existence of tensor products of ∞-operads -/

/-- **Existence of tensor products of ∞-operads** (Higher Algebra, Proposition 2.2.5.6).
Given any bifunctor `F` on `Fin∗` preserving pairs of inert morphisms and any pair of ∞-operads
`p : P ⟶ N(Fin∗)` and `q : Q ⟶ N(Fin∗)`, there exists an ∞-operad `r : R ⟶ N(Fin∗)` and a
bifunctor `f : P ⊗ Q ⟶ R` over `(p ⊗ₘ q) ≫ nerveProdComparison _ _ ≫ nerveMap F` such that for
every ∞-operad `s : X ⟶ N(Fin∗)`, precomposition with `f` induces a categorical equivalence from
`R`-algebras in `X` to bifunctors from `(P, Q)` to `X`. -/
theorem exists_operadTensorProduct
    (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (hF : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N'),
      IsInert f → IsInert g → IsInert (F.map (CategoryTheory.Prod.mkHom f g)))
    {P Q : SSet.{u}} [P.Quasicategory] [Q.Quasicategory]
    (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u}) :
    let base := (p ⊗ₘ q) ≫ nerveProdComparison _ _ ≫ nerveMap F
    let bifunctor {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u}) (g : P ⊗ Q ⟶ X) : Prop :=
      g ≫ s = base ∧ ∀ (α : (Δ[1] : SSet.{u}) ⟶ P) (β : (Δ[1] : SSet.{u}) ⟶ Q),
        IsInertEdge p α → IsInertEdge q β → IsInertEdge s (lift α β ≫ g)
    ∃ (R : SSet.{u}) (_ : R.Quasicategory) (r : R ⟶ FinitePointed.nerve.{u})
      (f : P ⊗ Q ⟶ R), IsInfinityOperad r ∧ bifunctor r f ∧
        ∀ (X : SSet.{u}) [X.Quasicategory] (s : X ⟶ FinitePointed.nerve.{u}),
          IsInfinityOperad s →
          ∃ θ : (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u}) ⟶
              (mapsOverSubcomplex base s (bifunctor s) : SSet.{u}),
            θ ≫ mapsOverInclusion base s (bifunctor s) =
              mapsOverInclusion r s (IsOperadMap r s) ≫ (pre f).app X ∧
            categoricalEquivalences θ := by
  intro base bifunctor
  let A : MarkedOver inertEdges.{u} :=
    preoperadProductOver F hF (naturalPreoperad p) (naturalPreoperad q)
  obtain ⟨Rm, i, hR, -, hw⟩ := exists_markedOperad_replacement A
  have : Rm.obj.left.obj.Quasicategory := hR.choose
  let R : SSet.{u} := Rm.obj.left.obj
  let r : R ⟶ FinitePointed.nerve.{u} := Rm.obj.hom.hom
  have hr : IsInfinityOperad r := hR.choose_spec.1
  have hmR : Rm.obj.left.marked = {e | IsInertEdge r e} := hR.choose_spec.2
  let f : P ⊗ Q ⟶ R := i.hom.left.hom
  have hfr : f ≫ r = base := congrArg MarkedSSet.Hom.hom (Over.w i.hom)
  -- Characterize marked edges of `A` as pairs of inert edges.
  have hAmem (e : (Δ[1] : SSet.{u}) ⟶ P ⊗ Q) :
      (e : (Δ[1] : SSet.{u}) ⟶ A.obj.left.obj) ∈ A.obj.left.marked ↔
        IsInertEdge p (e ≫ fst P Q) ∧ IsInertEdge q (e ≫ snd P Q) := by
    refine (MarkedSSet.mem_tensorObj_marked_iff
      (naturalPreoperad p).obj.left (naturalPreoperad q).obj.left e).trans ?_
    rw [marked_naturalPreoperad p, marked_naturalPreoperad q]
    rfl
  -- Characterize bifunctors into any ∞-category over `N(Fin∗)` as maps preserving `A`'s marking.
  have hBifunc_iff {X : SSet.{u}} [X.Quasicategory] {s : X ⟶ FinitePointed.nerve.{u}}
      {g : P ⊗ Q ⟶ X} (hg : g ≫ s = base) :
      bifunctor s g ↔ ∀ e : (Δ[1] : SSet.{u}) ⟶ P ⊗ Q,
        (e : (Δ[1] : SSet.{u}) ⟶ A.obj.left.obj) ∈ A.obj.left.marked → IsInertEdge s (e ≫ g) := by
    constructor
    · intro h e he
      obtain ⟨hα, hβ⟩ := (hAmem e).1 he
      rw [← lift_comp_fst_snd e]
      exact h.2 (e ≫ fst P Q) (e ≫ snd P Q) hα hβ
    · intro h
      refine ⟨hg, fun α β hα hβ ↦ h (lift α β) ((hAmem (lift α β)).2 ?_)⟩
      rw [lift_fst, lift_snd]
      exact ⟨hα, hβ⟩
  have hf_bi : bifunctor r f := (hBifunc_iff hfr).2 fun e he ↦
    hmR.le (i.hom.left.map_mem he)
  refine ⟨R, inferInstance, r, f, hr, hf_bi, fun X _ s hs ↦ ?_⟩
  have : InnerFibration s := (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 ‹_›
  -- Construct the restriction map `θ : Alg(R, X) ⟶ BiFunc(P, Q; X)`.
  obtain ⟨θ, hθ⟩ := exists_mapsOverSubcomplex_precomp (p := s) (a := base) (b := r)
    (Q := IsOperadMap r s) (Q' := bifunctor s) f hfr fun G hG hG' ↦ by
      refine (hBifunc_iff (by rw [Category.assoc, hG, hfr])).2 fun e he ↦ ?_
      rw [← Category.assoc]
      exact hG'.2 (e ≫ f) (hmR.le (i.hom.left.map_mem he))
  refine ⟨θ, hθ, ?_⟩
  -- Detect `categoricalEquivalences θ` on cores of fiberwise diagram categories.
  refine (categoricalEquivalences_iff_mapsOverRestrictionCoreTests hfr hθ).2 fun K ↦ ?_
  obtain ⟨hQK, hsK, hInertK⟩ := hs.fiberwiseDiagrams_inert K
  have : (fiberwiseDiagrams K s).Quasicategory := hQK
  let sK := fiberwiseDiagrams.proj K s
  let Z_K := naturalPreoperad sK
  have hZK : IsMarkedOperad Z_K := isMarkedOperad_naturalPreoperad hsK
  let U := mapsOverPointwise K s (bifunctor s)
  let V := mapsOverPointwise K s (IsOperadMap r s)
  have hV_iff (G : R ⟶ fiberwiseDiagrams K s) (hG : G ≫ sK = r) :
      V G ↔ ∀ e : (Δ[1] : SSet.{u}) ⟶ R,
        (e : (Δ[1] : SSet.{u}) ⟶ Rm.obj.left.obj) ∈ Rm.obj.left.marked →
          (e ≫ G : (Δ[1] : SSet.{u}) ⟶ Z_K.obj.left.obj) ∈ Z_K.obj.left.marked := by
    change V G ↔ ∀ e ∈ Rm.obj.left.marked, e ≫ G ∈ (naturalPreoperad sK).obj.left.marked
    rw [marked_naturalPreoperad sK]
    constructor
    · intro h e he
      refine (hInertK (e ≫ G)).2 ⟨?_, fun k ↦ ?_⟩
      · rw [Category.assoc, hG]
        exact Rm.property e he
      · rw [Category.assoc]
        exact (h k).2 e (hmR.le he)
    · intro h k
      refine ⟨by rw [Category.assoc, fiberwiseDiagrams.ι_evalAtVertex_comp, hG], fun e he ↦ ?_⟩
      rw [← Category.assoc]
      exact ((hInertK (e ≫ G)).1 (h e (hmR.ge he))).2 k
  have hU_iff (G : P ⊗ Q ⟶ fiberwiseDiagrams K s) (hG : G ≫ sK = base) :
      U G ↔ ∀ e : (Δ[1] : SSet.{u}) ⟶ P ⊗ Q,
        (e : (Δ[1] : SSet.{u}) ⟶ A.obj.left.obj) ∈ A.obj.left.marked →
          (e ≫ G : (Δ[1] : SSet.{u}) ⟶ Z_K.obj.left.obj) ∈ Z_K.obj.left.marked := by
    change U G ↔ ∀ e : (Δ[1] : SSet.{u}) ⟶ P ⊗ Q,
      (e : (Δ[1] : SSet.{u}) ⟶ A.obj.left.obj) ∈ A.obj.left.marked →
        e ≫ G ∈ (naturalPreoperad sK).obj.left.marked
    rw [marked_naturalPreoperad sK]
    constructor
    · intro h e he
      refine (hInertK (e ≫ G)).2 ⟨?_, fun k ↦ ?_⟩
      · rw [Category.assoc, hG]
        exact A.property e he
      · have hGk : (G ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X) ≫ s = base := by
          rw [Category.assoc, fiberwiseDiagrams.ι_evalAtVertex_comp, hG]
        rw [Category.assoc]
        exact (hBifunc_iff hGk).1 (h k) e he
    · intro h k
      have hGk : (G ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X) ≫ s = base := by
        rw [Category.assoc, fiberwiseDiagrams.ι_evalAtVertex_comp, hG]
      refine (hBifunc_iff hGk).2 fun e he ↦ ?_
      rw [← Category.assoc]
      exact ((hInertK (e ≫ G)).1 (h e he)).2 k
  -- Construct the restriction map `ψ` on maps into `fiberwiseDiagrams K s`.
  obtain ⟨ψ, hψ⟩ := exists_mapsOverSubcomplex_precomp (p := sK) (a := base) (b := r)
    (Q := V) (Q' := U) f hfr fun G hG hGV ↦ (hU_iff (f ≫ G) (by rw [Category.assoc, hG, hfr])).2
      fun e he ↦ by
        change (e ≫ f ≫ G) ∈ Z_K.obj.left.marked
        rw [← Category.assoc]
        exact (hV_iff G hG).1 hGV (e ≫ f) (i.hom.left.map_mem he)
  refine ⟨ψ, hψ, ?_⟩
  -- Compare `equivalenceCoreMap ψ` with `precomp i Z_K` via `exists_homIsoEquivalenceCore`.
  let mR : (mapsOverSubcomplex r sK V : SSet.{u}) ⟶
      (ihom Rm.obj.left.obj).obj Z_K.obj.left.obj := mapsOverInclusion r sK V
  have : Mono mR := mono_mapsOverInclusion r sK V
  obtain ⟨eR, heR⟩ := hZK.exists_homIsoEquivalenceCore (B := Rm) mR fun {L} h ↦ by
    let h' : R ⊗ L ⟶ fiberwiseDiagrams K s := h
    refine (exists_comp_mapsOverInclusion_iff (a := r) (p := sK) (Q := V) h').trans ?_
    refine and_congr_right fun hw ↦ forall_congr' fun l ↦ ?_
    exact hV_iff _ (by rw [Category.assoc, hw, lift_fst_assoc, Category.id_comp])
  let mA : (mapsOverSubcomplex base sK U : SSet.{u}) ⟶
      (ihom A.obj.left.obj).obj Z_K.obj.left.obj := mapsOverInclusion base sK U
  have : Mono mA := mono_mapsOverInclusion base sK U
  obtain ⟨eA, heA⟩ := hZK.exists_homIsoEquivalenceCore (B := A) mA fun {L} h ↦ by
    let h' : (P ⊗ Q) ⊗ L ⟶ fiberwiseDiagrams K s := h
    refine (exists_comp_mapsOverInclusion_iff (a := base) (p := sK) (Q := U) h').trans ?_
    refine and_congr_right fun hw ↦ forall_congr' fun l ↦ ?_
    exact hU_iff _ (by rw [Category.assoc, hw, lift_fst_assoc, Category.id_comp])
  have hsq : precomp i Z_K ≫ eA.hom = eR.hom ≫ equivalenceCoreMap ψ := by
    have : Mono ((equivalenceCore (mapsOverSubcomplex base sK U : SSet.{u})).ι ≫ mA) :=
      mono_comp _ _
    rw [← cancel_mono ((equivalenceCore (mapsOverSubcomplex base sK U : SSet.{u})).ι ≫ mA),
      Category.assoc, heA, precomp_comp_homInclusion, ← heR, Category.assoc, Category.assoc,
      Category.assoc]
    change eR.hom ≫ (equivalenceCore (mapsOverSubcomplex r sK V : SSet.{u})).ι ≫
        mapsOverInclusion r sK V ≫ (pre f).app (fiberwiseDiagrams K s) =
      eR.hom ≫ equivalenceCoreMap ψ ≫
        (equivalenceCore (mapsOverSubcomplex base sK U : SSet.{u})).ι ≫
          mapsOverInclusion base sK U
    rw [← hψ, ← Category.assoc (equivalenceCoreMap ψ), equivalenceCoreMap_ι, Category.assoc]
  have : InnerFibration sK := (HigherToposTheory.innerFibration_nerve_iff_quasicategory sK).2 ‹_›
  have : (mapsOverSubcomplex r sK V : SSet.{u}).Quasicategory :=
    quasicategory_mapsOverSubcomplex r sK V
  have : (mapsOverSubcomplex base sK U : SSet.{u}).Quasicategory :=
    quasicategory_mapsOverSubcomplex base sK U
  have : (Rm ⟶[SSet.{u}] Z_K).KanComplex := hZK.kanComplex_hom Rm
  have : (A ⟶[SSet.{u}] Z_K).KanComplex := hZK.kanComplex_hom A
  have : (equivalenceCore (mapsOverSubcomplex r sK V : SSet.{u}) : SSet.{u}).KanComplex :=
    kanComplex_equivalenceCore _
  have : (equivalenceCore (mapsOverSubcomplex base sK U : SSet.{u}) : SSet.{u}).KanComplex :=
    kanComplex_equivalenceCore _
  have hpre : simplicialGeometricWeakEquivalences (precomp i Z_K) := by
    have h := hw Z_K hZK
    rw [← sharpSliceEnrichment_whiskerRight] at h
    exact h
  have hcore : simplicialGeometricWeakEquivalences (equivalenceCoreMap ψ) := by
    have hEq : equivalenceCoreMap ψ = eR.inv ≫ precomp i Z_K ≫ eA.hom := by
      rw [hsq, Iso.inv_hom_id_assoc]
    rw [hEq]
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ hpre (MorphismProperty.of_isIso _ _))
  exact (homotopyInverse_iff_geometricWeakEquivalence _).2 hcore

end HigherAlgebra.Operad
