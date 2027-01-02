module

public import HigherAlgebra.Operad.ConcatenationUniqueness
public import HigherToposTheory.Chapter2.HomotopicMorphisms
-- Reuse the private comparison of two decompositions with the same blocks.
import all HigherAlgebra.Module.TrivialAlgebraModules
import HigherAlgebra.Nerve.CoherentCylinders
-- Reuse the private lemmas about the ends, the edges and the faces of cylinders and prisms.
import all HigherAlgebra.Operad.ConcatenationUniqueness

/-!
# Comparison of concatenations with the same factors

Let `X` be an ∞-operad and let `W` and `W'` be two maps from a simplicial set `D` to `X`. Suppose
that both maps have coCartesian projections to the same finite family of maps, and that the
projections decompose the underlying finite pointed sets into blocks. The two maps to the category
of finite pointed sets may be different. We prove that `W` and `W'` are homotopic.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open HigherAlgebra.Nerve
open HigherAlgebra.Operad.SmashPattern (Decomposition)
open HigherAlgebra.Operad.StrictConcatenation (actSub)
open HigherAlgebra.Quasicategory (homotopyCategoryToBase)
open HigherToposTheory (AreHomotopic areHomotopic_iff_areLeftHomotopic coherentIsoCylinder
  nerveEdge)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.ConcatenationUniqueness

noncomputable section

section Blocks

variable {J : Type u} {M M' : FinitePointed.{u}} {N : J → FinitePointed.{u}} {f : ∀ j, M ⟶ N j}

private theorem eq_of_blocks (hf : Decomposition f)
    {y y' : Option (SmashPattern.ordinary M)} (h : ∀ j, (f j).toFun y = (f j).toFun y') :
    y = y' := by
  obtain ⟨hi, α, hα⟩ := hf
  have key (m : SmashPattern.ordinary M) (z : Option (SmashPattern.ordinary M))
      (hz : ∀ j, (f j).toFun (some m) = (f j).toFun z) : some m = z := by
    obtain ⟨⟨j, n⟩, rfl⟩ := α.surjective m
    exact (hi j n).unique (hα ⟨j, n⟩) ((hz j).symm.trans (hα ⟨j, n⟩))
  cases y with
  | some m => exact key m y' h
  | none =>
    cases y' with
    | none => rfl
    | some m => exact (key m none fun j ↦ (h j).symm).symm

private theorem hom_ext_of_blocks (hf : Decomposition f) {g g' : M' ⟶ M}
    (h : ∀ j, g ≫ f j = g' ≫ f j) : g = g' :=
  Pointed.Hom.ext (funext fun x ↦ eq_of_blocks hf fun j ↦
    congrArg (fun k : M' ⟶ N j ↦ k.toFun x) (h j))

end Blocks

variable {D X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}

private theorem decomposition_of_edges {J : Type} {b : D ⟶ FinitePointed.nerve.{u}}
    {β : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})} (h : IsBlockFamily b β) (v : D _⦋0⦌)
    {N : J → FinitePointed.{u}} {f : ∀ j, (homotopyCategoryToBase b).obj (mk v) ⟶ N j}
    (hf : ∀ j, lift (SSet.const v) (𝟙 Δ[1]) ≫ β j = nerveEdge (f j)) :
    Decomposition (fun j : ULift.{u} J ↦ f j.down) := by
  obtain ⟨M, N', f', hM, hf', hβ⟩ := h v
  have he (j : J) : Arrow.mk (f' j) = Arrow.mk (f j) :=
    HigherToposTheory.NerveSimplices.arrow_eq_of_edge_eq ((hβ j).symm.trans (hf j))
  obtain rfl : N' = N := funext fun j ↦ congrArg Arrow.rightFunc.obj (he j)
  obtain rfl : (homotopyCategoryToBase b).obj (mk v) = M :=
    congrArg (fun x : ComposableArrows FinitePointed.{u} 0 ↦ x.obj 0) hM
  obtain rfl : f' = f := funext fun j ↦ (Arrow.mk_inj _ _).1 (he j)
  exact hf'

/-- Two maps to an ∞-operad are homotopic if they have coCartesian projections to the same factors.
The underlying block decompositions may be different. -/
theorem areHomotopic_of_projectionData [X.Quasicategory] (hp : IsInfinityOperad p) {J : Type}
    {W W' : D ⟶ X} {b b' : D ⟶ FinitePointed.nerve.{u}} {a : J → (D ⟶ (actSub p : SSet.{u}))}
    {β β' : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})} (h : HasProjectionData p W b a β)
    (h' : HasProjectionData p W' b' a β') : AreHomotopic W W' := by
  have ends {V : D ⟶ X} {c : D ⟶ FinitePointed.nerve.{u}}
      {γ : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})} (k : HasProjectionData p V c a γ) (j : J) :
      ι₀ ≫ γ j = c ∧ ι₁ ≫ γ j = a j ≫ (actSub p).ι ≫ p := by
    obtain ⟨H, H₀, H₁, hH, _⟩ := k.2.2 j
    rw [← hH, reassoc_of% H₀, reassoc_of% H₁]
    exact ⟨k.1, rfl⟩
  choose α hα using fun j ↦ exists_natTrans_of_cylinder (ends h j).1 (ends h j).2
  choose α' hα' using fun j ↦ exists_natTrans_of_cylinder (ends h' j).1 (ends h' j).2
  have hd (v : D _⦋0⦌) := decomposition_of_edges h.2.1 v fun j ↦ hα j v
  have hd' (v : D _⦋0⦌) := decomposition_of_edges h'.2.1 v fun j ↦ hα' j v
  choose θ hθ using fun v ↦ Module.exists_iso_of_decompositions (hd' v) (hd v)
  let Θ : homotopyCategoryToBase b' ≅ homotopyCategoryToBase b :=
    Truncated.HomotopyCategory.mkNatIso θ fun x y e ↦ hom_ext_of_blocks (hd y) fun j ↦ by
      have h₁ := (α j.down).naturality (Truncated.HomotopyCategory.homMk e)
      have h₂ := (α' j.down).naturality (Truncated.HomotopyCategory.homMk e)
      calc _ = _ ≫ (θ y).hom ≫ (α j.down).app (mk y) := Category.assoc _ _ _
        _ = _ ≫ (α' j.down).app (mk y) := congrArg _ (hθ y j)
        _ = (α' j.down).app (mk x) ≫ _ := h₂
        _ = ((θ x).hom ≫ (α j.down).app (mk x)) ≫ _ := congrArg (· ≫ _) (hθ x j).symm
        _ = (θ x).hom ≫ (α j.down).app (mk x) ≫ _ := Category.assoc _ _ _
        _ = _ ≫ _ ≫ (α j.down).app (mk y) := congrArg _ h₁.symm
        _ = _ := (Category.assoc _ _ _).symm
  obtain ⟨K, K₀, K₁, hK⟩ := exists_coherentCylinder Θ
  have lifts : ∃ k : D ⊗ coherentIso.{u} ⟶ X,
      lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ k = W ∧ k ≫ p = K := by
    let i : D ⟶ D ⊗ coherentIso.{u} := lift (𝟙 D) (SSet.const coherentIso.x₁)
    have : Mono i := mono_of_mono_fac (CartesianMonoidalCategory.lift_fst _ _ : i ≫ fst D _ = 𝟙 D)
    have : HasLiftingProperty i p := hp.categoricalFibrations _
      ⟨this, coherentIso.categoricalEquivalence_cylinder_endpoint D coherentIso.x₁⟩
    let sq : CommSq W i p K := ⟨h.1.trans K₁.symm⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  obtain ⟨k, hk₁, hk⟩ := lifts
  let E := (D ◁ SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge) ≫ K
  have hE : ι₀ ≫ E = b' ∧ ι₁ ≫ E = b := by
    have he₀ := intervalEnd_comp (A := D) coherentIso.x₀ coherentEdge 1
      (coherentIso.hom.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    have he₁ := intervalEnd_comp (A := D) coherentIso.x₁ coherentEdge 0
      (coherentIso.hom.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    exact ⟨((Category.assoc _ _ _).symm.trans (congrArg (· ≫ K) he₀)).trans K₀,
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ K) he₁)).trans K₁⟩
  have prism (j : J) : ∃ B : D ⊗ Δ[2] ⟶ FinitePointed.nerve.{u},
      (D ◁ stdSimplex.δ (2 : Fin 3)) ≫ B = E ∧ (D ◁ stdSimplex.δ (0 : Fin 3)) ≫ B = β j ∧
        (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ B = β' j := by
    let t := stdSimplex.isTerminalObj₀.from FinitePointed.nerve.{u}
    have : InnerFibration t :=
      (quasicategory_iff_of_isTerminal t stdSimplex.isTerminalObj₀).1 inferInstance
    obtain ⟨B, -, B₂, B₀⟩ := Fibrations.exists_prism_lift t (stdSimplex.isTerminalObj₀.from _)
      E (β j) (hE.2.trans (ends h j).1.symm) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine ⟨B, B₂, B₀, cylinder_ext ?_ ?_ fun v ↦ ?_⟩
    · rw [← Category.assoc, triangleEnd.1, Category.assoc, B₂, hE.1, (ends h' j).1]
    · rw [← Category.assoc, triangleEnd.2, Category.assoc, B₀, (ends h j).2, (ends h' j).2]
    · have slice (i : Fin 3) : lift (SSet.const v) (𝟙 Δ[1]) ≫ (D ◁ stdSimplex.δ i) ≫ B =
          stdSimplex.δ i ≫ lift (SSet.const v) (𝟙 Δ[2]) ≫ B := by
        rw [← Category.assoc, ← slice_whiskerLeft, Category.assoc]
      rw [hα', ← hθ v ⟨j⟩, slice]
      refine longFace_nerve ?_ ?_
      · rw [← slice, B₂]
        exact hK v
      · rw [← slice, B₀]
        exact hα j v
  choose B B₂ B₀ B₁ using prism
  have t := h.transport hp (b' := b') (W' := lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ k)
    (by rw [Category.assoc, hk, K₀]) rfl hk₁ B (fun j ↦ by rw [hk]; exact (B₂ j).symm)
    fun j ↦ (B₀ j).symm
  simp only [B₁] at t
  obtain ⟨l, hl₀, hl₁, -⟩ := exists_verticalEquivalence hp t h'
  have homotopic {f g : D ⟶ X} (m : D ⊗ coherentIso.{u} ⟶ X)
      (h₀ : lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ m = f)
      (h₁ : lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ m = g) : AreHomotopic f g :=
    (areHomotopic_iff_areLeftHomotopic f g).2 ⟨coherentIsoCylinder D, m, h₀, h₁⟩
  exact (homotopic k rfl hk₁).symm.trans (homotopic l hl₀ hl₁)

end

end HigherAlgebra.Operad.ConcatenationUniqueness
