module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.FiberSequences
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.CofiberFunctor
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Exact functors on functor categories

Let `C` be a stable quasicategory and `K` a simplicial set. The evaluation of functors at a vertex
of `K` is an exact functor from `Fun(K, C)` to `C`, and so is the restriction along a map `L ⟶ K`.
An edge `k ⟶ l` of `K` gives the exact functor that sends `F` to the cofiber of `F k ⟶ F l`.

Exact functors preserve fiber sequences of edges and suspensions.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} {K L : SSet.{u}}

/-- An exact functor preserves fiber sequences of edges. -/
theorem HasFiberSequence.map {F : C ⟶ D} (hF : IsExact F) {a x b : C _⦋0⦌} {f : Edge a x}
    {g : Edge x b} (h : HasFiberSequence f g) : HasFiberSequence (f.map F) (g.map F) := by
  obtain ⟨σ, z, p, q, hσ, hs⟩ := h
  have key {T : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]} {y y' : C _⦋0⦌} {e : Edge y y'}
      (he : SSet.yonedaEquiv.symm e.edge = T ≫ σ) :
      SSet.yonedaEquiv.symm (e.map F).edge = T ≫ σ ≫ F := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he, Category.assoc]
  exact ⟨σ ≫ F, _, p.map F, q.map F, hF.isFiberSequence_comp hσ, key hs.left, key hs.top,
    key hs.bottom, key hs.right⟩

variable [C.Quasicategory] [D.Quasicategory]

omit [C.Quasicategory] [D.Quasicategory] in
/-- An exact functor between stable quasicategories preserves suspensions. -/
theorem IsSuspension.map (hC : IsStable C) (hD : IsStable D) {F : C ⟶ D} (hF : IsExact F)
    {x y : C _⦋0⦌} (h : IsSuspension x y) :
    IsSuspension (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) := by
  obtain ⟨σ, hσ, hz, rfl, rfl⟩ := h
  exact ⟨σ ≫ F, hF.isCofiberSequence_comp hC hD hσ, hF.isZero_app hz, rfl, rfl⟩

/-- A square of functors is a pullback square exactly when its values are pullback squares. -/
theorem isPullbackSquare_functionSpace_iff (hC : IsStable C)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C) :
    IsPullbackSquare σ ↔ ∀ k : K _⦋0⦌, IsPullbackSquare (σ ≫ evalAtVertex k C) :=
  isLimitDiagram_functor_iff (horn22LeftConeIsoSquare.hom ≫ σ) fun _ ↦ hC.admitsPullbacks _

omit [C.Quasicategory] in
private theorem pre_evalAtVertex (i : L ⟶ K) (l : L _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex l C = evalAtVertex (i.app (op ⦋0⦌) l) C := by
  have h : CartesianMonoidalCategory.lift (SSet.const l) (𝟙 ((ihom K).obj C)) ≫ (i ▷ _) =
      CartesianMonoidalCategory.lift (SSet.const (i.app _ l)) (𝟙 ((ihom K).obj C)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc, h]
  rfl

/-- A functor is a zero object of the functor quasicategory exactly when all its values are zero
objects. -/
theorem isZero_functionSpace_iff (hC : IsStable C) (F : ((ihom K).obj C) _⦋0⦌) :
    IsZero ((ihom K).obj C) F ↔ ∀ k : K _⦋0⦌, IsZero C ((evalAtVertex k C).app (op ⦋0⦌) F) := by
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  obtain ⟨z, hz⟩ := hC.1
  have hz' := isZero_functionSpaceVertexEquiv_const K hz
  have h₀ (k : K _⦋0⦌) : IsZero C ((evalAtVertex k C).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv K C (SSet.const z))) := by
    rwa [evalAtVertex_app_functionSpaceVertexEquiv, const_app_zero_vertex z k]
  refine ⟨fun hF k ↦ ?_, fun hF ↦ isZero_of_nonempty_iso hz' ?_⟩
  · obtain ⟨i⟩ := nonempty_iso_of_isZero hz' hF
    exact isZero_of_nonempty_iso (h₀ k) ⟨(SSet.mapHomotopyCategory (evalAtVertex k C)).mapIso i⟩
  · obtain ⟨e⟩ := nonempty_edge_of_isZero_left hz' F
    have : IsIso (homMk e) :=
      (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun k ↦ by
        obtain ⟨j⟩ := nonempty_iso_of_isZero (h₀ k) (hF k)
        have h : homMk (e.map (evalAtVertex k C)) = j.hom := hom_ext_of_isZero_left (h₀ k) _ _
        have : IsIso (homMk (e.map (evalAtVertex k C))) := h ▸ inferInstance
        exact this
    exact ⟨asIso (homMk e)⟩

/-- The evaluation of functors at a vertex is exact. -/
theorem isExact_evalAtVertex (hC : IsStable C) (k : K _⦋0⦌) : IsExact (evalAtVertex k C) :=
  ⟨fun x hx ↦ (isZero_functionSpace_iff hC x).1 hx k, fun σ hσ ↦
    ⟨(isZero_functionSpace_iff hC _).1 hσ.1 k, (isPullbackSquare_functionSpace_iff hC σ).1 hσ.2 k⟩⟩

/-- The restriction of functors along a map of simplicial sets is exact. -/
theorem isExact_pre (hC : IsStable C) (i : L ⟶ K) : IsExact ((pre i).app C) := by
  have key (l : L _⦋0⦌) : IsExact ((pre i).app C ≫ evalAtVertex l C) := by
    rw [pre_evalAtVertex]
    exact isExact_evalAtVertex hC _
  refine ⟨fun x hx ↦ (isZero_functionSpace_iff hC _).2 fun l ↦ (key l).isZero_app hx, fun σ hσ ↦
    ⟨(isZero_functionSpace_iff hC _).2 fun l ↦ (key l).isZero_app hσ.1,
      (isPullbackSquare_functionSpace_iff hC _).2 fun l ↦ ?_⟩⟩
  rw [Category.assoc]
  exact ((key l).isFiberSequence_comp hσ).2

/-- An edge `k ⟶ l` of `K` gives an exact functor that sends `F` to the cofiber of `F k ⟶ F l`. -/
theorem IsStable.exists_isExact_cofiber (hC : IsStable C) {k l : K _⦋0⦌} (e : Edge k l) :
    ∃ G : (ihom K).obj C ⟶ C, IsExact G ∧ ∀ F : K ⟶ C,
      ∃ g : Edge (F.app (op ⦋0⦌) l) (G.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv K C F)),
        HasFiberSequence (e.map F) g := by
  obtain ⟨G, hG, h⟩ := hC.exists_cofiberFunctor
  refine ⟨(pre (SSet.yonedaEquiv.symm e.edge)).app C ≫ G, (isExact_pre hC _).comp hG,
    fun F ↦ ?_⟩
  have key : G.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ C
      (SSet.yonedaEquiv.symm (e.map F).edge)) =
        ((pre (SSet.yonedaEquiv.symm e.edge)).app C ≫ G).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv K C F) := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.functionSpaceVertexEquiv_pre]
    rfl
  exact key ▸ h (e.map F)

end HigherAlgebra.Stable
