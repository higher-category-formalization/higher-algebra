module

public import HigherAlgebra.Operad.Generalized.InertProducts
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherAlgebra.Quasicategory.RelativelyFinal
public import HigherToposTheory.Chapter1.WeakContractibility
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.Operad.InertEdge
import HigherToposTheory.Chapter6.CartesianConeTransport

/-!
# Objects over `⟨0⟩`

Every object of `Fin∗` has exactly one morphism to `⟨0⟩`, and it is inert. So there is a homotopy
from the identity of `N(Fin∗)` to the constant map at `⟨0⟩`. We lift it along coCartesian edges and
obtain two criteria for the finality of objects over `⟨0⟩`.

* Let `q : X ⟶ N(Fin∗)` have coCartesian lifts of inert morphisms. If the fiber over `⟨0⟩` is a
  contractible Kan complex, then its objects are final relative to `q`
  (`HasInertLifts.isRelativelyFinal`).
* There is a similar statement for maps to `C ⊗ N(Fin∗)` and the part over `⟨0⟩`, considered over
  `C` (`isRelativelyFinal_of_isPullback_prod`).

We also characterize contractible Kan complexes by lifting properties
(`kanComplex_and_isWeaklyContractible_iff`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits MonoidalCategory
  Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsWeaklyContractible nerveEdge nerveVertex
  trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex)
open scoped Simplicial

universe u

namespace HigherAlgebra

open SSet.modelCategoryQuillen in
/-- A simplicial set is a contractible Kan complex if and only if its map to the point has the
lifting property against the inclusions `∂Δ[n] ⟶ Δ[n]`. -/
theorem Quasicategory.kanComplex_and_isWeaklyContractible_iff {K : SSet.{u}} (t : K ⟶ Δ[0]) :
    K.KanComplex ∧ IsWeaklyContractible K ↔ ∀ n, HasLiftingProperty (boundary.{u} n).ι t := by
  rw [← HigherToposTheory.trivialKanFibrations_iff, stdSimplex.isTerminalObj₀.hom_ext t
    (stdSimplex.isTerminalObj₀.from K)]
  refine ⟨fun ⟨_, h⟩ ↦
    (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex K).2 h, fun h ↦ ?_⟩
  have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
  have := HigherToposTheory.CartesianConeTransport.kanComplex_of_trivialKanFibrations h
  exact ⟨this, (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex K).1 h⟩

namespace FinitePointed

/-- The natural map from the identity to the constant functor at `⟨0⟩`. -/
private def toZeroNatTrans : 𝟭 FinitePointed.{u} ⟶ (Functor.const _).obj (obj 0) where
  app M := toZero M
  naturality _ _ _ := zero_isZero_obj.isTerminal.hom_ext _ _

/-- The homotopy from the identity of `N(Fin∗)` to the constant map at `⟨0⟩`. -/
private noncomputable def zeroHomotopy : nerve.{u} ⊗ Δ[1] ⟶ nerve :=
  HigherToposTheory.nerveNatTransCylinder toZeroNatTrans

private theorem ι₀_zeroHomotopy : ι₀ ≫ zeroHomotopy.{u} = 𝟙 _ :=
  (HigherToposTheory.ι₀_nerveNatTransCylinder _).trans rfl

private theorem ι₁_zeroHomotopy :
    ι₁ ≫ zeroHomotopy.{u} = SSet.const (nerveVertex (obj 0)) := by
  refine (HigherToposTheory.ι₁_nerveNatTransCylinder _).trans ?_
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem lift_zeroHomotopy (M : FinitePointed.{u}) :
    lift (SSet.const (nerveVertex M)) (𝟙 _) ≫ zeroHomotopy.{u} = nerveEdge (toZero M) := by
  let e : (Δ[1] : SSet.{u}) ⟶ nerve.{u} :=
    lift (SSet.const (nerveVertex M)) (𝟙 _) ≫ zeroHomotopy.{u}
  have h (i : Fin 2) {c : FinitePointed.{u}}
      (hc : stdSimplex.δ i ≫ e = SSet.const (nerveVertex c)) :
      nerve.{u}.δ i (SSet.yonedaEquiv e) = nerveVertex c := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hc,
      SSet.yonedaEquiv_symm_zero]
  have h₁ := h 1 (c := M) (by
    rw [reassoc_of% δ_one_comp_lift_const_id, ι₀_zeroHomotopy, Category.comp_id])
  have h₀ := h 0 (c := obj 0) (by
    rw [reassoc_of% δ_zero_comp_lift_const_id, ι₁_zeroHomotopy, SSet.comp_const])
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (Edge.mk (SSet.yonedaEquiv e) h₁ h₀)
  rw [zero_isZero_obj.isTerminal.hom_ext f (toZero M)] at hf
  exact SSet.yonedaEquiv.injective
    ((congrArg Edge.edge hf).symm.trans (Equiv.apply_symm_apply _ _).symm)

private theorem lift_const_snd_zeroHomotopy (K : SSet.{u}) :
    lift (SSet.const (nerveVertex (obj 0))) (snd K Δ[1]) ≫ zeroHomotopy.{u} =
      SSet.const (nerveVertex (obj 0)) := by
  have h : lift (SSet.const (nerveVertex (obj.{u} 0))) (snd K Δ[1]) =
      snd K Δ[1] ≫ lift (SSet.const (nerveVertex (obj 0))) (𝟙 _) := by
    rw [comp_lift, Category.comp_id, SSet.comp_const]
  have h' : nerveEdge (toZero (obj.{u} 0)) = SSet.const (nerveVertex (obj 0)) := by
    rw [zero_isZero_obj.isTerminal.hom_ext (toZero _) (𝟙 _)]
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact (nerve.σ₀_mk₀_eq _).symm
  rw [h, Category.assoc, lift_zeroHomotopy, h', SSet.comp_const]

end FinitePointed

namespace Operad

open FinitePointed (toZero zeroHomotopy)

variable {X C : SSet.{u}}

/-- Let `q : X ⟶ N(Fin∗)` have coCartesian lifts of inert morphisms. If the fiber over `⟨0⟩` is a
contractible Kan complex, then the objects over `⟨0⟩` are final relative to `q`. -/
theorem HasInertLifts.isRelativelyFinal [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}}
    (hq : HasInertLifts q) (h : (nerveFiber q (FinitePointed.obj 0)).KanComplex ∧
      IsWeaklyContractible (nerveFiber q (FinitePointed.obj 0)))
    {w : X _⦋0⦌} (hw : q.app (op ⦋0⦌) w = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
    IsRelativelyFinal q w := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨w, rfl⟩ := exists_nerveFiber_vertex hw
  refine isRelativelyFinal_of_isPullback (r := stdSimplex.isTerminalObj₀.from _)
    FinitePointed.ι₀_zeroHomotopy (FinitePointed.ι₁_zeroHomotopy.trans (SSet.comp_const _ _).symm)
    ?_ (fun x ↦ ?_) (IsPullback.of_hasPullback q _)
    (fun n ↦ (kanComplex_and_isWeaklyContractible_iff _).1 h (n + 1)) w
  · refine Eq.trans (congrArg (· ≫ _) ?_)
      ((FinitePointed.lift_const_snd_zeroHomotopy _).trans (SSet.comp_const _ _).symm)
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · obtain ⟨y, e, he, he'⟩ := hq _ _ _ (FinitePointed.isInert_toZero (nerveEquiv (q.app _ x))) x
      (ComposableArrows.ext₀ rfl)
    refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_, he'⟩
    · rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · refine ((symm_edge_comp_eq_nerveEdge_iff _ _).2 he).trans ?_
      rw [← FinitePointed.lift_zeroHomotopy]
      congr 3
      exact ComposableArrows.ext₀ rfl

/-- Let `p : X ⟶ C ⊗ N(Fin∗)` be an inner fibration such that the morphisms to `⟨0⟩` have
coCartesian lifts inside the fibers over `C`. If the part of `X` over `⟨0⟩` has the lifting property
against the inclusions `∂Δ[n + 1] ⟶ Δ[n + 1]` over `C`, then its objects are final relative
to `p`. -/
theorem isRelativelyFinal_of_isPullback_prod [C.Quasicategory]
    {p : X ⟶ C ⊗ FinitePointed.nerve.{u}} [InnerFibration p]
    (hp : ∀ (x : X _⦋0⦌) (M : FinitePointed.{u}),
      (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
      ∃ e : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ e = SSet.const x ∧
        e ≫ p ≫ fst C FinitePointed.nerve.{u} =
          SSet.const ((p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x) ∧
        e ≫ p ≫ snd C FinitePointed.nerve.{u} = nerveEdge (toZero M) ∧ IsCocartesianEdge p e)
    {X₀ : SSet.{u}} {g : X₀ ⟶ X} {p₀ : X₀ ⟶ C}
    (sq : IsPullback g p₀ p (lift (𝟙 C) (SSet.const (nerveVertex (FinitePointed.obj.{u} 0)))))
    (hp₀ : ∀ n : ℕ, HasLiftingProperty (boundary.{u} (n + 1)).ι p₀) (w : X₀ _⦋0⦌) :
    IsRelativelyFinal p (g.app (op ⦋0⦌) w) := by
  have : (C ⊗ FinitePointed.nerve.{u}).Quasicategory :=
    quasicategory_of_innerFibration (snd C FinitePointed.nerve.{u})
  refine isRelativelyFinal_of_isPullback (r := fst C FinitePointed.nerve.{u})
    (H := lift (fst _ _ ≫ fst _ _) (snd C FinitePointed.nerve.{u} ▷ _ ≫ zeroHomotopy))
    ?_ ?_ ?_ (fun x ↦ ?_) sq hp₀ w
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, ι₀_comp_assoc, FinitePointed.ι₀_zeroHomotopy, Category.comp_id,
        Category.id_comp]
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, ι₁_comp_assoc, FinitePointed.ι₁_zeroHomotopy, Category.assoc,
        lift_snd, SSet.comp_const, SSet.comp_const]
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · have h : (lift (𝟙 C) (SSet.const (nerveVertex (FinitePointed.obj.{u} 0)))) ▷ Δ[1] ≫
          snd C FinitePointed.nerve.{u} ▷ Δ[1] =
            lift (SSet.const (nerveVertex (FinitePointed.obj.{u} 0))) (snd C Δ[1]) := by
        rw [← comp_whiskerRight, lift_snd]
        apply CartesianMonoidalCategory.hom_ext
        · rw [whiskerRight_fst, lift_fst, SSet.comp_const]
        · rw [whiskerRight_snd, lift_snd]
      rw [Category.assoc, lift_snd, reassoc_of% h, FinitePointed.lift_const_snd_zeroHomotopy,
        Category.assoc, lift_snd, SSet.comp_const]
  · obtain ⟨e, he, he₁, he₂, he'⟩ := hp x
      (nerveEquiv ((p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x)) (ComposableArrows.ext₀ rfl)
    refine ⟨e, he, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, he'⟩
    · rw [Category.assoc, he₁, Category.assoc, lift_fst, lift_fst_assoc, SSet.const_comp]
      rfl
    · rw [Category.assoc, he₂, Category.assoc, lift_snd, ← FinitePointed.lift_zeroHomotopy,
        ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp]
        exact congrArg _ (ComposableArrows.ext₀ rfl)
      · rw [lift_snd, Category.assoc, whiskerRight_snd, lift_snd]

end Operad

end HigherAlgebra
