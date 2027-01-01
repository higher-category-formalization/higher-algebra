module

import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.FiberProducts
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.TransportMappingSpaces
import HigherAlgebra.Quasicategory.CocartesianFamilies
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import HigherToposTheory.Chapter5.AccessibleProducts
import all HigherAlgebra.Quasicategory.CocartesianEdgePrecomposition
public import HASpec.Ch02.S04.S04.I005
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension HigherAlgebra.Quasicategory
open scoped Simplicial CategoryTheory.Prod
universe u
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpacePostcompose)
namespace HABook

/-- Over a thin nerve, (R) leaves only the probes over the cone vertex. -/
private theorem globalLimitTest {C : Type u} [SmallCategory C] [Quiver.IsThin C]
    {Y : SSet.{u}} [Y.Quasicategory] {q : Y ⟶ nerve C} {I : Type u}
    {c : simplicialLeftCone (nerve (Discrete I)) ⟶ Y} {z : Y _⦋0⦌} {t : I → Y _⦋0⦌}
    {e : ∀ s, Edge z (t s)}
    (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const z)
    (he : ∀ s, discreteConeLeg s ≫ c = SSet.yonedaEquiv.symm (e s).edge)
    {N : C} {R : I → C} {r : ∀ s, N ⟶ R s} (hr : ∀ s, EdgeOver q (e s) (r s))
    (hN : q.app (op ⦋0⦌) z = ComposableArrows.mk₀ N)
    (hEarlier : ∀ (y : Y _⦋0⦌) (M : C), (M ⟶ N) → M ≠ N →
      q.app (op ⦋0⦌) y = ComposableArrows.mk₀ M →
      HasSimplicialHomotopyInverse (Pi.lift fun s ↦ rightMappingSpacePostcompose y (e s))) :
    IsRelativeLimitDiagram q c ↔
      ∀ (y : Y _⦋0⦌), q.app (op ⦋0⦌) y = ComposableArrows.mk₀ N →
        HasSimplicialHomotopyInverse (Pi.lift fun s ↦ rightMappingSpacePostcompose y (e s)) := by
  rw [isRelativeLimitDiagram_iff_isMappingSpaceProduct hc he hr hN]
  constructor
  · intro h y hy
    exact (isMappingSpaceProduct_iff_of_isThin hy hN hr).1 (h y N (𝟙 N) hy)
  · intro h y M f hy
    apply (isMappingSpaceProduct_iff_of_isThin hy hN hr).2
    by_cases hM : M = N
    · subst M
      exact h y hy
    exact hEarlier y M f hM hy
open CartesianMonoidalCategory (lift snd)
open LeanFormalizations.Quasicategories (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open HomotopicalAlgebra

/-- The last-fiber transports and (R) exhibit every family of cocartesian lifts as a
relative limit, including the empty family. Only the displayed transports are required. -/
private theorem limitOfLastCylinders {C : Type u} [SmallCategory C] [Quiver.IsThin C]
    {Y : SSet.{u}} [Y.Quasicategory] {q : Y ⟶ nerve C} {I : Type u}
    {N : C} {R : I → C} {r : ∀ i, N ⟶ R i}
    {A : SSet.{u}} {B : I → SSet.{u}} {k : A ⟶ Y} {s : A ⟶ Δ[0]}
    (hA : IsPullback k s q (SSet.const (ComposableArrows.mk₀ N))) {l : ∀ i, B i ⟶ Y}
    {t : ∀ i, B i ⟶ Δ[0]}
    (hB : ∀ i, IsPullback (l i) (t i) q (SSet.const (ComposableArrows.mk₀ (R i))))
    (F : A ⟶ ∏ᶜ B) (H : I → (A ⊗ Δ[1] ⟶ Y)) (h₀ : ∀ i, ι₀ ≫ H i = k)
    (h₁ : ∀ i, ι₁ ≫ H i = (F ≫ Pi.π B i) ≫ l i)
    (hp : ∀ i, H i ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (r i)))
    (hco : ∀ i, ∀ a : A _⦋0⦌, IsCocartesianEdge q (lift (SSet.const a) (𝟙 _) ≫ H i))
    (hF : categoricalEquivalences F)
    {c : simplicialLeftCone (nerve (Discrete I)) ⟶ Y} {z : Y _⦋0⦌} {w : I → Y _⦋0⦌}
    {e : ∀ i, Edge z (w i)}
    (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const z)
    (he : ∀ i, discreteConeLeg i ≫ c = SSet.yonedaEquiv.symm (e i).edge)
    (hr : ∀ i, IsCocartesianLift q (e i) (r i))
    (hN : q.app (op ⦋0⦌) z = ComposableArrows.mk₀ N)
    (hEarlier : ∀ (y : Y _⦋0⦌) (M : C), (M ⟶ N) → M ≠ N →
      q.app (op ⦋0⦌) y = ComposableArrows.mk₀ M →
      HasSimplicialHomotopyInverse (Pi.lift fun i ↦ rightMappingSpacePostcompose y (e i))) :
    IsRelativeLimitDiagram q c := by
  have : InnerFibration q := (innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have qf {D : SSet.{u}} {i : D ⟶ Y} {v : D ⟶ Δ[0]} {M : C}
      (sq : IsPullback i v q (SSet.const (ComposableArrows.mk₀ M))) : D.Quasicategory :=
    have : InnerFibration v := (innerFibration_iff _).2
      (innerFibrations.of_isPullback sq (mem_innerFibrations q))
    quasicategory_of_innerFibration v
  have := qf hA
  have : (∏ᶜ B).Quasicategory := quasicategory_pi_of_factors fun i ↦ qf (hB i)
  have surj (a : Y _⦋0⦌) (ha : q.app (op ⦋0⦌) a = ComposableArrows.mk₀ N) :
      ∃ b, k.app (op ⦋0⦌) b = a := by
    obtain ⟨b, hb, -⟩ := Types.exists_of_isPullback
      (hA.map ((evaluation _ _).obj (op ⦋0⦌))) a (stdSimplex.obj₀Equiv.symm 0) ha
    exact ⟨b, hb⟩
  apply (globalLimitTest hc he (fun i ↦ (hr i).1) hN hEarlier).2
  intro y hy
  obtain ⟨a, rfl⟩ := surj y hy
  obtain ⟨b, rfl⟩ := surj z hN
  choose d hd using fun i ↦ exists_edge_of_cylinder (H i) (h₀ i) (h₁ i) b
  have m := (isMappingSpaceProduct_iff_of_cocartesian_cylinder hA hB F H h₀ h₁ hp hco a b d hd).2
    (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).1 hF).2 a b)
  exact (isMappingSpaceProduct_iff_of_isThin (f := 𝟙 N) hy hN (fun i ↦ (hr i).1)).1
    (m.of_isCocartesianLift (fun i ↦ ⟨edgeOver_of_cylinder (hp i) (hd i), by
      rw [hd]; exact hco i b⟩) hr)

/-- A family of last-cone transports, viewed in the total space over the nerve. -/
private theorem computesLast {C : Type u} [SmallCategory C] [Quiver.IsThin C]
    {X Y : SSet.{u}} [Y.Quasicategory] {p : X ⟶ nerve C} {q : Y ⟶ nerve C} {I : Type u}
    {N : C} {R : I → C} (r : ∀ i, N ⟶ R i)
    {T : ObjectProperty X.HomotopyCategory}
    (a : OutsideVertex T → I → ((Δ[1] : SSet.{u}) ⟶ X))
    (ha : ∀ x, IsLeftAnodyneFamily T x.val (a x))
    (hx : ∀ x : OutsideVertex T, p.app (op ⦋0⦌) x.val = ComposableArrows.mk₀ N)
    (hb : ∀ x i, a x i ≫ p = nerveEdge (r i))
    (F : nerveFiber q N ⟶ ∏ᶜ fun i ↦ nerveFiber q (R i))
    (hF : categoricalEquivalences F)
    (ht : ∀ i, IsFiberTransport q (r i) (F ≫ Pi.π _ i))
    (hR : ∀ (y z : Y _⦋0⦌) (w : I → Y _⦋0⦌) (e : ∀ i, Edge z (w i))
      (M : C), (M ⟶ N) → M ≠ N → q.app (op ⦋0⦌) y = ComposableArrows.mk₀ M →
      q.app (op ⦋0⦌) z = ComposableArrows.mk₀ N → (∀ i, IsCocartesianLift q (e i) (r i)) →
      HasSimplicialHomotopyInverse (Pi.lift fun i ↦ rightMappingSpacePostcompose y (e i))) :
    ComputesRightKanExtensions T q p q (I := fun _ ↦ I) a := by
  refine ⟨ha, ?_, ?_⟩
  · intro x c hpoint hlegs hco
    obtain ⟨z, hz⟩ : ∃ z, simplicialLeftConePoint.app _ ≫ c = SSet.const z :=
      ⟨SSet.yonedaEquiv _, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
    rw [hz, SSet.const_comp, hx] at hpoint
    have hN := const_vertex_injective hpoint
    have leg (i : I) : ∃ w, ∃ d : Edge z w,
        SSet.yonedaEquiv.symm d.edge = discreteConeLeg i ≫ c := by
      have h : stdSimplex.δ 1 ≫ discreteConeLeg i ≫ c = SSet.const z := by
        rw [← Category.assoc, δ_one_discreteConeLeg, hz]
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
      obtain rfl := const_vertex_injective h
      exact ⟨_, HigherAlgebra.Quasicategories.exists_edge_eq _⟩
    choose w e he using leg
    have hr (i : I) : IsCocartesianLift q (e i) (r i) := by
      refine ⟨?_, by rw [he]; exact hco i⟩
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, he, hlegs, hb]
      rfl
    choose H h₀ h₁ hp hc using ht
    exact limitOfLastCylinders (IsPullback.of_hasPullback q _)
      (fun i ↦ IsPullback.of_hasPullback q _) F H h₀ h₁ hp hc hF hz
      (fun i ↦ (he i).symm) hr hN (fun y M f h hy ↦ hR y z w e M f h hy hN hr)
  · intro x z hz
    have : (∏ᶜ fun i ↦ nerveFiber q (R i)).Quasicategory :=
      quasicategory_pi_of_factors fun _ ↦ inferInstance
    obtain ⟨w, e, hw, he⟩ := (essSurj_mapHomotopyCategory_iff_of_isFiberTransport ht).1
      ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).1 hF).1 z
      fun i ↦ by
        have h := hz i
        rw [hb, δ_zero_nerveEdge, SSet.const_comp] at h
        exact const_vertex_injective h
    refine ⟨w, fun i ↦ SSet.yonedaEquiv.symm (e i).edge, hw.trans (hx x).symm, fun i ↦
      ⟨(e i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _),
       (e i).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _), ?_, (he i).2⟩⟩
    rw [hb, SSet.yonedaEquiv_symm_comp, (he i).1]
    rfl

end HABook
