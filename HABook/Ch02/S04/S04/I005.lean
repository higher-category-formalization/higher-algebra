module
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
end HABook
