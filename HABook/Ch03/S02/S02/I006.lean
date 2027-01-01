module

public import HASpec.Ch03.S02.S02.I006
import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Quasicategory.MapsOverColocalization
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

open CategoryTheory Limits Opposite SSet
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (IsEquivalenceEdge evalAtVertex nerveEdge)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HABook

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ FinitePointed.nerve.{u}}

/-- In the naturality square for each inert projection the two horizontal
edges are coCartesian. Thus the unary component tests their common diagonal.
For arity zero the Segal test has no components. -/
private theorem unary_components {F G : O ⟶ C} (hr : IsInfinityOperad r)
    (hq : IsInfinityOperad q) (hF : IsOperadMap r q F) (hG : IsOperadMap r q G)
    (H : SSet.Homotopy F G)
    (hover : ∀ x, SSet.yonedaEquiv.symm (homEdge H x).edge ≫ q =
      SSet.const (r.app (op ⦋0⦌) x))
    (hu : ∀ x, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsIso (homMk (homEdge H x))) (x : O _⦋0⦌) : IsIso (homMk (homEdge H x)) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨M, hx⟩ : ∃ M, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ M :=
    nerveEquiv.symm.surjective _ |>.imp fun _ h ↦ h.symm
  have he : EdgeOver q (homEdge H x) (𝟙 M) := by
    apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
    rw [hover, hx]
    exact (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq M).symm).symm
  choose z c hc using fun i ↦ hr.1 M _ (FinitePointed.ρ M i) (FinitePointed.isInert_ρ M i) x hx
  have liftMap {A : O ⟶ C} (hA : IsOperadMap r q A) (i) :
      IsCocartesianLift q ((c i).map A) (FinitePointed.ρ M i) := by
    have hi := (symm_edge_comp_eq_nerveEdge_iff _ _).2 (hc i).1
    constructor
    · apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hA.1, hi]
    · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact (hA.2 _ ⟨⟨_, _, _, hi, FinitePointed.isInert_ρ M i⟩, (hc i).2⟩).2
  choose d τ using fun i ↦ exists_compStruct (homEdge H x) ((c i).map G)
  apply (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
  refine nonempty_invStruct_of_isCocartesianEdge (p := q) _ ?_
    ⟨(Edge.InvStruct.invStructId _).ofEq (he.trans (nerve.σ₀_mk₀_eq M).symm).symm⟩
  refine (isCocartesianEdge_iff_forall_ρ hq.1 hq.2.1
    (by intro i; exact ⟨some i, rfl, fun j hj ↦ hj⟩) he (liftMap hG) (fun i ↦ (τ i).some)).2
    fun i ↦ ?_
  obtain ⟨σ⟩ := nonempty_compStruct_iff.2
    ((homEdge_naturality H (c i)).trans (homMk_comp_homMk (τ i).some))
  have := hu (z i) (hc i).1.target
  exact (isCocartesianEdge_iff_of_compStruct σ (liftMap hF i).2).1
    (isCocartesianEdge_of_isIso_homMk q (homEdge H _))

end HABook
