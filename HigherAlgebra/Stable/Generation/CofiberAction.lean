module

public import HigherAlgebra.Stable.FiberSequences
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
-- Identify the value of the chosen cofiber functor with the last corner of its square.
import all HigherAlgebra.Stable.CofiberFunctor
import HigherAlgebra.Pointed.FiberUniqueness
import HigherAlgebra.Pointed.CofiberAdjunction
import HigherAlgebra.Pointed.CofiberChoices
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.ConnectivityInvariance

/-!
# Cofibers of colimits of arrows

For the extension argument in HA 1.4.4.11 we need the cofiber functor to
preserve filtered colimits as well as finite ones. The adjunction used to
prove exactness in `IsStable.exists_cofiberFunctor` gives preservation of
every colimit that exists. Uniqueness of cofibers identifies the value
on an edge with the third term of any fiber sequence starting at that edge.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable HigherAlgebra.Limits
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable.Generation
noncomputable section
public section

/-- The simplicial set of arrows in `C`. -/
abbrev Ar (C : SSet.{u}) := (ihom (Δ[1] : SSet.{u})).obj C

variable {C : SSet.{u}} [C.Quasicategory]

/-- The vertex of the arrow category representing an edge. -/
abbrev arr {x y : C _⦋0⦌} (e : Edge x y) : (Ar C) _⦋0⦌ :=
  functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm e.edge)

/-- A functor computing cofibers and preserving all existing colimits. -/
structure Computes (F : Ar C ⟶ C) : Prop where
  /-- Colimits of arrows are sent to colimits. -/
  colim : ∀ {K : SSet.{u}} (q : simplicialRightCone K ⟶ Ar C), IsColimitDiagram q →
    IsColimitDiagram (q ≫ F)
  /-- The value on the first map of a fiber sequence is its last object. -/
  value : ∀ {x y z : C _⦋0⦌} {a : Edge x y} {b : Edge y z}, HasFiberSequence a b →
    Nonempty (mk (F.app (op ⦋0⦌) (arr a)) ≅ mk z)

/-- A stable quasicategory admits a colimit-preserving cofiber functor. -/
theorem exists_computes (st : IsStable C) : ∃ F : Ar C ⟶ C, Computes F := by
  let : (Ar C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_topEdge st.1 fun f => st.hasCofiber f)
  obtain ⟨t, ht⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_arrowsFromZero st.1)
  have adj := isQuasicategoryLeftAdjoint_cofiberFunctor st.1 hs (G := t ≫ (arrowsFromZero C).ι)
    (by rw [Category.assoc, ht]) fun x => (mem_fullSubcategory_obj_zero _ _).1 (t.app _ x).2
  refine ⟨cofiberFunctor s, fun q hq => adj.isColimitDiagram_comp q hq, ?_⟩
  intro x y z e g h
  obtain ⟨τ, _, _, _, hτ, sides⟩ := h
  let σ := (functionSpaceVertexEquiv _ C).symm ((s ≫ (cofiberSequences C).ι).app (op ⦋0⦌) (arr e))
  have hσ : IsCofiberSequence σ := (mem_fullSubcategory_obj_zero _ _).1 (s.app _ (arr e)).2
  have htop : SSet.ι₀ ≫ σ = SSet.yonedaEquiv.symm e.edge := by
    apply (functionSpaceVertexEquiv _ C).injective
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) (arr e)
    refine Eq.trans ?_ he
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    rfl
  have i := hσ.nonempty_iso ((st.isFiberSequence_iff_isCofiberSequence τ).mp hτ)
    (htop.trans sides.left)
  rw [sides.corners.2.2.2, cofiberFunctor_app s (arr e)] at i
  exact i

/-- An isomorphism of arrows in the homotopy category induces an
isomorphism of their images under any functor from the arrow category. -/
theorem changeArrow (F : Ar C ⟶ C) {x y x' y' : C _⦋0⦌} (a : Edge x y) (b : Edge x' y')
    (i : mk x ≅ mk x') (j : mk y ≅ mk y') (w : homMk a ≫ j.hom = i.hom ≫ homMk b) :
    Nonempty (mk (F.app (op ⦋0⦌) (arr a)) ≅ mk (F.app (op ⦋0⦌) (arr b))) :=
  ((areHomotopic_iff_nonempty_iso _ _).mp (areHomotopic_of_commSq i j w)).map
    (SSet.mapHomotopyCategory F).mapIso

end
end
end HigherAlgebra.Stable.Generation
