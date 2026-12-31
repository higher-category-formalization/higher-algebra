module

public import HigherAlgebra.Stable.FiberSequences
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Pointed.ZeroEdges
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Detecting equivalences of fully faithful left adjoints

We use the counit argument of HA 1.4.4.2 with a fiber in place of a cofiber.
The right adjoint sends the counit to an equivalence and preserves the pullback
defining its fiber. Thus it sends the fiber to an object equivalent to the image
of zero. By adjunction, every object in the image of the left adjoint has a unique
map to the fiber in the homotopy category. This argument requires stability only
in the target of the left adjoint.
-/

open CategoryTheory SSet Opposite HigherToposTheory
open HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories
  (IsZero exists_edge_of_homotopyCategory_hom leftCylinderEndpoint)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- A fully faithful left adjoint to a stable quasicategory is an equivalence if its
image detects zero objects by maps in the homotopy category. -/
public theorem IsStable.isCategoricalEquivalence_of_detectsZero
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (st : IsStable C) {F : D ⟶ C} {G : C ⟶ D}
    (adj : IsQuasicategoryLeftAdjoint F G) (ff : SimplicialMap.IsFullyFaithful F)
    (gen : ∀ y : C _⦋0⦌,
      (∀ d : D _⦋0⦌, Nonempty (Unique (mk (F.app (op ⦋0⦌) d) ⟶ mk y))) →
      CategoryTheory.Limits.IsZero (mk y)) :
    SimplicialMap.IsCategoricalEquivalence F := by
  obtain ⟨a⟩ := adj.nonempty_adjunction
  refine (SimplicialMap.isGeometricEquivalence_iff F).2 ⟨ff, ?_⟩
  have ess (z : C _⦋0⦌) : Nonempty (mk (F.app _ (G.app _ z)) ≅ mk z) := by
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (a.counit.app (mk z))
    change Edge (F.app (op ⦋0⦌) (G.app (op ⦋0⦌) z)) z at e
    -- The right triangle identity identifies G(e) with the inverse unit at G(z).
    have unit : IsIso (a.unit.app ((mapHomotopyCategory G).obj (mk z))) :=
      (adj.isFullyFaithful_iff_isIso_unit a).1 ff ((mapHomotopyCategory G).obj (mk z))
    have eqv : IsIso (homMk (e.map G)) := by
      erw [← mapHomotopyCategory_map_homMk, he]
      exact @isIso_of_hom_comp_eq_id _ _ _ _ _ unit _ (a.right_triangle_components (mk z))
    obtain ⟨y, k, h⟩ := st.exists_hasFiberSequence_left e
    apply h.nonempty_iso_of_isZero_left st
    apply st.isZero_of_subsingleton
    suffices hy : CategoryTheory.Limits.IsZero (mk y) from ⟨fun f g ↦ hy.eq_of_tgt f g⟩
    -- Pull G(e) back along the image of the edge from zero to z.
    obtain ⟨σ, o, p, q, hσ, hs⟩ := h
    have ho : IsZero C o := hs.corners.2.2.1 ▸ hσ.1
    have hpb : IsPullbackSquare (σ ≫ G) :=
      adj.isLimitDiagram_comp (horn22LeftConeIsoSquare.hom ≫ σ) hσ.2
    have bottom : IsEquivalenceEdge (leftCylinderEndpoint 1 Δ[1] ≫ σ ≫ G) := by
      apply isIso_homMk_of_edge_eq (e.map G) _ _ eqv
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, Edge.mk'_edge, Equiv.symm_apply_apply,
        ← SSet.yonedaEquiv_symm_comp, hs.bottom, Category.assoc]
      rfl
    have top := (isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero
      (σ ≫ G) bottom).1 hpb
    have hp : IsIso (homMk (p.map G)) := by
      refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv
        (leftCylinderEndpoint 0 Δ[1] ≫ σ ≫ G))) (p.map G) ?_ top
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, Edge.mk'_edge, Equiv.symm_apply_apply,
        ← SSet.yonedaEquiv_symm_comp, hs.top, Category.assoc]
      rfl
    -- Adjunction and G(p) identify maps to the fiber with maps to zero.
    apply gen
    intro d
    let : Unique ((mapHomotopyCategory F).obj (mk d) ⟶ mk o) :=
      ((isZero_homotopyCategory_mk ho).2 _).some
    exact ⟨((a.homEquiv (mk d) (mk y)).trans
      ((Iso.homCongr (Iso.refl (mk d)) (asIso (homMk (p.map G)))).trans
        (a.homEquiv (mk d) (mk o)).symm)).unique⟩
  exact ⟨fun z ↦ ⟨(mapHomotopyCategory G).obj z, ess (HomotopyCategory.objEquiv z)⟩⟩

end HigherAlgebra.Stable
