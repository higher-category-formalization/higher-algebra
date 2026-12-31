module

public import HigherToposTheory.Chapter6.ConnectedObjects
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Connected objects and weakly contractible colimits

For the loop-space argument of [HA 1.4.3.9](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=153),
the colimit of a sifted diagram of connected spaces remains connected.
We test connectedness by mapping into discrete objects in an arbitrary ∞-topos.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.PointedObjects

/-- A small weakly contractible colimit of connected objects in an ∞-topos is connected.
The restrictions of a map to a discrete object factor uniquely through the final object.
These factorizations agree along each edge and hence over the entire diagram. -/
public theorem isConnectedObject_colimitConeApex {X K : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [FunctorToTypes.Small.{u} K]
    (hK : IsWeaklyContractible K) {q : simplicialRightCone K ⟶ X} (hq : IsColimitDiagram q)
    (hc : ∀ k : K _⦋0⦌,
      IsConnectedObject ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    IsConnectedObject (colimitConeApex q) := by
  obtain ⟨k₀⟩ := hK.nonempty
  obtain ⟨t, _, _, ht⟩ := hX.isConnectedObject_iff_exists.mp (hc k₀)
  obtain ⟨term⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).mpr ht).isTerminal_homotopyCategory
  obtain ⟨f, _⟩ := exists_edge_of_homotopyCategory_hom (term.from (mk (colimitConeApex q)))
  change Edge (colimitConeApex q) t at f
  apply (hX.isConnectedObject_iff_bijective ht f).mpr
  intro Z hZ
  have factor (k : K _⦋0⦌) : Function.Bijective
      (fun a : mk t ⟶ mk Z ↦ homMk (colimitConeLeg q k) ≫ homMk f ≫ a) := by
    obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (homMk (colimitConeLeg q k) ≫ homMk f)
    change Edge ((colimitConeDiagram q).app (op ⦋0⦌) k) t at g
    have h := (hX.isConnectedObject_iff_bijective ht g).mp (hc k) Z hZ
    erw [hg] at h
    simpa only [Category.assoc] using h
  constructor
  · intro a b h
    exact (factor k₀).injective (congrArg (homMk (colimitConeLeg q k₀) ≫ ·) h)
  · intro a
    choose b hb using fun k ↦ (factor k).surjective (homMk (colimitConeLeg q k) ≫ a)
    dsimp only at hb
    have along (i j : K _⦋0⦌) (e : Edge i j) : b i = b j := by
      apply (factor i).injective
      dsimp only
      erw [hb i, ← homMk_map_comp_homMk_colimitConeLeg q e, Category.assoc, Category.assoc, hb j]
    have same (k : K _⦋0⦌) : b k₀ = b k := by
      refine congrArg (π₀.lift b along) (show π₀.mk k₀ = π₀.mk k from ?_)
      exact (realizationComponentEquiv K).injective (hK.1.injective (Subsingleton.elim _ _))
    refine ⟨b k₀, ?_⟩
    obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (homMk f ≫ b k₀)
    obtain ⟨r, hr⟩ := exists_edge_of_homotopyCategory_hom a
    dsimp only
    erw [← hg, ← hr]
    apply hq.homMk_eq_of_isTruncatedObject hZ
    intro k
    erw [hg, hr, same k, hb k]

end HigherAlgebra.PointedObjects
