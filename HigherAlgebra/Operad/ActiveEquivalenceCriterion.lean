module

public import HigherAlgebra.Operad.MultimorphismSpace
public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Quasicategory.MappingSpaceOverMap
import HigherAlgebra.Operad.Generalized.RightFibrations
import HigherAlgebra.Quasicategory.MappingSpacesOverEdges
/- The private lemma `IsDirectSum.exists_of_invStruct` replaces the summands of a direct sum by
equivalent objects. -/
import all HigherAlgebra.Operad.DirectSum
/- The private lemma `exists_inert_active_factorization` factors a morphism of finite pointed sets
into an inert and an active morphism. -/
import all HigherAlgebra.Operad.InertActiveFactorization

/-!
# Equivalences of ∞-operads

Let `F : X ⟶ Y` be a map of ∞-operads. We show that `F` is a categorical equivalence if it is
essentially surjective on the objects over `⟨1⟩` and a homotopy equivalence on the spaces of
active operations with values in an object over `⟨1⟩`
(`IsOperadMap.categoricalEquivalences_of_active`).

The mapping spaces into an object over `⟨n⟩` are products of mapping spaces into objects over `⟨1⟩`,
and every morphism to `⟨1⟩` is an inert morphism followed by the active one. So the active
operations determine all mapping spaces.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse rightMappingSpaceMap)
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ allToOne)

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
  {q : Y ⟶ FinitePointed.nerve.{u}} {F : X ⟶ Y}

/-- If a map of ∞-operads is a homotopy equivalence on the spaces of active operations into objects
over `⟨1⟩`, then it is a homotopy equivalence on all mapping spaces. -/
theorem IsOperadMap.hasSimplicialHomotopyInverse_of_active (hp : IsInfinityOperad p)
    (hq : IsInfinityOperad q) (hF : IsOperadMap p q F)
    (h : ∀ (N : FinitePointed.{u}) (x y : X _⦋0⦌), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
      p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      HasSimplicialHomotopyInverse (mappingSpaceOverMap hF.1 x y (allToOne N)))
    (x y : X _⦋0⦌) : HasSimplicialHomotopyInverse (rightMappingSpaceMap F x y) := by
  have map₀ {a : X _⦋0⦌} {c} (ha : p.app (op ⦋0⦌) a = c) : q.app (op ⦋0⦌) (F.app (op ⦋0⦌) a) = c :=
    (ConcreteCategory.congr_hom (congr_app hF.1 (op ⦋0⦌)) a).trans ha
  refine hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_parts hF.1 fun M N f hx hy ↦ ?_
  choose z e he using fun i ↦ hp.1 N _ (ρ N i) (FinitePointed.isInert_ρ N i) y hy
  have he' (i) := hF.isCocartesianLift (FinitePointed.isInert_ρ N i) (he i)
  refine hasSimplicialHomotopyInverse_mappingSpaceOverMap_of_isMappingSpaceProduct hF.1
    (fun i ↦ (he i).1) (hp.2.1 M N f x y hx hy z e he)
    (hq.2.1 M N f _ _ (map₀ hx) (map₀ hy) _ _ he') fun i ↦ ?_
  obtain ⟨K, g, a, hg, ha, hga⟩ := exists_inert_active_factorization (f ≫ ρ N i)
  obtain rfl := (FinitePointed.preimage_none_eq_iff a).1 ha
  obtain ⟨x', d, hd⟩ := hp.1 M K g hg x hx
  exact hasSimplicialHomotopyInverse_mappingSpaceOverMap_of_isCocartesianLift hF.1 hga hd
    (hF.isCocartesianLift hg hd) (he i).1.target (h K x' (z i) hd.1.target (he i).1.target)

/-- A map of ∞-operads is a categorical equivalence if it is essentially surjective on the objects
over `⟨1⟩` and a homotopy equivalence on the spaces of active operations into objects over
`⟨1⟩`. -/
theorem IsOperadMap.categoricalEquivalences_of_active (hp : IsInfinityOperad p)
    (hq : IsInfinityOperad q) (hF : IsOperadMap p q F)
    (h : ∀ (N : FinitePointed.{u}) (x y : X _⦋0⦌), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
      p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      HasSimplicialHomotopyInverse (mappingSpaceOverMap hF.1 x y (allToOne N)))
    (h' : ∀ y : Y _⦋0⦌, q.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∃ (x : X _⦋0⦌) (k : Edge (F.app (op ⦋0⦌) x) y),
        p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) ∧ Nonempty k.InvStruct ∧
          EdgeOver q k (𝟙 (FinitePointed.obj 1))) :
    categoricalEquivalences F := by
  refine (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).2
    ⟨⟨fun y ↦ ?_⟩, hF.hasSimplicialHomotopyInverse_of_active hp hq h⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (q.app (op ⦋0⦌) y)
  choose z e he using fun i ↦ hq.1 N _ (ρ N i) (FinitePointed.isInert_ρ N i) y hN
  choose x k hx hk hk' using fun i ↦ h' (z i) (he i).1.target
  obtain ⟨s, d, hs, hd⟩ := hp.2.2 N x hx
  have hs' : IsDirectSum q (fun i ↦ F.app (op ⦋0⦌) (x i)) (F.app (op ⦋0⦌) s) fun i ↦ (d i).map F :=
    ⟨(ConcreteCategory.congr_hom (congr_app hF.1 (op ⦋0⦌)) s).trans hs,
      fun i ↦ hF.isCocartesianLift (FinitePointed.isInert_ρ N i) (hd i)⟩
  obtain ⟨e', he'⟩ := hs'.exists_of_invStruct fun i ↦ ⟨k i, hk i, hk' i⟩
  obtain ⟨g, hg, -⟩ := he'.exists_invStruct hq.2.1 ⟨hN, he⟩
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct g).2 hg
  exact ⟨HomotopyCategory.mk s, ⟨@asIso _ _ _ _ _ this⟩⟩

end HigherAlgebra.Operad
