module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherAlgebra.Quasicategory.ColocalizingEdge
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization

/-!
# Fibers of a full subcategory

Let `p : X ⟶ S` be a map of simplicial sets and let `P` be a class of objects of `X`. The inclusion
of the full subcategory on `P` gives a map from the fiber over `t` of the restriction of `p` to the
fiber of `p` over `t` (`baseChangeMap`), for every vertex `t` of `S`.

Its values have the property `P` (`prop_baseChangeMap_ι`), and maps into the fiber of `p` with
values in `P` factor through it (`exists_comp_baseChangeMap_ι`). If `p` is an inner fibration, then
the map of fibers is fully faithful (`isFullyFaithful_baseChangeMap_ι`), and it detects equivalences
(`isEquivalenceEdge_comp_baseChangeMap_ι_iff`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (IsEquivalenceEdge baseChangeMap baseChangeMap_fst fullSubcategory
  isPullback_baseChangeMap)
open HigherToposTheory.PresentableFibrations (strictFiber)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} {p : X ⟶ S} {P : ObjectProperty X.HomotopyCategory}

/-- A map into the fiber of `p` whose values have the property `P` lifts to the fiber of the
restriction of `p` to the full subcategory on `P`. -/
theorem exists_comp_baseChangeMap_ι {t : S _⦋0⦌} {K : SSet.{u}} (g : K ⟶ strictFiber p t)
    (hg : ∀ v : K _⦋0⦌, P (HomotopyCategory.mk
      ((pullback.fst p (SSet.const t)).app (op ⦋0⦌) (g.app (op ⦋0⦌) v)))) :
    ∃ g' : K ⟶ strictFiber ((fullSubcategory X P).ι ≫ p) t,
      g' ≫ baseChangeMap rfl (SSet.const t) = g :=
  ⟨(isPullback_baseChangeMap rfl _).lift (Subcomplex.lift (g ≫ pullback.fst _ _)
    (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ hg)) g rfl,
    (isPullback_baseChangeMap rfl _).lift_snd _ _ _⟩

/-- The objects of the fiber of the full subcategory on `P` have the property `P`. -/
theorem prop_baseChangeMap_ι {t : S _⦋0⦌}
    (c : (strictFiber ((fullSubcategory X P).ι ≫ p) t) _⦋0⦌) :
    P (HomotopyCategory.mk ((pullback.fst p (SSet.const t)).app (op ⦋0⦌)
      ((baseChangeMap (rfl : (fullSubcategory X P).ι ≫ p = _) (SSet.const t)).app (op ⦋0⦌) c))) :=
  (congrArg (fun x ↦ P (HomotopyCategory.mk x)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (baseChangeMap_fst rfl (SSet.const t)) (op ⦋0⦌)) c)).mpr
      (prop_fullSubcategory _)

/-- The fiber of the restriction of `p` to a full subcategory is a full subcategory of the fiber of
`p`. -/
theorem isFullyFaithful_baseChangeMap_ι [InnerFibration p] (t : S _⦋0⦌) :
    HigherToposTheory.SimplicialMap.IsFullyFaithful
      (baseChangeMap (rfl : (fullSubcategory X P).ι ≫ p = _)
        (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)) := by
  have := quasicategory_strictFiber (p := p) t
  let Q : ObjectProperty (strictFiber p t).HomotopyCategory :=
    P.inverseImage (mapHomotopyCategory (pullback.fst p (SSet.const t)))
  have := HigherToposTheory.fullSubcategory_quasicategory Q
  let i : strictFiber ((fullSubcategory X P).ι ≫ p) t ⟶ strictFiber p t :=
    baseChangeMap rfl (SSet.const t)
  have : Mono i := (MorphismProperty.monomorphisms SSet.{u}).of_isPullback
    (isPullback_baseChangeMap rfl _) (inferInstanceAs (Mono (fullSubcategory X P).ι))
  have hr : Subcomplex.range i ≤ fullSubcategory (strictFiber p t) Q :=
    HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun c ↦ prop_baseChangeMap_ι c
  obtain ⟨j, hj⟩ := exists_comp_baseChangeMap_ι (P := P) (fullSubcategory (strictFiber p t) Q).ι
    fun v ↦ prop_fullSubcategory v
  have hij : Subcomplex.lift i hr ≫ j = 𝟙 _ := by
    rw [← cancel_mono i, Category.assoc, hj, Category.id_comp]
    rfl
  have : IsIso (Subcomplex.lift i hr) := ⟨j, hij, by
    rw [← cancel_mono (fullSubcategory (strictFiber p t) Q).ι, Category.assoc, Category.id_comp]
    exact hj⟩
  have : (strictFiber ((fullSubcategory X P).ι ≫ p) t).Quasicategory :=
    have : InnerFibration ((fullSubcategory X P).ι ≫ p) := innerFibration_fullSubcategory_ι_comp
    quasicategory_strictFiber t
  exact HigherToposTheory.SimplicialMap.IsFullyFaithful.comp_of_quasicategories
    (isFullyFaithful_of_isIso (Subcomplex.lift i hr))
      (HigherToposTheory.isFullyFaithful_fullSubcategory_ι Q)

/-- An edge of the fiber of the full subcategory on `P` is an equivalence if and only if its image
in the fiber of `p` is an equivalence. -/
theorem isEquivalenceEdge_comp_baseChangeMap_ι_iff [InnerFibration p] {t : S _⦋0⦌}
    (e : (Δ[1] : SSet.{u}) ⟶ strictFiber ((fullSubcategory X P).ι ≫ p) t) :
    IsEquivalenceEdge (e ≫ baseChangeMap rfl (SSet.const t)) ↔ IsEquivalenceEdge e := by
  have := quasicategory_strictFiber (p := p) t
  have : InnerFibration ((fullSubcategory X P).ι ≫ p) := innerFibration_fullSubcategory_ι_comp
  have := quasicategory_strictFiber (p := (fullSubcategory X P).ι ≫ p) t
  let F : strictFiber ((fullSubcategory X P).ι ≫ p) t ⟶ strictFiber p t :=
    baseChangeMap rfl (SSet.const t)
  obtain ⟨φ⟩ := HigherToposTheory.SimplicialMap.IsFullyFaithful.ordinary
    (isFullyFaithful_baseChangeMap_ι (p := p) (P := P) t)
  let k := Edge.mk' (SSet.yonedaEquiv e)
  have h : (k.map F).edge = (Edge.mk' (SSet.yonedaEquiv (e ≫ F))).edge :=
    (SSet.yonedaEquiv_comp e F).symm
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · have : IsIso ((mapHomotopyCategory F).map (homMk k)) :=
      HigherToposTheory.isIso_homMk_of_edge_eq _ _ h.symm he
    exact φ.isIso_of_isIso_map (homMk k)
  · have : IsIso (homMk k) := he
    exact HigherToposTheory.isIso_homMk_of_edge_eq _ _ h
      ((mapHomotopyCategory F).map_isIso (homMk k))

end HigherAlgebra.Quasicategory
