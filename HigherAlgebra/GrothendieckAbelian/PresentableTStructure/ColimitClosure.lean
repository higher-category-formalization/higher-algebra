module

public import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.TStructure
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
public import HigherToposTheory.Chapter5.Filtered
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.ColimitHomology
import HigherAlgebra.Limits.UniverseLift
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.SiteSheafUniversalProperty

/-!
# Colimits of complexes with vanishing homology

Let `A` be a Grothendieck abelian category. In `D(A)`, the objects without homology in a fixed set
of degrees are closed under small filtered colimits and under small coproducts.

A filtered simplicial set receives a cofinal map from a directed poset. So both statements reduce to
colimits over ordinary categories `J` such that colimits of shape `J` in `A` are exact.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.UniverseLift
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open SSet.HomotopyCategory (mk)
open scoped Simplicial ZeroObject

universe w v u

namespace HigherAlgebra.GrothendieckAbelian

section Reindex

variable {K N C : SSet.{u}} (r : N ⟶ K) (q : simplicialRightCone K ⟶ C)

/-- Restricting the diagram of a cone does not change the apex. -/
private theorem apex_reindex : SSet.yonedaEquiv (simplicialJoinInr N Δ[0] ≫
    simplicialRightConeFunctor.map r ≫ q) = colimitConeApex q := by
  have h : simplicialJoinInr N Δ[0] ≫ simplicialRightConeFunctor.map r =
      simplicialJoinInr K Δ[0] :=
    (simplicialRightConePoint.naturality r).symm.trans (Category.id_comp _)
  exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) h))

/-- The diagram of the restriction of a cone is the restriction of the diagram. -/
private theorem base_reindex : simplicialJoinInl N Δ[0] ≫ simplicialRightConeFunctor.map r ≫ q =
    r ≫ simplicialRightConeDiagram.app K ≫ q := by
  have h : simplicialJoinInl N Δ[0] ≫ simplicialRightConeFunctor.map r =
      r ≫ simplicialRightConeDiagram.app K := (simplicialRightConeDiagram.naturality r).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) h).trans (Category.assoc _ _ _))

end Reindex

variable {A : Type u} [Category.{v} A] [Abelian A]
  {Q : ObjectProperty (ChainComplex A ℤ)}

variable {M : (fullChainComplexDGCategory Q).NerveModel} {p : ℤ → Prop}
  {R : ObjectProperty ((SSet.uliftFunctor.{w, max u v}).obj M.toSSet).HomotopyCategory}

private theorem stableUnderColimitsOfShape_of_isCofinal [IsGrothendieckAbelian.{w} A]
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (hR : ∀ x : M.toSSet _⦋0⦌, R (mk (ULift.up x)) ↔ homologyVanishing M p (mk x)) {J : Type w}
    [SmallCategory J] [HasColimitsOfShape J A] [HasExactColimitsOfShape J A] {K : SSet.{max u v w}}
    (r : nerve (AsSmall.{max u v} J) ⟶ K) (hr : IsCofinal r) : StableUnderColimitsOfShape R K := by
  have := M.quasicategory
  have : ((SSet.uliftFunctor.{w, max u v}).obj M.toSSet).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  refine stableUnderColimitsOfShape_iff.2 fun q hq h ↦ ?_
  have hc := (hr.isColimitDiagram_reindex_iff _).2 hq
  refine (hR _).2 (homologyVanishing_mk_iff.2 fun k hk ↦ ?_)
  have key := isZero_homology_of_isColimitDiagram hQ M hc (k := k) fun j ↦
    (congrArg (fun f : nerve (AsSmall.{max u v} J) ⟶ (SSet.uliftFunctor.{w, max u v}).obj
      M.toSSet ↦ IsZero ((M.vertex (ULift.down (f.app (.op ⦋0⦌) j))).obj.homology k))
        (base_reindex r q)).mpr
          (homologyVanishing_mk_iff.1 ((hR _).1 (h (r.app (.op ⦋0⦌) j))) k hk)
  exact (congrArg (fun x : ((SSet.uliftFunctor.{w, max u v}).obj M.toSSet) _⦋0⦌ ↦
    IsZero ((M.vertex (ULift.down x)).obj.homology k)) (apex_reindex r q)).mp key

variable [IsGrothendieckAbelian.{w} A]

/-- The objects of `D(A)` without homology in the degrees with a given property are closed under
small filtered colimits. The colimits may be taken in a universe lift of `D(A)`. -/
theorem stableUnderColimitsOfShape_ulift_of_isFiltered
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (hR : ∀ x : M.toSSet _⦋0⦌, R (mk (ULift.up x)) ↔ homologyVanishing M p (mk x))
    {K : SSet.{max u v w}} [FunctorToTypes.Small.{w} K] (hK : HigherToposTheory.IsFiltered K) :
    StableUnderColimitsOfShape R K := by
  let K₀ : SSet.{w} := FunctorToTypes.shrink.{w} K
  let e : (SSet.uliftFunctor.{max u v, w}).obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{w, max u v} K
  have hK₀ : IsKappaFiltered K₀ Cardinal.aleph0.{w} := by
    rw [isKappaFiltered_iff_shared,
      ← LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{w, max u v},
      ← isKappaFiltered_iff_shared, isKappaFiltered_iff_of_iso e,
      ← isKappaFiltered_lift_iff.{max u v w, w, max u v}, Cardinal.lift_aleph0]
    exact hK
  obtain ⟨J, _, f, hJ, hf⟩ := exists_cofinal_filteredPoset hK₀
  have hJ' (S : Set J) (hS : S.Finite) : ∃ b, ∀ a ∈ S, a ≤ b :=
    have : Finite S := hS.to_subtype
    hJ S (hasCardinalLT_of_finite _ _ le_rfl)
  have : Nonempty J := ⟨(hJ' ∅ Set.finite_empty).choose⟩
  have : IsDirectedOrder J := ⟨fun a b ↦ by
    obtain ⟨c, hc⟩ := hJ' {a, b} (Set.toFinite _)
    exact ⟨c, hc a (by simp), hc b (by simp)⟩⟩
  exact stableUnderColimitsOfShape_of_isCofinal hQ hR
    ((nerveAsSmallIso.{w, w, max u v} J).inv ≫ (SSet.uliftFunctor.{max u v, w}).map f ≫ e.hom)
    ((isCofinal_of_isIso _).comp (((isCofinal_cofinalLift_iff.{w, max u v} f).2 hf).comp
      (isCofinal_of_isIso _)))

/-- The objects of `D(A)` without homology in the degrees with a given property are closed under
small filtered colimits. -/
theorem stableUnderColimitsOfShape_homologyVanishing_of_isFiltered
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel) (p : ℤ → Prop) {K : SSet.{max u v}}
    [FunctorToTypes.Small.{w} K] (hK : HigherToposTheory.IsFiltered K) :
    StableUnderColimitsOfShape (homologyVanishing M p) K := by
  have := M.quasicategory
  let R : ObjectProperty ((SSet.uliftFunctor.{w, max u v}).obj M.toSSet).HomotopyCategory :=
    fun X ↦ homologyVanishing M p (mk (SSet.HomotopyCategory.objEquiv X).down)
  have hK' : HigherToposTheory.IsFiltered ((SSet.uliftFunctor.{w, max u v}).obj K) := by
    change IsKappaFiltered _ Cardinal.aleph0
    rw [← Cardinal.lift_aleph0.{w, max u v}, isKappaFiltered_lift_iff, isKappaFiltered_iff_shared,
      LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff, ← isKappaFiltered_iff_shared]
    exact hK
  have := IndAmbient.small_lift.{max u v, w, w} K
  exact stableUnderColimitsOfShape_of_ulift (R := R) (fun _ ↦ Iff.rfl)
    (stableUnderColimitsOfShape_ulift_of_isFiltered hQ (R := R) (fun _ ↦ Iff.rfl) hK')

/-- The objects of `D(A)` without homology in the degrees with a given property are closed under
small coproducts. -/
theorem stableUnderColimitsOfShape_homologyVanishing_const
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel) (p : ℤ → Prop) (I : Type (max u v))
    [Small.{w} I] :
    StableUnderColimitsOfShape (homologyVanishing M p)
      ((SimplicialObject.const (Type (max u v))).obj I) := by
  have := M.quasicategory
  let R : ObjectProperty ((SSet.uliftFunctor.{w, max u v}).obj M.toSSet).HomotopyCategory :=
    fun X ↦ homologyVanishing M p (mk (SSet.HomotopyCategory.objEquiv X).down)
  let J := Discrete (Shrink.{w} I)
  let r : nerve (AsSmall.{max u v} J) ≅ (SSet.uliftFunctor.{w, max u v}).obj
      ((SimplicialObject.const (Type (max u v))).obj I) :=
    (nerveAsSmallIso.{w, w, max u v} J).symm ≪≫ (SSet.uliftFunctor.{max u v, w}).mapIso
      (SiteSheafUniversalProperty.discreteNerveConstIso (Equiv.refl (Shrink.{w} I))) ≪≫
        NatIso.ofComponents (fun _ ↦ (Equiv.ulift.trans
          ((equivShrink.{w} I).symm.trans Equiv.ulift.symm)).toIso) fun _ ↦ rfl
  exact stableUnderColimitsOfShape_of_ulift (R := R) (fun _ ↦ Iff.rfl)
    (stableUnderColimitsOfShape_of_isCofinal hQ (fun _ ↦ Iff.rfl) r.hom (isCofinal_of_isIso _))

end HigherAlgebra.GrothendieckAbelian
