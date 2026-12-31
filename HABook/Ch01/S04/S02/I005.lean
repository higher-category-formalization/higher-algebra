module

public import HASpec.Ch01.S04.S02.I005
-- The three corners of the span and the apex of its pushout cocone.
import all HigherAlgebra.FiniteSpaces.PointedInduction
-- A final space belongs to the finite-colimit closure of the point.
import all HigherAlgebra.FiniteSpaces.PointedInclusion
import HigherAlgebra.Pointed.SuspensionColimits
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.PointedGroupObjects

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Pointed HigherAlgebra.PointedObjects
open LeanFormalizations.Quasicategories (IsFinal IsPointed IsZero)
open scoped Simplicial

universe u

namespace HABook

private noncomputable abbrev PointedSpaces : SSet.{u+1} := pointedObjects spaces.{u}

/-- A suspension square becomes a pushout of finite spaces after forgetting the
basepoints, provided the object at the first corner has finite underlying space. -/
private theorem finite_suspension
    {s : PointedSpaces.{u} ⟶ (ihom ((Δ[1] : SSet.{u+1}) ⊗ Δ[1])).obj PointedSpaces.{u}}
    (hs : IsSuspensionSection s) (x : PointedSpaces.{u} _⦋0⦌)
    (hx : IsFiniteSpace (HomotopyCategory.mk ((pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) x))) :
    IsFiniteSpace (HomotopyCategory.mk
      ((suspension s ≫ pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) x)) := by
  let q := (functionSpaceVertexEquiv _ PointedSpaces.{u}).symm (s.app (op ⦋0⦌) x)
  let τ := q ≫ pointedObjectsTarget spaces.{u}
  have ev (v) : q.app (op ⦋0⦌) v = (s ≫ evalAtVertex v PointedSpaces.{u}).app (op ⦋0⦌) x := by
    dsimp only [q]
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    rfl
  obtain ⟨hz₁, hz₂, hq⟩ := (isSuspensionSection_iff.1 hs).2 x
  have ht : IsPushoutSquare τ :=
    (isPushoutSquare_iff_pointedObjectsTarget ⟨_, isFinal_onePointSpace⟩ q).1 hq
  have hf (y : PointedSpaces.{u} _⦋0⦌) (hy : IsZero _ y) :
      IsFiniteSpace (HomotopyCategory.mk ((pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) y)) :=
    isFiniteSpace_of_isFinal ((isFinal_pointedObjects_iff y).1 hy.2)
  have hspan : StableUnderColimitsOfShape IsFiniteSpace (Λ[2, 0] : SSet.{u+1}) :=
    stableUnderColimitsOfShape_colimitClosure (𝒦 := fun K ↦ K.Finite)
      onePointSpaceVertex inferInstance
  have hcol := stableUnderColimitsOfShape_iff.1 hspan (horn20RightConeIsoSquare.hom ≫ τ) ht
    fun w ↦ by
      change IsFiniteSpace (HomotopyCategory.mk (τ.app (op ⦋0⦌)
        ((simplicialJoinInl (Λ[2, 0] : SSet.{u+1}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app
          (op ⦋0⦌) w)))
      rcases horn20_vertex_cases w with hw | hw | hw
      · rw [hw]
        change IsFiniteSpace (HomotopyCategory.mk ((pointedObjectsTarget spaces.{u}).app
          (op ⦋0⦌) (q.app (op ⦋0⦌) (squareShapeVertex 0 0))))
        rw [ev, hs.comp_evalAtVertex_zero_zero]
        exact hx
      · rw [hw]
        exact hf _ hz₁
      · rw [hw]
        exact hf _ hz₂
  erw [colimitConeApex_horn20 τ] at hcol
  change IsFiniteSpace (HomotopyCategory.mk ((pointedObjectsTarget spaces.{u}).app (op ⦋0⦌)
    (q.app (op ⦋0⦌) (squareShapeVertex 1 1)))) at hcol
  rw [ev] at hcol
  exact hcol

/-- Higher Algebra, Notation 1.4.2.5 (p. 141). The pointed finite spaces form the
subcategory of pointed spaces with finite target. Every ambient suspension restricts
to this subcategory, and its iterates give a sequence of spheres from each zero-sphere. -/
public theorem pointedFiniteSuspension : HASpec.pointedFiniteSuspension.{u} := by
  unfold HASpec.pointedFiniteSuspension
  intro A P Q Susp
  obtain ⟨i, hi, hfamily⟩ := exists_pointedFiniteSpaces_inclusion.{u}
  have himage := (hfamily P i).1 ⟨𝟙 P, Category.id_comp i⟩
  obtain ⟨⟨z, hz⟩⟩ := nonempty_zeroSphere.{u}
  refine ⟨i, hi, ?_, ?_, ⟨z, hz⟩, ?_⟩
  · intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact himage y
    · intro hx
      obtain ⟨g, hg⟩ := (hfamily Δ[0] (SSet.const x)).2 (fun _ ↦ by
        simpa [SSet.const_app] using hx)
      let v := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
      refine ⟨g.app (op ⦋0⦌) v, ?_⟩
      simpa [SSet.const_app] using ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) v
  · have : A.Quasicategory := pointedObjects_quasicategory _
    have ht : ∃ t, IsFinal spaces.{u} t := ⟨_, isFinal_onePointSpace⟩
    have hA : IsPointed A := exists_isZeroObject_pointedObjects ht
    have hfin : AdmitsFiniteColimits spaces.{u} := by
      intro K hK p
      have : FunctorToTypes.Small.{u} K := LocalMorphismClasses.small_of_finite K
      exact exists_colimitDiagram_spaces p
    have hp := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).1 hfin).2
    have hp' := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).1
      (admitsFiniteColimits_pointedObjects ht hp)).2
    obtain ⟨s, hs⟩ := exists_isSuspensionSection hA (hasCofiber_of_admitsPushouts hA hp')
    exact ⟨s, isSuspensionSection_iff.1 hs⟩
  · intro s hs F
    obtain ⟨t, ht⟩ := (hfamily P (i ≫ F)).2 fun x ↦
      finite_suspension (s := s) (isSuspensionSection_iff.2 hs) (i.app _ x) (himage x)
    refine ⟨⟨t, ht⟩, ?_⟩
    intro z _
    let sphere : ℕ → P _⦋0⦌ := Nat.rec z (fun _ y ↦ t.app (op ⦋0⦌) y)
    exact ⟨sphere, rfl, fun n ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) (sphere n)⟩

end HABook
