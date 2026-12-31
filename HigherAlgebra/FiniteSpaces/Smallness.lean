module

public import HigherAlgebra.FiniteSpaces.Colimits
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter5.CompactlyGeneratedEquivalence
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter7.PointedObjects
import all HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint
import all HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks

/-!
# Essential smallness of finite spaces and pointed finite spaces

For the categories of [HA 1.4.2.5](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=141),
choose small representatives for the finite indexing simplicial sets. The resulting
size bound lets us replace the source of a spectrum object by a small model.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.CompactlyGeneratedEquivalence
  (isEssentiallySmallQuasicategory_of_categoricalEquivalences)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- A locally small quasicategory with finite colimits generated under those
colimits by a small family of objects is essentially small. Only the vertices
of the source of the generating map need to form a small type. -/
theorem isEssentiallySmallQuasicategory_of_finiteColimitGeneration
    {C P : SSet.{u+1}} [P.Quasicategory] {j : C ⟶ P} [Small.{u} (C _⦋0⦌)]
    (gen : IsColimitGenerated (fun K => K.Finite) j) (col : AdmitsFiniteColimits P)
    (loc : IsLocallySmallQuasicategory.{u} P) :
    IsEssentiallySmallQuasicategory.{u} P := by
  -- Finite shapes have finite levels. Encode each level in a fixed countable set.
  let U := IndAmbient.lift.{u,u+1}
  let κ := Cardinal.aleph0.{u}
  let I := {d : ShapeData κ.out // (U.obj d.toSSet).Finite}
  let T : I → SSet.{u+1} := fun i => U.obj i.1.toSSet
  have rep (K : SSet.{u+1}) (hk : K.Finite) : ∃ i, Nonempty (K ≅ T i) := by
    let : FunctorToTypes.Small.{u} K := LocalMorphismClasses.small_of_finite K
    let B := FunctorToTypes.shrink.{u} K
    have bound (n : SimplexCategoryᵒᵖ) : HasCardinalLT (B.obj n) κ := by
      apply (hasCardinalLT_aleph0_iff _).mpr
      have : Finite (K.obj n) := by cases n; infer_instance
      exact Finite.of_equiv _ (equivShrink.{u} (K.obj n))
    obtain ⟨d, ⟨e⟩⟩ := exists_iso_shapeData bound
    let j : K ≅ U.obj d.toSSet := (IndAmbient.shrinkLiftIso.{u,u+1} K).symm ≪≫ U.mapIso e
    exact ⟨⟨d, SSet.finite_of_iso j⟩, ⟨j⟩⟩
  have ex : AdmitsColimitsIndexedBy (fun K => K.Finite) P := fun K hK => col K
  refine gen.isEssentiallySmallQuasicategory ex loc T (fun i => i.2)
    (fun i => @LocalMorphismClasses.small_of_finite _ i.2)
    Cardinal.isRegular_aleph0 (fun i => ?_) rep
  have : (T i).Finite := i.2
  exact (hasCardinalLT_aleph0_iff _).mpr inferInstance

namespace FiniteSpaces

/-- The finite-colimit closure of the one-point space is essentially small. -/
theorem isEssentiallySmallQuasicategory_finiteSpaces :
    IsEssentiallySmallQuasicategory.{u} (finiteSpaces.{u} : SSet.{u+1}) := by
  let : (finiteSpaces.{u} : SSet.{u+1}).Quasicategory := finiteSpaces_quasicategory
  exact isEssentiallySmallQuasicategory_of_finiteColimitGeneration
    (isColimitGenerated_toColimitClosure (𝒦 := fun K => K.Finite) onePointSpaceVertex)
    admitsFiniteColimits_finiteSpaces
    (isLocallySmall_fullSubcategory isLocallySmallQuasicategory_spaces IsFiniteSpace)

/-- Pointed finite spaces form an essentially small quasicategory, by comparison
with the undercategory at a final finite space. -/
theorem isEssentiallySmallQuasicategory_pointedFiniteSpaces :
    IsEssentiallySmallQuasicategory.{u} (pointedFiniteSpaces.{u} : SSet.{u+1}) := by
  let S : SSet.{u+1} := finiteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  let : (pointedFiniteSpaces.{u} : SSet.{u+1}).Quasicategory := pointedFiniteSpaces_quasicategory
  obtain ⟨x, hx⟩ := exists_isFinal_finiteSpaces.{u}
  let p := (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ S)
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have sm := essentiallySmall_undercategory
    (LocalMorphismClasses.small_of_finite (Δ[0] : SSet.{u+1}))
    isEssentiallySmallQuasicategory_finiteSpaces p
  exact isEssentiallySmallQuasicategory_of_categoricalEquivalences
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).mp
      (isCategoricalEquivalence_finalUndercategoryToPointed hx)) sm

end FiniteSpaces

end HigherAlgebra
