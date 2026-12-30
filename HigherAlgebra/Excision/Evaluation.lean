module

public import HigherAlgebra.Excision.ChangeOfSource
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.Excision.Reflective
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PresheafProductTopoi

/-!
# Evaluation on reduced excisive functors

For a small diagram shape, left Kan extension from a vertex is left adjoint
to evaluation. For reduced excisive functors, compose with the reflector.
Changing the source along an equivalence extends this construction to an
essentially small source, as needed for the spectrum objects of
[Higher Algebra, Proposition 1.4.4.4](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=156).
-/

open CategoryTheory MonoidalClosed SSet Opposite HigherToposTheory
open scoped Simplicial

universe u v

namespace HigherAlgebra

/-- Evaluation of a diagram at a vertex has a left adjoint if the diagram
shape is degreewise small and the target admits small colimits. -/
public theorem exists_leftAdjoint_evalAtVertex {C D : SSet.{v}}
    [FunctorToTypes.Small.{u} C] [D.Quasicategory]
    (hd : PresheafAmbient.AdmitsSmallColimits.{u, v} D) (x : C _⦋0⦌) :
    ∃ L : D ⟶ (ihom C).obj D, IsQuasicategoryLeftAdjoint L (evalAtVertex x D) := by
  let pt := (Δ[0] : SSet.{v})
  let v : pt _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  let δ : pt ⟶ C := SSet.yonedaEquiv.symm x
  let : FunctorToTypes.Small.{u} pt := LocalMorphismClasses.small_of_finite _
  let : ((ihom pt).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : IsIso (evalAtVertex v D) :=
    PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext v
      (fun f g => stdSimplex.isTerminalObj₀.hom_ext f g)
  obtain ⟨K, hK⟩ :=
    SmallSetLocality.exists_leftKanExtension_leftAdjoint_of_admitsSmallColimits δ hd
  have e : δ.app (op ⦋0⦌) v = x := SSet.yonedaEquiv.apply_symm_apply x
  have hpt := isQuasicategoryLeftAdjoint_of_iso (asIso (evalAtVertex v D)).symm
  have adj := isQuasicategoryLeftAdjoint_comp _ _ _ _ hpt hK
  change IsQuasicategoryLeftAdjoint _ ((pre δ).app D ≫ evalAtVertex v D) at adj
  rw [pre_app_comp_evalAtVertex, e] at adj
  exact ⟨_, adj⟩

namespace Excision

private theorem smallSource {A D : SSet.{u+1}} [FunctorToTypes.Small.{u} A] [D.Quasicategory]
    (hd : IsPresentableQuasicategory.{u, u+1} D) :
    IsPresentableQuasicategory.{u, u+1} (reducedExcisiveFunctors A D : SSet.{u+1}) ∧
      ∀ x : A _⦋0⦌, ∃ L : D ⟶ (reducedExcisiveFunctors A D : SSet.{u+1}),
        IsQuasicategoryLeftAdjoint L ((reducedExcisiveFunctors A D).ι ≫ evalAtVertex x D) := by
  let P : ObjectProperty ((ihom A).obj D).HomotopyCategory := fun X =>
    let F := (functionSpaceVertexEquiv A D).symm (HomotopyCategory.objEquiv X)
    IsExcisive F ∧ IsReduced F
  have eq : reducedExcisiveFunctors A D = fullSubcategory _ P := by
    ext n x
    exact forall_and.symm
  rw [eq]
  have h := isStronglyReflective_reducedExcisive (C := A) hd
  obtain ⟨R, hR⟩ := h.1
  refine ⟨h.2.2, fun x => ?_⟩
  obtain ⟨K, hK⟩ := exists_leftAdjoint_evalAtVertex hd.2 x
  exact ⟨K ≫ R, isQuasicategoryLeftAdjoint_comp _ _ _ _ hK hR⟩

/-- Reduced excisive functors from an essentially small quasicategory into
a presentable one form a presentable quasicategory. Each evaluation has a
left adjoint, without choosing a small presentation in the statement. -/
public theorem presentable_and_exists_leftAdjoint_eval_reducedExcisiveFunctors
    {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    (small : IsEssentiallySmallQuasicategory.{u} C)
    (hd : IsPresentableQuasicategory.{u, u+1} D) :
    IsPresentableQuasicategory.{u, u+1} (reducedExcisiveFunctors C D : SSet.{u+1}) ∧
      ∀ x : C _⦋0⦌, ∃ L : D ⟶ (reducedExcisiveFunctors C D : SSet.{u+1}),
        IsQuasicategoryLeftAdjoint L ((reducedExcisiveFunctors C D).ι ≫ evalAtVertex x D) := by
  obtain ⟨A, smallA, qa, e, he⟩ := small
  -- Pull back along an inverse so that evaluation at x becomes evaluation at g(x).
  obtain ⟨g, hA, hC⟩ := PresheafToposCotensors.exists_homotopyInverse he
  have hg : categoricalEquivalences g := (SSet.categoricalEquivalences_iff_exists_inverse _).mpr
    ⟨e, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hC,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp hA⟩
  let : (reducedExcisiveFunctors C D : SSet.{u+1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors C D
  let : (reducedExcisiveFunctors A D : SSet.{u+1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors A D
  obtain ⟨s, es, hs⟩ := exists_categoricalEquivalence_reducedExcisiveFunctors_pre D hg
  obtain ⟨r, hsr, hrs⟩ := PresheafToposCotensors.exists_homotopyInverse es
  obtain ⟨hp, hadj⟩ := smallSource (A := A) hd
  refine ⟨(isPresentableQuasicategory_iff_of_categoricalEquivalences es).mp hp, fun x => ?_⟩
  obtain ⟨L, hL⟩ := hadj (g.app (op ⦋0⦌) x)
  have adj := isQuasicategoryLeftAdjoint_comp _ _ _ _ hL
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id hsr hrs)
  refine ⟨L ≫ s, adj.of_areHomotopic_right ?_⟩
  have w := hrs.comp_right ((reducedExcisiveFunctors C D).ι ≫ evalAtVertex x D)
  rw [Category.id_comp, Category.assoc r, ← Category.assoc s, hs,
    Category.assoc (reducedExcisiveFunctors A D).ι, pre_app_comp_evalAtVertex] at w
  exact w

end Excision

end HigherAlgebra
