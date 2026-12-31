module

public import HigherToposTheory.Chapter5.AdjointFunctorPairings
import HigherToposTheory.Chapter5.AdjointFunctorCategories
import HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter7.PresheafProductTopoi
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Composition on categories of adjoints

In [HA 1.4.4.5](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=157), precomposition by
a left adjoint is compared with postcomposition by its right adjoint. To identify these
specific maps, compose a fixed adjunction with the family of all paired adjoints from
HTT 5.2.6.2. Both projections are categorical equivalences. The left projection gives
precomposition, and the opposite of the right projection gives postcomposition.
-/

open CategoryTheory MonoidalCategory MonoidalClosed SSet Opposite HigherToposTheory
open CartesianMonoidalCategory (lift fst snd lift_fst_assoc lift_snd_assoc comp_lift)
open HigherToposTheory.AdjointFunctorCategories HigherToposTheory.PresheafProductTopoi
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C B D : SSet.{u}} [C.Quasicategory] [B.Quasicategory] [D.Quasicategory]

private noncomputable abbrev rightProjection (C D : SSet.{u}) [C.Quasicategory] :=
  opFunctor.map (rightEndpoint C D) ≫ (opFunctorCompOpFunctorIso.app (FunRight D C : SSet)).hom

private theorem rightEquiv (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    categoricalEquivalences (rightProjection C D) :=
  categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_op_iff _).2
      (categoricalEquivalence_of_rlp_monomorphisms TwistedAttachment.endpointFibrations.2))
    (categoricalEquivalences.of_isIso _)

private theorem leftEquiv (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    categoricalEquivalences (leftEndpoint C D) :=
  categoricalEquivalence_of_rlp_monomorphisms TwistedAttachment.endpointFibrations.1

private noncomputable abbrev leftMap (C D : SSet.{u}) [C.Quasicategory] :=
  leftEndpoint C D ≫ (FunLeft C D).ι

private noncomputable abbrev rightMap (C D : SSet.{u}) [C.Quasicategory] :=
  opFunctor.map (rightEndpoint C D) ≫ (opFunctorCompOpFunctorIso.app (FunRight D C : SSet)).hom ≫
    (FunRight D C).ι

private theorem adjunctionVertex {f : C ⟶ B} {g : B ⟶ C} (adj : IsQuasicategoryLeftAdjoint f g) :
    ∃ v : (Paired C B) _⦋0⦌,
      functorSimplicialSetVertexEquiv C B ((leftMap C B).app (op ⦋0⦌) v) = f ∧
      functorSimplicialSetVertexEquiv B C ((rightMap C B).app (op ⦋0⦌) (opObjEquiv.symm v)) = g := by
  obtain ⟨v, hv, hw⟩ := lift_adjoint_pair adj
  refine ⟨v, ?_, ?_⟩
  · change functorSimplicialSetVertexEquiv C B
      ((FunLeft C B).ι.app _ (SSet.yonedaEquiv v.val.left)) = f
    rw [← SSet.yonedaEquiv_comp, hv, vert_embed]
  · change functorSimplicialSetVertexEquiv B C
      ((FunRight B C).ι.app _ (opObjEquiv (SSet.yonedaEquiv v.val.right))) = g
    rw [hw, rightPoint_vertex, ← SSet.yonedaEquiv_comp, rightPointUnop_inclusion, vert_embed]

private theorem composePairs (C B D : SSet.{u})
    [C.Quasicategory] [B.Quasicategory] [D.Quasicategory] :
    ∃ q : Paired C B ⊗ Paired B D ⟶ Paired C D,
      q ≫ leftMap C D =
        lift (fst _ _ ≫ leftMap C B) (snd _ _ ≫ leftMap B D) ≫ internalComp C B D ∧
      opFunctor.map q ≫ rightMap C D =
        (opTensorIso _ _).hom ≫ lift (snd _ _ ≫ rightMap B D) (fst _ _ ≫ rightMap C B) ≫
          internalComp D B C := by
  obtain ⟨q, hl, hr⟩ := exists_composePaired (𝟙 (Paired C B)) (𝟙 (Paired B D))
  simp only [Category.id_comp] at hl
  simp only [Category.id_comp, Functor.map_comp, Category.assoc] at hr
  exact ⟨q, hl, hr⟩

private noncomputable abbrev atVertex {X : SSet.{u}} (Y : SSet.{u}) (v : X _⦋0⦌) :=
  lift (SSet.const (X := Y) v) (𝟙 Y)

private theorem oppositeVertex {X Y : SSet.{u}} (v : X _⦋0⦌) :
    opFunctor.map (atVertex Y v) ≫ (opTensorIso X Y).hom =
      atVertex Y.op (X := X.op) (opObjEquiv.symm v) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- Composition by the chosen pair commutes with both endpoint projections. -/
private theorem paired (D : SSet.{u}) [D.Quasicategory] {f : C ⟶ B} {g : B ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint f g) :
    ∃ p : Paired B D ⟶ Paired C D,
      p ≫ leftEndpoint C D = leftEndpoint B D ≫ composeLeftAdjoint adj D ∧
      opFunctor.map p ≫ rightProjection C D = rightProjection B D ≫ composeRightAdjoint adj D := by
  obtain ⟨v, vf, vg⟩ := adjunctionVertex adj
  obtain ⟨q, hl, hr⟩ := composePairs C B D
  let i := atVertex (Paired B D) v
  have ll : (i ≫ q) ≫ leftMap C D = leftMap B D ≫ (pre f).app D := by
    rw [Category.assoc, hl, ← Category.assoc, comp_lift]
    unfold i atVertex
    rw [lift_fst_assoc, lift_snd_assoc, Category.id_comp, SSet.const_comp, lift_const_internalComp, vf]
  have rr : opFunctor.map (i ≫ q) ≫ rightMap C D = rightMap B D ≫ (ihom D).map g := by
    unfold i
    rw [Functor.map_comp, Category.assoc, hr, ← Category.assoc, oppositeVertex,
      ← Category.assoc, comp_lift]
    unfold atVertex
    rw [lift_snd_assoc, Category.id_comp, lift_fst_assoc, SSet.const_comp, lift_internalComp_const, vg]
  refine ⟨i ≫ q, ?_, ?_⟩
  · apply (cancel_mono (FunLeft C D).ι).1
    rw [Category.assoc, Category.assoc (leftEndpoint B D), composeLeftAdjoint_ι]
    exact ll.trans (Category.assoc (leftEndpoint B D) (FunLeft B D).ι ((pre f).app D))
  · apply (cancel_mono (FunRight D C).ι).1
    have e (X : SSet.{u}) [X.Quasicategory] :
        rightProjection X D ≫ (FunRight D X).ι = rightMap X D := Category.assoc _ _ _
    rw [Category.assoc, e, rr, Category.assoc (rightProjection B D), composeRightAdjoint_ι,
      ← e B]
    exact Category.assoc (rightProjection B D) (FunRight D B).ι ((ihom D).map g)

/-- For an adjunction `f ⊣ g`, precomposition by `f` on left adjoints into `D` is a
categorical equivalence exactly when postcomposition by `g` on right adjoints out of
`D` is a categorical equivalence. -/
public theorem categoricalEquivalences_composeLeftAdjoint_iff (D : SSet.{u}) [D.Quasicategory]
    {f : C ⟶ B} {g : B ⟶ C} (adj : IsQuasicategoryLeftAdjoint f g) :
    categoricalEquivalences (composeLeftAdjoint adj D) ↔
      categoricalEquivalences (composeRightAdjoint adj D) := by
  obtain ⟨p, hl, hr⟩ := paired D adj
  constructor
  · intro h
    have hp : categoricalEquivalences p := by
      apply categoricalEquivalences.of_postcomp _ _ (leftEquiv C D)
      rw [hl]
      exact categoricalEquivalences.comp_mem _ _ (leftEquiv B D) h
    apply categoricalEquivalences.of_precomp _ _ (rightEquiv B D)
    rw [← hr]
    exact categoricalEquivalences.comp_mem _ _ ((categoricalEquivalences_op_iff _).2 hp)
      (rightEquiv C D)
  · intro h
    have hp : categoricalEquivalences p := by
      apply (categoricalEquivalences_op_iff _).1
      apply categoricalEquivalences.of_postcomp _ _ (rightEquiv C D)
      rw [hr]
      exact categoricalEquivalences.comp_mem _ _ (rightEquiv B D) h
    apply categoricalEquivalences.of_precomp _ _ (leftEquiv B D)
    rw [← hl]
    exact categoricalEquivalences.comp_mem _ _ hp (leftEquiv C D)

end HigherAlgebra.Quasicategories
