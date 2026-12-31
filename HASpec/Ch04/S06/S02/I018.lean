module

public import HASpec.Ch04.S06.S02.I001
public import HigherToposTheory.Chapter2.InitialFinalObjects

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open scoped Simplicial

universe u

namespace HASpec

namespace BimoduleSpec

noncomputable def qSelf {CTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u}) :
    pullback p rmToAssoc.{u} ⟶ RMNerve.{u} :=
  pullback.snd p rmToAssoc.{u}

theorem assocToRM_comp_rmToAssoc :
    assocToRM.{u} ≫ rmToAssoc.{u} = 𝟙 AssocNerve.{u} := by
  apply NatTrans.ext; funext n
  refine ConcreteCategory.hom_ext _ _ fun X ↦ ?_
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_eqToHom_refl_conj _)

noncomputable def αSelf {CTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u}) :
    CTens ⟶ pullback (qSelf p) assocToRM.{u} :=
  pullback.lift
    (pullback.lift (𝟙 CTens) (p ≫ assocToRM.{u}) (by
      rw [Category.id_comp, Category.assoc, assocToRM_comp_rmToAssoc, Category.comp_id]))
    p
    (by dsimp only [qSelf]; rw [pullback.lift_snd])

theorem hαSelf {CTens : SSet.{u}} (p : CTens ⟶ AssocNerve.{u}) :
    αSelf p ≫ pullback.snd (qSelf p) assocToRM.{u} = p :=
  pullback.lift_snd _ _ _

end BimoduleSpec

open BimoduleSpec

/-- Higher Algebra, Proposition 4.6.2.18 (September 18, 2017, p. 628).

Let `C` be a monoidal ∞-category which admits geometric realizations of simplicial objects and
for which the tensor product `⊗ : C × C ⟶ C` preserves geometric realizations of simplicial
objects. Let `A ∈ Alg(C)`, let `1` be the unit object of `C` regarded as an initial object of
`Alg(C)`, and let `X ∈ LMod_A(C) ≃ _A BMod_1(C)` and `Y ∈ RMod_A(C) ≃ _1 BMod_A(C)`. A morphism
`c : 1 ⟶ Y ⊗_A X` in `_1 BMod_1(C) ≃ C` exhibits `Y` as a left dual of `X` if and only if:

`(*)` For each `C₀ ∈ C` (`≃ RMod_1(C)`) and each `M ∈ RMod_A(C)`, the composite map of mapping
spaces
`Map_{RMod_A(C)}(C₀ ⊗ Y, M) ⟶ Map_C(C₀ ⊗ Y ⊗_A X, M ⊗_A X) —(∘ c)→ Map_C(C₀, M ⊗_A X)`
is a homotopy equivalence (i.e. the natural transformation `u : id ⟶ G ∘ F` induced by `c`
between `F = (- ⊗_1 Y) : RMod_1(C) ⟶ RMod_A(C)` and `G = (- ⊗_A X) : RMod_A(C) ⟶ RMod_1(C)`
satisfies the unit mapping-space criterion `u.IsUnit` of HTT Definition 5.2.2.7). -/
def leftModuleDualityCriterion : Prop :=
  ∀ (CTens : SSet.{u}) [CTens.Quasicategory] (p : CTens ⟶ AssocNerve.{u}),
    isOperadCocartesianFibration assocMap p →
    let C := pullback p pt1
    AdmitsGeoReal C →
    (∃ T : C ⊗ C ⟶ C, isBinaryTensor p T ∧ PreservesGeoReal T) →
    ∀ (A U : (AlgC p) _⦋0⦌),
      HigherToposTheory.SimplicialMap.IsHInitial U →
      ∀ (X : (ABModB p A U) _⦋0⦌) (Y : (ABModB p U A) _⦋0⦌)
        (regA : (ABModB p A A) _⦋0⦌) (regU : (ABModB p U U) _⦋0⦌)
        (YX : (ABModB p U U) _⦋0⦌) (pairYX : (Bim2 p) _⦋0⦌)
        (hYX : Edge ((inc2 p).app (op ⦋0⦌) pairYX) ((incBim p U U).app (op ⦋0⦌) YX))
        (c : Edge regU YX)
        (_ : isRegBimod p ((incBMod p A A).app (op ⦋0⦌) regA) A)
        (_ : isRegBimod p ((incBMod p U U).app (op ⦋0⦌) regU) U)
        (_ : (restrictBim p ⟨1⟩ 0).app (op ⦋0⦌) pairYX = (incBMod p U A).app (op ⦋0⦌) Y)
        (_ : (restrictBim p ⟨1⟩ 1).app (op ⦋0⦌) pairYX = (incBMod p A U).app (op ⦋0⦌) X)
        (hhYX : edgeOverΔ p hYX d1_end)
        (_ : isOverConstAlgs p hYX.edge U U)
        (_ : IsCocartesianEdge (bimProj p) (SSet.yonedaEquiv.symm hYX.edge)),
        ExhibitsDualityCond1 p A U X Y regA regU YX pairYX hYX c hhYX ↔
          Cond3RModAt p (qSelf p) (αSelf p) (hαSelf p) A U X Y regU YX pairYX hYX c hhYX

end HASpec
