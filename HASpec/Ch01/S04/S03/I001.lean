module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.4.3.1 (p. 150). A spectrum is a spectrum object of the
∞-category `S` of spaces, and the ∞-category of spectra is `Sp = Sp(S_*)`.

Both `spectrumObjects spaces.{u}` and `spectrumObjects (pointedObjects spaces.{u})` are
quasicategories, each characterized as the full subcategory of `Fun(S^fin_*, -)` spanned by
the spectrum objects (`IsSpectrumObject`, i.e., reduced excisive functors from pointed finite
spaces). Reconciling the two sentences of the printed definition (via Remark 1.4.2.18),
postcomposition with the forgetful functor `pointedObjectsTarget spaces.{u} : S_* ⟶ S`
restricts to a categorical equivalence `Sp(S_*) ⟶ Sp(S)`. -/
@[expose] public def HASpec.spectraCategory : Prop :=
  let S : SSet.{u + 1} := spaces.{u}
  let Spt : SSet.{u + 1} := pointedObjects S
  let SpS : ((ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj S).Subcomplex :=
    spectrumObjects S
  let SpSpt : ((ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj Spt).Subcomplex :=
    spectrumObjects Spt
  (SpS : SSet.{u + 1}).Quasicategory ∧ (SpSpt : SSet.{u + 1}).Quasicategory ∧
  (∀ (K : SSet.{u + 1}) (g : K ⟶ (ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj S),
    (∃! h : K ⟶ (SpS : SSet.{u + 1}), h ≫ SpS.ι = g) ↔
      ∀ k : K _⦋0⦌, IsSpectrumObject ((functionSpaceVertexEquiv _ _).symm (g.app (op ⦋0⦌) k))) ∧
  (∀ (K : SSet.{u + 1}) (g : K ⟶ (ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj Spt),
    (∃! h : K ⟶ (SpSpt : SSet.{u + 1}), h ≫ SpSpt.ι = g) ↔
      ∀ k : K _⦋0⦌, IsSpectrumObject ((functionSpaceVertexEquiv _ _).symm (g.app (op ⦋0⦌) k))) ∧
  ∃ φ : (SpSpt : SSet.{u + 1}) ⟶ (SpS : SSet.{u + 1}),
    φ ≫ SpS.ι = SpSpt.ι ≫ (ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).map
      (pointedObjectsTarget S) ∧
    SimplicialMap.IsCategoricalEquivalence φ
