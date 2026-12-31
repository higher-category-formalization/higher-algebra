module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories

open HigherAlgebra.Spectra HigherToposTheory

universe u

/-- Higher Algebra, Proposition 1.4.3.7 (p. 152). If `C` is a compactly generated ∞-category,
then the ∞-category `Sp(C)` of spectrum objects of `C` is compactly generated.

Compactly generated is HTT, Definition 5.5.7.1 (`IsCompactlyGeneratedQuasicategory.{u, u + 1}`:
presentable and `ω`-accessible at smallness universe `u`). The target `C` and `Sp(C)` both live
in `SSet.{u + 1}`, matching `HigherAlgebra.Spectra.spectrumObjects`. -/
@[expose] public def HASpec.spectrumObjectsCompactlyGenerated : Prop :=
  ∀ (C : SSet.{u + 1}) [C.Quasicategory],
    IsCompactlyGeneratedQuasicategory.{u, u + 1} C →
      (spectrumObjects C : SSet.{u + 1}).Quasicategory ∧
      IsCompactlyGeneratedQuasicategory.{u, u + 1} (spectrumObjects C : SSet.{u + 1})
