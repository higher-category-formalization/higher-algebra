module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.FiniteSpaces.Defs

/-!
# Spectrum objects

The target `C` lives in the same universe as the category of pointed finite
spaces. The applications assume that `C` is a quasicategory with finite
limits. The two tests on a functor make sense without choosing any limits.
-/

public section

open CategoryTheory MonoidalClosed
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces

universe u

namespace HigherAlgebra.Spectra

/-- A spectrum object of `C` is a reduced excisive functor from pointed finite spaces. -/
@[expose] def IsSpectrumObject {C : SSet.{u+1}}
    (X : (pointedFiniteSpaces.{u} : SSet.{u+1}) ⟶ C) : Prop :=
  IsReduced X ∧ IsExcisive X

/-- The full subcategory `Sp(C)` of the functor category spanned by the spectrum objects. -/
@[expose] noncomputable def spectrumObjects (C : SSet.{u+1}) :
    ((ihom (pointedFiniteSpaces.{u} : SSet.{u+1})).obj C).Subcomplex :=
  reducedExcisiveFunctors pointedFiniteSpaces.{u} C

end HigherAlgebra.Spectra
