module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials

/-!
# Evaluation at the pointed zero-sphere

[Higher Algebra, Notation 1.4.2.20](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=146).
The zero-sphere is the pointed finite space obtained by adjoining a disjoint
basepoint to a point. We allow any representative and evaluate at the supplied
vertex. Applications assume that the target admits finite limits.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open HigherAlgebra.FiniteSpaces
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

/-- A representative of the pointed zero-sphere. Take a coproduct of two
copies of the generator of finite spaces, with the inclusion indexed by
`true` as basepoint. The comparison is an isomorphism in the homotopy
category of *pointed* finite spaces. -/
@[expose] def IsZeroSphere (s : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌) : Prop :=
  let S : SSet.{u+1} := finiteSpaces.{u}
  let pt : S _⦋0⦌ := (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let q : ULift.{u+1} Bool → ((Δ[0] : SSet.{u+1}) ⟶ S) := fun _ => SSet.const pt
  let leg := simplicialUndercategoryChange (r := q ⟨true⟩) (Sigma.desc q)
    (Sigma.ι (fun _ : ULift.{u+1} Bool => (Δ[0] : SSet.{u+1})) ⟨true⟩)
    (𝟙 S) (by rw [Category.comp_id, Sigma.ι_comp_desc])
  let mark (ht : IsFinal S pt) : simplicialUndercategory (Sigma.desc q) ⟶
      (pointedFiniteSpaces.{u} : SSet.{u+1}) := leg ≫ finalUndercategoryToPointed ht
  ∃ (ht : IsFinal S pt) (c : simplicialUndercategory (Sigma.desc q) _⦋0⦌),
    IsInfinityColimit (Sigma.desc q) c ∧
      Nonempty (HomotopyCategory.mk s ≅ HomotopyCategory.mk ((mark ht).app (op ⦋0⦌) c))

/-- The functor `Ω∞ : Sp(C) ⟶ C` evaluates spectrum objects at the chosen
pointed zero-sphere. -/
@[expose] noncomputable def omegaInfinity (C : SSet.{u+1})
    (s : {x : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌ // IsZeroSphere x}) :
    (spectrumObjects C : SSet.{u+1}) ⟶ C :=
  (spectrumObjects C).ι ≫ evalAtVertex s.val C

end HigherAlgebra.Spectra
