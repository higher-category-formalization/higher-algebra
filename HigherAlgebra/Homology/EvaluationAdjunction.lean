module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Evaluation of complexes has a right adjoint

Let `C` be a category with zero morphisms and a zero object. Let `i` and `j` be distinct indices of
a complex shape such that `i` is related to `j`. We prove that the functor `K ↦ K.X j` on complexes
has a right adjoint. It sends `X` to the complex with `X` in the degrees `i` and `j` and the
identity as differential.

So this functor preserves all colimits that exist. In particular, a pushout of complexes is a
pushout in degree `j`. No pushouts in `C` are assumed to exist. Mathlib has the dual computation of
maps out of a complex with two terms.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherAlgebra.Homology

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C] {ι : Type*}
  {c : ComplexShape ι} {i j : ι} {K : HomologicalComplex C c} {X : C}

open Classical in
/-- The map of complexes given by a map in degree `j`. -/
private noncomputable def toDouble (hij : c.Rel i j) (h : i ≠ j) (φ : K.X j ⟶ X) :
    K ⟶ double (𝟙 X) hij where
  f k :=
    if hk : k = i then (K.XIsoOfEq hk).hom ≫ K.d i j ≫ φ ≫ (doubleXIso₀ _ hij).inv ≫
      ((double (𝟙 X) hij).XIsoOfEq hk.symm).hom
    else if hk : k = j then (K.XIsoOfEq hk).hom ≫ φ ≫ (doubleXIso₁ _ hij h).inv ≫
      ((double (𝟙 X) hij).XIsoOfEq hk.symm).hom
    else 0
  comm' k l hkl := by
    by_cases hl : l = j
    · subst hl
      obtain rfl := c.prev_eq hkl hij
      rw [dite_eq_left rfl, dite_eq_right h.symm, dite_eq_left rfl]
      simp [double_d _ _ h]
    · by_cases hl' : l = i
      · subst hl'
        rw [double_d_eq_zero₁ _ _ _ _ hl, comp_zero, dite_eq_left rfl]
        simp
      · exact (isZero_double_X (𝟙 X) hij l hl' hl).eq_of_tgt _ _

private theorem toDouble_f (hij : c.Rel i j) (h : i ≠ j) (φ : K.X j ⟶ X) :
    (toDouble hij h φ).f j = φ ≫ (doubleXIso₁ _ hij h).inv := by
  simp [toDouble, h.symm]

private theorem hom_double_ext (hij : c.Rel i j) (h : i ≠ j) {f g : K ⟶ double (𝟙 X) hij}
    (hfg : f.f j = g.f j) : f = g := by
  refine to_double_hom_ext ?_ hfg
  have hf := f.comm i j
  rw [hfg, ← g.comm i j, double_d _ _ h] at hf
  simpa using hf

variable (C) in
/-- The evaluation of complexes at `j` has a right adjoint if some other index is related to
`j`. -/
theorem isLeftAdjoint_eval (hij : c.Rel i j) (h : i ≠ j) : (eval C c j).IsLeftAdjoint :=
  (Adjunction.adjunctionOfEquivRight (F := eval C c j) (G_obj := fun X => double (𝟙 X) hij)
    (fun K X =>
      { toFun φ := toDouble hij h φ
        invFun f := f.f j ≫ (doubleXIso₁ _ hij h).hom
        left_inv φ := by simp [toDouble_f]
        right_inv f := hom_double_ext hij h (by simp [toDouble_f]) })
    fun K L X f φ => hom_double_ext hij h (by simp [toDouble_f])).isLeftAdjoint

/-- A pushout of complexes is a pushout in every degree `j` such that some other index is related to
`j`. -/
theorem isPushout_f (hij : c.Rel i j) (h : i ≠ j) {K L M N : HomologicalComplex C c} {f : K ⟶ L}
    {g : K ⟶ M} {f' : L ⟶ N} {g' : M ⟶ N} (sq : IsPushout f g f' g') :
    IsPushout (f.f j) (g.f j) (f'.f j) (g'.f j) := by
  have := isLeftAdjoint_eval C hij h
  have : PreservesColimitsOfSize.{0, 0} (eval C c j) :=
    (Adjunction.ofIsLeftAdjoint (eval C c j)).leftAdjoint_preservesColimits
  exact sq.map (eval C c j)

end HigherAlgebra.Homology
