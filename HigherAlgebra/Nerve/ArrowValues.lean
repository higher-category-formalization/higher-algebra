module

public import HigherAlgebra.Nerve.DiagramArrows
public import HigherAlgebra.Nerve.SmallNerveProducts

/-!
# Values of diagrams at arrows

Let `F` be a diagram on the nerve of a small category `J` with values in a quasicategory. The value
of `F` at an arrow `φ : a ⟶ b` is a morphism of the homotopy category from `F a` to `F b`. The
relation `IsValue F φ f` says that `f : x ⟶ y` is this value. It is used when the objects `x` and
`y` are equal to `F a` and `F b`, but not by definition.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {J J' : Type} [SmallCategory J] [SmallCategory J'] {C : SSet.{u}}

/-- The value of the restriction of a diagram along a functor `r` at an object. -/
theorem app_smallNerveMap_comp (r : J' ⥤ J) (F : smallNerve.{u} J ⟶ C) {a : J'} {b : J}
    (h : r.obj a = b) :
    (smallNerveMap r ≫ F).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj a)) =
      F.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj b)) :=
  h ▸ congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The morphism `f` of the homotopy category is the value of `F` at the arrow `φ`. -/
@[expose] def IsValue (F : smallNerve.{u} J ⟶ C) {a b : J} (φ : a ⟶ b) {x y : C _⦋0⦌}
    (f : mk x ⟶ mk y) : Prop :=
  Represents (SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map φ)).edge ≫ F) f

/-- The values of the restriction of a diagram along a functor `r`. -/
theorem isValue_comp_iff (r : J' ⥤ J) (F : smallNerve.{u} J ⟶ C) {a b : J'} (φ : a ⟶ b)
    {x y : C _⦋0⦌} (f : mk x ⟶ mk y) :
    IsValue (smallNerveMap r ≫ F) φ f ↔ IsValue F (r.map φ) f := by
  rw [IsValue, yonedaEquiv_symm_edgeMk_comp_smallNerveMap_assoc]
  exact Iff.rfl

variable [C.Quasicategory] {F : smallNerve.{u} J ⟶ C}

/-- The map in the homotopy category given by an arrow is the value at this arrow. -/
theorem isValue_smallHom (F : smallNerve.{u} J ⟶ C) {a b : J} (φ : a ⟶ b) :
    IsValue F φ (smallHom F φ) :=
  represents_symm_mk₁_comp F _

/-- The value at an identity is the identity. -/
theorem isValue_id (F : smallNerve.{u} J ⟶ C) {a : J} {x : C _⦋0⦌}
    (hx : F.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj a)) = x) :
    IsValue F (𝟙 a) (𝟙 (mk x)) := by
  subst hx
  exact smallHom_id F a ▸ isValue_smallHom F (𝟙 a)

/-- Every arrow `a ⟶ b` has a value with given ends. -/
theorem exists_isValue (F : smallNerve.{u} J ⟶ C) {a b : J} (φ : a ⟶ b) {x y : C _⦋0⦌}
    (hx : F.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj a)) = x)
    (hy : F.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj b)) = y) :
    ∃ f : mk x ⟶ mk y, IsValue F φ f := by
  subst hx hy
  exact ⟨_, isValue_smallHom F φ⟩

namespace IsValue

variable {a b c : J} {φ : a ⟶ b} {ψ : b ⟶ c} {x y z : C _⦋0⦌} {f f' : mk x ⟶ mk y}
  {g : mk y ⟶ mk z}

/-- The ends of a value are the values at the objects. -/
theorem ends_eq (h : IsValue F φ f) : F.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj a)) = x ∧
    F.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj b)) = y :=
  ⟨(isValue_smallHom F φ).app_zero.symm.trans h.app_zero,
    (isValue_smallHom F φ).app_one.symm.trans h.app_one⟩

omit [C.Quasicategory] in
/-- The value at an arrow is unique. -/
theorem unique (h : IsValue F φ f) (h' : IsValue F φ f') : f = f' :=
  Represents.unique h h'

omit [C.Quasicategory] in
/-- Equal arrows have the same values. -/
theorem congr {φ' : a ⟶ b} (h : IsValue F φ f) (e : φ' = φ) : IsValue F φ' f :=
  e ▸ h

/-- The value at a composite is the composite of the values. -/
theorem comp (hf : IsValue F φ f) (hg : IsValue F ψ g) : IsValue F (φ ≫ ψ) (f ≫ g) := by
  obtain ⟨rfl, rfl⟩ := hf.ends_eq
  obtain ⟨-, rfl⟩ := hg.ends_eq
  obtain rfl := hf.unique (isValue_smallHom F φ)
  obtain rfl := hg.unique (isValue_smallHom F ψ)
  exact smallHom_comp F φ ψ ▸ isValue_smallHom F (φ ≫ ψ)

/-- A commutative square of arrows gives a commutative square of values. -/
theorem comp_eq_comp {b' : J} {φ' : a ⟶ b'} {ψ' : b' ⟶ c} {y' : C _⦋0⦌} {f' : mk x ⟶ mk y'}
    {g' : mk y' ⟶ mk z} (hf : IsValue F φ f) (hg : IsValue F ψ g) (hf' : IsValue F φ' f')
    (hg' : IsValue F ψ' g') (h : φ ≫ ψ = φ' ≫ ψ') : f ≫ g = f' ≫ g' :=
  (hf.comp hg).unique (h ▸ hf'.comp hg')

/-- The value at `φ` is an isomorphism if and only if the map given by `φ` is an isomorphism. -/
theorem isIso_iff (h : IsValue F φ f) : IsIso f ↔ IsIso (smallHom F φ) := by
  obtain ⟨rfl, rfl⟩ := h.ends_eq
  obtain rfl := h.unique (isValue_smallHom F φ)
  exact Iff.rfl

end IsValue

end HigherAlgebra.Nerve
