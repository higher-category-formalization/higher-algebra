module

public import HigherAlgebra.Homology.MappingComplexComposition
import HigherAlgebra.Homology.EvaluationAdjunction

/-!
# Mapping complexes out of a pushout

Let `Q` be a chain complex in a preadditive category. A chain map `w : K ⟶ L` induces a chain map
`moduleComplexPrecomp Q w` from the complex of maps `L ⟶ Q` to the complex of maps `K ⟶ Q`. If `w`
has a retraction in each degree, then this map is surjective in each degree.

Consider a pushout square of chain complexes. An element of degree `p` in the mapping complex out of
the pushout is the same as a pair of elements of degree `p` that agree on the common source. This
holds since a pushout of complexes is a pushout in each degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HigherAlgebra.MappingComplex

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Composition of families with a chain map `w` applied first. -/
def precomp {K L : ChainComplex A ℤ} (w : K ⟶ L) (Q : ChainComplex A ℤ) (p : ℤ) :
    Family L Q p →+ Family K Q p :=
  AddMonoidHom.mk' (fun f n => w.f n ≫ f n) fun _ _ => funext fun _ =>
    Preadditive.comp_add _ _ _ _ _ _

/-- Composition with a chain map commutes with the differential. -/
theorem differential_precomp {K L Q : ChainComplex A ℤ} (w : K ⟶ L) {p q : ℤ} (h : q + 1 = p)
    (f : Family L Q p) : differential h (precomp w Q p f) = precomp w Q q (differential h f) := by
  funext n
  simp [precomp, differential, entry, Preadditive.comp_sub, Linear.comp_units_smul]

/-- The map of mapping complexes given by composition with a chain map `w`. -/
def moduleComplexPrecomp (Q : ChainComplex A ℤ) {K L : ChainComplex A ℤ} (w : K ⟶ L) :
    moduleComplex L Q ⟶ moduleComplex K Q where
  f p := ModuleCat.ofHom (precomp w Q p).toIntLinearMap
  comm' _ q h := ModuleCat.hom_ext (LinearMap.ext fun f =>
    (moduleComplex_d_apply h _).trans ((differential_precomp w h f).trans
      (congrArg (precomp w Q q) (moduleComplex_d_apply h f)).symm))

/-- Composition with a chain map that has a retraction in each degree is surjective. -/
theorem moduleComplexPrecomp_f_surjective (Q : ChainComplex A ℤ) {K L : ChainComplex A ℤ}
    (w : K ⟶ L) (hw : ∀ n, ∃ r : L.X n ⟶ K.X n, w.f n ≫ r = 𝟙 (K.X n)) (p : ℤ) :
    Function.Surjective ((moduleComplexPrecomp Q w).f p) := by
  intro f
  choose r hr using hw
  exact ⟨(fun n => r n ≫ f n : Family L Q p), funext fun n =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f n) (hr n)).trans (Category.id_comp _))⟩

section Pushout

variable {M M' N N' : ChainComplex A ℤ} {f : M ⟶ M'} {g : M ⟶ N} {g' : M' ⟶ N'}
  {f' : N ⟶ N'}

/-- The square of mapping complexes of a commutative square commutes. -/
theorem moduleComplexPrecomp_comp_eq (sq : CommSq f g g' f') (Q : ChainComplex A ℤ) :
    moduleComplexPrecomp Q f' ≫ moduleComplexPrecomp Q g =
      moduleComplexPrecomp Q g' ≫ moduleComplexPrecomp Q f := by
  refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun x =>
    funext fun n => ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ x n) (HomologicalComplex.congr_hom sq.w n).symm

variable [HasZeroObject A]

private theorem isPushout_f_int (sq : IsPushout f g g' f') (n : ℤ) :
    IsPushout (f.f n) (g.f n) (g'.f n) (f'.f n) :=
  Homology.isPushout_f (i := n + 1) (by simp) (by lia) sq

/-- A family on a pushout is determined by its restrictions. -/
theorem moduleComplexPrecomp_ext (sq : IsPushout f g g' f') (Q : ChainComplex A ℤ) (p : ℤ)
    (x y : (moduleComplex N' Q).X p)
    (h₁ : (moduleComplexPrecomp Q f').f p x = (moduleComplexPrecomp Q f').f p y)
    (h₂ : (moduleComplexPrecomp Q g').f p x = (moduleComplexPrecomp Q g').f p y) : x = y :=
  funext fun n => (isPushout_f_int sq n).hom_ext (congrFun h₂ n) (congrFun h₁ n)

/-- Two families that agree on the common source come from a family on the pushout. -/
theorem exists_moduleComplexPrecomp_eq (sq : IsPushout f g g' f') (Q : ChainComplex A ℤ) (p : ℤ)
    (x : (moduleComplex N Q).X p) (y : (moduleComplex M' Q).X p)
    (h : (moduleComplexPrecomp Q g).f p x = (moduleComplexPrecomp Q f).f p y) :
    ∃ z, (moduleComplexPrecomp Q f').f p z = x ∧ (moduleComplexPrecomp Q g').f p z = y :=
  ⟨(fun n => (isPushout_f_int sq n).desc (y n) (x n) (congrFun h n).symm : Family N' Q p),
    funext fun n => (isPushout_f_int sq n).inr_desc _ _ _,
    funext fun n => (isPushout_f_int sq n).inl_desc _ _ _⟩

end Pushout

end HigherAlgebra.MappingComplex
