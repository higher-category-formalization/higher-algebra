module

public import HigherAlgebra.Homology.MappingComplexChainMaps
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# The composition of families of morphisms of chain complexes

Let `A` be a preadditive category. An element of degree `p` of the mapping complex of two chain
complexes `M` and `N` in `A` is a family of morphisms `M.X n ⟶ N.X (n + p)`. The composite
`compose h g f` of families of degrees `p` and `q` has a degree `r` with a proof `h : p + q = r`. We
prove that this composition is biadditive and associative and that it satisfies the Leibniz rule,
and we compute the composites with a chain map on both sides.

The complex `moduleComplex M N` is the mapping complex with values in modules over `ℤ`.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace HigherAlgebra.MappingComplex

variable {A : Type u} [Category.{v} A] [Preadditive A]

variable {K M N P : ChainComplex A ℤ} {p q r : ℤ}

/-- The composition of families, with a proof that the degrees add up. -/
def compose (h : p + q = r) (g : Family N P p) (f : Family M N q) : Family M P r := fun n =>
  f n ≫ entry g (n + q) (n + r) (by lia)

/-- The components of a composite. -/
theorem entry_compose (h : p + q = r) (g : Family N P p) (f : Family M N q) (i j : ℤ)
    (hij : i + r = j) : entry (compose h g f) i j hij = entry (comp g f) i j (by lia) := by
  subst h
  rfl

/-- The components of a family of morphisms are natural in the degree. -/
theorem family_congr (f : Family M N p) {m n : ℤ} (h : m = n) :
    f m = (M.XIsoOfEq h).hom ≫ f n ≫ (N.XIsoOfEq (by lia)).hom := by
  subst h
  simp

/-- Composition with a chain map on the right. -/
theorem compose_ofHom (g : Family M N p) (w : K ⟶ M) (n : ℤ) :
    compose (add_zero p) g (ofHom w) n = w.f n ≫ g n := by
  rw [compose, ofHom_apply, family_congr g (add_zero n).symm, entry]
  simp

/-- Composition with a chain map on the left. -/
theorem ofHom_compose (w : N ⟶ P) (f : Family M N p) (n : ℤ) :
    compose (zero_add p) (ofHom w) f n = f n ≫ w.f (n + p) := by
  simp [compose, entry, ofHom_apply]

/-- The family of a composite of chain maps. -/
theorem ofHom_comp (f : M ⟶ N) (g : N ⟶ P) :
    ofHom (f ≫ g) = compose (add_zero 0) (ofHom g) (ofHom f) := by
  funext n
  rw [compose_ofHom, ofHom_apply, ofHom_apply, HomologicalComplex.comp_f, Category.assoc]

/-- The composition of families is additive in the family applied last. -/
theorem compose_add_left (h : p + q = r) (g g' : Family N P p) (f : Family M N q) :
    compose h (g + g') f = compose h g f + compose h g' f := by
  subst h
  exact MappingComplex.add_comp g g' f

/-- The composition of families is additive in the family applied first. -/
theorem compose_add_right (h : p + q = r) (g : Family N P p) (f f' : Family M N q) :
    compose h g (f + f') = compose h g f + compose h g f' := by
  subst h
  exact MappingComplex.comp_add g f f'

/-- The composition of families is associative. -/
theorem compose_assoc {a b n : ℤ} (h₁ : r + q = a) (h₂ : q + p = b) (h₃ : a + p = n)
    (h₄ : r + b = n) (f : Family K M p) (g : Family M N q) (h : Family N P r) :
    compose h₃ (compose h₁ h g) f = compose h₄ h (compose h₂ g f) := by
  subst h₁ h₂ h₃
  exact family_ext fun i j hij =>
    (entry_comp_assoc f g h i j hij).trans (entry_compose _ _ _ i j hij).symm

/-- The Leibniz rule for the composition of families. -/
theorem differential_compose (h : p + q = r) {p' q' r' : ℤ} (hp : p' + 1 = p) (hq : q' + 1 = q)
    (hr : r' + 1 = r) (g : Family N P p) (f : Family M N q) :
    differential hr (compose h g f) = compose (by lia) (differential hp g) f +
      p.negOnePow • compose (by lia) g (differential hq f) := by
  subst h
  refine family_ext fun i j hij => (entry_differential_comp g f hp hq hr i j hij).trans ?_
  rw [entry_add, entry_compose _ _ _ i j hij, ← entry_compose (by lia : p + q' = r') g _ i j hij]
  exact congrArg _ (Linear.units_smul_comp _ _ _).symm

/-- The composition of families as a biadditive map. -/
def composeHom (h : p + q = r) : Family N P p →+ Family M N q →+ Family M P r :=
  AddMonoidHom.mk' (fun g => AddMonoidHom.mk' (compose h g) (compose_add_right h g))
    fun g g' => AddMonoidHom.ext (compose_add_left h g g')

/-- The mapping complex as a complex of `ℤ`-modules. This is `HigherAlgebra.mappingComplex` with
values in `ℤ`-modules instead of abelian groups, as `DGCategory` requires. -/
def moduleComplex (M N : ChainComplex A ℤ) : ChainComplex (ModuleCat.{v} ℤ) ℤ where
  X p := ModuleCat.of ℤ (Family M N p)
  d p q := if h : q + 1 = p then ModuleCat.ofHom (differential h).toIntLinearMap else 0
  shape p q h := dite_eq_right h
  d_comp_d' p q r h h' := by
    rw [dite_eq_left (show q + 1 = p from h), dite_eq_left (show r + 1 = q from h')]
    exact ModuleCat.hom_ext (LinearMap.ext fun f =>
      differential_differential (show q + 1 = p from h) (show r + 1 = q from h') f)

/-- The differential of `moduleComplex` is the differential of families. -/
theorem moduleComplex_d_apply (h : q + 1 = p) (f : Family M N p) :
    (moduleComplex M N).d p q f = differential h f :=
  congrArg (fun g : ModuleCat.of ℤ (Family M N p) ⟶ ModuleCat.of ℤ (Family M N q) => g f)
    (dite_eq_left h)

end HigherAlgebra.MappingComplex
