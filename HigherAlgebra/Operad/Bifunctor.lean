module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Bifunctors of ∞-operads and tensor products

Let `p : P ⟶ N(Fin∗)`, `q : Q ⟶ N(Fin∗)`, and `s : X ⟶ N(Fin∗)` be maps to the nerve of the
category of finite pointed sets, and let `smash : N(Fin∗) × N(Fin∗) ⟶ N(Fin∗)` be a map (for
instance, the nerve of the lexicographic smash functor). A bifunctor of ∞-operads from `P` and `Q`
to `X` over `smash` is a map `g : P × Q ⟶ X` over `(p × q) ≫ smash` that sends every simultaneous
pair of inert edges in `P` and `Q` to an inert edge in `X` (`IsOperadBifunctor`).

The full simplicial subset of maps over `(p × q) ≫ smash` spanned by bifunctors is
`bifunctorSubcomplex smash p q s`. When `X` is a quasicategory, `bifunctorSubcomplex smash p q s`
is a quasicategory (`quasicategory_bifunctorSubcomplex`).

Postcomposing a bifunctor `f : P × Q ⟶ R` with a map of ∞-operads `R ⟶ X` yields a bifunctor
`P × Q ⟶ X` (`IsOperadBifunctor.comp`). Consequently, precomposition with `f` determines a unique
map of simplicial sets from `algebraSubcomplex r s` to `bifunctorSubcomplex smash p q s`
compatible with the inclusions into the ambient function spaces
(`IsOperadBifunctor.existsUnique_precomp`). A bifunctor `f` exhibits `R` as a tensor product of `P`
and `Q` (`ExhibitsOperadTensorProduct`) if and only if for every target ∞-operad `X`, the unique
precomposition map is a categorical equivalence
(`IsOperadBifunctor.exhibitsOperadTensorProduct_iff`).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory HomotopicalAlgebra
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (overMappingSpace)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- Precomposition with `f` takes the vertex of a map `a` to the vertex of `f ≫ a`. -/
private theorem functionSpaceDiagramPoint_comp_pre {A B S : SSet.{u}} (f : A ⟶ B) (a : B ⟶ S) :
    functionSpaceDiagramPoint a ≫ (pre f).app S = functionSpaceDiagramPoint (f ≫ a) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_pre,
    Equiv.apply_symm_apply]

/-- Precomposition with a map over `S` determines a unique map between full simplicial subsets of
maps over `S` whenever it preserves the defining vertex property. -/
theorem existsUnique_mapsOverPrecomp {A B X S : SSet.{u}} {a : A ⟶ S} {b : B ⟶ S} {p : X ⟶ S}
    {Q : (B ⟶ X) → Prop} {Q' : (A ⟶ X) → Prop} (f : A ⟶ B) (hf : f ≫ b = a)
    (hQ : ∀ g : B ⟶ X, Q g → Q' (f ≫ g)) :
    ∃! θ : (mapsOverSubcomplex b p Q : SSet.{u}) ⟶ (mapsOverSubcomplex a p Q' : SSet.{u}),
      θ ≫ mapsOverInclusion a p Q' = mapsOverInclusion b p Q ≫ (pre f).app X := by
  obtain ⟨θ, hθ⟩ := exists_comp_mapsOverInclusion (a := a) (p := p) (Q := Q')
    (mapsOverInclusion b p Q ≫ (pre f).app X)
    (by
      rw [Category.assoc, ← (pre f).naturality p, mapsOverInclusion_comp_map_assoc,
        functionSpaceDiagramPoint_comp_pre, hf])
    (fun t ↦ by
      have h := hQ _ (prop_of_mapsOverSubcomplex t)
      obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv B X).surjective
        ((mapsOverInclusion b p Q).app (op ⦋0⦌) t)
      rw [← hg, Equiv.symm_apply_apply] at h
      refine (congrArg Q' ?_).mpr h
      refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ (functionSpaceVertexEquiv_pre f g))
      exact congrArg (((pre f).app X).app (op ⦋0⦌)) hg.symm)
  exact ⟨θ, hθ, fun θ' hθ' ↦ (cancel_mono (mapsOverInclusion a p Q')).1 (hθ'.trans hθ.symm)⟩

variable {P Q R X : SSet.{u}}

/-- A map `g : P ⊗ Q ⟶ X` is a bifunctor of ∞-operads over `smash` if it lies over
`(p ⊗ₘ q) ≫ smash` and sends every simultaneous pair of inert edges to an inert edge. -/
def IsOperadBifunctor
    (smash : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u})
    (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (s : X ⟶ FinitePointed.nerve.{u}) (g : P ⊗ Q ⟶ X) : Prop :=
  g ≫ s = (p ⊗ₘ q) ≫ smash ∧
    ∀ (α : (Δ[1] : SSet.{u}) ⟶ P) (β : (Δ[1] : SSet.{u}) ⟶ Q),
      IsInertEdge p α → IsInertEdge q β → IsInertEdge s (lift α β ≫ g)

/-- Postcomposing a bifunctor of ∞-operads with a map of ∞-operads yields a bifunctor of
∞-operads. -/
theorem IsOperadBifunctor.comp
    {smash : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u}}
    {p : P ⟶ FinitePointed.nerve.{u}} {q : Q ⟶ FinitePointed.nerve.{u}}
    {r : R ⟶ FinitePointed.nerve.{u}} {s : X ⟶ FinitePointed.nerve.{u}}
    {f : P ⊗ Q ⟶ R} {g : R ⟶ X}
    (hf : IsOperadBifunctor smash p q r f) (hg : IsOperadMap r s g) :
    IsOperadBifunctor smash p q s (f ≫ g) :=
  ⟨by rw [Category.assoc, hg.1, hf.1], fun α β hα hβ ↦ by
    rw [← Category.assoc]
    exact hg.2 _ (hf.2 α β hα hβ)⟩

/-- The full simplicial subset of maps from `P ⊗ Q` to `X` over `(p ⊗ₘ q) ≫ smash` spanned by
bifunctors of ∞-operads. -/
noncomputable def bifunctorSubcomplex
    (smash : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u})
    (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (s : X ⟶ FinitePointed.nerve.{u}) :
    (overMappingSpace (Over.mk ((p ⊗ₘ q) ≫ smash)) (Over.mk s)).Subcomplex :=
  mapsOverSubcomplex ((p ⊗ₘ q) ≫ smash) s (IsOperadBifunctor smash p q s)

/-- Bifunctors of ∞-operads into an ∞-category over `N(Fin∗)` form a quasicategory. -/
instance quasicategory_bifunctorSubcomplex [X.Quasicategory]
    (smash : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u})
    (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (s : X ⟶ FinitePointed.nerve.{u}) :
    (bifunctorSubcomplex smash p q s : SSet.{u}).Quasicategory :=
  have : InnerFibration s := (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 ‹_›
  quasicategory_mapsOverSubcomplex ((p ⊗ₘ q) ≫ smash) s (IsOperadBifunctor smash p q s)

/-- Precomposition with a bifunctor `f : P ⊗ Q ⟶ R` determines a unique map from `R`-algebras in
`X` to bifunctors from `P` and `Q` into `X`. -/
theorem IsOperadBifunctor.existsUnique_precomp
    {smash : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u}}
    {p : P ⟶ FinitePointed.nerve.{u}} {q : Q ⟶ FinitePointed.nerve.{u}}
    {r : R ⟶ FinitePointed.nerve.{u}} (s : X ⟶ FinitePointed.nerve.{u})
    {f : P ⊗ Q ⟶ R} (hf : IsOperadBifunctor smash p q r f) :
    ∃! θ : (algebraSubcomplex r s : SSet.{u}) ⟶ (bifunctorSubcomplex smash p q s : SSet.{u}),
      θ ≫ mapsOverInclusion ((p ⊗ₘ q) ≫ smash) s (IsOperadBifunctor smash p q s) =
        mapsOverInclusion r s (IsOperadMap r s) ≫ (pre f).app X :=
  existsUnique_mapsOverPrecomp f hf.1 fun _ hg ↦ hf.comp hg

/-- A bifunctor `f : P ⊗ Q ⟶ R` exhibits `R` as a tensor product of `P` and `Q` if for every
target ∞-operad `X`, the precomposition comparison from `R`-algebras in `X` to bifunctors from
`P` and `Q` into `X` is a categorical equivalence. -/
def ExhibitsOperadTensorProduct
    (smash : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u})
    (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (r : R ⟶ FinitePointed.nerve.{u}) (f : P ⊗ Q ⟶ R) : Prop :=
  ∀ (X : SSet.{u}) [X.Quasicategory] (s : X ⟶ FinitePointed.nerve.{u}),
    IsInfinityOperad s →
    ∃ θ : (algebraSubcomplex r s : SSet.{u}) ⟶ (bifunctorSubcomplex smash p q s : SSet.{u}),
      θ ≫ mapsOverInclusion ((p ⊗ₘ q) ≫ smash) s (IsOperadBifunctor smash p q s) =
        mapsOverInclusion r s (IsOperadMap r s) ≫ (pre f).app X ∧
      categoricalEquivalences θ

/-- Because precomposition with a bifunctor `f` is uniquely determined, `f` exhibits a tensor
product if and only if every comparison satisfying the ambient precomposition equation is a
categorical equivalence. -/
theorem IsOperadBifunctor.exhibitsOperadTensorProduct_iff
    {smash : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u}}
    {p : P ⟶ FinitePointed.nerve.{u}} {q : Q ⟶ FinitePointed.nerve.{u}}
    {r : R ⟶ FinitePointed.nerve.{u}} {f : P ⊗ Q ⟶ R}
    (hf : IsOperadBifunctor smash p q r f) :
    ExhibitsOperadTensorProduct smash p q r f ↔
      ∀ (X : SSet.{u}) [X.Quasicategory] (s : X ⟶ FinitePointed.nerve.{u}),
        IsInfinityOperad s →
        ∀ θ : (algebraSubcomplex r s : SSet.{u}) ⟶ (bifunctorSubcomplex smash p q s : SSet.{u}),
          θ ≫ mapsOverInclusion ((p ⊗ₘ q) ≫ smash) s (IsOperadBifunctor smash p q s) =
            mapsOverInclusion r s (IsOperadMap r s) ≫ (pre f).app X →
          categoricalEquivalences θ := by
  refine ⟨fun h X _ s hs θ hθ ↦ ?_, fun h X _ s hs ↦ ?_⟩
  · obtain ⟨θ₀, hθ₀, heq⟩ := h X s hs
    obtain ⟨_, _, huniq⟩ := hf.existsUnique_precomp s
    rw [huniq θ hθ, ← huniq θ₀ hθ₀]
    exact heq
  · obtain ⟨θ, hθ, -⟩ := hf.existsUnique_precomp s
    exact ⟨θ, hθ, h X s hs θ hθ⟩

end HigherAlgebra.Operad
