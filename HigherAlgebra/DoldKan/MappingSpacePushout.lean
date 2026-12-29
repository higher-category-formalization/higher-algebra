module

public import HigherAlgebra.Homology.MappingComplexPushout
public import HigherAlgebra.Homology.TruncatedChainMap
public import HigherAlgebra.SimplicialAbelian.KanFibration
public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import HigherAlgebra.Homology.TruncationPullback
import HigherAlgebra.ModelCategory.HomotopyPullbackSymmetry
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter4.DoldKanMappingFibers

/-!
# Mapping spaces out of a pushout of chain complexes

For chain complexes `K` and `Q` in a preadditive category, the space of maps from `K` to `Q` is the
simplicial set of the Dold–Kan construction of the truncation of the mapping complex. We consider a
pushout square of chain complexes in which one map `f` has a retraction in each degree. We prove
that the mapping spaces into every complex `Q` form a homotopy pullback square.

The mapping complexes form a pullback square. Truncation, the Dold–Kan functor and the forgetful
functor preserve pullbacks, so the mapping spaces form a pullback square of simplicial sets.
Composition with `f` is surjective in each degree on mapping complexes, so it is a Kan fibration on
mapping spaces. A pullback along a Kan fibration is a homotopy pullback, because the Kan–Quillen
model structure is right proper.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra HigherToposTheory
open HigherAlgebra.Homology HigherAlgebra.MappingComplex HigherAlgebra.SimplicialAbelian
open AlgebraicTopology.DoldKan

universe v u

namespace HigherAlgebra.DoldKan

/-- The Dold–Kan construction and the forgetful functor to simplicial sets preserve pullbacks. -/
theorem isPullback_toSSet_map_gamma {S T U V : ChainComplex AddCommGrpCat.{v} ℕ} {f : S ⟶ T}
    {g : S ⟶ U} {a : T ⟶ V} {b : U ⟶ V} (h : IsPullback f g a b) :
    IsPullback (toSSet.map (Γ₀.map f)) (toSSet.map (Γ₀.map g))
      (toSSet.map (Γ₀.map a)) (toSSet.map (Γ₀.map b)) :=
  (h.map (Abelian.DoldKan.equivalence (A := AddCommGrpCat.{v})).inverse).map toSSet

variable {A : Type u} [Category.{v} A] [Preadditive A]

attribute [local instance] kanQuillenModelCategory in
/-- Let `M'` and `N` be glued along `M` to the pushout `N'`, where `f : M ⟶ M'` has a retraction in
each degree. Then the space of maps from `N'` to `Q` is the homotopy pullback of the spaces of maps
from `N` and `M'` over the space of maps from `M`. The spaces are given by truncations `T` of the
mapping complexes, with chain maps `t` between them that are given by composition. -/
theorem exists_isHomotopyPullback_of_isPushout [HasZeroObject A] {M M' N N' : ChainComplex A ℤ}
    {f : M ⟶ M'} {g : M ⟶ N} {g' : M' ⟶ N'} {f' : N ⟶ N'} (sq : IsPushout f g g' f')
    (hf : ∀ n, ∃ r : M'.X n ⟶ M.X n, f.f n ≫ r = 𝟙 (M.X n)) (Q : ChainComplex A ℤ)
    {T T' U U' : ChainComplex AddCommGrpCat.{v} ℕ}
    {iM : ∀ n : ℕ, T.X n →+ (moduleComplex M Q).X n}
    {iM' : ∀ n : ℕ, T'.X n →+ (moduleComplex M' Q).X n}
    {iN : ∀ n : ℕ, U.X n →+ (moduleComplex N Q).X n}
    {iN' : ∀ n : ℕ, U'.X n →+ (moduleComplex N' Q).X n}
    (hM : IsTruncation _ T iM) (hM' : IsTruncation _ T' iM')
    (hN : IsTruncation _ U iN) (hN' : IsTruncation _ U' iN')
    {tf : T' ⟶ T} {tg : U ⟶ T} {tg' : U' ⟶ T'} {tf' : U' ⟶ U}
    (htf : ∀ n x, iM n (tf.f n x) = (moduleComplexPrecomp Q f).f n (iM' n x))
    (htg : ∀ n x, iM n (tg.f n x) = (moduleComplexPrecomp Q g).f n (iN n x))
    (htg' : ∀ n x, iM' n (tg'.f n x) = (moduleComplexPrecomp Q g').f n (iN' n x))
    (htf' : ∀ n x, iN n (tf'.f n x) = (moduleComplexPrecomp Q f').f n (iN' n x)) :
    ∃ s : CommSq (toSSet.map (Γ₀.map tf')) (toSSet.map (Γ₀.map tg'))
        (toSSet.map (Γ₀.map tg)) (toSSet.map (Γ₀.map tf)),
      IsHomotopyPullback s := by
  have h := isPullback_toSSet_map_gamma (hN'.isPullback hN hM' hM
    (moduleComplexPrecomp_comp_eq sq.toCommSq Q) (moduleComplexPrecomp_ext sq Q)
    (exists_moduleComplexPrecomp_eq sq Q) htf' htg' htg htf)
  have : Fibration (toSSet.map (Γ₀.map tf)) :=
    DoldKanMappingFibers.fibration_Γ_map tf fun n => hM'.surjective_map hM htf n.succ_pos
      (moduleComplexPrecomp_f_surjective Q f hf _)
  exact ⟨h.toCommSq, ModelCategory.isHomotopyPullback_of_isPullback_of_fibration_right h
    (.inr KanModelStructure.rightProper)⟩

end HigherAlgebra.DoldKan
