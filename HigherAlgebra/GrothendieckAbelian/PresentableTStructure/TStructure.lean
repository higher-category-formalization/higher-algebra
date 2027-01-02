module

public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.TStructure
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
import HigherAlgebra.GrothendieckAbelian.ChainComplexTStructure
import HigherAlgebra.GrothendieckAbelian.DerivedLocalization
import HigherAlgebra.Stable.TStructureRestriction
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# The homological t-structure on the derived ∞-category

Let `A` be a Grothendieck abelian category and let `D(A)` be the differential graded nerve of the
fibrant complexes of the injective model structure. The complexes without homology in negative
degrees and the complexes without homology in positive degrees are the two halves of a t-structure
on `D(A)`.

The inclusion of `D(A)` in the differential graded nerve of all complexes is a fully faithful right
adjoint, so it is exact. Its image contains the coconnective half of the t-structure on the larger
∞-category. So that t-structure restricts to `D(A)`.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.Stable
open SSet.HomotopyCategory (mk)
open scoped Simplicial ZeroObject

universe w v u

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A] {Q : ObjectProperty (ChainComplex A ℤ)}

/-- The objects of a differential graded nerve of complexes that have no homology in the degrees
with the property `p`. -/
abbrev homologyVanishing (M : (fullChainComplexDGCategory Q).NerveModel) (p : ℤ → Prop) :
    ObjectProperty M.toSSet.HomotopyCategory := fun X ↦
  ∃ x : M.toSSet _⦋0⦌, mk x = X ∧ ∀ k, p k → IsZero ((M.vertex x).obj.homology k)

/-- A vertex represents an object of `homologyVanishing M p` if and only if its complex has no
homology in the degrees with the property `p`. -/
theorem homologyVanishing_mk_iff {M : (fullChainComplexDGCategory Q).NerveModel} {p : ℤ → Prop}
    {x : M.toSSet _⦋0⦌} : homologyVanishing M p (mk x) ↔
      ∀ k, p k → IsZero ((M.vertex x).obj.homology k) :=
  ⟨fun ⟨_, h, hy⟩ ↦ SSet.HomotopyCategory.objEquiv.symm.injective h ▸ hy, fun h ↦ ⟨x, rfl, h⟩⟩

/-- Equivalent objects of a differential graded nerve of complexes have isomorphic homology. -/
theorem nonempty_homology_iso {M : (fullChainComplexDGCategory Q).NerveModel}
    {x y : M.toSSet _⦋0⦌} (h : Nonempty (mk x ≅ mk y)) (k : ℤ) :
    Nonempty ((M.vertex x).obj.homology k ≅ (M.vertex y).obj.homology k) := by
  obtain ⟨F, -, -, -, hobj, -, -⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  let H := HomotopyCategory.homologyFunctor A (.down ℤ) k
  let e (z : M.toSSet _⦋0⦌) : H.obj (F.obj (mk z)) ≅ (M.vertex z).obj.homology k :=
    eqToIso (congrArg H.obj (hobj z)) ≪≫
      (HomotopyCategory.homologyFunctorFactors A (.down ℤ) k).app (M.vertex z).obj
  exact h.map fun i ↦ (e x).symm ≪≫ (F ⋙ H).mapIso i ≪≫ e y

/-- The differential graded nerve of the fibrant complexes of the injective model structure is a
full subcategory of a differential graded nerve of all complexes. The inclusion is exact and does
not change the complexes, and every fibrant complex is in its image. -/
theorem exists_exact_inclusion [IsGrothendieckAbelian.{w} A]
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel) :
    ∃ (N : (fullChainComplexDGCategory (fun _ : ChainComplex A ℤ ↦ True)).NerveModel)
      (j : M.toSSet ⟶ N.toSSet), IsExact j ∧ (SSet.mapHomotopyCategory j).Full ∧
        (SSet.mapHomotopyCategory j).Faithful ∧
        (∀ d, (N.vertex (j.app (.op ⦋0⦌) d)).obj = (M.vertex d).obj) ∧
          ∀ y, Q (N.vertex y).obj → ∃ d, j.app (.op ⦋0⦌) d = y := by
  let T : ObjectProperty (ChainComplex A ℤ) := fun _ ↦ True
  let M' := (chainComplexDGCategory A).nerveModel
  let e (n : ℕ) : (chainComplexDGCategory A).Family n ≃ (fullChainComplexDGCategory T).Family n :=
    { toFun := fun y ↦ ⟨fun i ↦ ⟨y.1 i, trivial⟩, fun I {_ _ _} h ↦ y.2 I h⟩
      invFun := ofInduced
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let N : (fullChainComplexDGCategory T).NerveModel :=
    ⟨M'.toSSet, fun n ↦ (M'.equiv n).trans (Equiv.subtypeEquiv (e n) fun _ ↦ Iff.rfl),
      fun m n α s ↦ congrArg (e m) (M'.equiv_map m n α s)⟩
  have := M.quasicategory
  have := M'.quasicategory
  have hN := (quasicategory_and_isStable_of_allChainComplexes N).2
  obtain ⟨j, L, hj, -, hj', hL⟩ := exists_derivedLocalization.{w, v, u} hQ M M'
  obtain ⟨ff⟩ := hj'.ordinary
  have hv (d : M.toSSet _⦋0⦌) : (N.vertex (j.app (.op ⦋0⦌) d)).obj = (M.vertex d).obj :=
    congrArg (fun x ↦ x.1 0) (hj 0 d)
  refine ⟨N, j, .of_isQuasicategoryLeftAdjoint hN hL, ff.full, ff.faithful, hv, fun y hy ↦ ?_⟩
  obtain ⟨d, hd⟩ := M.vertex_bijective.2 ⟨(N.vertex y).obj, hy⟩
  exact ⟨d, M'.vertex_bijective.1 ((hv d).trans (congrArg (·.obj) hd))⟩

/-- The complexes without homology in negative degrees and the complexes without homology in
positive degrees are the two halves of a t-structure on the differential graded nerve of the fibrant
complexes of the injective model structure. -/
theorem isTStructure_homologyVanishing [IsGrothendieckAbelian.{w} A]
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel) (hM : IsStable M.toSSet) :
    IsTStructure (homologyVanishing M (· < 0)) (homologyVanishing M (· > 0)) := by
  have : EnoughInjectives A := IsGrothendieckAbelian.enoughInjectives.{w}
  have := M.quasicategory
  obtain ⟨N, j, hE, _, _, hv, hs⟩ := exists_exact_inclusion.{w} hQ M
  have := N.quasicategory
  have hN := (quasicategory_and_isStable_of_allChainComplexes N).2
  have key := (isTStructure_of_chainComplexes N).inverseImage_of_fullyFaithful hM hN hE ?_
  · convert key using 1
    · ext X
      induction X using SSet.HomotopyCategory.rec with | mk x => ?_
      rw [homologyVanishing_mk_iff, ← hv]
      exact (homologyVanishing_mk_iff (M := N) (p := (· < 0))).symm
    · ext X
      induction X using SSet.HomotopyCategory.rec with | mk x => ?_
      rw [homologyVanishing_mk_iff, ← hv]
      refine ⟨fun h ↦ ⟨_, ⟨Iso.refl _⟩, ?_, h⟩, fun ⟨y, hy, _, h⟩ k hk ↦ ?_⟩
      · exact (hv x).symm ▸ (hQ _).1 (M.vertex x).property
      · exact (h k hk).of_iso (nonempty_homology_iso (M := N) hy k).some.symm
  · rintro X ⟨y, hy, hf, -⟩
    obtain ⟨d, rfl⟩ := hs y ((hQ _).2 hf)
    exact ⟨mk d, hy⟩

end HigherAlgebra.GrothendieckAbelian
