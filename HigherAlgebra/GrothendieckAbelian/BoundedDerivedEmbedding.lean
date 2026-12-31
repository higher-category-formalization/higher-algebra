module

public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherAlgebra.Homology.BoundedChainComplex
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
import HigherAlgebra.DGCategory.Nerve.Induced
import HigherAlgebra.DGCategory.Nerve.ModelMaps
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.DGCategory.Nerve.StrictDiagrams
import HigherAlgebra.DGCategory.Nerve.ThickeningChains
import HigherAlgebra.DGCategory.SimplicialSquares
import HigherAlgebra.DoldKan.MooreComplex
import HigherAlgebra.DoldKan.NormalizedFamiliesFunctor
import HigherAlgebra.GrothendieckAbelian.InjectiveModelStructure
import HigherAlgebra.Homology.AbelianGroupComplex
import HigherAlgebra.Homology.CochainRegrading
import HigherAlgebra.Homology.ConnectiveCover
import HigherAlgebra.Homology.CyclesAndBoundaries
import HigherAlgebra.Homology.HomComplexQuasiIso
import HigherAlgebra.Homology.HomotopyLifting
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.MappingComplexQuasiIso
import HigherAlgebra.Homology.TruncatedChainMap
import HigherAlgebra.Homology.TruncationPullback
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Quasicategory.ColocalizingEdge
import HigherAlgebra.SimplicialAbelian.FibrantSimplicialCategory
import HigherAlgebra.SimplicialAbelian.HomotopyGroups
import HigherAlgebra.SimplicialAbelian.KanFibration
import HigherAlgebra.SimplicialCategory.NerveLowSimplices
import HigherAlgebra.SimplicialCategory.NerveMappingSpaces
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter4.DoldKanMappingFibers
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PointwiseUnitCriterion
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence
import HigherToposTheory.Foundations.SimplicialHomotopyGroupRecognition
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.FullSubcategory
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The bounded derived embedding `D⁻(A) ↪ D(A)`

Higher Algebra, Proposition 1.3.5.24 (p. 130). Let `A` be a Grothendieck abelian category with
enough projective objects, and let `L : N_dg(Ch(A)) ⟶ D(A)` be a left adjoint to the inclusion
`j : D(A) ↪ N_dg(Ch(A))`. Then the composite functor `F : D⁻(A) ↪ N_dg(Ch(A)) ⟶ D(A)` is fully
faithful, and its essential image consists of the fibrant chain complexes whose homology vanishes
below some `-n` (`n : ℕ`).

The proof has four parts:
1. A quasi-isomorphism of chain complexes of abelian groups induces a geometric weak equivalence on
   `normalizedFamiliesFunctor ℤ` (via Dold–Kan, naturality of `homotopyGroupEquivHomology`,
   basepoint translation in simplicial abelian groups, and Whitehead's recognition theorem).
2. In `N_dg(Ch(A))`, postcomposition with a quasi-isomorphism induces a weak equivalence on right
   mapping spaces out of any bounded-below complex of projectives (via Lemma 1.3.2.20,
   `CycleWhiskering`, and the comparison with the coherent nerve).
3. Every unit component `η_z : Z ⟶ Q` of `L ⊣ j` is a quasi-isomorphism of chain complexes (by
   comparing with a fibrant replacement `Z ⟶ Q'` from the injective model structure).
4. Enriched naturality of `η` identifies `F = i ≫ L` on mapping spaces with postcomposition by
   `η`, proving full faithfulness; projective covers of bounded-below complexes (`ConnectiveCover`)
   identify the essential image.
-/

public section

open CategoryTheory CategoryTheory.Limits Finset Opposite MonoidalCategory HigherToposTheory
open AlgebraicTopology AlgebraicTopology.DoldKan HomotopicalAlgebra
open HigherAlgebra HigherAlgebra.DGCategory HigherAlgebra.DGNerve HigherAlgebra.DoldKan
open HigherAlgebra.Homology HigherAlgebra.SimplicialAbelian HigherAlgebra.Quasicategory
open HigherAlgebra.Quasicategories HigherAlgebra.CoherentNerve
open HigherToposTheory.AccessibleLocalization (isFullyFaithful_of_categoricalEquivalences)
open LeanFormalizations.Quasicategories (rightMappingSpacePostcompose
  toKanHomotopyCategory isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial ZeroObject

universe w v u

namespace HigherAlgebra.GrothendieckAbelian

/-! ### Part 1: Quasi-isomorphisms and `normalizedFamiliesFunctor` -/

section NormalizedFamiliesWeakEquivalence

private theorem quasiIso_of_isTruncation {M N : ChainComplex (ModuleCat.{u} ℤ) ℤ}
    {S T : ChainComplex AddCommGrpCat.{u} ℕ}
    {iM : ∀ n : ℕ, S.X n →+ M.X (n : ℤ)} {iN : ∀ n : ℕ, T.X n →+ N.X (n : ℤ)}
    (hM : IsTruncation M S iM) (hN : IsTruncation N T iN)
    (φ : M ⟶ N) [hφ : QuasiIso φ] (t : S ⟶ T)
    (ht : ∀ n x, iN n (t.f n x) = φ.f n (iM n x)) : QuasiIso t := by
  obtain ⟨h₁, h₂⟩ := (quasiIso_iff_isBoundary φ).1 hφ
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    refine quasiIsoAt_of_forall_exists t 1 0 0 (by simp) (by simp) ?_ ?_
    · intro x _ y hy
      have hx : IsCycle (iM 0 x) :=
        (isCycle_iff (j := -1) (by simp) _).2 (hM.isChainMap.2 x)
      have hb : IsBoundary (φ.f (0 : ℕ) (iM 0 x)) := by
        refine ⟨(1 : ℕ), iN 1 y, ?_⟩
        rw [← hN.map_d 0 y, hy, ht 0 x]
      have hrel : (ComplexShape.down ℤ).Rel ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := rfl
      obtain ⟨z', hz'⟩ := (isBoundary_iff hrel (iM 0 x)).1 (h₁ 0 _ hx hb)
      obtain ⟨z, rfl⟩ := (hM.bijective 1 Nat.zero_lt_one).2 z'
      exact ⟨z, hM.injective 0 ((hM.map_d 0 z).trans hz')⟩
    · intro y _
      have hy : IsCycle (iN 0 y) :=
        (isCycle_iff (j := -1) (by simp) _).2 (hN.isChainMap.2 y)
      obtain ⟨x', hx', hb⟩ := h₂ 0 _ hy
      obtain ⟨x, rfl⟩ := (hM.exists_eq_iff x').2 (hx' (-1))
      have hrel : (ComplexShape.down ℤ).Rel ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := rfl
      obtain ⟨w', hw'⟩ := (isBoundary_iff hrel (φ.f (0 : ℕ) (iM 0 x) - iN 0 y)).1 hb
      obtain ⟨w, rfl⟩ := (hN.bijective 1 Nat.zero_lt_one).2 w'
      refine ⟨x, by rw [S.shape 0 0 (by simp)]; rfl, w, hN.injective 0 ?_⟩
      rw [ht 0 x, map_add, hN.map_d 0 w, hw']
      abel
  | succ n =>
    refine quasiIsoAt_of_forall_exists t (n + 2) (n + 1) n (by simp) (by simp) ?_ ?_
    · intro x hx y hy
      have hx' : IsCycle (iM (n + 1) x) :=
        (isCycle_iff (j := (n : ℤ)) (x := iM (n + 1) x) (by simp)).2
          ((hM.map_d n x).symm.trans ((congrArg (iM n) hx).trans (map_zero _)))
      have hb : IsBoundary (φ.f (n + 1 : ℕ) (iM (n + 1) x)) := by
        refine ⟨(n + 2 : ℕ), iN (n + 2) y, ?_⟩
        rw [← hN.map_d (n + 1) y, hy, ht (n + 1) x]
      have hrel : (ComplexShape.down ℤ).Rel ((n + 2 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) := by
        change ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ); omega
      obtain ⟨z', hz'⟩ := (isBoundary_iff hrel (iM (n + 1) x)).1 (h₁ (n + 1 : ℕ) _ hx' hb)
      obtain ⟨z, rfl⟩ := (hM.bijective (n + 2) (Nat.succ_pos _)).2 z'
      exact ⟨z, hM.injective (n + 1) ((hM.map_d (n + 1) z).trans hz')⟩
    · intro y hy
      have hy' : IsCycle (iN (n + 1) y) :=
        (isCycle_iff (j := (n : ℤ)) (x := iN (n + 1) y) (by simp)).2
          ((hN.map_d n y).symm.trans ((congrArg (iN n) hy).trans (map_zero _)))
      obtain ⟨x', hx', hb⟩ := h₂ (n + 1 : ℕ) _ hy'
      obtain ⟨x, rfl⟩ := (hM.bijective (n + 1) (Nat.succ_pos _)).2 x'
      have hrel : (ComplexShape.down ℤ).Rel ((n + 2 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) := by
        change ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ); omega
      obtain ⟨w', hw'⟩ := (isBoundary_iff hrel (φ.f (n + 1 : ℕ) (iM (n + 1) x) - iN (n + 1) y)).1 hb
      obtain ⟨w, rfl⟩ := (hN.bijective (n + 2) (Nat.succ_pos _)).2 w'
      refine ⟨x, hM.injective n ((hM.map_d n x).trans ((hx' (n : ℤ)).trans (map_zero _).symm)),
        w, hN.injective (n + 1) ?_⟩
      rw [ht (n + 1) x, map_add, hN.map_d (n + 1) w, hw']
      abel

private theorem homotopyGroupEquivHomology_naturality
    {A B : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ B) (n : ℕ)
    (a : SimplicialAbelian.HomotopyGroup A n) :
    homotopyGroupEquivHomology B n
        (SimplicialHomotopyGroup.map (SimplicialAbelian.toSSet.map f) (0 : B _⦋0⦌)
          (map_zero (f.app (op ⦋0⦌)).hom) a) =
      HomologicalComplex.homologyMap ((normalizedMooreComplex AddCommGrpCat.{u}).map f) n
        (homotopyGroupEquivHomology A n a) := by
  obtain ⟨p, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a
  let q : PointedSimplex B n :=
    p.pushforward' (SimplicialAbelian.toSSet.map f) (0 : B _⦋0⦌) (map_zero (f.app (op ⦋0⦌)).hom)
  obtain ⟨z, hz, hzπ⟩ := homotopyGroupEquivHomology_mk A p
  obtain ⟨z', hz', hz'π⟩ := homotopyGroupEquivHomology_mk B q
  let N := normalizedMooreComplex AddCommGrpCat.{u}
  let z'' : (N.obj B).cycles n := HomologicalComplex.cyclesMap (N.map f) n z
  have hinc : (inclusionOfMooreComplexMap B).f n ((N.obj B).iCycles n z'') =
      (inclusionOfMooreComplexMap B).f n ((N.obj B).iCycles n z') := by
    have h1 : (N.obj B).iCycles n z'' = (N.map f).f n ((N.obj A).iCycles n z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (N.map f) n) z
    have h2 : (inclusionOfMooreComplexMap B).f n ((N.map f).f n ((N.obj A).iCycles n z)) =
        f.app (op ⦋n⦌) ((inclusionOfMooreComplexMap A).f n ((N.obj A).iCycles n z)) :=
      ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (Normalization.moore_naturality f) n)
        ((N.obj A).iCycles n z)
    have h3 : PointedSimplex.val q = f.app (op ⦋n⦌) (PointedSimplex.val p) := by
      change SSet.yonedaEquiv (p.map ≫ SimplicialAbelian.toSSet.map f) = _
      rw [SSet.yonedaEquiv_comp]
      rfl
    rw [h1, h2, hz, hz', h3]
  have hinj_inc : Function.Injective ((inclusionOfMooreComplexMap B).f n) := by
    rw [inclusionOfMooreComplexMap_f]
    exact HigherToposTheory.DoldKanMappingFibers.objX_arrow_injective B n
  have hinj_cyc : Function.Injective ((N.obj B).iCycles n) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  have hzeq : z'' = z' := hinj_cyc (hinj_inc hinc)
  rw [SimplicialHomotopyGroup.map_mk, hz'π, ← hzeq, hzπ]
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (N.map f) n) z).symm

/-- Translation by a `0`-simplex in a simplicial abelian group is an isomorphism of underlying
simplicial sets. -/
private noncomputable def translateIso (A : SimplicialObject AddCommGrpCat.{u}) (x : A _⦋0⦌) :
    SimplicialAbelian.toSSet.obj A ≅ SimplicialAbelian.toSSet.obj A where
  hom :=
    { app := fun Δ => ↾fun (a : A.obj Δ) => a + A.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x
      naturality := fun Δ Δ' α => ConcreteCategory.hom_ext _ _ fun (a : A.obj Δ) => by
        change A.map α a + A.map (SimplexCategory.const Δ'.unop ⦋0⦌ 0).op x =
          A.map α (a + A.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x)
        rw [map_add]
        congr 1
        have hc : α.unop ≫ SimplexCategory.const Δ.unop ⦋0⦌ 0 =
            SimplexCategory.const Δ'.unop ⦋0⦌ 0 := by
          ext i : 3; exact Fin.eq_zero _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Quiver.Hom.op_unop α, ← op_comp, hc] }
  inv :=
    { app := fun Δ => ↾fun (a : A.obj Δ) => a - A.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x
      naturality := fun Δ Δ' α => ConcreteCategory.hom_ext _ _ fun (a : A.obj Δ) => by
        change A.map α a - A.map (SimplexCategory.const Δ'.unop ⦋0⦌ 0).op x =
          A.map α (a - A.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x)
        rw [map_sub]
        congr 1
        have hc : α.unop ≫ SimplexCategory.const Δ.unop ⦋0⦌ 0 =
            SimplexCategory.const Δ'.unop ⦋0⦌ 0 := by
          ext i : 3; exact Fin.eq_zero _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Quiver.Hom.op_unop α, ← op_comp, hc] }
  hom_inv_id := SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun (a : A.obj Δ) => by
    change (a + _) - _ = a; abel
  inv_hom_id := SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun (a : A.obj Δ) => by
    change (a - _) + _ = a; abel

private theorem translateIso_hom_app_zero (A : SimplicialObject AddCommGrpCat.{u}) (x : A _⦋0⦌) :
    (translateIso A x).hom.app (op ⦋0⦌) (0 : A _⦋0⦌) = x := by
  have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext i : 3; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  change (0 : A _⦋0⦌) + A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [hc, op_id, A.map_id]
  exact zero_add x

private theorem translateIso_naturality {A B : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ B)
    (x : A _⦋0⦌) :
    (translateIso A x).hom ≫ SimplicialAbelian.toSSet.map f =
      SimplicialAbelian.toSSet.map f ≫ (translateIso B (f.app (op ⦋0⦌) x)).hom := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun (a : A.obj Δ) => ?_
  change f.app Δ (a + A.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x) =
    f.app Δ a + B.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (f.app (op ⦋0⦌) x)
  rw [map_add]
  congr 1
  exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const Δ.unop ⦋0⦌ 0).op) x

private theorem piZero_equiv_homotopyGroupZero {K : SSet.{u}} (o : K _⦋0⦌) :
    ∃ e : SSet.π₀ K ≃ SimplicialHomotopyGroup K 0 o,
      ∀ y : K _⦋0⦌, e (SSet.π₀.mk y) = SimplicialHomotopyGroup.mk ⟨SSet.const y, SSet.boundary.hom_ext₀⟩ := by
  let toFun : SSet.π₀ K → SimplicialHomotopyGroup K 0 o :=
    SSet.π₀.lift (fun y => SimplicialHomotopyGroup.mk ⟨SSet.const y, SSet.boundary.hom_ext₀⟩)
      fun y z e => by
        obtain ⟨r⟩ := (SimplicialHomotopyGroup.nonempty_relStruct₀_iff
          (⟨SSet.const z, SSet.boundary.hom_ext₀⟩ : K.PtSimplex 0 o)
          ⟨SSet.const y, SSet.boundary.hom_ext₀⟩).2
            ⟨SSet.yonedaEquiv.symm e.edge, fun j => by
              refine Fin.cases ?_ (fun i => ?_) j
              · simpa only [ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_true,
                  SSet.yonedaEquiv_symm_zero] using e.δ_zero_yonedaEquiv_symm
              · obtain rfl := Subsingleton.elim i (0 : Fin 1)
                simpa only [show (0 : Fin 1).succ = 1 from rfl, show (1 : Fin 2) ≠ 0 by decide,
                  ite_false, SSet.yonedaEquiv_symm_zero] using e.δ_one_yonedaEquiv_symm⟩
        exact (SimplicialHomotopyGroup.mk_eq_mk_of_relStruct r).symm
  let invFun : SimplicialHomotopyGroup K 0 o → SSet.π₀ K :=
    Quot.lift (fun p => SSet.π₀.mk (SSet.yonedaEquiv p.map)) fun p q hr => by
      obtain ⟨r⟩ := hr
      let e : K.Edge (SSet.yonedaEquiv q.map) (SSet.yonedaEquiv p.map) :=
        SSet.Edge.mk (SSet.yonedaEquiv r.map)
          (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]; exact congrArg SSet.yonedaEquiv r.δ_succ_map)
          (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]; exact congrArg SSet.yonedaEquiv r.δ_castSucc_map)
      exact (SSet.π₀.sound e).symm
  refine ⟨⟨toFun, invFun, fun a => ?_, fun c => ?_⟩, fun y => rfl⟩
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective a
    change SSet.π₀.mk (SSet.yonedaEquiv (SSet.const y)) = SSet.π₀.mk y
    rw [SSet.yonedaEquiv_const]
  · obtain ⟨p, rfl⟩ := SimplicialHomotopyGroup.mk_surjective c
    change SimplicialHomotopyGroup.mk ⟨SSet.const (SSet.yonedaEquiv p.map), SSet.boundary.hom_ext₀⟩ =
      SimplicialHomotopyGroup.mk p
    congr 1
    ext : 1
    exact (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply SSet.yonedaEquiv p.map)

private theorem simplicialHomotopyGroup_map_congr {K L : SSet.{u}} {n : ℕ}
    {f g : K ⟶ L} (hfg : f = g) {a : K _⦋0⦌} {b : L _⦋0⦌}
    (hf : f.app (op ⦋0⦌) a = b) (hg : g.app (op ⦋0⦌) a = b)
    (x : SimplicialHomotopyGroup K n a) :
    SimplicialHomotopyGroup.map f b hf x = SimplicialHomotopyGroup.map g b hg x := by
  subst hfg
  rfl

private theorem simplicialGeometricWeakEquivalences_toSSet_map_of_quasiIso
    {A B : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ B)
    [QuasiIso ((normalizedMooreComplex AddCommGrpCat.{u}).map f)] :
    simplicialGeometricWeakEquivalences (SimplicialAbelian.toSSet.map f) := by
  let _ (X : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) := homotopyAddCommGroup X n
  have : (SimplicialAbelian.toSSet.obj A).KanComplex := kanComplex_of_iso_forget (Iso.refl _)
  have : (SimplicialAbelian.toSSet.obj B).KanComplex := kanComplex_of_iso_forget (Iso.refl _)
  have hzero (n : ℕ) : Function.Bijective (SimplicialHomotopyGroup.map (n := n)
      (x := (0 : A _⦋0⦌)) (SimplicialAbelian.toSSet.map f) (0 : B _⦋0⦌)
      (map_zero (f.app (op ⦋0⦌)).hom)) := by
    have hcomp : (homotopyGroupEquivHomology B n) ∘
        SimplicialHomotopyGroup.map (n := n) (x := (0 : A _⦋0⦌))
          (SimplicialAbelian.toSSet.map f) (0 : B _⦋0⦌) (map_zero (f.app (op ⦋0⦌)).hom) =
        HomologicalComplex.homologyMap ((normalizedMooreComplex AddCommGrpCat.{u}).map f) n ∘
          (homotopyGroupEquivHomology A n) :=
      funext (homotopyGroupEquivHomology_naturality f n)
    have hH : Function.Bijective
        (HomologicalComplex.homologyMap ((normalizedMooreComplex AddCommGrpCat.{u}).map f) n) :=
      (ConcreteCategory.isIso_iff_bijective _).1
        ((quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance)
    exact ((homotopyGroupEquivHomology B n).bijective.of_comp_iff' _).1
      (hcomp.symm ▸ hH.comp (homotopyGroupEquivHomology A n).bijective)
  refine simplicialGeometricWeakEquivalences_of_bijective_homotopyGroups
    (SimplicialAbelian.toSSet.map f) ?_ fun (x : A _⦋0⦌) n => ?_
  · obtain ⟨eA, heA⟩ := piZero_equiv_homotopyGroupZero (K := SimplicialAbelian.toSSet.obj A) (0 : A _⦋0⦌)
    obtain ⟨eB, heB⟩ := piZero_equiv_homotopyGroupZero (K := SimplicialAbelian.toSSet.obj B) (0 : B _⦋0⦌)
    have hnat : eB ∘ SSet.mapπ₀ (SimplicialAbelian.toSSet.map f) =
        SimplicialHomotopyGroup.map (n := 0) (x := (0 : A _⦋0⦌))
          (SimplicialAbelian.toSSet.map f) (0 : B _⦋0⦌) (map_zero (f.app (op ⦋0⦌)).hom) ∘ eA := by
      funext c
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
      simp only [Function.comp_apply, SSet.mapπ₀_mk, heA, heB, SimplicialHomotopyGroup.map_mk]
      congr 1
      ext : 1
      exact (SSet.const_comp y (SimplicialAbelian.toSSet.map f)).symm
    exact (eB.bijective.of_comp_iff' _).1 (hnat.symm ▸ (hzero 0).comp eA.bijective)
  · have hbij_iso {K L : SSet.{u}} (e : K ≅ L) {a : K _⦋0⦌} {b : L _⦋0⦌} (h : e.hom.app _ a = b) :
        Function.Bijective (SimplicialHomotopyGroup.map (n := n + 1) (x := a) e.hom b h) := by
      have h' : e.inv.app (op ⦋0⦌) b = a := by
        rw [← h, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, e.hom_inv_id]; rfl
      refine Function.bijective_iff_has_inverse.2 ⟨SimplicialHomotopyGroup.map e.inv a h',
        fun g => ?_, fun g => ?_⟩
      · rw [← SimplicialHomotopyGroup.map_comp]
        exact (simplicialHomotopyGroup_map_congr e.hom_inv_id _ rfl g).trans
          (SimplicialHomotopyGroup.map_id g)
      · rw [← SimplicialHomotopyGroup.map_comp]
        exact (simplicialHomotopyGroup_map_congr e.inv_hom_id _ rfl g).trans
          (SimplicialHomotopyGroup.map_id g)
    have htA := hbij_iso (translateIso A x) (translateIso_hom_app_zero A x)
    have htB := hbij_iso (translateIso B (f.app (op ⦋0⦌) x))
      (translateIso_hom_app_zero B (f.app (op ⦋0⦌) x))
    have hsq : SimplicialHomotopyGroup.map (n := n + 1) (x := x)
          (SimplicialAbelian.toSSet.map f) _ rfl ∘
          SimplicialHomotopyGroup.map (translateIso A x).hom x (translateIso_hom_app_zero A x) =
        SimplicialHomotopyGroup.map (translateIso B (f.app (op ⦋0⦌) x)).hom _
          (translateIso_hom_app_zero B (f.app (op ⦋0⦌) x)) ∘
          SimplicialHomotopyGroup.map (n := n + 1) (x := (0 : A _⦋0⦌))
            (SimplicialAbelian.toSSet.map f) (0 : B _⦋0⦌) (map_zero (f.app (op ⦋0⦌)).hom) := by
      funext g
      simp only [Function.comp_apply, ← SimplicialHomotopyGroup.map_comp]
      exact simplicialHomotopyGroup_map_congr (translateIso_naturality f x) _ _ g
    exact (Function.Bijective.of_comp_iff _ htA).1 (hsq.symm ▸ htB.comp (hzero (n + 1)))

/-- A quasi-isomorphism of chain complexes of `ℤ`-modules induces a geometric weak equivalence on
the simplicial sets of normalized families. -/
private theorem simplicialGeometricWeakEquivalences_normalizedFamiliesFunctor_map
    {M N : ChainComplex (ModuleCat.{u} ℤ) ℤ} (φ : M ⟶ N) [QuasiIso φ] :
    simplicialGeometricWeakEquivalences ((normalizedFamiliesFunctor ℤ).map φ) := by
  obtain ⟨S, iM, hM⟩ := exists_isTruncation M
  obtain ⟨T, iN, hN⟩ := exists_isTruncation N
  obtain ⟨t, ht⟩ := hM.exists_map hN φ
  have : QuasiIso t := quasiIso_of_isTruncation hM hN φ t ht
  let u := DoldKan.normalizedMooreComplexΓ₀Iso AddCommGrpCat.{u}
  have : QuasiIso ((normalizedMooreComplex AddCommGrpCat.{u}).map (Γ₀.map t)) := by
    have : IsIso (u.hom.app S) := (u.app S).isIso_hom
    have : IsIso (u.hom.app T) := (u.app T).isIso_hom
    have : QuasiIso (u.hom.app S) := inferInstance
    have : QuasiIso (u.hom.app T) := inferInstance
    have hnat : t ≫ u.hom.app T =
        u.hom.app S ≫ (normalizedMooreComplex AddCommGrpCat.{u}).map (Γ₀.map t) :=
      u.hom.naturality t
    have : QuasiIso (u.hom.app S ≫ (normalizedMooreComplex AddCommGrpCat.{u}).map (Γ₀.map t)) := by
      rw [← hnat]; exact quasiIso_comp t (u.hom.app T)
    exact quasiIso_of_comp_left (u.hom.app S)
      ((normalizedMooreComplex AddCommGrpCat.{u}).map (Γ₀.map t))
  have hw := simplicialGeometricWeakEquivalences_toSSet_map_of_quasiIso (Γ₀.map t)
  have hnat : (gammaIso hM).hom ≫ (normalizedFamiliesFunctor ℤ).map φ =
      SimplicialAbelian.toSSet.map (Γ₀.map t) ≫ (gammaIso hN).hom :=
    normalizedFamilies_hom_ext fun _ y => (gammaEquiv_naturality hM hN φ t ht y).symm
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have : IsIso (gammaIso hM).hom := (gammaIso hM).isIso_hom
  have : IsIso (gammaIso hN).hom := (gammaIso hN).isIso_hom
  refine simplicialGeometricWeakEquivalences.of_precomp (gammaIso hM).hom _
    (simplicialGeometricWeakEquivalences.of_isIso (gammaIso hM).hom) ?_
  rw [hnat]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hw
    (simplicialGeometricWeakEquivalences.of_isIso (gammaIso hN).hom)

end NormalizedFamiliesWeakEquivalence

/-! ### Part 2: Postcomposition with a quasi-isomorphism out of a projective complex -/

section PostcompositionQuasiIso

variable {A : Type u} [Category.{v} A] [Abelian A]

private theorem quasiIso_ulift_map {M N : ChainComplex (ModuleCat.{v} ℤ) ℤ} (φ : M ⟶ N)
    [hφ : QuasiIso φ] :
    QuasiIso (((ModuleCat.uliftFunctor.{max u v, v} ℤ).mapHomologicalComplex _).map φ) := by
  obtain ⟨h₁, h₂⟩ := (quasiIso_iff_isBoundary φ).1 hφ
  rw [quasiIso_iff_isBoundary]
  refine ⟨fun i x hx hb => ?_, fun i y hy => ?_⟩
  · have hx' : IsCycle x.down := fun j => congrArg ULift.down (hx j)
    have hb' : IsBoundary (φ.f i x.down) := by
      obtain ⟨j, z, hz⟩ := hb
      exact ⟨j, z.down, congrArg ULift.down hz⟩
    obtain ⟨j, w, hw⟩ := h₁ i x.down hx' hb'
    exact ⟨j, ULift.up w, congrArg ULift.up hw⟩
  · have hy' : IsCycle y.down := fun j => congrArg ULift.down (hy j)
    obtain ⟨x, hx, hb⟩ := h₂ i y.down hy'
    refine ⟨ULift.up x, fun j => congrArg ULift.up (hx j), ?_⟩
    obtain ⟨j, w, hw⟩ := hb
    exact ⟨j, ULift.up w, congrArg ULift.up hw⟩

private theorem quasiIso_of_forget₂_addCommGrp {M N : ChainComplex (ModuleCat.{v} ℤ) ℤ}
    (ψ : M ⟶ N)
    [hθ : QuasiIso (((forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}).mapHomologicalComplex _).map ψ)] :
    QuasiIso ψ := by
  let F := forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}
  let C := (F.mapHomologicalComplex (.down ℤ)).obj M
  let C' := (F.mapHomologicalComplex (.down ℤ)).obj N
  let θ : C ⟶ C' := (F.mapHomologicalComplex (.down ℤ)).map ψ
  have hbij (p : ℤ) : Function.Bijective (HomologicalComplex.homologyMap θ p) :=
    (ConcreteCategory.isIso_iff_bijective _).1
      ((quasiIsoAt_iff_isIso_homologyMap θ p).1 (hθ.quasiIsoAt p))
  have hex_cyc (K : ChainComplex AddCommGrpCat.{v} ℤ) (p : ℤ) (x : K.X p)
      (hx : K.d p (p - 1) x = 0) : ∃ z : K.cycles p, K.iCycles p z = x :=
    (ShortComplex.ab_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (K.iCycles p) (K.d p (p - 1)) (by simp))
      (K.cyclesIsKernel p (p - 1) (by simp))) x hx
  have hπ_zero (K : ChainComplex AddCommGrpCat.{v} ℤ) (p : ℤ) (z : K.cycles p) :
      K.homologyπ p z = 0 ↔ ∃ w : K.X (p + 1), K.d (p + 1) p w = K.iCycles p z := by
    constructor
    · intro hz
      obtain ⟨w, hw⟩ := (ShortComplex.ab_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
        (ShortComplex.mk (K.toCycles (p + 1) p) (K.homologyπ p) (by simp))
        (K.homologyIsCokernel (p + 1) p (by simp))) z hz
      exact ⟨w, (ConcreteCategory.congr_hom (K.toCycles_i (p + 1) p) w).symm.trans
        (congrArg (K.iCycles p) hw)⟩
    · rintro ⟨w, hw⟩
      have hinj : Function.Injective (K.iCycles p) :=
        (AddCommGrpCat.mono_iff_injective _).1 inferInstance
      have htw : K.toCycles (p + 1) p w = z :=
        hinj ((ConcreteCategory.congr_hom (K.toCycles_i (p + 1) p) w).trans hw)
      rw [← htw]
      exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (p + 1) p) w
  have hi (p : ℤ) (z : C.cycles p) :
      C'.iCycles p (HomologicalComplex.cyclesMap θ p z) = ψ.f p (C.iCycles p z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i θ p) z
  have hπ (p : ℤ) (z : C.cycles p) :
      HomologicalComplex.homologyMap θ p (C.homologyπ p z) =
        C'.homologyπ p (HomologicalComplex.cyclesMap θ p z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality θ p) z
  rw [quasiIso_iff_isBoundary]
  refine ⟨fun p x hx hb => ?_, fun p y hy => ?_⟩
  · obtain ⟨z, hz⟩ := hex_cyc C p x (hx (p - 1))
    obtain ⟨w, hw⟩ := (isBoundary_iff (j := p + 1) (x := ψ.f p x) (by simp)).1 hb
    have h0 : HomologicalComplex.homologyMap θ p (C.homologyπ p z) = 0 := by
      rw [hπ, hπ_zero, hi, hz]
      exact ⟨w, hw⟩
    have hz0 : C.homologyπ p z = 0 := (hbij p).1 (h0.trans (map_zero _).symm)
    obtain ⟨w', hw'⟩ := (hπ_zero C p z).1 hz0
    exact ⟨p + 1, w', hw'.trans hz⟩
  · obtain ⟨z', hz'⟩ := hex_cyc C' p y (hy (p - 1))
    obtain ⟨a, ha⟩ := (hbij p).2 (C'.homologyπ p z')
    obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (C.homologyπ p)).1 inferInstance a
    refine ⟨C.iCycles p z, (isCycle_iff (j := p - 1) (x := C.iCycles p z) (by simp)).2
      (ConcreteCategory.congr_hom (C.iCycles_d p (p - 1)) z), ?_⟩
    have hdiff : C'.homologyπ p (HomologicalComplex.cyclesMap θ p z - z') = 0 := by
      rw [map_sub, ← hπ, ha, sub_self]
    obtain ⟨w, hw⟩ := (hπ_zero C' p _).1 hdiff
    rw [map_sub, hi, hz'] at hw
    exact ⟨p + 1, w, hw⟩

private theorem quasiIso_cyclePostcomp_projective
    {ChAll : ObjectProperty (ChainComplex A ℤ)}
    (X Y Z : ChAll.FullSubcategory)
    (hP : ∀ k, Projective (X.obj.X k)) (a : ℤ) (ha : ∀ k < a, IsZero (X.obj.X k))
    (u : Y ⟶ Z) [QuasiIso u.hom] :
    QuasiIso ((fullChainComplexDGCategory ChAll).ulift.cyclePostcomp X
      (u := DGCategory.liftEquiv (fullChainMapEquivZeroCycles u).1)
      (congrArg DGCategory.liftEquiv (fullChainMapEquivZeroCycles u).2)) := by
  have : ((ChainComplex.cochainComplexEquivalence A).functor.obj X.obj).IsKProjective :=
    isKProjective_cochainComplex_of_projective hP a ha
  let D := fullChainComplexDGCategory ChAll
  let c := fullChainMapEquivZeroCycles u
  let ψ : D.Map X Y ⟶ D.Map X Z := D.cyclePostcomp X c.2
  have hψ : QuasiIso ψ := by
    let e (p : ℤ) : ((D.Map X Y).X p : Type v) ≃+ MappingComplex.Family X.obj Y.obj p :=
      AddEquiv.refl _
    let e' (p : ℤ) : ((D.Map X Z).X p : Type v) ≃+ MappingComplex.Family X.obj Z.obj p :=
      AddEquiv.refl _
    let C : ChainComplex AddCommGrpCat.{v} ℤ :=
      ((forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}).mapHomologicalComplex _).obj (D.Map X Y)
    let C' : ChainComplex AddCommGrpCat.{v} ℤ :=
      ((forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}).mapHomologicalComplex _).obj (D.Map X Z)
    obtain ⟨θ, hθ, hθq⟩ := exists_quasiIso_family_postcomp (M := X.obj) (C := C) (C' := C')
      u.hom e e'
      (fun p x => MappingComplex.moduleComplex_d_apply (sub_add_cancel p 1) x)
      (fun p x => MappingComplex.moduleComplex_d_apply (sub_add_cancel p 1) x)
    have hEq : ((forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}).mapHomologicalComplex _).map ψ = θ := by
      refine HomologicalComplex.hom_ext _ _ fun p => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
        funext fun n => ?_)
      refine Eq.trans ?_ (hθ p x n).symm
      exact MappingComplex.ofHom_compose u.hom x n
    have : QuasiIso (((forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}).mapHomologicalComplex _).map ψ) :=
      hEq.symm ▸ hθq
    exact quasiIso_of_forget₂_addCommGrp ψ
  have hlift : D.ulift.cyclePostcomp X
      (u := DGCategory.liftEquiv c.1) (congrArg DGCategory.liftEquiv c.2) =
      ((ModuleCat.uliftFunctor.{max u v, v} ℤ).mapHomologicalComplex _).map ψ := by
    ext p x
    rfl
  rw [hlift]
  exact quasiIso_ulift_map ψ

private theorem normalizedFamilies_zero_ext {M : ChainComplex (ModuleCat.{u} ℤ) ℤ}
    {s t : (normalizedFamilies M) _⦋0⦌}
    (h : s.1 0 (𝟙 ⦋0⦌) = t.1 0 (𝟙 ⦋0⦌)) : s = t := by
  refine Subtype.ext (funext₂ fun m α => ?_)
  cases m with
  | zero =>
    have hα : α = 𝟙 ⦋0⦌ := by ext i : 3; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [hα, h]
  | succ m =>
    have hnot : ¬ Function.Injective α.toOrderHom := fun hinj => by
      have : (0 : Fin (m + 2)) = 1 := hinj ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      exact Fin.zero_ne_one this
    exact (s.2.eq_zero α hnot).trans (t.2.eq_zero α hnot).symm

private theorem sigma_lift_eq {C : Type (max u v)} {D : DGCategory.{max u v, v} ℤ C}
    {X X' Y Y' : C} {f : (D.Map X Y).X 0} {g : (D.Map X' Y').X 0}
    (h : (⟨X, Y, f⟩ : Σ X Y, (D.Map X Y).X 0) = ⟨X', Y', g⟩) :
    (⟨X, Y, DGCategory.liftEquiv f⟩ : Σ X Y, (D.ulift.Map X Y).X 0) =
      ⟨X', Y', DGCategory.liftEquiv g⟩ := by
  cases h
  rfl

private theorem weakEquiv_enrichedHomPostcompose_of_eq
    {C : SmallSimplicialCategory.{u}} {A A' B B' D D' : C}
    (hA : A = A') (hB : B = B') (hD : D = D')
    (p : 𝟙_ SSet.{u} ⟶ (B ⟶[SSet.{u}] D))
    (p' : 𝟙_ SSet.{u} ⟶ (B' ⟶[SSet.{u}] D'))
    (hp : HEq p p')
    (h : simplicialGeometricWeakEquivalences (enrichedHomPostcompose A' p')) :
    simplicialGeometricWeakEquivalences (enrichedHomPostcompose A p) := by
  subst hA hB hD
  cases hp
  exact h

private theorem unitHomEquiv_symm_heq {X X' : SSet.{u}} (hX : X = X')
    (m : X _⦋0⦌) (m' : X' _⦋0⦌) (hm : HEq m m') :
    HEq (X.unitHomEquiv.symm m) (X'.unitHomEquiv.symm m') := by
  subst hX
  cases hm
  rfl

private theorem map_edge_of_bijective {X Y : SSet.{u}} (Φ : X ⟶ Y)
    (h0 : Function.Bijective (Φ.app (op ⦋0⦌))) (h1 : Function.Bijective (Φ.app (op ⦋1⦌)))
    {y z : Y _⦋0⦌} (E : Y.Edge y z) :
    ∃ (y₀ z₀ : X _⦋0⦌) (e₀ : X.Edge y₀ z₀),
      Φ.app (op ⦋0⦌) y₀ = y ∧ Φ.app (op ⦋0⦌) z₀ = z ∧ Φ.app (op ⦋1⦌) e₀.edge = E.edge := by
  obtain ⟨y₀, hy₀⟩ := h0.2 y
  obtain ⟨z₀, hz₀⟩ := h0.2 z
  obtain ⟨e₁, he₁⟩ := h1.2 E.edge
  have hsrc : X.δ 1 e₁ = y₀ := h0.1 <| by
    have hnat := NatTrans.naturality_apply Φ (SimplexCategory.δ (1 : Fin 2)).op e₁
    exact hnat.trans ((congrArg (Y.δ 1) he₁).trans (E.src_eq.trans hy₀.symm))
  have htgt : X.δ 0 e₁ = z₀ := h0.1 <| by
    have hnat := NatTrans.naturality_apply Φ (SimplexCategory.δ (0 : Fin 2)).op e₁
    exact hnat.trans ((congrArg (Y.δ 0) he₁).trans (E.tgt_eq.trans hz₀.symm))
  exact ⟨y₀, z₀, SSet.Edge.mk e₁ hsrc htgt, hy₀, hz₀, he₁⟩

private theorem isIso_map_postcompose_of_coherentNerve
    {C : SmallSimplicialCategory.{u}} [∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex]
    [(simplicialNerveFunctor.obj C).Quasicategory]
    {M : SSet.{u}} [M.Quasicategory] (Φ : simplicialNerveFunctor.obj C ⟶ M)
    (hΦ : SimplicialMap.IsFullyFaithful Φ)
    {x₀ y₀ z₀ : (simplicialNerveFunctor.obj C) _⦋0⦌} (e₀ : (simplicialNerveFunctor.obj C).Edge y₀ z₀)
    {x y z : M _⦋0⦌} (E : M.Edge y z)
    (hx : Φ.app (op ⦋0⦌) x₀ = x) (hy : Φ.app (op ⦋0⦌) y₀ = y) (hz : Φ.app (op ⦋0⦌) z₀ = z)
    (hE : Φ.app (op ⦋1⦌) e₀.edge = E.edge)
    (hweak : simplicialGeometricWeakEquivalences
      (enrichedHomPostcompose (coherentNerveVertexEquiv C x₀) (coherentNerveEdgePoint e₀))) :
    IsIso (toSimplicialGeometricHomotopyCategory.map (rightMappingSpacePostcompose x E)) := by
  have hkan_e0 : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x₀ e₀)) := by
    have : (LeanFormalizations.Quasicategories.rightMappingSpace x₀ y₀).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x₀ y₀
    have : (LeanFormalizations.Quasicategories.rightMappingSpace x₀ z₀).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x₀ z₀
    obtain ⟨H⟩ := CoherentNerve.nonempty_homotopy_homToMappingSpace_postcompose (C := C) x₀ e₀
    have : IsIso (toKanHomotopyCategory.map (homToMappingSpace x₀ y₀)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (hasSimplicialHomotopyInverse_homToMappingSpace x₀ y₀)
    have : IsIso (toKanHomotopyCategory.map (homToMappingSpace x₀ z₀)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (hasSimplicialHomotopyInverse_homToMappingSpace x₀ z₀)
    have : IsIso (toKanHomotopyCategory.map
        (enrichedHomPostcompose (coherentNerveVertexEquiv C x₀) (coherentNerveEdgePoint e₀))) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hweak
    have heq : toKanHomotopyCategory.map (homToMappingSpace x₀ y₀) ≫
        toKanHomotopyCategory.map (rightMappingSpacePostcompose x₀ e₀) =
      toKanHomotopyCategory.map
        (enrichedHomPostcompose (coherentNerveVertexEquiv C x₀) (coherentNerveEdgePoint e₀)) ≫
        toKanHomotopyCategory.map (homToMappingSpace x₀ z₀) := by
      rw [← toKanHomotopyCategory.map_comp, ← toKanHomotopyCategory.map_comp]
      exact (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨H⟩
    have : IsIso (toKanHomotopyCategory.map (homToMappingSpace x₀ y₀) ≫
        toKanHomotopyCategory.map (rightMappingSpacePostcompose x₀ e₀)) := by
      rw [heq]; infer_instance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (homToMappingSpace x₀ y₀)) _
  have hkan_E : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x E)) := by
    have htrans := (isIso_map_postcompose_iff hΦ x₀ e₀).1 hkan_e0
    have hEq : ∀ (x' y' z' : M _⦋0⦌) (hx' : x' = x) (hy' : y' = y) (hz' : z' = z)
        (E' : M.Edge y' z') (hE' : E'.edge = E.edge),
        IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x' E')) →
        IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x E)) := by
      rintro _ _ _ rfl rfl rfl E' hE' h
      rwa [SSet.Edge.ext hE'] at h
    exact hEq _ _ _ hx hy hz (e₀.map Φ) hE htrans
  exact Localization.inverts toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences _
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hkan_E)

private theorem isIso_map_postcompose_of_projective_quasiIso
    {ChAll : ObjectProperty (ChainComplex A ℤ)}
    (MAll : (fullChainComplexDGCategory ChAll).NerveModel)
    [MAll.toSSet.Quasicategory]
    {x y z : MAll.toSSet _⦋0⦌} (E : MAll.toSSet.Edge y z)
    (hP : ∀ k, Projective ((MAll.vertex x).obj.X k))
    (a : ℤ) (ha : ∀ k < a, IsZero ((MAll.vertex x).obj.X k))
    [QuasiIso (MAll.edgeEquivFullChainMap y z E).hom] :
    IsIso (toSimplicialGeometricHomotopyCategory.map (rightMappingSpacePostcompose x E)) := by
  let D := fullChainComplexDGCategory ChAll
  let D' := D.ulift
  let _ := D'.simplicialCategory
  let C : SmallSimplicialCategory.{max u v} := EnrichedCat.of SSet.{max u v} D'.CycleCategory
  have : ∀ a b : C, (a ⟶[SSet.{max u v}] b).KanComplex := D'.kanComplex_cycleCategory
  have : ((simplicialNerveFunctor).obj C).Quasicategory :=
    D'.cycleModel.quasicategory_simplicialNerve
  let Φ : (simplicialNerveFunctor).obj C ⟶ MAll.toSSet :=
    D'.cycleModel.comparison MAll.ulift
  have hΦ : SimplicialMap.IsFullyFaithful Φ :=
    isFullyFaithful_of_categoricalEquivalences
      (D'.cycleModel.categoricalEquivalences_comparison MAll.ulift)
  let u := MAll.edgeEquivFullChainMap y z E
  let c := fullChainMapEquivZeroCycles u
  let hu : (D'.Map (MAll.vertex y) (MAll.vertex z)).d 0 (-1) (DGCategory.liftEquiv c.1) = 0 :=
    congrArg DGCategory.liftEquiv c.2
  have hbij0 : Function.Bijective (Φ.app (op ⦋0⦌)) :=
    D'.cycleModel.comparison_bijective MAll.ulift (n := 0) (by lia)
  have hbij1 : Function.Bijective (Φ.app (op ⦋1⦌)) :=
    D'.cycleModel.comparison_bijective MAll.ulift (n := 1) (by lia)
  obtain ⟨x₀, hx₀⟩ := hbij0.2 x
  obtain ⟨y₀, z₀, e₀, hy₀, hz₀, he₁⟩ := map_edge_of_bijective Φ hbij0 hbij1 E
  have hx₀_vtx : coherentNerveVertexEquiv C x₀ = D'.cycleObj (MAll.vertex x) := by
    have h1 := coherentNerveVertexEquiv_eval (C := C) x₀
    have h2 := congrArg (fun t => (MAll.ulift.equiv 0 t).1.1 0) hx₀
    have h3 := congrArg (fun t => t.1.1 0) (D'.cycleModel.equiv_comparison MAll.ulift x₀)
    exact h1.trans (h3.symm.trans h2)
  have hy₀_vtx : coherentNerveVertexEquiv C y₀ = D'.cycleObj (MAll.vertex y) := by
    have h1 := coherentNerveVertexEquiv_eval (C := C) y₀
    have h2 := congrArg (fun t => (MAll.ulift.equiv 0 t).1.1 0) hy₀
    have h3 := congrArg (fun t => t.1.1 0) (D'.cycleModel.equiv_comparison MAll.ulift y₀)
    exact h1.trans (h3.symm.trans h2)
  have hz₀_vtx : coherentNerveVertexEquiv C z₀ = D'.cycleObj (MAll.vertex z) := by
    have h1 := coherentNerveVertexEquiv_eval (C := C) z₀
    have h2 := congrArg (fun t => (MAll.ulift.equiv 0 t).1.1 0) hz₀
    have h3 := congrArg (fun t => t.1.1 0) (D'.cycleModel.equiv_comparison MAll.ulift z₀)
    exact h1.trans (h3.symm.trans h2)
  have hE_edge : MAll.ulift.edge E.edge = ⟨MAll.vertex y, MAll.vertex z, DGCategory.liftEquiv c.1⟩ := by
    have h1 := MAll.edge_eq_cycle E
    rw [← NerveModel.fullChainMapEquivZeroCycles_edgeEquivFullChainMap E] at h1
    exact sigma_lift_eq h1
  refine isIso_map_postcompose_of_coherentNerve Φ hΦ e₀ E hx₀ hy₀ hz₀ he₁ ?_
  have hq : QuasiIso (D'.cyclePostcomp (MAll.vertex x) hu) :=
    quasiIso_cyclePostcomp_projective (MAll.vertex x) (MAll.vertex y) (MAll.vertex z) hP a ha u
  let f_hom : 𝟙_ SSet.{max u v} ⟶
      ((D'.cycleObj (MAll.vertex y) : C) ⟶[SSet.{max u v}] (D'.cycleObj (MAll.vertex z) : C)) :=
    eHomEquiv SSet.{max u v} (D'.cycleHom hu)
  have hpost_weak : simplicialGeometricWeakEquivalences
      (enrichedHomPostcompose (C := C) (D'.cycleObj (MAll.vertex x)) f_hom) := by
    have hwh : enrichedHomPostcompose (C := C) (D'.cycleObj (MAll.vertex x)) f_hom =
        eHomWhiskerLeft SSet.{max u v} (D'.cycleObj (MAll.vertex x)) (D'.cycleHom hu) :=
      (enrichedHomPostcompose_formula (C := C) (D'.cycleObj (MAll.vertex x)) f_hom).trans
        (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    rw [hwh, D'.eHomWhiskerLeft_cycleHom]
    exact simplicialGeometricWeakEquivalences_normalizedFamiliesFunctor_map _
  refine weakEquiv_enrichedHomPostcompose_of_eq hx₀_vtx hy₀_vtx hz₀_vtx
    (coherentNerveEdgePoint e₀) f_hom ?_ hpost_weak
  rw [coherentNerveEdgePoint_eq]
  have heHom_eq : f_hom =
      ((D'.cycleObj (MAll.vertex y) : C) ⟶[SSet.{max u v}]
        (D'.cycleObj (MAll.vertex z) : C)).unitHomEquiv.symm
        ((normalizedFamiliesUnit (DGCategory.liftEquiv c.1) hu).app (op ⦋0⦌) PUnit.unit) :=
    (D'.eHomEquiv_cycleHom hu).trans (Equiv.symm_apply_apply _ _).symm
  rw [heHom_eq]
  refine unitHomEquiv_symm_heq (by rw [hy₀_vtx, hz₀_vtx]; rfl) _ _ ?_
  have hY₀ : CoherentNerve.obj e₀.edge 0 = D'.cycleObj (MAll.vertex y) :=
    (congrArg (fun v => CoherentNerve.obj v 0) e₀.src_eq).trans
      ((coherentNerveVertexEquiv_eval (C := C) y₀).symm.trans hy₀_vtx)
  have hZ₀ : CoherentNerve.obj e₀.edge 1 = D'.cycleObj (MAll.vertex z) :=
    (congrArg (fun v => CoherentNerve.obj v 0) e₀.tgt_eq).trans
      ((coherentNerveVertexEquiv_eval (C := C) z₀).symm.trans hz₀_vtx)
  have hcmp : (MAll.ulift.equiv 1 E.edge).1 = (D'.cycleModel.coherentFamily e₀.edge).1 := by
    rw [← he₁]
    exact congrArg Subtype.val (D'.cycleModel.equiv_comparison MAll.ulift e₀.edge)
  have happ := D'.cycleModel.coherentFamily_apply e₀.edge (m := 0) hasEnds_edge
    (e := Fin.elim0) ⟨fun i => i.elim0, fun i => i.elim0, by simp⟩
  have hchain_heq : HEq (CoherentNerve.arrow e₀.edge 0 1 (by decide))
      ((normalizedFamiliesUnit (DGCategory.liftEquiv c.1) hu).app (op ⦋0⦌) PUnit.unit) := by
    have hpair : (⟨(D'.cycleModel.coherentFamily e₀.edge).1.1 0,
        (D'.cycleModel.coherentFamily e₀.edge).1.1 1,
        (D'.cycleModel.coherentFamily e₀.edge).1.2 {0, 1} hasEnds_edge⟩ :
          Σ X Y, (D'.Map X Y).X 0) =
        ⟨MAll.vertex y, MAll.vertex z, DGCategory.liftEquiv c.1⟩ := by
      have h1 : ∀ F G : D'.Family 1, F = G →
          (⟨F.1 0, F.1 1, F.2 {0, 1} hasEnds_edge⟩ : Σ X Y, (D'.Map X Y).X 0) =
          ⟨G.1 0, G.1 1, G.2 {0, 1} hasEnds_edge⟩ := by
        rintro _ _ rfl; rfl
      exact (h1 _ _ hcmp.symm).trans hE_edge
    have hzero_heq : ∀ (Y Z : C) (s : (normalizedFamilies (D'.Map Y Z)) _⦋0⦌)
        (t : (normalizedFamilies (D'.Map (MAll.vertex y) (MAll.vertex z))) _⦋0⦌),
        Y = D'.cycleObj (MAll.vertex y) → Z = D'.cycleObj (MAll.vertex z) →
        (⟨Y, Z, s.1 0 (𝟙 ⦋0⦌)⟩ : Σ X Y, (D'.Map X Y).X 0) =
          ⟨MAll.vertex y, MAll.vertex z, t.1 0 (𝟙 ⦋0⦌)⟩ → HEq s t := by
      rintro Y Z s t rfl rfl heq
      apply heq_of_eq
      apply normalizedFamilies_zero_ext
      simpa using heq
    refine hzero_heq (CoherentNerve.obj e₀.edge 0) (CoherentNerve.obj e₀.edge 1)
      (CoherentNerve.arrow e₀.edge 0 1 (by decide)) _ hY₀ hZ₀ ?_
    refine Eq.trans ?_ hpair
    congr 2
    rw [happ]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have hsig : Equiv.Perm.sign (default : Equiv.Perm (Fin 0)) = 1 := by
      rw [Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1, Equiv.Perm.sign_one]
    rw [hsig, Units.val_one, one_smul]
    have hmap := (CoherentNerve.map_app_eq_arrow (C := C) e₀.edge (i := 0) (j := 1) (by decide)
      (by decide) (flagSimplex (fun l : Fin 0 => ((default : Equiv.Perm (Fin 0)) l).elim0)
        (by decide) fun l => ((default : Equiv.Perm (Fin 0)) l).elim0)).trans
          (CoherentNerve.map_const_zero _ _)
    exact congrArg (fun s => s.1 0 (𝟙 ⦋0⦌)) hmap.symm
  have hce_heq : HEq (coherentNerveEdgeEquiv (coherentNerveVertexEquiv C y₀)
      (coherentNerveVertexEquiv C z₀) e₀.toCoherentNerveEdge)
      (CoherentNerve.arrow e₀.edge 0 1 (by decide)) := by
    have hce := coherentNerveEdgeEquiv_apply (C := C) e₀.toCoherentNerveEdge
    have hsrc_eq : SSet.yonedaEquiv e₀.toCoherentNerveEdge.val = e₀.edge :=
      Equiv.apply_symm_apply SSet.yonedaEquiv e₀.edge
    refine (heq_of_eq hce).trans ?_
    have h1 : ∀ (f : (Δ[1] : SSet.{max u v}) ⟶ simplicialNerveFunctor.obj C)
        (A B : C) (hA : (SSet.yonedaEquiv f).obj coherentIntervalSource = A)
        (hB : (SSet.yonedaEquiv f).obj coherentIntervalTarget = B),
        HEq (SSet.unitHomEquiv _ (coherentIntervalPathIso.hom ≫
          (SSet.yonedaEquiv f).map coherentIntervalSource coherentIntervalTarget ≫
            eqToHom (by rw [hA, hB])))
          (CoherentNerve.arrow (SSet.yonedaEquiv f) 0 1 (by decide)) := by
      intro f A B hA hB
      subst hA hB
      apply heq_of_eq
      simp only [eqToHom_refl, Category.comp_id]
      exact (CoherentNerve.map_app_eq_arrow (C := C) (SSet.yonedaEquiv f) (i := 0) (j := 1)
        (by decide) (by decide) ((coherentIntervalPathIso.hom).app (op ⦋0⦌) PUnit.unit)).trans
          (CoherentNerve.map_const_zero _ _)
    have h2 := h1 e₀.toCoherentNerveEdge.val (coherentNerveVertexEquiv C y₀)
      (coherentNerveVertexEquiv C z₀)
      ((coherentNerveEdge_source e₀.toCoherentNerveEdge.val).symm.trans e₀.toCoherentNerveEdge.2.1)
      ((coherentNerveEdge_target e₀.toCoherentNerveEdge.val).symm.trans e₀.toCoherentNerveEdge.2.2)
    refine h2.trans ?_
    rw [hsrc_eq]
  exact hce_heq.trans hchain_heq

end PostcompositionQuasiIso

/-! ### Part 3: K-injective precomposition and unit quasi-isomorphisms -/

section UnitQuasiIso

variable {A : Type u} [Category.{v} A] [Abelian A]

private theorem bijective_precomp_homotopyCategory_of_rlp
    {Z Q R : ChainComplex A ℤ} (f : Z ⟶ Q) [QuasiIso f]
    (hR : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : R ⟶ 0)) :
    Function.Bijective (fun φ : (HomotopyCategory.quotient A (.down ℤ)).obj Q ⟶
        (HomotopyCategory.quotient A (.down ℤ)).obj R =>
      (HomotopyCategory.quotient A (.down ℤ)).map f ≫ φ) := by
  have : ((ChainComplex.cochainComplexEquivalence A).functor.obj R).IsKInjective :=
    isKInjective_cochainComplex_of_rlp hR
  have : QuasiIso ((ChainComplex.cochainComplexEquivalence A).functor.map f) :=
    quasiIso_cochainComplex_map f
  constructor
  · intro φ₁ φ₂ h
    dsimp only at h
    obtain ⟨g₁, rfl⟩ := (HomotopyCategory.quotient A (.down ℤ)).map_surjective φ₁
    obtain ⟨g₂, rfl⟩ := (HomotopyCategory.quotient A (.down ℤ)).map_surjective φ₂
    rw [← Functor.map_comp, ← Functor.map_comp] at h
    have hH : Nonempty (Homotopy (f ≫ (g₁ - g₂)) 0) := by
      have H := HomotopyCategory.homotopyOfEq _ _ h
      refine ⟨(Homotopy.ofEq (Preadditive.comp_sub _ _ _)).trans
        ((Homotopy.equivSubZero (f := f ≫ g₁) (g := f ≫ g₂)).1 H)⟩
    obtain ⟨y, hy⟩ := (nonempty_homotopy_iff_exists_cochain _ _).1 hH
    rw [Functor.map_comp, CochainComplex.HomComplex.Cochain.ofHom_comp,
      Functor.map_zero, CochainComplex.HomComplex.Cochain.ofHom_zero, add_zero] at hy
    obtain ⟨z, hz⟩ := exists_δ_eq_of_precomp
      ((ChainComplex.cochainComplexEquivalence A).functor.map f) (m := -1) (n := 0) (n' := 1)
      (by simp) (by simp)
      (CochainComplex.HomComplex.Cochain.ofHom
        ((ChainComplex.cochainComplexEquivalence A).functor.map (g₁ - g₂))) (by simp) y hy.symm
    have h0 : Nonempty (Homotopy (g₁ - g₂) 0) :=
      (nonempty_homotopy_iff_exists_cochain _ _).2 ⟨z, by simp [hz]⟩
    exact HomotopyCategory.eq_of_homotopy g₁ g₂ ((Homotopy.equivSubZero (f := g₁) (g := g₂)).2 h0.some)
  · intro ψ
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient A (.down ℤ)).map_surjective ψ
    obtain ⟨h, ⟨H⟩⟩ := exists_homotopy_comp_of_isKInjective f g
    exact ⟨(HomotopyCategory.quotient A (.down ℤ)).map h,
      (Functor.map_comp _ _ _).symm.trans (HomotopyCategory.eq_of_homotopy _ _ H)⟩

private theorem exists_fibrant_replacement [IsGrothendieckAbelian.{w} A] (Z : ChainComplex A ℤ) :
    ∃ (Q' : ChainComplex A ℤ) (f : Z ⟶ Q'), QuasiIso f ∧
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : Q' ⟶ 0) := by
  obtain ⟨M, -, hw, hfib, -, -⟩ :=
    exists_injectiveModelStructure.{w} A (c := ComplexShape.down ℤ) fun j => ⟨j + 1, by simp⟩
  let _ : ModelCategory (ChainComplex A ℤ) := M
  let d := MorphismProperty.factorizationData
    (trivialCofibrations (ChainComplex A ℤ)) (fibrations (ChainComplex A ℤ)) (0 : Z ⟶ 0)
  have hi : QuasiIso d.i := by
    have h1 := ((mem_trivialCofibrations_iff d.i).1 d.hi).2
    have h2 : weakEquivalences (ChainComplex A ℤ) d.i := (weakEquivalence_iff d.i).1 h1
    exact (congrFun (congrFun (congrFun hw Z) d.Z) d.i).mp h2
  have hp : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : d.Z ⟶ 0) := by
    have h1 : fibrations (ChainComplex A ℤ) (0 : d.Z ⟶ 0) :=
      Subsingleton.elim d.p (0 : d.Z ⟶ 0) ▸ d.hp
    exact (congrFun (congrFun (congrFun hfib d.Z) 0) 0).mp h1
  exact ⟨d.Z, d.i, hi, hp⟩

private theorem exists_homotopyCategory_iso_of_quasiIso_fibrant
    {Z Q₁ Q₂ : ChainComplex A ℤ} (f₁ : Z ⟶ Q₁) (f₂ : Z ⟶ Q₂) [QuasiIso f₁] [QuasiIso f₂]
    (hQ₁ : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : Q₁ ⟶ 0))
    (hQ₂ : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : Q₂ ⟶ 0)) :
    Nonempty ((HomotopyCategory.quotient A (.down ℤ)).obj Q₁ ≅
      (HomotopyCategory.quotient A (.down ℤ)).obj Q₂) := by
  have b₁₁ := bijective_precomp_homotopyCategory_of_rlp f₁ hQ₁
  have b₁₂ := bijective_precomp_homotopyCategory_of_rlp f₁ hQ₂
  have b₂₁ := bijective_precomp_homotopyCategory_of_rlp f₂ hQ₁
  have b₂₂ := bijective_precomp_homotopyCategory_of_rlp f₂ hQ₂
  obtain ⟨g, hg⟩ := b₁₂.2 ((HomotopyCategory.quotient A (.down ℤ)).map f₂)
  obtain ⟨h, hh⟩ := b₂₁.2 ((HomotopyCategory.quotient A (.down ℤ)).map f₁)
  dsimp only at hg hh
  refine ⟨{
    hom := g
    inv := h
    hom_inv_id := b₁₁.1 (by dsimp only; rw [← Category.assoc, hg, hh, Category.comp_id])
    inv_hom_id := b₂₂.1 (by dsimp only; rw [← Category.assoc, hh, hg, Category.comp_id]) }⟩

end UnitQuasiIso

/-! ### Part 4: Helper lemmas and main theorem (Higher Algebra, Proposition 1.3.5.24) -/

section Main

private theorem homotopyHomMap_comp {X Y Z : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (f : X ⟶ Y) (g : Y ⟶ Z) (x y : X _⦋0⦌) :
    homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl =
      homotopyHomMap f (x := x) (y := y) rfl rfl ≫
        homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl := by
  apply (cancel_epi (rightMappingSpaceHomotopyIso x y).hom).1
  rw [← rightMappingSpaceHomotopyIso_naturality,
    ← rightMappingSpaceHomotopyIso_naturality_assoc,
    ← rightMappingSpaceHomotopyIso_naturality,
    ← Functor.map_comp_assoc,
    ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
  rfl

variable {A : Type u} [Category.{v} A] [Abelian A]

private theorem isFullyFaithful_of_induced
    {C C' : Type (max u v)} {D : DGCategory.{max u v, v} ℤ C}
    {f : C' → C} (hf : Function.Injective f)
    (M : D.NerveModel) (N : (D.induced f).NerveModel)
    (ι : N.toSSet ⟶ M.toSSet)
    (hι : ∀ (n : ℕ) (s : N.toSSet _⦋n⦌),
      (M.equiv n (ι.app (op ⦋n⦌) s)).1 = ofInduced (N.equiv n s).1) :
    SimplicialMap.IsFullyFaithful ι := by
  have := M.quasicategory
  have := N.quasicategory
  obtain ⟨j, hj, hj', hr⟩ := M.exists_mono_of_injective N hf
  have heq : ι = j := NerveModel.hom_ext fun n s => Subtype.ext ((hι n s).trans (hj' n s).symm)
  subst heq
  have hrange : SSet.Subcomplex.range ι = fullSubcategory M.toSSet (M.inRange f) := by
    ext ⟨⟨n⟩⟩ t
    refine (hr n t).trans ⟨fun H v => ?_, fun H i => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋n⦌ i :=
        ⟨v.toOrderHom 0, SimplexCategory.Hom.ext_zero_left _ _ rfl⟩
      exact (congrArg (· ∈ Set.range f) (M.vertex_map_const t i)).mpr (H i)
    · exact (congrArg (· ∈ Set.range f) (M.vertex_map_const t i)).mp
        (H (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
  have : Mono ι := hj
  have h1 : SimplicialMap.IsFullyFaithful (SSet.Subcomplex.toRange ι) :=
    isFullyFaithful_of_categoricalEquivalences
      (MorphismProperty.of_isIso _ (SSet.Subcomplex.toRange ι))
  have h2 : SimplicialMap.IsFullyFaithful (SSet.Subcomplex.range ι).ι :=
    hrange ▸ isFullyFaithful_fullSubcategory_ι (M.inRange f)
  simpa only [SSet.Subcomplex.toRange_ι] using
    HigherToposTheory.AccessibleLocalization.isFullyFaithful_comp h1 h2

private theorem isFullyFaithful_minus_incl
    {ChAll : ObjectProperty (ChainComplex A ℤ)} (hChAll : ∀ K, ChAll K)
    (MMinus : (fullChainComplexDGCategory
      (Homology.boundedBelow (isProjective A).FullSubcategory)).NerveModel)
    (MAll : (fullChainComplexDGCategory ChAll).NerveModel)
    (i : MMinus.toSSet ⟶ MAll.toSSet)
    (hi : ∀ (n : ℕ) (s : MMinus.toSSet _⦋n⦌),
      (MAll.equiv n (i.app (.op ⦋n⦌) s)).1 =
        ⟨fun k => ⟨((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj
            ((MMinus.equiv n s).1.1 k).obj, hChAll _⟩,
          fun I _ _ _ h k => ((MMinus.equiv n s).1.2 I h k).hom⟩) :
    SimplicialMap.IsFullyFaithful i := by
  let incl := (isProjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)
  let DAll := fullChainComplexDGCategory ChAll
  let fMinus : (Homology.boundedBelow (isProjective A).FullSubcategory).FullSubcategory →
      ChAll.FullSubcategory := fun K => ⟨incl.obj K.obj, hChAll _⟩
  have hfMinus : Function.Injective fMinus := by
    intro X Y h
    apply ObjectProperty.FullSubcategory.ext
    have h' : incl.obj X.obj = incl.obj Y.obj := congrArg (fun K : ChAll.FullSubcategory => K.obj) h
    have hX : X.obj.X = Y.obj.X := funext fun k =>
      ObjectProperty.FullSubcategory.ext (congrArg (fun K : ChainComplex A ℤ => K.X k) h')
    refine HomologicalComplex.ext hX fun k l _ => ObjectProperty.hom_ext _ ?_
    have he (U V : ChainComplex A ℤ) (e : U = V) :
        U.d k l ≫ eqToHom (congrArg (fun T : ChainComplex A ℤ => T.X l) e) =
          eqToHom (congrArg (fun T : ChainComplex A ℤ => T.X k) e) ≫ V.d k l := by
      subst e; simp
    have h'' := he _ _ h'
    change (X.obj.d k l).hom ≫ (eqToHom (congrFun hX l)).hom =
      (eqToHom (congrFun hX k)).hom ≫ (Y.obj.d k l).hom
    rw [ObjectProperty.eqToHom_hom, ObjectProperty.eqToHom_hom]
    exact h''
  let famEquiv (n : ℕ) : (fullChainComplexDGCategory
      (Homology.boundedBelow (isProjective A).FullSubcategory)).Family n ≃
      (DAll.induced fMinus).Family n :=
    { toFun := fun x => ⟨x.1, fun I _ _ _ h k => (x.2 I h k).hom⟩
      invFun := fun x => ⟨x.1, fun I _ _ _ h k => ObjectProperty.homMk (x.2 I h k)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hcoh_iff {n : ℕ} (x : (fullChainComplexDGCategory
      (Homology.boundedBelow (isProjective A).FullSubcategory)).Family n) :
      (DAll.induced fMinus).IsCoherent (famEquiv n x) ↔
        (fullChainComplexDGCategory _).IsCoherent x := by
    change DAll.IsCoherent (ofInduced (famEquiv n x)) ↔ _
    rw [isCoherent_fullChainComplexDGCategory_iff, isCoherent_fullChainComplexDGCategory_iff]
    refine forall₅_congr fun I a b m h => forall_congr' fun k => ?_
    have hxiso (K : ChainComplex (isProjective A).FullSubcategory ℤ) {p q : ℤ} (hpq : p = q) :
        (K.XIsoOfEq hpq).hom.hom = ((incl.obj K).XIsoOfEq hpq).hom := by
      subst hpq; rfl
    have hdiff : ((MappingComplex.differential (sub_add_cancel m 1) (x.2 I h) k)).hom =
        MappingComplex.differential (sub_add_cancel m 1) ((ofInduced (famEquiv n x)).2 I h) k := by
      simp only [MappingComplex.differential, MappingComplex.entry]
      change ((x.2 I h k).hom ≫ ((x.1 b).obj.d (k + m) (k + (m - 1))).hom) -
          (m.negOnePow : ℤ) • (((x.1 a).obj.d k (k - 1)).hom ≫ (x.2 I h (k - 1)).hom ≫
            ((x.1 b).obj.XIsoOfEq _).hom.hom) = _
      rw [hxiso]
      rfl
    have hsum : (∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #(I.filter (i.1 < ·)) •
          ((x.2 (I.erase i) (by grind : HasEnds _ a b (m - 1)) :
              MappingComplex.Family (x.1 a).obj (x.1 b).obj (m - 1)) k -
            MappingComplex.compose (h.degree_add (i := i.1) (by grind))
              (x.2 (I.filter (i.1 ≤ ·)) (by grind : HasEnds _ i b _))
              (x.2 (I.filter (· ≤ i.1)) (by grind : HasEnds _ a i _)) k)).hom =
        ∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #(I.filter (i.1 < ·)) •
          (((ofInduced (famEquiv n x)).2 (I.erase i) (by grind : HasEnds _ a b (m - 1)) :
              MappingComplex.Family (incl.obj (x.1 a).obj) (incl.obj (x.1 b).obj) (m - 1)) k -
            MappingComplex.compose (h.degree_add (i := i.1) (by grind))
              ((ofInduced (famEquiv n x)).2 (I.filter (i.1 ≤ ·)) (by grind : HasEnds _ i b _))
              ((ofInduced (famEquiv n x)).2 (I.filter (· ≤ i.1)) (by grind : HasEnds _ a i _)) k) := by
      change ((isProjective A).ι.map _) = _
      rw [Functor.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Functor.map_zsmul, Functor.map_sub]
      congr 2
      simp only [MappingComplex.compose, MappingComplex.entry]
      change ((x.2 _ _ k).hom ≫ (x.2 _ _ _).hom ≫ ((x.1 b).obj.XIsoOfEq _).hom.hom) = _
      rw [hxiso]
      rfl
    constructor
    · intro H
      apply ObjectProperty.hom_ext
      exact hdiff.trans (H.trans hsum.symm)
    · intro H
      exact hdiff.symm.trans ((congrArg InducedCategory.Hom.hom H).trans hsum)
  let MMinusInd : (DAll.induced fMinus).NerveModel :=
    { toSSet := MMinus.toSSet
      equiv := fun n => (MMinus.equiv n).trans ((famEquiv n).subtypeEquiv fun x => (hcoh_iff x).symm)
      equiv_map := fun m n α s => by
        have hpb : (DAll.induced fMinus).pullback α.toOrderHom (famEquiv n (MMinus.equiv n s).1) =
            famEquiv m ((fullChainComplexDGCategory _).pullback α.toOrderHom (MMinus.equiv n s).1) := by
          apply ofInduced_injective hfMinus
          rw [ofInduced_pullback, pullback_fullChainComplexDGCategory,
            pullback_fullChainComplexDGCategory]
          refine Sigma.ext rfl (heq_of_eq ?_)
          funext J a b q h
          let toA (f : MappingComplex.Family
              ((MMinus.equiv n s).1.1 (α.toOrderHom a)).obj
              ((MMinus.equiv n s).1.1 (α.toOrderHom b)).obj q) :
              MappingComplex.Family
                (incl.obj ((MMinus.equiv n s).1.1 (α.toOrderHom a)).obj)
                (incl.obj ((MMinus.equiv n s).1.1 (α.toOrderHom b)).obj) q :=
            fun k => (f k).hom
          dsimp only [ofInduced, famEquiv, Equiv.coe_fn_mk]
          by_cases hα : Set.InjOn α.toOrderHom J
          · refine (dite_eq_left_of_eq_true (eq_true hα)).trans ?_
            refine Eq.trans ?_
              (congrArg toA (dite_eq_left_of_eq_true (eq_true hα)).symm)
            rfl
          · refine (dite_eq_right_of_eq_false (eq_false hα)).trans ?_
            refine Eq.trans ?_
              (congrArg toA (dite_eq_right_of_eq_false (eq_false hα)).symm)
            by_cases hJ : #J = 2 ∧ α.toOrderHom a = α.toOrderHom b
            · refine (dite_eq_left_of_eq_true (eq_true hJ)).trans ?_
              refine Eq.trans ?_
                (congrArg toA (dite_eq_left_of_eq_true (eq_true hJ)).symm)
              funext k
              exact (ObjectProperty.eqToHom_hom _).symm
            · refine (dite_eq_right_of_eq_false (eq_false hJ)).trans ?_
              refine Eq.trans ?_
                (congrArg toA (dite_eq_right_of_eq_false (eq_false hJ)).symm)
              rfl
        change famEquiv m (MMinus.equiv m (MMinus.toSSet.map α.op s)).1 =
          (DAll.induced fMinus).pullback α.toOrderHom (famEquiv n (MMinus.equiv n s).1)
        rw [hpb, ← MMinus.equiv_map m n α s] }
  exact isFullyFaithful_of_induced hfMinus MAll MMinusInd i fun n s => hi n s

private theorem unit_quasiIso [IsGrothendieckAbelian.{w} A]
    {ChAll : ObjectProperty (ChainComplex A ℤ)}
    (MAll : (fullChainComplexDGCategory ChAll).NerveModel)
    (MFib : (fullChainComplexDGCategory (fun Q : ChainComplex A ℤ =>
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : Q ⟶ 0))).NerveModel)
    (j : MFib.toSSet ⟶ MAll.toSSet)
    (L : MAll.toSSet ⟶ MFib.toSSet)
    (hj_ff : SimplicialMap.IsFullyFaithful j)
    (hj_vtx : ∀ y : MFib.toSSet _⦋0⦌, (MAll.vertex (j.app (.op ⦋0⦌) y)).obj = (MFib.vertex y).obj)
    (η : AdjunctionUnitTransformation L j)
    (hη : letI := MAll.quasicategory; η.IsUnit)
    (z : MAll.toSSet _⦋0⦌) :
    QuasiIso (MAll.edgeEquivFullChainMap z ((L ≫ j).app (.op ⦋0⦌) z) (η.component z)).hom := by
  have : MAll.toSSet.Quasicategory := MAll.quasicategory
  have : MFib.toSSet.Quasicategory := MFib.quasicategory
  have : MAll.toSSet.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : MFib.toSSet.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let Fibrant : ObjectProperty (ChainComplex A ℤ) := fun Q =>
    (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp (0 : Q ⟶ 0)
  obtain ⟨GAll, hGAll_full, hGAll_faith, -, hGAll_obj, -, hGAll_map⟩ :=
    MAll.exists_functor_homotopyCategory_of_chainComplexes
  let Z : ChainComplex A ℤ := (MAll.vertex z).obj
  let Q : ChainComplex A ℤ := (MAll.vertex ((L ≫ j).app (.op ⦋0⦌) z)).obj
  let u : Z ⟶ Q := (MAll.edgeEquivFullChainMap z ((L ≫ j).app (.op ⦋0⦌) z) (η.component z)).hom
  have hQ : Fibrant Q := by
    have : Q = (MFib.vertex (L.app (.op ⦋0⦌) z)).obj := hj_vtx (L.app (.op ⦋0⦌) z)
    rw [this]
    exact (MFib.vertex (L.app (.op ⦋0⦌) z)).property
  have hu_bij {R : ChainComplex A ℤ} (hR : Fibrant R) :
      Function.Bijective (fun φ : (HomotopyCategory.quotient A (.down ℤ)).obj Q ⟶
          (HomotopyCategory.quotient A (.down ℤ)).obj R =>
        (HomotopyCategory.quotient A (.down ℤ)).map u ≫ φ) := by
    obtain ⟨y, hy⟩ := MFib.vertex_bijective.2 ⟨R, hR⟩
    have hjy : (MAll.vertex (j.app (.op ⦋0⦌) y)).obj = R :=
      (hj_vtx y).trans (congrArg (fun K : Fibrant.FullSubcategory => K.obj) hy)
    have hcomp_iso : IsIso (toKanHomotopyCategory.map
        (rightMappingSpacePostcompose (SSet.opObjEquiv.symm (j.app (.op ⦋0⦌) y))
          (opEdge (η.component z)))) := by
      have hunit := hη z y
      have hj_op : SimplicialMap.IsFullyFaithful (SSet.opFunctor.map j) :=
        HigherToposTheory.SimplicialMap.isFullyFaithful_op hj_ff
      have : (LeanFormalizations.Quasicategories.rightMappingSpace
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm (L.app (.op ⦋0⦌) z))).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      have : (LeanFormalizations.Quasicategories.rightMappingSpace
          ((SSet.opFunctor.map j).app (.op ⦋0⦌) (SSet.opObjEquiv.symm y))
          ((SSet.opFunctor.map j).app (.op ⦋0⦌) (SSet.opObjEquiv.symm (L.app (.op ⦋0⦌) z)))).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      let f1 := LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (SSet.opFunctor.map j) (SSet.opObjEquiv.symm y)
        (SSet.opObjEquiv.symm (L.app (.op ⦋0⦌) z))
      let f2 := rightMappingSpacePostcompose
        (SSet.opObjEquiv.symm (j.app (.op ⦋0⦌) y)) (opEdge (η.component z))
      have : IsIso (toKanHomotopyCategory.map f1) :=
        (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
          ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
            (SSet.opFunctor.map j)).1 hj_op _ _)
      have hunit_eq : η.mappingSpaceComparison z y = f1 ≫ f2 := rfl
      have : IsIso (toKanHomotopyCategory.map f1 ≫ toKanHomotopyCategory.map f2) :=
        (toKanHomotopyCategory.map_comp f1 f2).symm ▸ (hunit_eq ▸ hunit)
      exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f1) (toKanHomotopyCategory.map f2)
    have hcoloc : IsColocalizing (fun X => X = SSet.HomotopyCategory.mk
        (SSet.opObjEquiv.symm (j.app (.op ⦋0⦌) y))) (opEdge (η.component z)) := by
      rw [isColocalizing_iff]
      rintro w hw
      have hw' : w = SSet.opObjEquiv.symm (j.app (.op ⦋0⦌) y) :=
        congrArg SSet.HomotopyCategory.objEquiv hw
      subst hw'
      exact hcomp_iso
    have hbij_op := hcoloc.bijective_comp_homMk
      (z := SSet.opObjEquiv.symm (j.app (.op ⦋0⦌) y)) rfl
    have hbij_all : Function.Bijective (fun φ : SSet.HomotopyCategory.mk ((L ≫ j).app (.op ⦋0⦌) z) ⟶
          SSet.HomotopyCategory.mk (j.app (.op ⦋0⦌) y) =>
        SSet.HomotopyCategory.homMk (η.component z) ≫ φ) := by
      have heq : (HigherToposTheory.ToposShape.opHomEquiv z (j.app (.op ⦋0⦌) y)) ∘
          (fun φ : SSet.HomotopyCategory.mk ((L ≫ j).app (.op ⦋0⦌) z) ⟶
              SSet.HomotopyCategory.mk (j.app (.op ⦋0⦌) y) =>
            SSet.HomotopyCategory.homMk (η.component z) ≫ φ) =
          (fun g => g ≫ SSet.HomotopyCategory.homMk (opEdge (η.component z))) ∘
          (HigherToposTheory.ToposShape.opHomEquiv ((L ≫ j).app (.op ⦋0⦌) z)
            (j.app (.op ⦋0⦌) y)) := by
        funext φ
        simp only [Function.comp_apply, HigherToposTheory.ToposShape.opHomEquiv_comp,
          HigherToposTheory.ToposShape.opHomEquiv_homMk]
      exact ((HigherToposTheory.ToposShape.opHomEquiv z (j.app (.op ⦋0⦌) y)).bijective.of_comp_iff'
        _).1 (heq.symm ▸ hbij_op.comp
          (HigherToposTheory.ToposShape.opHomEquiv ((L ≫ j).app (.op ⦋0⦌) z)
            (j.app (.op ⦋0⦌) y)).bijective)
    let e₁ : GAll.obj (SSet.HomotopyCategory.mk z) ≅
        (HomotopyCategory.quotient A (.down ℤ)).obj Z := eqToIso (hGAll_obj z)
    let e₂ : GAll.obj (SSet.HomotopyCategory.mk ((L ≫ j).app (.op ⦋0⦌) z)) ≅
        (HomotopyCategory.quotient A (.down ℤ)).obj Q := eqToIso (hGAll_obj _)
    let e₃ : GAll.obj (SSet.HomotopyCategory.mk (j.app (.op ⦋0⦌) y)) ≅
        (HomotopyCategory.quotient A (.down ℤ)).obj R := eqToIso ((hGAll_obj _).trans (by rw [hjy]))
    have hGAll_u : e₁.inv ≫ GAll.map (SSet.HomotopyCategory.homMk (η.component z)) ≫ e₂.hom =
        (HomotopyCategory.quotient A (.down ℤ)).map u := by
      obtain ⟨_, _, hm⟩ := (Arrow.mk_eq_mk_iff _ _).1 (hGAll_map _ _ (η.component z))
      simpa [e₁, e₂, u] using congrArg (fun f => e₁.inv ≫ f ≫ e₂.hom) hm
    have hG1 : Function.Bijective (GAll.map (X := SSet.HomotopyCategory.mk ((L ≫ j).app (.op ⦋0⦌) z))
        (Y := SSet.HomotopyCategory.mk (j.app (.op ⦋0⦌) y))) :=
      ⟨fun _ _ h => GAll.map_injective h, fun f => GAll.map_surjective f⟩
    have hG2 : Function.Bijective (GAll.map (X := SSet.HomotopyCategory.mk z)
        (Y := SSet.HomotopyCategory.mk (j.app (.op ⦋0⦌) y))) :=
      ⟨fun _ _ h => GAll.map_injective h, fun f => GAll.map_surjective f⟩
    have hbij_G : Function.Bijective (fun φ : GAll.obj (SSet.HomotopyCategory.mk ((L ≫ j).app (.op ⦋0⦌) z)) ⟶
          GAll.obj (SSet.HomotopyCategory.mk (j.app (.op ⦋0⦌) y)) =>
        GAll.map (SSet.HomotopyCategory.homMk (η.component z)) ≫ φ) := by
      have heqG : (fun φ => GAll.map (SSet.HomotopyCategory.homMk (η.component z)) ≫ φ) ∘
          GAll.map (X := SSet.HomotopyCategory.mk ((L ≫ j).app (.op ⦋0⦌) z))
            (Y := SSet.HomotopyCategory.mk (j.app (.op ⦋0⦌) y)) =
          GAll.map ∘ (fun φ => SSet.HomotopyCategory.homMk (η.component z) ≫ φ) := by
        funext φ; simp only [Function.comp_apply, GAll.map_comp]
      exact (Function.Bijective.of_comp_iff _ hG1).1 (heqG.symm ▸ hG2.comp hbij_all)
    let c1 := Iso.homCongr e₂.symm e₃.symm
    let c2 := Iso.homCongr e₁ e₃
    have htr : (fun φ => (HomotopyCategory.quotient A (.down ℤ)).map u ≫ φ) =
        c2 ∘ (fun φ => GAll.map (SSet.HomotopyCategory.homMk (η.component z)) ≫ φ) ∘ c1 := by
      funext φ
      simp [c1, c2, ← hGAll_u, Category.assoc]
    rw [htr]
    exact c2.bijective.comp (hbij_G.comp c1.bijective)
  obtain ⟨Q', f, hf_qiso, hQ'⟩ := exists_fibrant_replacement.{w} Z
  have bfQ := bijective_precomp_homotopyCategory_of_rlp f hQ
  have bfQ' := bijective_precomp_homotopyCategory_of_rlp f hQ'
  obtain ⟨g, hg⟩ := (hu_bij hQ').2 ((HomotopyCategory.quotient A (.down ℤ)).map f)
  obtain ⟨h, hh⟩ := bfQ.2 ((HomotopyCategory.quotient A (.down ℤ)).map u)
  dsimp only at hg hh
  have hgh : g ≫ h = 𝟙 _ := (hu_bij hQ).1 (by dsimp only; rw [← Category.assoc, hg, hh, Category.comp_id])
  have hhg : h ≫ g = 𝟙 _ := bfQ'.1 (by dsimp only; rw [← Category.assoc, hh, hg, Category.comp_id])
  obtain ⟨g', rfl⟩ := (HomotopyCategory.quotient A (.down ℤ)).map_surjective g
  have : IsIso ((HomotopyCategory.quotient A (.down ℤ)).map g') := ⟨h, hgh, hhg⟩
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let Hk := HomotopyCategory.homologyFunctor A (.down ℤ) k
  let ιk := HomotopyCategory.homologyFunctorFactors A (.down ℤ) k
  have hnat (X Y : ChainComplex A ℤ) (α : X ⟶ Y) :
      HomologicalComplex.homologyMap α k =
        ιk.inv.app X ≫ Hk.map ((HomotopyCategory.quotient A (.down ℤ)).map α) ≫ ιk.hom.app Y := by
    change (HomologicalComplex.homologyFunctor A (.down ℤ) k).map α = _
    rw [← Iso.inv_hom_id_app_assoc ιk X ((HomologicalComplex.homologyFunctor A (.down ℤ) k).map α),
      ← ιk.hom.naturality α]
    rfl
  have : IsIso (HomologicalComplex.homologyMap g' k) := by
    rw [hnat Q Q' g']; infer_instance
  have hcomp : HomologicalComplex.homologyMap u k ≫ HomologicalComplex.homologyMap g' k =
      HomologicalComplex.homologyMap f k := by
    rw [← HomologicalComplex.homologyMap_comp, hnat Z Q' (u ≫ g'), Functor.map_comp, hg, ← hnat Z Q' f]
  have : IsIso (HomologicalComplex.homologyMap f k) :=
    (quasiIsoAt_iff_isIso_homologyMap f k).1 inferInstance
  have : IsIso (HomologicalComplex.homologyMap u k ≫ HomologicalComplex.homologyMap g' k) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap g' k)

private theorem isFullyFaithful_comp_leftAdjoint
    {ChAll : ObjectProperty (ChainComplex A ℤ)}
    (MMinus : (fullChainComplexDGCategory
      (Homology.boundedBelow (isProjective A).FullSubcategory)).NerveModel)
    (MAll : (fullChainComplexDGCategory ChAll).NerveModel)
    (MFib : (fullChainComplexDGCategory (fun Q : ChainComplex A ℤ =>
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : Q ⟶ 0))).NerveModel)
    (i : MMinus.toSSet ⟶ MAll.toSSet)
    (j : MFib.toSSet ⟶ MAll.toSSet)
    (L : MAll.toSSet ⟶ MFib.toSSet)
    (hi_ff : SimplicialMap.IsFullyFaithful i)
    (hi_vtx : ∀ x : MMinus.toSSet _⦋0⦌,
      (MAll.vertex (i.app (.op ⦋0⦌) x)).obj =
        ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj (MMinus.vertex x).obj)
    (η : AdjunctionUnitTransformation L j)
    (hη : letI := MAll.quasicategory; η.IsUnit)
    (hunit_qiso : ∀ z : MAll.toSSet _⦋0⦌,
      QuasiIso (MAll.edgeEquivFullChainMap z ((L ≫ j).app (.op ⦋0⦌) z) (η.component z)).hom) :
    SimplicialMap.IsFullyFaithful (i ≫ L) := by
  have : MMinus.toSSet.Quasicategory := MMinus.quasicategory
  have : MAll.toSSet.Quasicategory := MAll.quasicategory
  have : MFib.toSSet.Quasicategory := MFib.quasicategory
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory]
  intro x y
  change IsIso (homotopyHomMap (i ≫ L) (x := x) (y := y) rfl rfl)
  rw [homotopyHomMap_comp]
  have : IsIso (homotopyHomMap i (x := x) (y := y) rfl rfl) :=
    (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory i).1 hi_ff x y
  let a := i.app (.op ⦋0⦌) x
  let b := i.app (.op ⦋0⦌) y
  have hPa : ∀ k, Projective ((MAll.vertex a).obj.X k) := fun k => by
    rw [hi_vtx x]; exact ((MMinus.vertex x).obj.X k).property
  obtain ⟨m, hm⟩ := (Homology.boundedBelow_iff _).1 (MMinus.vertex x).property
  have ha_zero : ∀ k < m, IsZero ((MAll.vertex a).obj.X k) := fun k hk => by
    rw [hi_vtx x]
    exact (isProjective A).ι.map_isZero (hm k hk)
  have : QuasiIso (MAll.edgeEquivFullChainMap b ((L ≫ j).app (.op ⦋0⦌) b) (η.component b)).hom :=
    hunit_qiso b
  have : IsIso (toSimplicialGeometricHomotopyCategory.map
      (rightMappingSpacePostcompose a (η.component b))) :=
    isIso_map_postcompose_of_projective_quasiIso MAll (η.component b) hPa m ha_zero
  have hpost : IsIso (homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex MAll.toSSet a)
      (homotopyEnrichmentEdge (η.component b))) := by
    have hsq := rightMappingSpaceHomotopyIso_postcompose a (η.component b)
    have : IsIso ((rightMappingSpaceHomotopyIso a b).hom ≫
        homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex MAll.toSSet a)
          (homotopyEnrichmentEdge (η.component b))) := by
      rw [← hsq]; infer_instance
    exact IsIso.of_isIso_comp_left (rightMappingSpaceHomotopyIso a b).hom _
  have hnat : homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex MAll.toSSet a)
        (homotopyEnrichmentEdge (η.component b)) =
      homotopyHomMap L (x := a) (y := b) rfl rfl ≫ η.geometricHomMap a (L.app (.op ⦋0⦌) b) := by
    have hι₀ : CartesianMonoidalCategory.lift (𝟙 MAll.toSSet)
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = SSet.ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [CartesianMonoidalCategory.lift_fst, SSet.ι₀_fst])
        (by rw [CartesianMonoidalCategory.lift_snd, SSet.ι₀_snd])
    have hι₁ : CartesianMonoidalCategory.lift (𝟙 MAll.toSSet)
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = SSet.ι₁ :=
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [CartesianMonoidalCategory.lift_fst, SSet.ι₁_fst])
        (by rw [CartesianMonoidalCategory.lift_snd, SSet.ι₁_snd])
    have h₀ : CartesianMonoidalCategory.lift (𝟙 MAll.toSSet)
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ η.h = 𝟙 MAll.toSSet := by
      rw [hι₀, η.h₀]
    have h₁ : CartesianMonoidalCategory.lift (𝟙 MAll.toSSet)
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ η.h = L ≫ j := by
      rw [hι₁, η.h₁]
    have hc := homotopyEnrichment_cylinder_naturality η.h (𝟙 MAll.toSSet) (L ≫ j) a b h₀ h₁
      (η.component a) (η.component b) (η.component_yoneda a).symm (η.component_yoneda b).symm
    change homotopyHomMap (𝟙 MAll.toSSet) (x := a) (y := b) rfl rfl ≫
        homotopyHomPostcompose _ (homotopyEnrichmentEdge (η.component b)) =
      homotopyHomMap (L ≫ j) (x := a) (y := b) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (η.component a)) _ at hc
    have hid : homotopyHomMap (𝟙 MAll.toSSet) (x := a) (y := b) rfl rfl = 𝟙 _ := by
      apply (cancel_epi (rightMappingSpaceHomotopyIso a b).hom).1
      rw [← rightMappingSpaceHomotopyIso_naturality,
        LeanFormalizations.Quasicategories.rightMappingSpaceMap_id,
        toSimplicialGeometricHomotopyCategory.map_id, Category.id_comp, Category.comp_id]
      rfl
    rw [hid, Category.id_comp, homotopyHomMap_comp, Category.assoc] at hc
    exact hc
  have : IsIso (η.geometricHomMap a (L.app (.op ⦋0⦌) b)) :=
    η.isIso_geometricHomMap hη a (L.app (.op ⦋0⦌) b)
  have : IsIso (homotopyHomMap L (x := a) (y := b) rfl rfl ≫
      η.geometricHomMap a (L.app (.op ⦋0⦌) b)) := hnat ▸ hpost
  have : IsIso (homotopyHomMap L (x := a) (y := b) rfl rfl) :=
    IsIso.of_isIso_comp_right _ (η.geometricHomMap a (L.app (.op ⦋0⦌) b))
  infer_instance

private theorem essentialImage_comp_leftAdjoint [EnoughProjectives A]
    {ChAll : ObjectProperty (ChainComplex A ℤ)}
    (MMinus : (fullChainComplexDGCategory
      (Homology.boundedBelow (isProjective A).FullSubcategory)).NerveModel)
    (MAll : (fullChainComplexDGCategory ChAll).NerveModel)
    (MFib : (fullChainComplexDGCategory (fun Q : ChainComplex A ℤ =>
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : Q ⟶ 0))).NerveModel)
    (i : MMinus.toSSet ⟶ MAll.toSSet)
    (j : MFib.toSSet ⟶ MAll.toSSet)
    (L : MAll.toSSet ⟶ MFib.toSSet)
    (hi_vtx : ∀ x : MMinus.toSSet _⦋0⦌,
      (MAll.vertex (i.app (.op ⦋0⦌) x)).obj =
        ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj (MMinus.vertex x).obj)
    (hj_vtx : ∀ y : MFib.toSSet _⦋0⦌, (MAll.vertex (j.app (.op ⦋0⦌) y)).obj = (MFib.vertex y).obj)
    (η : AdjunctionUnitTransformation L j)
    (hunit_qiso : ∀ z : MAll.toSSet _⦋0⦌,
      QuasiIso (MAll.edgeEquivFullChainMap z ((L ≫ j).app (.op ⦋0⦌) z) (η.component z)).hom)
    (y : MFib.toSSet _⦋0⦌) :
    (∃ x : MMinus.toSSet _⦋0⦌, Nonempty (SSet.HomotopyCategory.mk ((i ≫ L).app (.op ⦋0⦌) x) ≅
      SSet.HomotopyCategory.mk y)) ↔
    ∃ n : ℕ, ∀ k : ℤ, k < -(n : ℤ) → IsZero ((MFib.vertex y).obj.homology k) := by
  obtain ⟨GFib, hGFib_full, hGFib_faith, -, hGFib_obj, -, -⟩ :=
    MFib.exists_functor_homotopyCategory_of_chainComplexes
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    obtain ⟨m, hm⟩ := (Homology.boundedBelow_iff _).1 (MMinus.vertex x).property
    refine ⟨(-m).toNat, fun k hk => ?_⟩
    let a := i.app (.op ⦋0⦌) x
    let P : ChainComplex A ℤ := (MAll.vertex a).obj
    let Q : ChainComplex A ℤ := (MFib.vertex (L.app (.op ⦋0⦌) a)).obj
    have hPa : IsZero (P.X k) := by
      change IsZero ((MAll.vertex a).obj.X k)
      rw [hi_vtx x]
      exact (isProjective A).ι.map_isZero (hm k (by lia))
    have hPh : IsZero (P.homology k) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ hPa
    have : QuasiIso (MAll.edgeEquivFullChainMap a ((L ≫ j).app (.op ⦋0⦌) a) (η.component a)).hom :=
      hunit_qiso a
    have hQh : IsZero (Q.homology k) := by
      have hQeq : (MAll.vertex ((L ≫ j).app (.op ⦋0⦌) a)).obj = Q := hj_vtx (L.app (.op ⦋0⦌) a)
      have : IsIso (HomologicalComplex.homologyMap
          (MAll.edgeEquivFullChainMap a ((L ≫ j).app (.op ⦋0⦌) a) (η.component a)).hom k) :=
        (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
      have hz := hPh.of_iso (asIso (HomologicalComplex.homologyMap
        (MAll.edgeEquivFullChainMap a ((L ≫ j).app (.op ⦋0⦌) a) (η.component a)).hom k)).symm
      exact hQeq ▸ hz
    have heK : (HomotopyCategory.quotient A (.down ℤ)).obj Q ≅
        (HomotopyCategory.quotient A (.down ℤ)).obj (MFib.vertex y).obj :=
      eqToIso (hGFib_obj (L.app (.op ⦋0⦌) a)).symm ≪≫ GFib.mapIso e ≪≫ eqToIso (hGFib_obj y)
    let Hk := HomotopyCategory.homologyFunctor A (.down ℤ) k
    let ιk := HomotopyCategory.homologyFunctorFactors A (.down ℤ) k
    have heH : Q.homology k ≅ (MFib.vertex y).obj.homology k :=
      (ιk.app Q).symm ≪≫ Hk.mapIso heK ≪≫ ιk.app (MFib.vertex y).obj
    exact hQh.of_iso heH.symm
  · rintro ⟨n, hn⟩
    let Y : ChainComplex A ℤ := (MFib.vertex y).obj
    obtain ⟨P, f, hP, hPn, hfh⟩ := Homology.exists_projective_isIso_homologyMap Y (-(n : ℤ))
    have hf_qiso : QuasiIso f := by
      rw [quasiIso_iff]
      intro k
      rw [quasiIsoAt_iff_isIso_homologyMap]
      by_cases hk : k < -(n : ℤ)
      · have hPk : IsZero (P.homology k) :=
          ShortComplex.isZero_homology_of_isZero_X₂ _ (hPn k hk)
        have hYk : IsZero (Y.homology k) := hn k hk
        exact ⟨0, hPk.eq_of_src _ _, hYk.eq_of_src _ _⟩
      · exact hfh k (by lia)
    let P' : ChainComplex (isProjective A).FullSubcategory ℤ :=
      HomologicalComplex.liftObjectProperty (isProjective A) P hP
    have hP' : Homology.boundedBelow (isProjective A).FullSubcategory P' := by
      rw [Homology.boundedBelow_iff]
      refine ⟨-(n : ℤ), fun k hk => ?_⟩
      rw [IsZero.iff_id_eq_zero]
      apply ObjectProperty.hom_ext
      exact (IsZero.iff_id_eq_zero _).1 (hPn k hk)
    obtain ⟨x, hx⟩ := MMinus.vertex_bijective.2 ⟨P', hP'⟩
    refine ⟨x, ?_⟩
    let a := i.app (.op ⦋0⦌) x
    have haP : (MAll.vertex a).obj = P := by
      rw [hi_vtx x, hx]
      rfl
    let Q : ChainComplex A ℤ := (MFib.vertex (L.app (.op ⦋0⦌) a)).obj
    have hQa : (MAll.vertex ((L ≫ j).app (.op ⦋0⦌) a)).obj = Q := hj_vtx (L.app (.op ⦋0⦌) a)
    let u : P ⟶ Q := eqToHom haP.symm ≫
      (MAll.edgeEquivFullChainMap a ((L ≫ j).app (.op ⦋0⦌) a) (η.component a)).hom ≫ eqToHom hQa
    have : QuasiIso (MAll.edgeEquivFullChainMap a ((L ≫ j).app (.op ⦋0⦌) a) (η.component a)).hom :=
      hunit_qiso a
    have : QuasiIso u := inferInstance
    obtain ⟨eK⟩ := exists_homotopyCategory_iso_of_quasiIso_fibrant u f
      (MFib.vertex (L.app (.op ⦋0⦌) a)).property (MFib.vertex y).property
    have eG : GFib.obj (SSet.HomotopyCategory.mk (L.app (.op ⦋0⦌) a)) ≅
        GFib.obj (SSet.HomotopyCategory.mk y) :=
      eqToIso (hGFib_obj (L.app (.op ⦋0⦌) a)) ≪≫ eK ≪≫ eqToIso (hGFib_obj y).symm
    obtain ⟨φ, hφ⟩ := GFib.map_surjective eG.hom
    obtain ⟨ψ, hψ⟩ := GFib.map_surjective eG.inv
    exact ⟨{
      hom := φ
      inv := ψ
      hom_inv_id := GFib.map_injective (by rw [GFib.map_comp, hφ, hψ, eG.hom_inv_id, GFib.map_id]; rfl)
      inv_hom_id := GFib.map_injective (by rw [GFib.map_comp, hψ, hφ, eG.inv_hom_id, GFib.map_id]) }⟩

/-- **Higher Algebra, Proposition 1.3.5.24.** Let `A` be a Grothendieck abelian category with
enough projective objects, and let `L : N_dg(Ch(A)) ⟶ D(A)` be a left adjoint to the inclusion
`j : D(A) ↪ N_dg(Ch(A))`. Then the composite `F = i ≫ L : D⁻(A) ⟶ D(A)` is fully faithful, and a
vertex of `D(A)` lies in its essential image if and only if its homology vanishes below `-n` for
some `n : ℕ`. -/
theorem boundedDerivedEmbedding [IsGrothendieckAbelian.{w} A] [EnoughProjectives A]
    {ChAll : ObjectProperty (ChainComplex A ℤ)} (hChAll : ∀ K, ChAll K)
    (MMinus : (fullChainComplexDGCategory
      (Homology.boundedBelow (isProjective A).FullSubcategory)).NerveModel)
    (MAll : (fullChainComplexDGCategory ChAll).NerveModel)
    (MFib : (fullChainComplexDGCategory (fun Q : ChainComplex A ℤ =>
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : Q ⟶ 0))).NerveModel)
    (i : MMinus.toSSet ⟶ MAll.toSSet)
    (j : MFib.toSSet ⟶ MAll.toSSet)
    (L : MAll.toSSet ⟶ MFib.toSSet)
    (hi : ∀ (n : ℕ) (s : MMinus.toSSet _⦋n⦌),
      (MAll.equiv n (i.app (.op ⦋n⦌) s)).1 =
        ⟨fun k => ⟨((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj
            ((MMinus.equiv n s).1.1 k).obj, hChAll _⟩,
          fun I _ _ _ h k => ((MMinus.equiv n s).1.2 I h k).hom⟩)
    (hj : ∀ (n : ℕ) (s : MFib.toSSet _⦋n⦌),
      (MAll.equiv n (j.app (.op ⦋n⦌) s)).1 =
        ⟨fun k => ⟨((MFib.equiv n s).1.1 k).obj, hChAll _⟩,
          fun I _ _ _ h k => (MFib.equiv n s).1.2 I h k⟩)
    (hAdj : IsQuasicategoryLeftAdjoint L j) :
    let F : MMinus.toSSet ⟶ MFib.toSSet := i ≫ L
    SimplicialMap.IsFullyFaithful F ∧
    ∀ y : MFib.toSSet _⦋0⦌,
      (∃ x : MMinus.toSSet _⦋0⦌, Nonempty (SSet.HomotopyCategory.mk (F.app (.op ⦋0⦌) x) ≅
        SSet.HomotopyCategory.mk y)) ↔
      ∃ n : ℕ, ∀ k : ℤ, k < -(n : ℤ) → IsZero ((MFib.vertex y).obj.homology k) := by
  have : MAll.toSSet.Quasicategory := MAll.quasicategory
  have : MFib.toSSet.Quasicategory := MFib.quasicategory
  let Fibrant : ObjectProperty (ChainComplex A ℤ) := fun Q =>
    (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp (0 : Q ⟶ 0)
  let fFib : Fibrant.FullSubcategory → ChAll.FullSubcategory := fun K => ⟨K.obj, hChAll K.obj⟩
  have hfFib : Function.Injective fFib := fun _ _ h =>
    fullSubcategory_obj_injective Fibrant (congrArg (fun K : ChAll.FullSubcategory => K.obj) h)
  have hj_ff : SimplicialMap.IsFullyFaithful j :=
    isFullyFaithful_of_induced hfFib MAll MFib j hj
  have hi_ff : SimplicialMap.IsFullyFaithful i :=
    isFullyFaithful_minus_incl hChAll MMinus MAll i hi
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L j).1 hAdj
  have hj_vtx (y : MFib.toSSet _⦋0⦌) :
      (MAll.vertex (j.app (.op ⦋0⦌) y)).obj = (MFib.vertex y).obj :=
    congrArg (fun K : ChAll.FullSubcategory => K.obj) (congrArg (fun x => x.1 0) (hj 0 y))
  have hi_vtx (x : MMinus.toSSet _⦋0⦌) :
      (MAll.vertex (i.app (.op ⦋0⦌) x)).obj =
        ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj (MMinus.vertex x).obj :=
    congrArg (fun K : ChAll.FullSubcategory => K.obj) (congrArg (fun x => x.1 0) (hi 0 x))
  have hunit_qiso := unit_quasiIso.{w} MAll MFib j L hj_ff hj_vtx η hη
  exact ⟨isFullyFaithful_comp_leftAdjoint MMinus MAll MFib i j L hi_ff hi_vtx η hη hunit_qiso,
    essentialImage_comp_leftAdjoint MMinus MAll MFib i j L hi_vtx hj_vtx η hunit_qiso⟩

end Main

end HigherAlgebra.GrothendieckAbelian
