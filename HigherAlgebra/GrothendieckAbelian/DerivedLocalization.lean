module

public import HigherAlgebra.DGCategory.Nerve.FullChainComplexes
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

import HigherAlgebra.DGCategory.Nerve.ChainComplexesStable
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.DGCategory.Nerve.Induced
import HigherAlgebra.DGCategory.Nerve.MappingSpace
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.DGCategory.Nerve.StrictSquares
import HigherAlgebra.GrothendieckAbelian.InjectiveModelStructure
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Homology.MappingComplexQuasiIso
import HigherAlgebra.Homology.NonnegativeTruncation
import HigherAlgebra.Homology.SplitReplacement
import HigherAlgebra.Homology.TruncatedChainMap
import HigherAlgebra.Limits.PushoutLocality
import HigherAlgebra.Localization.InvertedEdges
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.SimplicialAbelian.DiscreteQuotient
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter7.ClosedComplementLocality
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# The derived ∞-category of a Grothendieck abelian category as a localization

Let `A` be a Grothendieck abelian category. The full subcategory `D(A)` of the differential graded
nerve `N_dg(Ch(A))` spanned by the fibrant complexes of the injective model structure is a
localization of `N_dg(Ch(A))`: the canonical inclusion `j : D(A) ⟶ N_dg(Ch(A))` is monomorphic,
fully faithful, and admits a left adjoint `L`.

For every chain complex `X`, the injective model structure provides a trivial cofibration
`f : X ⟶ Q` with `Q` fibrant. Replacing `f` by the epimorphism of a degreewise split short exact
sequence `0 ⟶ K ⟶ T ⟶ Q ⟶ 0` up to homotopy equivalence, the kernel `K` is acyclic, so the mapping
complex `Map(K, R)` is acyclic for every fibrant `R` (by K-injectivity of fibrant complexes). Its
Dold–Kan mapping space is therefore weakly contractible, so `K ⟶ 0` and hence its pushout `T ⟶ Q`
and `f : X ⟶ Q` are inverted by maps into fibrant complexes. Thus `f` exhibits `Q` as a
`D(A)`-localization of `X`, and HTT Proposition 5.2.7.8 yields the left adjoint `L`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory HomotopicalAlgebra
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.StronglySaturatedClasses (squareLeftEdge squareRightEdge)
open HigherAlgebra.DGCategory HigherAlgebra.Homology HigherAlgebra.Localization
open HigherAlgebra.MappingComplex HigherAlgebra.SimplicialAbelian
open HigherToposTheory.AccessibleLocalization (isFullyFaithful_comp
  isFullyFaithful_of_categoricalEquivalences)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open LeanFormalizations.Quasicategories (leftMappingSpace rightMappingSpace)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial ZeroObject SSet.modelCategoryQuillen

universe w v u

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A]

section MappingSpaceContractibility

private theorem isWeaklyContractible_of_rlp_I {K : SSet.{v}}
    (h : SSet.modelCategoryQuillen.I.rlp (SSet.stdSimplex.isTerminalObj₀.{v}.from K)) :
    IsWeaklyContractible K := by
  let e := SSet.stdSimplex.isTerminalObj₀.{v}.uniqueUpToIso terminalIsTerminal
  have hterm : SSet.modelCategoryQuillen.I.rlp (terminal.from K) := by
    have hc : SSet.stdSimplex.isTerminalObj₀.{v}.from K ≫ e.hom = terminal.from K :=
      terminal.hom_ext _ _
    exact hc ▸ MorphismProperty.comp_mem _ _ _ h (MorphismProperty.of_isIso _ e.hom)
  have : K.KanComplex := by
    change HomotopicalAlgebra.Fibration (terminal.from K)
    rw [SSet.modelCategoryQuillen.fibration_iff]
    exact MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
      (SSet.rlp_monomorphisms ▸ hterm)
  rw [← trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex,
    trivialKanFibrations_eq_rlp_monomorphisms, SSet.rlp_monomorphisms]
  exact h

/-- If a chain complex of abelian groups is acyclic, the Dold–Kan simplicial set of its
nonnegative truncation is weakly contractible. -/
private theorem isWeaklyContractible_gamma_of_acyclic {C : ChainComplex AddCommGrpCat.{v} ℤ}
    (hC : C.Acyclic) {T : ChainComplex AddCommGrpCat.{v} ℕ} {i : ∀ n : ℕ, T.X n ⟶ C.X n}
    (hi : IsNonnegativeTruncation i) :
    IsWeaklyContractible (toSSet.obj (AlgebraicTopology.DoldKan.Γ₀.obj T)) := by
  let G : AddCommGrpCat.{v} := AddCommGrpCat.of PUnit.{v + 1}
  have hs : Function.Surjective (0 : T.X 0 ⟶ G) := fun _ => ⟨0, rfl⟩
  have hρ (x : T.X 0) : (0 : T.X 0 ⟶ G) x = 0 ↔ ∃ w : T.X 1, T.d 1 0 w = x := by
    refine ⟨fun _ => (hi.exists_d_eq_iff 0 x).2 ?_, fun _ => rfl⟩
    have h0 := hC 0
    rw [C.exactAt_iff' (1 : ℤ) 0 (-1) (by simp) (by simp), ShortComplex.ab_exact_iff] at h0
    exact h0 (i 0 x) ((hi.exists_eq_iff (i 0 x)).1 ⟨x, rfl⟩)
  obtain ⟨q, -, hq⟩ := exists_rlp_toSSet_map_const (T := T) (G := G) 0 hs hρ
    fun n => hi.exactAt n (hC (n + 1 : ℕ))
  let hTerm : IsTerminal (toSSet.obj ((SimplicialObject.const AddCommGrpCat.{v}).obj G)) :=
    IsTerminal.ofUniqueHom
      (fun _ => { app := fun _ => ↾fun _ => PUnit.unit })
      (fun _ _ => by ext; rfl)
  let e := hTerm.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have hcomp : toSSet.map q ≫ e.hom = SSet.stdSimplex.isTerminalObj₀.from _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine isWeaklyContractible_of_rlp_I (hcomp ▸ ?_)
  exact MorphismProperty.comp_mem _ _ _ hq (MorphismProperty.of_isIso _ e.hom)

/-- If `K` is an acyclic chain complex and `R` is K-injective after regrading, then the left
mapping space from `K` to `R` in the differential graded nerve of `Ch(A)` is weakly contractible. -/
private theorem isWeaklyContractible_leftMappingSpace_of_acyclic
    (M' : (chainComplexDGCategory A).NerveModel) {k r : M'.toSSet _⦋0⦌}
    (hk : (M'.vertex k).Acyclic) [(regrade (M'.vertex r)).IsKInjective] :
    IsWeaklyContractible (leftMappingSpace k r) := by
  have := M'.quasicategory
  have hC : (mappingComplex (M'.vertex k) (M'.vertex r)).Acyclic :=
    acyclic_of_family (C := mappingComplex (M'.vertex k) (M'.vertex r))
      (fun _ => AddEquiv.refl _) (fun p x => mappingComplex_d_apply (sub_add_cancel p 1) x) hk
  obtain ⟨T, i, hi⟩ := exists_isTruncation (moduleComplex (M'.vertex k) (M'.vertex r))
  let i' : ∀ n : ℕ, T.X n ⟶ (mappingComplex (M'.vertex k) (M'.vertex r)).X (n : ℤ) :=
    fun n => AddCommGrpCat.ofHom (i n)
  have hi' : IsNonnegativeTruncation i' :=
    { comm := fun n x =>
        (hi.map_d n x).trans
          ((moduleComplex_d_apply (by lia : (n : ℤ) + 1 = (n + 1 : ℕ)) _).trans
            (mappingComplex_d_apply (by lia : (n : ℤ) + 1 = (n + 1 : ℕ)) _).symm)
      bijective := hi.bijective
      injective_zero := hi.injective_zero
      exists_eq_iff := fun y => (hi.exists_eq_iff y).trans (by
        have h1 : (moduleComplex (M'.vertex k) (M'.vertex r)).d (0 : ℕ) (-1) y =
            differential (by lia : (-1 : ℤ) + 1 = (0 : ℕ)) y :=
          moduleComplex_d_apply (by lia : (-1 : ℤ) + 1 = (0 : ℕ)) y
        have h2 : (mappingComplex (M'.vertex k) (M'.vertex r)).d (0 : ℕ) (-1) y =
            differential (by lia : (-1 : ℤ) + 1 = (0 : ℕ)) y :=
          mappingComplex_d_apply (by lia : (-1 : ℤ) + 1 = (0 : ℕ)) y
        rw [h1, h2]
        exact Iff.rfl) }
  have hwc : IsWeaklyContractible (toSSet.obj (AlgebraicTopology.DoldKan.Γ₀.obj T)) :=
    isWeaklyContractible_gamma_of_acyclic hC hi'
  have hwc' : IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace k r) :=
    (isWeaklyContractible_iff_of_iso (M'.mappingSpaceIso k r hi)).2
      ((isWeaklyContractible_ulift_iff.{v, max u v} _).2 hwc)
  exact (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace
    k r).2 hwc'

end MappingSpaceContractibility

section LocalizationMorphisms

private theorem acyclic_of_isDegreewiseSplit_of_quasiIso {K T Q : ChainComplex A ℤ}
    {a : K ⟶ T} {p : T ⟶ Q} {w : a ≫ p = 0}
    (h : IsDegreewiseSplit (.mk a p w)) [QuasiIso p] : K.Acyclic := by
  have hS : (ShortComplex.mk a p w).ShortExact :=
    { exact := by
        rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
        ext k
        have hk : IsZero ((HomologicalComplex.eval A _ k).obj (ShortComplex.mk a p w).homology) :=
          ((ShortComplex.exact_iff_isZero_homology _).1 (h k).some.shortExact.exact).of_iso
            ((ShortComplex.mk a p w).mapHomologyIso (HomologicalComplex.eval A _ k)).symm
        exact hk.eq_of_src _ _
      mono_f := HomologicalComplex.mono_of_mono_f a fun n => (h n).some.mono_f
      epi_g := HomologicalComplex.epi_of_epi_f p fun n => (h n).some.epi_g }
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have hp1 : IsIso (HomologicalComplex.homologyMap p (n + 1)) := inferInstance
  have hδ : hS.δ (n + 1) n (by simp) = 0 :=
    (cancel_epi (HomologicalComplex.homologyMap p (n + 1))).1
      ((hS.comp_δ (n + 1) n (by simp)).trans (comp_zero.symm))
  have ha_mono : Mono (HomologicalComplex.homologyMap a n) :=
    (hS.homology_exact₁ (n + 1) n (by simp)).mono_g hδ
  have hp0 : IsIso (HomologicalComplex.homologyMap p n) := inferInstance
  have ha_zero : HomologicalComplex.homologyMap a n = 0 :=
    (cancel_mono (HomologicalComplex.homologyMap p n)).1
      ((by rw [← HomologicalComplex.homologyMap_comp, w, HomologicalComplex.homologyMap_zero] :
        HomologicalComplex.homologyMap a n ≫ HomologicalComplex.homologyMap p n = 0).trans
        zero_comp.symm)
  exact IsZero.of_mono_eq_zero (HomologicalComplex.homologyMap a n) ha_zero

private theorem isPushoutSquare_of_isDegreewiseSplit (M' : (chainComplexDGCategory A).NerveModel)
    {K T Q Z : ChainComplex A ℤ} {a : K ⟶ T} {p : T ⟶ Q} {w : a ≫ p = 0}
    (h : IsDegreewiseSplit (.mk a p w)) (hZ : IsZero Z) :
    IsPushoutSquare (M'.square (chainComplexUnderlyingCategory A)
      (⟨by rw [w, zero_comp]⟩ : CommSq a (0 : K ⟶ Z) p (0 : Z ⟶ Q))) := by
  let sq : CommSq a (0 : K ⟶ Z) p (0 : Z ⟶ Q) := ⟨by rw [w, zero_comp]⟩
  refine M'.isPushoutSquare_square_of_top (chainComplexUnderlyingCategory A) sq
    { ext := fun {R q x y} h₁ _ => by
        funext n
        obtain ⟨-, s, -, hs, -⟩ := h.exists_splitting n
        have h₃ : p.f n ≫ (x : Family Q R q) n = p.f n ≫ (y : Family Q R q) n :=
          (comp_chainMapEquivZeroCycles_right p x n).symm.trans ((congrFun h₁ n).trans
            (comp_chainMapEquivZeroCycles_right p y n))
        have h₄ := s ≫= h₃
        rwa [← Category.assoc, ← Category.assoc, hs, Category.id_comp, Category.id_comp] at h₄
      exists_eq := fun {R q} x y hxy => by
        have hx (n : ℤ) : a.f n ≫ (x : Family T R q) n = 0 :=
          (comp_chainMapEquivZeroCycles_right a x n).symm.trans ((congrFun hxy n).trans
            ((comp_chainMapEquivZeroCycles_right (0 : K ⟶ Z) y n).trans zero_comp))
        choose r s _ _ hrs using h.exists_splitting
        refine ⟨(fun n => s n ≫ (x : Family T R q) n : Family Q R q), funext fun n => ?_,
          funext fun n => (isZero_X_of_isZero hZ n).eq_of_src _ _⟩
        refine (comp_chainMapEquivZeroCycles_right p _ n).trans ?_
        have h₂ := hrs n =≫ (x : Family T R q) n
        rwa [Preadditive.add_comp, Category.assoc, Category.assoc, hx, comp_zero, zero_add,
          Category.id_comp] at h₂ }
    fun R q y => by
      choose r s hr _ _ using h.exists_splitting
      refine ⟨(fun n => r n ≫ (y : Family K R q) n : Family T R q),
        funext fun n => (comp_chainMapEquivZeroCycles_right a _ n).trans ?_⟩
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (y : Family K R q) n) (hr n)).trans (Category.id_comp _))

/-- A quasi-isomorphism `f : X ⟶ Q` of chain complexes is inverted by maps in `N_dg(Ch(A))` into
every fibrant complex. -/
private theorem mem_arrowsInvertedBy_of_quasiIso (M' : (chainComplexDGCategory A).NerveModel)
    {P : ObjectProperty M'.toSSet.HomotopyCategory}
    (hP : ∀ r : M'.toSSet _⦋0⦌, P (mk r) →
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : M'.vertex r ⟶ 0))
    {X Q : ChainComplex A ℤ} (f : X ⟶ Q) [QuasiIso f] :
    SSet.yonedaEquiv.symm (M'.ofCycle ((chainComplexUnderlyingCategory A).equiv f)).edge ∈
      arrowsInvertedBy P := by
  have := M'.quasicategory
  have : HasFiniteBiproducts A := HasFiniteBiproducts.of_hasFiniteCoproducts
  have hStable : Stable.IsStable M'.toSSet := (quasicategory_and_isStable_of_chainComplexes M').2
  have hQsat := isQuasisaturated_arrowsInvertedBy
    (hStable.admitsFiniteColimits (Λ[2, 0] : SSet.{max u v})) P
  let U := chainComplexUnderlyingCategory A
  obtain ⟨K, T, a, p, w, q, q', hsplit, hqp, hqq', hq'q⟩ :=
    exists_isDegreewiseSplit_comp_g_eq (fun j => ⟨j - 1, by simp⟩) f
  have hq_qi : QuasiIso q := (HomotopyEquiv.mk q q' (.ofEq hqq') hq'q.some).quasiIso_hom
  have : QuasiIso (q ≫ p) := hqp.symm ▸ inferInstance
  have hp_qi : QuasiIso p := quasiIso_of_comp_left q p
  have hK : K.Acyclic := acyclic_of_isDegreewiseSplit_of_quasiIso hsplit
  have hZ : IsZero (0 : ChainComplex A ℤ) := isZero_zero _
  have hZ_ac : (0 : ChainComplex A ℤ).Acyclic := fun n =>
    ShortComplex.exact_of_isZero_X₂ _ (isZero_X_of_isZero hZ n)
  let sq : CommSq a (0 : K ⟶ 0) p (0 : (0 : ChainComplex A ℤ) ⟶ Q) := ⟨by rw [w, zero_comp]⟩
  let σ := M'.square U sq
  have hσ : IsPushoutSquare σ := isPushoutSquare_of_isDegreewiseSplit M' hsplit hZ
  have hleft : squareLeftEdge σ ∈ arrowsInvertedBy P := by
    intro r hr
    have := isKInjective_cochainComplex_of_rlp (hP r hr)
    obtain ⟨eL, heL⟩ := Quasicategories.exists_edge_yonedaEquiv_symm (squareLeftEdge σ) rfl rfl
    have heL_edge : M'.edge eL.edge = ⟨K, 0, (U.equiv (0 : K ⟶ 0)).1⟩ := by
      have h1 : eL.edge = SSet.yonedaEquiv (squareLeftEdge σ) :=
        (Equiv.apply_symm_apply _ _).symm.trans (congrArg SSet.yonedaEquiv heL)
      exact h1 ▸ M'.edge_squareLeftEdge_square U sq
    obtain ⟨hk, hz⟩ := M'.vertex_of_edge_eq eL heL_edge
    rw [← heL, ← isIso_nativePrecomposition_iff_representedEdge]
    exact Limits.isIso_nativePrecomposition_of_isWeaklyContractible eL
      (isWeaklyContractible_leftMappingSpace_of_acyclic M' (hk.symm ▸ hK))
      (isWeaklyContractible_leftMappingSpace_of_acyclic M' (hz.symm ▸ hZ_ac))
  have hright : squareRightEdge σ ∈ arrowsInvertedBy P :=
    hQsat.right_mem_of_isPushoutSquare σ hσ hleft
  let eq_edge := M'.ofCycle (U.equiv q)
  let ep_edge := M'.ofCycle (U.equiv p)
  let ef_edge := M'.ofCycle (U.equiv f)
  have hep : SSet.yonedaEquiv.symm ep_edge.edge = squareRightEdge σ := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact M'.edge_injective ((M'.edge_ofCycle _).trans (M'.edge_squareRightEdge_square U sq).symm)
  have heq_mem : SSet.yonedaEquiv.symm eq_edge.edge ∈ arrowsInvertedBy P := by
    refine hQsat.mem_of_isEquivalenceEdge _ ?_
    have : IsIso (homMk eq_edge) :=
      M'.isIso_homMk_of_edge_eq (isHomotopyInverse_chainComplex ⟨.ofEq hqq'⟩ hq'q) eq_edge
        (M'.edge_ofCycle _)
    exact (isEquivalenceEdge_edge_iff eq_edge).2 this
  have hcomp : homMk eq_edge ≫ homMk ep_edge = homMk ef_edge :=
    M'.homMk_ofCycle_comp (U.equiv q) (U.equiv p) (U.equiv f)
      ((homotopyClass_eq_iff _ _).2 ⟨0, by
        rw [map_zero]
        change 0 = (chainComplexDGCategory A).comp (add_zero 0) (U.equiv p).1 (U.equiv q).1 -
          (U.equiv f).1
        rw [← U.equiv_comp, hqp, sub_self]⟩)
  exact (hQsat.mem_of_comp_eq hcomp).1 heq_mem (hep.symm ▸ hright)

end LocalizationMorphisms

/-- **Higher Algebra, Proposition 1.3.5.13.** Let `A` be a Grothendieck abelian category and let
`Q` be the class of chain complexes that are fibrant in the injective model structure. For any
models `M` of the differential graded nerve of fibrant complexes and `M'` of the differential
graded nerve of all chain complexes, the canonical inclusion `j : M ⟶ M'` forgetting the fibrancy
witnesses is monomorphic, fully faithful, and admits a left adjoint `L : M' ⟶ M`. -/
theorem exists_derivedLocalization [IsGrothendieckAbelian.{w} A]
    {Q : ObjectProperty (ChainComplex A ℤ)}
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel)
    (M' : (chainComplexDGCategory A).NerveModel) :
    ∃ (j : M.toSSet ⟶ M'.toSSet) (L : M'.toSSet ⟶ M.toSSet),
      (∀ (n : ℕ) (s : M.toSSet _⦋n⦌),
        (M'.equiv n (j.app (.op ⦋n⦌) s)).1 = ofInduced (M.equiv n s).1) ∧
      Mono j ∧ SimplicialMap.IsFullyFaithful j ∧
      IsQuasicategoryLeftAdjoint L j := by
  have := M'.quasicategory
  have := M.quasicategory
  let P : ObjectProperty M'.toSSet.HomotopyCategory :=
    M'.inRange (fun K : Q.FullSubcategory => K.obj)
  have hP_iff (r : M'.toSSet _⦋0⦌) : P (mk r) ↔ Q (M'.vertex r) := by
    change M'.vertex r ∈ Set.range (fun K : Q.FullSubcategory => K.obj) ↔ Q (M'.vertex r)
    exact ⟨fun ⟨K, hK⟩ => hK ▸ K.property, fun h => ⟨⟨M'.vertex r, h⟩, rfl⟩⟩
  have : (fullSubcategory M'.toSSet P : SSet.{max u v}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨j, hj_mono, hj_eq, hj_range⟩ :=
    M'.exists_mono_of_injective M (fullSubcategory_obj_injective Q)
  have hr : SSet.Subcomplex.range j = fullSubcategory M'.toSSet P := by
    ext ⟨⟨n⟩⟩ t
    refine (hj_range n t).trans ⟨fun H v => ?_, fun H i => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋n⦌ i :=
        ⟨v.toOrderHom 0, SimplexCategory.Hom.ext_zero_left _ _ rfl⟩
      exact (congrArg (· ∈ Set.range _) (M'.vertex_map_const t i)).mpr (H i)
    · exact (congrArg (· ∈ Set.range _) (M'.vertex_map_const t i)).mp
        (H (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
  let jSub : M.toSSet ⟶ (fullSubcategory M'.toSSet P : SSet.{max u v}) :=
    SSet.Subcomplex.lift j hr.le
  have hjSub_iso : IsIso jSub := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro Δ
    refine (isIso_iff_bijective _).2 ⟨fun s s' h => ?_, fun ⟨t, ht⟩ => ?_⟩
    · have h' : j.app Δ s = j.app Δ s' := congrArg Subtype.val h
      exact (mono_iff_injective (j.app Δ)).1 ((NatTrans.mono_iff_mono_app j).1 hj_mono Δ) h'
    · rw [← hr] at ht
      obtain ⟨s, rfl⟩ := ht
      exact ⟨s, rfl⟩
  let eSub : M.toSSet ≅ (fullSubcategory M'.toSSet P : SSet.{max u v}) := asIso jSub
  have hj_fac : eSub.hom ≫ (fullSubcategory M'.toSSet P).ι = j :=
    SSet.Subcomplex.lift_ι j hr.le
  have hj_ff : SimplicialMap.IsFullyFaithful j := by
    rw [← hj_fac]
    exact isFullyFaithful_comp
      (isFullyFaithful_of_categoricalEquivalences (MorphismProperty.of_isIso _ eSub.hom))
      (isFullyFaithful_fullSubcategory_ι P)
  obtain ⟨MC, hcof, hweq, hfib, -, -⟩ :=
    exists_injectiveModelStructure.{w} A (c := .down ℤ) (fun n => ⟨n + 1, by simp⟩)
  let _ := MC
  have hRefl : IsReflectiveSubcategory P := by
    refine isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism P fun x => ?_
    let X := M'.vertex x
    let fac := MorphismProperty.factorizationData
      (trivialCofibrations (ChainComplex A ℤ)) (fibrations (ChainComplex A ℤ)) (0 : X ⟶ 0)
    have hf_qi : QuasiIso fac.i := hweq.le _ fac.hi.2
    have hZ_fib : Q fac.Z := by
      rw [hQ]
      have h1 : fibrations (ChainComplex A ℤ) (0 : fac.Z ⟶ 0) :=
        ((isZero_zero _).eq_of_tgt fac.p 0) ▸ fac.hp
      exact hfib.le _ h1
    let ef := M'.ofCycle ((chainComplexUnderlyingCategory A).equiv fac.i)
    refine ⟨SSet.yonedaEquiv.symm ef.edge, ?_, ?_⟩
    · have h0 := congrArg SSet.yonedaEquiv ef.δ_one_yonedaEquiv_symm
      rw [Equiv.apply_symm_apply, SSet.stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const] at h0
      exact h0.trans (M'.ofObject_vertex x)
    · refine IsLocalizationMorphism.of_mem_arrowsInvertedBy ?_ ?_
      · rw [hP_iff, M'.vertex_ofObject]
        exact hZ_fib
      · exact mem_arrowsInvertedBy_of_quasiIso M' (fun r hr => (hQ _).1 ((hP_iff r).1 hr)) fac.i
  obtain ⟨L₀, hL₀⟩ := hRefl
  refine ⟨j, L₀ ≫ eSub.inv, hj_eq, hj_mono, hj_ff, ?_⟩
  refine hL₀.of_endpointIso (Iso.refl _) eSub ?_ ?_
  · rw [Category.assoc, eSub.inv_hom_id, Category.comp_id, Iso.refl_hom, Category.id_comp]
  · rw [hj_fac, Iso.refl_hom, Category.comp_id]

end HigherAlgebra.GrothendieckAbelian
