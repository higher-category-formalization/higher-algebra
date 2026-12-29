module

public import HigherAlgebra.Stable.StableSubcategory
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategory.FilteredColimitFactorization
import HigherAlgebra.Quasicategory.SubcategoryLimits
import HigherAlgebra.Quasicategory.SubcategoryOpposite
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter4.CombinatorialModelNerveLimits
import HigherToposTheory.Chapter5.KappaRightExactSubcategoryColimits
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations

/-!
# Filtered colimits of stable quasicategories

We show that the quasicategory of stable quasicategories has small filtered colimits, and that a
small filtered cocone in it is a colimit cocone exactly when it is a colimit cocone of
quasicategories.

Consider a filtered colimit of stable quasicategories along exact functors. Exact functors preserve
finite colimits, and the library HigherToposTheory shows that quasicategories with finite colimits
are closed under filtered colimits. So the colimit has finite colimits, and the functors of the
cocone preserve them. The same holds for finite limits, by passage to opposites. A square in the
colimit factors, up to homotopy, through one of the given stable quasicategories. There pushout
squares are the same as pullback squares, and so this also holds in the colimit. In the same way the
initial object of the colimit comes from a zero object, so it is a zero object.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategory
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open LeanFormalizations.Quasicategories (IsPointed IsZero HasKappaSmallColimits
  PreservesKappaSmallColimits)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Stable

section Apex

variable {N : SSet.{u}} [N.Quasicategory]

/-- The functor `f` factors, up to homotopy, through a stable quasicategory with a functor to `N`
that preserves finite limits and finite colimits. -/
private def FactorsThroughStable {A : SSet.{u}} (f : A ⟶ N) : Prop :=
  ∃ (M : SSet.{u}) (F : M ⟶ N) (g : A ⟶ M), M.Quasicategory ∧ IsStable M ∧
    PreservesFiniteLimitDiagrams F ∧ PreservesFiniteColimits F ∧ AreHomotopic (g ≫ F) f

private theorem isPullbackSquare_of_isPushoutSquare {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ N}
    (h : FactorsThroughStable σ) (hσ : IsPushoutSquare σ) : IsPullbackSquare σ := by
  obtain ⟨M, F, τ, _, hM, hF, hF', ht⟩ := h
  obtain ⟨q, hq, hqc⟩ := hM.admitsFiniteColimits (Λ[2, 0] : SSet.{u})
    (simplicialRightConeDiagram.app _ ≫ horn20RightConeIsoSquare.hom ≫ τ)
  let τ' := horn20RightConeIsoSquare.inv ≫ q
  have e : horn20RightConeIsoSquare.hom ≫ τ' = q := Iso.hom_inv_id_assoc _ _
  have h₁ : IsPullbackSquare τ' := (hM.isPushoutSquare_iff_isPullbackSquare _).1 (by
    rwa [IsPushoutSquare, e])
  have h₂ : AreHomotopic (q ≫ F) ((horn20RightConeIsoSquare.hom ≫ τ) ≫ F) := by
    refine areHomotopic_of_isColimitDiagram_same_base (hF' _ q hqc) ?_
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ F) hq).trans (Category.assoc _ _ _)))
    exact (iff_of_eq (congrArg IsColimitDiagram (Category.assoc _ _ _))).2
      ((isPushoutSquare_iff_of_areHomotopic ht).2 hσ)
  have h₃ : AreHomotopic (τ' ≫ F) (τ ≫ F) :=
    (iff_of_eq (congrArg₂ AreHomotopic (Category.assoc _ _ _)
      ((Iso.inv_hom_id_assoc _ _).symm.trans (congrArg (horn20RightConeIsoSquare.inv ≫ ·)
        (Category.assoc _ _ _).symm)))).2 (h₂.comp_left horn20RightConeIsoSquare.inv)
  refine (isPullbackSquare_iff_of_areHomotopic (h₃.trans ht)).1 ?_
  exact (iff_of_eq (congrArg IsLimitDiagram (Category.assoc _ _ _))).1 (hF _ _ h₁)

private theorem isPushoutSquare_of_isPullbackSquare {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ N}
    (h : FactorsThroughStable σ) (hσ : IsPullbackSquare σ) : IsPushoutSquare σ := by
  obtain ⟨M, F, τ, _, hM, hF, hF', ht⟩ := h
  obtain ⟨q, hq, hqc⟩ := hM.admitsPullbacks
    (simplicialLeftConeDiagram.app _ ≫ horn22LeftConeIsoSquare.hom ≫ τ)
  let τ' := horn22LeftConeIsoSquare.inv ≫ q
  have e : horn22LeftConeIsoSquare.hom ≫ τ' = q := Iso.hom_inv_id_assoc _ _
  have h₁ : IsPushoutSquare τ' := (hM.isPushoutSquare_iff_isPullbackSquare _).2 (by
    rwa [IsPullbackSquare, e])
  have h₂ : AreHomotopic (q ≫ F) ((horn22LeftConeIsoSquare.hom ≫ τ) ≫ F) := by
    refine areHomotopic_of_isLimitDiagram_of_areHomotopic_base
      (hF (Λ[2, 2] : SSet.{u}) q hqc) ?_ ((iff_of_eq (congrArg (AreHomotopic · _)
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ F) hq).trans (Category.assoc _ _ _))))).2 (.refl _))
    exact (iff_of_eq (congrArg IsLimitDiagram (Category.assoc _ _ _))).2
      ((isPullbackSquare_iff_of_areHomotopic ht).2 hσ)
  have h₃ : AreHomotopic (τ' ≫ F) (τ ≫ F) :=
    (iff_of_eq (congrArg₂ AreHomotopic (Category.assoc _ _ _)
      ((Iso.inv_hom_id_assoc _ _).symm.trans (congrArg (horn22LeftConeIsoSquare.inv ≫ ·)
        (Category.assoc _ _ _).symm)))).2 (h₂.comp_left horn22LeftConeIsoSquare.inv)
  refine (isPushoutSquare_iff_of_areHomotopic (h₃.trans ht)).1 ?_
  exact (iff_of_eq (congrArg IsColimitDiagram (Category.assoc _ _ _))).1 (hF' _ _ h₁)

private theorem isPointed_of_factorsThroughStable (h₁ : AdmitsFiniteColimits N)
    (hf : ∀ (A : SSet.{u}) [A.Finite] (f : A ⟶ N), FactorsThroughStable f) : IsPointed N := by
  have : N.op.Quasicategory := quasicategory_op
  obtain ⟨x, -⟩ := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts N).1 h₁).1
  obtain ⟨M, F, -, _, hM, hF, hF', -⟩ := hf (Δ[0] : SSet.{u}) (SSet.const x)
  have : M.op.Quasicategory := quasicategory_op
  have hM' := (isStable_op_iff.2 hM).admitsFiniteColimits
  obtain ⟨z, hz⟩ := hM.1
  have k₁ := ((preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts
    hM.admitsFiniteColimits F).1 hF').1 z hz.1
  have k₂ := ((preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts
    hM' (opFunctor.map F)).1
      ((FiniteLimitColimit.preservesFiniteLimitDiagrams_iff_op hM' F).1 hF)).1 _
        ((isZero_op_iff z).2 hz).1
  exact ⟨_, (isZero_op_iff (F.app (op ⦋0⦌) z)).1 ⟨k₂, k₁⟩⟩

private theorem isStable_of_factorsThroughStable (h₁ : AdmitsFiniteColimits N)
    (h₂ : AdmitsFiniteColimits N.op)
    (hf : ∀ (A : SSet.{u}) [A.Finite] (f : A ⟶ N), FactorsThroughStable f) : IsStable N :=
  isStable_iff_finite_limits_and_colimits.2 ⟨isPointed_of_factorsThroughStable h₁ hf,
    fun K _ p => ⟨admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 h₂ K p,
      (admitsFiniteColimits_iff_exists_isInfinityColimit N).1 h₁ K p⟩,
    fun σ => ⟨isPullbackSquare_of_isPushoutSquare (hf _ σ),
      isPushoutSquare_of_isPullbackSquare (hf _ σ)⟩⟩

end Apex

section Closure

/-- Quasicategories with finite colimits and functors that preserve them. -/
private abbrev finiteColimitSubcategory : CatInfinitySubcategory.{u} :=
  colimitSubcategory fun K => K.Finite

private theorem hasKappaSmallColimits_iff (C : SSet.{u}) [C.Quasicategory] :
    HasKappaSmallColimits C Cardinal.aleph0.{u} ↔ AdmitsFiniteColimits C := by
  rw [admitsFiniteColimits_iff_exists_isInfinityColimit]
  constructor
  · intro h K hK p
    obtain ⟨c, hc⟩ := h ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK) p
    exact ⟨(simplicialUndercategoryIsoShared p).inv.app (op ⦋0⦌) c,
      (isInfinityColimit_iff_isColimitCocone p _).2 (by simpa using hc)⟩
  · intro h K hK p
    have : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
    obtain ⟨c, hc⟩ := h K p
    exact ⟨_, (isInfinityColimit_iff_isColimitCocone p c).1 hc⟩

private theorem finiteColimitSubcategory_eq :
    finiteColimitSubcategory.{u}.subcomplex = catRexKappa.{u, u} Cardinal.aleph0.{u} := by
  rw [subcomplex_eq_catInfinitySubcategory, catRexKappa]
  congr 1
  · funext C
    have := C.2
    exact propext (hasKappaSmallColimits_iff C.1).symm
  · funext C D F
    exact propext (FiniteLimitColimit.preservesKappaSmallColimits_aleph0_iff F).symm

private theorem isClosed_finiteColimitSubcategory :
    IsClosedUnderSmallKappaFilteredColimitDiagrams.{u} Cardinal.aleph0.{u}
      finiteColimitSubcategory.{u}.subcomplex :=
  finiteColimitSubcategory_eq.{u} ▸ catRexKappa_isClosedUnderSmallKappaFilteredColimitDiagrams _

variable {A : SSet.{u + 1}} {p : A ⟶ catInfinity.{u}}

private theorem isStable_endpoints (h : ∀ a, IsStable (catInfinity.vertexEquiv (p.app _ a)).1)
    {e : (Δ[1] : SSet.{u + 1}) ⟶ A} {C D : SmallQuasicategory.{u}}
    {f : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D} (hf : f.val = e ≫ p) :
    IsStable C.1 ∧ IsStable D.1 := by
  have key (x : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) (E : SmallQuasicategory.{u})
      (hE : catInfinity.vertexEquiv (SSet.yonedaEquiv (x ≫ f.val)) = E) : IsStable E.1 := by
    subst hE
    have := h (SSet.yonedaEquiv (x ≫ e))
    rwa [← SSet.yonedaEquiv_comp, Category.assoc, ← hf] at this
  exact ⟨key _ _ f.property.1, key _ _ f.property.2⟩

/-- A subcategory that contains stable quasicategories and exact functors contains every diagram of
them. -/
private theorem range_le_of_range_le_stable (D : CatInfinitySubcategory.{u})
    (hP : ∀ C : SmallQuasicategory.{u}, IsStable C.1 → D.obj C.1)
    (hR : ∀ (B C : SmallQuasicategory.{u}) (F : B.1 ⟶ C.1), IsStable B.1 → IsStable C.1 →
      IsExact F → D.hom F)
    (h : Subcomplex.range p ≤ stableQuasicategories.{u}) : Subcomplex.range p ≤ D.subcomplex := by
  rw [subcomplex_eq_catInfinitySubcategory, range_le_catInfinitySubcategory_iff]
  obtain ⟨h₀, h₁⟩ := (range_le_catInfinitySubcategory_iff p).1 h
  exact ⟨fun a => hP _ (h₀ a), fun e B C f hf =>
    have hs := isStable_endpoints h₀ hf
    hR B C _ hs.1 hs.2 (h₁ e B C f hf)⟩

private theorem range_le_finiteColimit (h : Subcomplex.range p ≤ stableQuasicategories.{u}) :
    Subcomplex.range p ≤ finiteColimitSubcategory.{u}.subcomplex := by
  refine range_le_of_range_le_stable _ (fun C hC K hK d => ?_) (fun B C F hB hC hF K hK => ?_) h
  · have := C.2
    have : K.Finite := hK
    exact hC.admitsFiniteColimits K d
  · have := B.2
    have := C.2
    have : K.Finite := hK
    exact (preservesFiniteColimits_iff_isExact hB hC).2 hF K

private theorem range_le_opposite (h : Subcomplex.range p ≤ stableQuasicategories.{u}) :
    Subcomplex.range p ≤ (oppositeSubcategory finiteColimitSubcategory.{u}).subcomplex := by
  refine range_le_of_range_le_stable _ (fun C hC K hK d => ?_) (fun B C F hB hC hF K hK => ?_) h
  · have := C.2
    have : C.1.op.Quasicategory := quasicategory_op
    have : K.Finite := hK
    exact (isStable_op_iff.2 hC).admitsFiniteColimits K d
  · have := B.2
    have := C.2
    have : B.1.op.Quasicategory := quasicategory_op
    have : C.1.op.Quasicategory := quasicategory_op
    have : K.Finite := hK
    exact (preservesFiniteColimits_iff_isExact (isStable_op_iff.2 hB) (isStable_op_iff.2 hC)).2
      ((isExact_op_iff hB hC).2 hF) K

private theorem range_le_stable (h₀ : ∀ a, IsStable (catInfinity.vertexEquiv (p.app _ a)).1)
    (h : Subcomplex.range p ≤ finiteColimitSubcategory.{u}.subcomplex) :
    Subcomplex.range p ≤ stableQuasicategories.{u} := by
  rw [subcomplex_eq_catInfinitySubcategory, range_le_catInfinitySubcategory_iff] at h
  refine (range_le_catInfinitySubcategory_iff p).2 ⟨h₀, fun e B C f hf => ?_⟩
  have hs := isStable_endpoints h₀ hf
  have := B.2
  have := C.2
  exact (preservesFiniteColimits_iff_isExact hs.1 hs.2).1 fun K hK => h.2 e B C f hf (K := K) hK

variable {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]

omit [FunctorToTypes.Small.{u} K] in
private theorem isColimitDiagram_opposite {c : simplicialRightCone K ⟶ catInfinity.{u}}
    (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ catInfinityOpposite) :=
  (isColimitDiagram_comp_iff_of_categoricalEquivalences catInfinityOpposite_equivalence c).2 hc

private theorem isStable_apex (hK : IsKappaFiltered K Cardinal.aleph0.{u})
    {c : simplicialRightCone K ⟶ catInfinity.{u}} (hc : IsColimitDiagram c)
    (hp : Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ stableQuasicategories.{u}) :
    IsStable (catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))).1 ∧
      Subcomplex.range c ≤ finiteColimitSubcategory.{u}.subcomplex := by
  have hr := (isClosed_finiteColimitSubcategory hK c (range_le_finiteColimit hp) hc).1
  have hl : Subcomplex.range c ≤
      (oppositeSubcategory finiteColimitSubcategory.{u}).subcomplex := by
    rw [range_le_oppositeSubcategory_iff]
    refine (isClosed_finiteColimitSubcategory hK _ ?_ (isColimitDiagram_opposite hc)).1
    have := (range_le_oppositeSubcategory_iff _ _).1 (range_le_opposite hp)
    rwa [Category.assoc] at this
  refine ⟨?_, hr⟩
  have hv (D : CatInfinitySubcategory.{u}) (h : Subcomplex.range c ≤ D.subcomplex) :
      D.obj (catInfinity.vertexEquiv
        (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))).1 :=
    (D.mem_subcomplex_vertex_iff _).1 (h _ ⟨_, (SSet.yonedaEquiv_comp _ _).symm⟩)
  have := (catInfinity.vertexEquiv
    (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))).2
  refine isStable_of_factorsThroughStable (fun A hA => hv _ hr hA) (fun A hA => hv _ hl hA)
    fun A _ f => ?_
  obtain ⟨M, F, g, hg, hF, k, rfl⟩ := exists_factorization_of_isColimitDiagram hK c hc A f
  have hM := ((range_le_catInfinitySubcategory_iff _).1 hp).1 k
  refine ⟨_, F, g, Subtype.property _, hM, ?_,
    fun A hA => ((range_edge_le_subcomplex_iff _ F).1 (hF.trans hr)).2.2 (K := A) hA, hg⟩
  have := (catInfinity.vertexEquiv ((simplicialRightConeDiagram.app K ≫ c).app _ k)).2
  have := quasicategory_op (X := (catInfinity.vertexEquiv
    ((simplicialRightConeDiagram.app K ≫ c).app _ k)).1)
  exact (FiniteLimitColimit.preservesFiniteLimitDiagrams_iff_op
    (isStable_op_iff.2 hM).admitsFiniteColimits F).2 fun A hA =>
      ((range_edge_le_subcomplex_iff _ F).1 (hF.trans hl)).2.2 (K := A) hA

private theorem isClosed_stableQuasicategories :
    IsClosedUnderSmallKappaFilteredColimitDiagrams.{u} Cardinal.aleph0.{u}
      stableQuasicategories.{u} := by
  intro K _ hK c hp hc
  obtain ⟨hN, hr⟩ := isStable_apex hK hc hp
  have hv : ∀ x : (simplicialRightCone K) _⦋0⦌,
      IsStable (catInfinity.vertexEquiv (c.app _ x)).1 := by
    intro x
    rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u + 1}) x with ⟨k, rfl⟩ | ⟨y, rfl⟩
    · exact ((range_le_catInfinitySubcategory_iff _).1 hp).1 k
    · obtain rfl : y = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      rw [SSet.yonedaEquiv_comp] at hN
      exact hN
  refine ⟨range_le_stable hv hr, fun F h₀ h₁ h₂ => range_le_stable (fun x => ?_)
    ((isClosed_finiteColimitSubcategory hK c (range_le_finiteColimit hp) hc).2 F h₀ h₁
      (range_le_finiteColimit h₂))⟩
  have hv₂ := ((range_le_catInfinitySubcategory_iff _).1 h₂).1
  rw [← h₁] at hv
  let y : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hn (i : Fin 2) :
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ F).app (op ⦋0⦌)
        ((simplicialJoinInr K (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌) y) =
      (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ F).app (op ⦋0⦌)
        ((stdSimplex.δ i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]).app (op ⦋0⦌) y) := by
    have h : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ F =
        stdSimplex.δ i ≫ simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ F := by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases j
  · exact (hn 1).trans (congrArg _ (stdSimplex.obj₀Equiv.injective rfl)) ▸ hv _
  · exact (hn 0).trans (congrArg _ (stdSimplex.obj₀Equiv.injective rfl)) ▸ hv₂ _

private theorem isColimitDiagram_of_comp_ι (hK : IsKappaFiltered K Cardinal.aleph0.{u})
    (c : simplicialRightCone K ⟶ (stableQuasicategories.{u} : SSet.{u + 1}))
    (hc : IsColimitDiagram (c ≫ stableQuasicategories.{u}.ι)) : IsColimitDiagram c := by
  refine isColimitDiagram_of_isEdgeDeterminedSubcomplex
    (catInfinitySubcategory_isEdgeDetermined _ _) c hc
    (isClosed_stableQuasicategories hK _ ?_ hc).2
  rintro n _ ⟨x, rfl⟩
  exact (c.app n _).2

omit [FunctorToTypes.Small.{u} K] in
private theorem isKappaFiltered_aleph0 (hK : HigherToposTheory.IsFiltered K) :
    IsKappaFiltered K Cardinal.aleph0.{u} := by
  rw [← isKappaFiltered_lift_iff.{u + 1, u, u + 1}, Cardinal.lift_aleph0]
  exact hK

private theorem exists_isColimitDiagram (hK : HigherToposTheory.IsFiltered K)
    (p : K ⟶ (stableQuasicategories.{u} : SSet.{u + 1})) :
    ∃ c : simplicialRightCone K ⟶ (stableQuasicategories.{u} : SSet.{u + 1}),
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        IsColimitDiagram (c ≫ stableQuasicategories.{u}.ι) := by
  obtain ⟨c, hcp, hc⟩ := exists_small_colimitDiagram_catInfinity (p ≫ stableQuasicategories.{u}.ι)
  have h := (isClosed_stableQuasicategories (isKappaFiltered_aleph0 hK) c (by
    refine (iff_of_eq (congrArg (fun q => Subcomplex.range q ≤ _) hcp)).2 ?_
    rintro n _ ⟨x, rfl⟩
    exact (p.app n x).2) hc).1
  obtain ⟨c', rfl⟩ : ∃ c' : simplicialRightCone K ⟶ (stableQuasicategories.{u} : SSet.{u + 1}),
      c' ≫ stableQuasicategories.{u}.ι = c := ⟨Subcomplex.lift c h, Subcomplex.lift_ι c h⟩
  exact ⟨c', (cancel_mono stableQuasicategories.{u}.ι).1 ((Category.assoc _ _ _).trans hcp),
    isColimitDiagram_of_comp_ι (isKappaFiltered_aleph0 hK) c' hc, hc⟩

/-- The quasicategory of stable quasicategories has small filtered colimits. -/
theorem exists_isColimitDiagram_stableQuasicategories (hK : HigherToposTheory.IsFiltered K)
    (p : K ⟶ (stableQuasicategories.{u} : SSet.{u + 1})) :
    ∃ c : simplicialRightCone K ⟶ (stableQuasicategories.{u} : SSet.{u + 1}),
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c := by
  obtain ⟨c, hp, hc, -⟩ := exists_isColimitDiagram hK p
  exact ⟨c, hp, hc⟩

/-- A small filtered cocone of stable quasicategories and exact functors is a colimit cocone exactly
when it is a colimit cocone of quasicategories. -/
theorem isColimitDiagram_iff_comp_ι_stableQuasicategories (hK : HigherToposTheory.IsFiltered K)
    (c : simplicialRightCone K ⟶ (stableQuasicategories.{u} : SSet.{u + 1})) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ stableQuasicategories.{u}.ι) := by
  refine ⟨fun h => ?_, isColimitDiagram_of_comp_ι (isKappaFiltered_aleph0 hK) c⟩
  obtain ⟨c', hp, h₁, h₂⟩ := exists_isColimitDiagram hK (simplicialRightConeDiagram.app K ≫ c)
  exact isColimitDiagram_comp_ι_of_isColimitDiagram c c' hp.symm h h₁ h₂

end Closure

end HigherAlgebra.Stable
