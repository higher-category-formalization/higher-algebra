module

public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.AdjointableDiagrams.AdjointableArrows
import HigherAlgebra.AdjointableDiagrams.AdjointableArrowsPresentable
import HigherAlgebra.AdjointableDiagrams.CatInfinityStrictSquares
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Presentable.CatInfinityPresentable
import HigherAlgebra.Presentable.PresentableIntersections
import HigherAlgebra.Quasicategories.ColimitUniversalArrows
import HigherAlgebra.Quasicategories.EdgeDeterminedSubcomplexes
import HigherAlgebra.Quasicategory.ColimitPreservingSubcategory
import HigherAlgebra.SimplicialCategory.DiagramCategoryFunctor
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PresentableAdjointFunctor
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter7.ToposSpaceTensoring

/-!
# The ∞-category of ∞-categories with colimits is presentable

Let `𝒦` be an essentially small class of small simplicial sets. We show that the ∞-category
`catInfinityColimit 𝒦` of small ∞-categories with `𝒦`-indexed colimits and functors that preserve
them is presentable, and that its forgetful functor to `Cat∞` has a left adjoint
(`isPresentableQuasicategory_catInfinityColimit`).

For the proof we embed a simplicial set `K` into a simplicial set `W` that is categorically
equivalent to a point. An ∞-category `C` has `K`-indexed colimits if and only if the restriction
functor `Fun(W, C) ⟶ Fun(K, C)` has a left adjoint. A functor `C ⟶ D` between two such
∞-categories preserves `K`-indexed colimits if and only if its restriction square is left
adjointable. So `catInfinityColimit 𝒦` is an intersection of preimages of the subcategory of
`Fun(Δ¹, Cat∞)` whose objects are the right adjoints and whose morphisms are the left adjointable
squares. This subcategory is presentable, and its inclusion is a right adjoint. The functor
`Cat∞ ⟶ Fun(Δ¹, Cat∞)` that sends `C` to its restriction functor is a right adjoint as well, since
`Fun(W, -)` and `Fun(K, -)` are. Hence the intersection is presentable.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialCategory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.AdjointableDiagrams HigherAlgebra.Quasicategories HigherAlgebra.Quasicategory
open HigherAlgebra.CoherentNerve HigherToposTheory.CocompletionInclusionAdjoint
open HigherAlgebra.Limits (HasColimitsOfShape PreservesColimitsOfShape)
open MonoidalCategory MonoidalClosed
open HigherToposTheory.PresentableAdjointFunctor
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

attribute [local instance] quasicategory_coe

noncomputable section

section Restriction

variable {A B : SSet.{u}} (i : A ⟶ B) [Mono i]

/-- The source (`j = 0`) or target (`j = 1`) of an edge of `Cat∞`. -/
private def edgeObj (s : catInfinity.{u} _⦋1⦌) (j : Fin 2) : SmallQuasicategory.{u} :=
  obj (C := catInfinitySimplicial.{u}) s j

/-- The functor that belongs to an edge of `Cat∞`. -/
private def edgeFunctor (s : catInfinity.{u} _⦋1⦌) : (edgeObj s 0).1 ⟶ (edgeObj s 1).1 :=
  catInfinity.homVertexEquiv _ _ (arrow s 0 1 (by decide))

/-- The functor that sends `C` to the arrow `Fun(B, C) ⟶ Fun(A, C)`. -/
private def restrictionArrow : catInfinity.{u} ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u} :=
  simplicialNerveFunctor.map (diagramRestriction i) ≫ FibrantArrow.toArrows _

private theorem toFunctor_restriction (C : SmallQuasicategory.{u}) :
    ((diagramRestriction i).obj C).toFunctor = (pre i).app C.1 :=
  FibrantArrow.toFunctor_eq rfl

private theorem squareSrc_restriction (s : catInfinity.{u} _⦋1⦌) :
    squareSrc ((simplicialNerveFunctor.map (diagramRestriction i)).app _ s) =
      (ihom B).map (edgeFunctor s) :=
  homVertexEquiv_diagramRestriction_homSrc i (arrow s 0 1 (by decide))

private theorem squareTgt_restriction (s : catInfinity.{u} _⦋1⦌) :
    squareTgt ((simplicialNerveFunctor.map (diagramRestriction i)).app _ s) =
      (ihom A).map (edgeFunctor s) :=
  homVertexEquiv_diagramRestriction_homTgt i (arrow s 0 1 (by decide))

omit [Mono i] in
private theorem represents_congr {C D C' D' : SmallQuasicategory.{u}}
    {σ σ₁ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}} (hσ : σ = σ₁) {G G₁ : C.1 ⟶ D.1}
    {U U₁ : C.1 ⟶ C'.1} {V V₁ : D.1 ⟶ D'.1} {G' G₁' : C'.1 ⟶ D'.1} (w : G ≫ V = U ≫ G')
    (w₁ : G₁ ≫ V₁ = U₁ ≫ G₁') (hG : G = G₁) (hU : U = U₁) (hV : V = V₁) (hG' : G' = G₁')
    (H : Represents σ (eqToIso (congrArg functorHomotopyObj w))) :
    Represents σ₁ (eqToIso (congrArg functorHomotopyObj w₁)) := by
  subst hσ hG hU hV hG'
  exact H

private theorem represents_restrictionArrow (s : catInfinity.{u} _⦋1⦌) :
    Represents (C := diagramCategory B (edgeObj s 0)) (D := diagramCategory A (edgeObj s 0))
      (C' := diagramCategory B (edgeObj s 1)) (D' := diagramCategory A (edgeObj s 1))
      (uncurry (SSet.yonedaEquiv.symm s ≫ restrictionArrow i))
      (eqToIso (congrArg functorHomotopyObj ((pre i).naturality (edgeFunctor s)).symm)) := by
  obtain ⟨w, H⟩ := represents_toArrows ((simplicialNerveFunctor.map (diagramRestriction i)).app _ s)
  refine represents_congr ?_ w ((pre i).naturality _).symm (toFunctor_restriction i _) ?_ ?_
    (toFunctor_restriction i _) H
  · rw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
    rfl
  · exact squareSrc_restriction i s
  · exact squareTgt_restriction i s

/-- A functor to `Fun(S, C)`, for a small `S`, is a right adjoint if its composites with the
evaluations at the vertices of `S` are right adjoints. -/
private theorem exists_leftAdjoint_of_evalAtVertex {B C S : SSet.{u + 1}} [B.Quasicategory]
    [C.Quasicategory] [((ihom S).obj C).Quasicategory] [FunctorToTypes.Small.{u} S]
    (hB : IsPresentableQuasicategory.{u, u + 1} B) (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (G : B ⟶ (ihom S).obj C)
    (hG : ∀ x, ∃ F, IsQuasicategoryLeftAdjoint F (G ≫ evalAtVertex x C)) :
    ∃ F, IsQuasicategoryLeftAdjoint F G := by
  have h x := (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
    _ hB hC).1 (hG x)
  refine (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
    G hB (IsPresentableQuasicategory.functorQuasicategory hC)).2 ⟨?_, fun {K} _ c hc ↦ ?_⟩
  · choose κ hκ using fun x ↦ (h x).1
    obtain ⟨κ₀, hκ₀⟩ := hB.1.2
    let μ : Cardinal.{u} := max κ₀ (⨆ x, κ x)
    have hτ : (Order.succ μ).IsRegular :=
      Cardinal.isRegular_succ (hκ₀.1.isRegular.aleph0_le.trans (le_max_left _ _))
    refine ⟨Order.succ μ, hκ₀.1.of_le hτ ((le_max_left _ _).trans (Order.le_succ _)),
      inferInstance, fun {K} _ hK c hc ↦ ?_⟩
    have h' x : IsColimitDiagram ((c ≫ G) ≫ evalAtVertex x C) := (congrArg
      (IsColimitDiagram (K := K)) (Category.assoc c G (evalAtVertex x C))).mpr
        ((AccessibleProducts.isSmallKappaContinuous_of_le (hκ x) hτ
          (((le_ciSup Cardinal.bddAbove_of_small x).trans (le_max_right _ _)).trans
            (Order.le_succ _))).preserves_colimit hK c hc)
    exact (isColimitDiagram_functorSimplicialSet_iff (c ≫ G) fun x ↦
      ⟨_, (Category.assoc _ _ _).symm, h' x⟩).2 h'
  · exact ToposSpaceTensoring.isLimitDiagram_functorSimplicialSet_of_pointwise (c ≫ G) fun x ↦
      (congrArg (IsLimitDiagram (K := K)) (Category.assoc c G (evalAtVertex x C))).mpr
        ((h x).2 c hc)

/-- The functor `restrictionArrow i` has a left adjoint. -/
private theorem exists_leftAdjoint_restrictionArrow :
    ∃ F, IsQuasicategoryLeftAdjoint F (restrictionArrow i) := by
  refine exists_leftAdjoint_of_evalAtVertex isPresentableQuasicategory_catInfinity
    isPresentableQuasicategory_catInfinity _ fun x ↦ ?_
  obtain ⟨x, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases x
  · obtain ⟨F, hF⟩ := exists_leftAdjoint_diagramCategoryFunctor B
    refine ⟨F, (congrArg (IsQuasicategoryLeftAdjoint F) ?_).mp hF⟩
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (FibrantArrow.toArrows_evalAtVertex_zero catInfinitySimplicial.{u}))).symm
    exact (congrArg simplicialNerveFunctor.map (diagramRestriction_srcFunctor i)).symm.trans
      (simplicialNerveFunctor.map_comp _ _)
  · obtain ⟨F, hF⟩ := exists_leftAdjoint_diagramCategoryFunctor A
    refine ⟨F, (congrArg (IsQuasicategoryLeftAdjoint F) ?_).mp hF⟩
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (FibrantArrow.toArrows_evalAtVertex_one catInfinitySimplicial.{u}))).symm
    exact (congrArg simplicialNerveFunctor.map (diagramRestriction_tgtFunctor i)).symm.trans
      (simplicialNerveFunctor.map_comp _ _)

/-- The arrows of `Cat∞` that are right adjoints, with the left adjointable squares. -/
private abbrev rightAdjointArrows : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).Subcomplex :=
  admissibleArrows.{u} (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
    (fun _ _ _ _ _ _ _ _ β ↦ LeftAdjointable β)

/-- If `B` is categorically equivalent to a point, then an edge of `Cat∞` is sent by
`restrictionArrow i` to a left adjointable square if and only if it is a functor that preserves
`A`-indexed colimits between ∞-categories that have `A`-indexed colimits. -/
private theorem restrictionArrow_mem_iff
    (hB : categoricalEquivalences (SSet.stdSimplex.isTerminalObj₀.from B)) {n : ℕ}
    (σ : catInfinity.{u} _⦋n⦌) :
    (restrictionArrow i).app _ σ ∈ rightAdjointArrows.obj _ ↔
      ∀ θ : ⦋1⦌ ⟶ ⦋n⦌, HasColimitsOfShape A (edgeObj (catInfinity.{u}.map θ.op σ) 0).1 ∧
        HasColimitsOfShape A (edgeObj (catInfinity.{u}.map θ.op σ) 1).1 ∧
          PreservesColimitsOfShape A (edgeFunctor (catInfinity.{u}.map θ.op σ)) := by
  refine forall_congr' fun θ ↦ ?_
  have key : SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map θ.op
      ((restrictionArrow i).app _ σ)) =
        SSet.yonedaEquiv.symm (catInfinity.{u}.map θ.op σ) ≫ restrictionArrow i := by
    rw [← NatTrans.naturality_apply, SSet.yonedaEquiv_symm_comp]
  dsimp only
  rw [key]
  refine ((represents_restrictionArrow i _).condition_iff
    (E := fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
    (Q := fun _ _ _ _ _ _ _ _ β ↦ LeftAdjointable β)).trans
      (Iff.trans ⟨fun h ↦ h.2.2, fun h ↦ ?_⟩ (leftAdjointable_restriction_iff
        ((pre i).naturality (edgeFunctor _)).symm hB))
  exact ⟨(leftAdjointable_iff.1 h).1, (leftAdjointable_iff.1 h).2.1, h⟩

end Restriction

/-- The ∞-categories with colimits of the shapes `A a` are cut out by right adjoints. -/
private theorem colimitPreservingSubcategory_eq_iInf {𝒦 : ObjectProperty SSet.{u}} {I : Type*}
    {A B : I → SSet.{u}} (i : ∀ a, A a ⟶ B a) [∀ a, Mono (i a)]
    (hB : ∀ a, categoricalEquivalences (SSet.stdSimplex.isTerminalObj₀.from (B a)))
    (hA : ∀ a, 𝒦 (A a)) (h𝒦 : ∀ K, 𝒦 K → ∃ a, Nonempty (A a ≅ K)) :
    colimitPreservingSubcategory 𝒦 = ⨅ a, rightAdjointArrows.preimage (restrictionArrow (i a)) := by
  ext ⟨⟨n⟩⟩ σ
  refine Iff.trans ?_ ((Set.ext_iff.1 (Subfunctor.iInf_obj _ _) σ).trans Set.mem_iInter).symm
  refine (?_ : _ ↔ ∀ θ : ⦋1⦌ ⟶ ⦋n⦌, catInfinity.{u}.map θ.op σ ∈
    (colimitPreservingSubcategory 𝒦).obj _).trans ((forall_congr' fun θ ↦ ?_).trans
      (forall_comm.trans (forall_congr' fun a ↦ (restrictionArrow_mem_iff (i a) (hB a) σ).symm)))
  · exact ⟨fun h θ ↦ (colimitPreservingSubcategory 𝒦).map θ.op h,
      isEdgeDeterminedSubcomplex_iff.1 (catInfinitySubcategory_isEdgeDetermined _ _) n σ⟩
  · generalize catInfinity.{u}.map θ.op σ = s
    have hs : s = SSet.yonedaEquiv ((catInfinity.edgeEquiv _ _).symm (edgeFunctor s)).val :=
      (Equiv.symm_apply_eq _).1 (yonedaEquiv_symm_eq_edgeEquiv_symm s)
    have h := mem_catInfinitySubcategory_one_iff
      (P := fun X : SmallQuasicategory.{u} ↦ AdmitsColimitsIndexedBy 𝒦 X.1)
      (R := fun _ _ f ↦ PreservesColimitsIndexedBy 𝒦 f)
      (fun C _ ↦ PreservesColimitsIndexedBy.id 𝒦 C.1)
      ((catInfinity.edgeEquiv _ _).symm (edgeFunctor s))
    rw [← hs, Equiv.apply_symm_apply] at h
    refine h.trans ⟨fun h a ↦ ⟨h.1 (hA a), h.2.1 (hA a), h.2.2 (hA a)⟩, fun h ↦ ⟨?_, ?_, ?_⟩⟩
    all_goals
      intro K hK
      obtain ⟨a, ⟨e⟩⟩ := h𝒦 K hK
    · exact (h a).1.of_isCofinal (isCofinal_of_isIso e.hom)
    · exact (h a).2.1.of_isCofinal (isCofinal_of_isIso e.hom)
    · exact (h a).2.2.of_isCofinal (isCofinal_of_isIso e.hom)

/-- Every simplicial set embeds into one that is categorically equivalent to a point. -/
private theorem exists_mono_categoricalEquivalences (K : SSet.{u}) :
    ∃ (W : SSet.{u}) (i : K ⟶ W), Mono i ∧
      categoricalEquivalences (SSet.stdSimplex.isTerminalObj₀.from W) := by
  let D := MorphismProperty.factorizationData (MorphismProperty.monomorphisms SSet.{u})
    trivialKanFibrations (SSet.stdSimplex.isTerminalObj₀.from K)
  refine ⟨D.Z, D.i, D.hi, ?_⟩
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp D.p :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ D.hp
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from D.Z) D.p ▸
    categoricalEquivalence_of_rlp_monomorphisms h

end

/-- **The ∞-category of ∞-categories with colimits is presentable.** Let `𝒦` be an essentially small
class of small simplicial sets. Then the ∞-category of small ∞-categories with `𝒦`-indexed colimits
and functors that preserve them is presentable, and its forgetful functor to `Cat∞` has a left
adjoint. -/
theorem isPresentableQuasicategory_catInfinityColimit (𝒦 : ObjectProperty SSet.{u})
    [ObjectProperty.EssentiallySmall.{u} 𝒦] :
    IsPresentableQuasicategory.{u, u + 1} (catInfinityColimit.{u} 𝒦) ∧
      ∃ F, IsQuasicategoryLeftAdjoint F (catInfinityColimitToCatInfinity.{u} 𝒦) := by
  obtain ⟨Q, _, hQ, hQ'⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{u} 𝒦
  choose W i hi hW using exists_mono_categoricalEquivalences.{u}
  obtain ⟨hA, hι⟩ := quasicategory_and_categoricalFibrations_leftAdjointableArrows.{u}
  have H := isPresentableQuasicategory_and_rightAdjoint_iInf_preimage
    rightAdjointArrows.{u} (fun K : Subtype Q ↦ restrictionArrow (i K.1))
    isPresentableQuasicategory_catInfinity
    isPresentableQuasicategory_catInfinity.functorQuasicategory
    isPresentableQuasicategory_leftAdjointableArrows.1 hι
    isPresentableQuasicategory_leftAdjointableArrows.2
    (fun K ↦ exists_leftAdjoint_restrictionArrow (i K.1))
  rw [← colimitPreservingSubcategory_eq_iInf (𝒦 := 𝒦) (fun K : Subtype Q ↦ i K.1)
    (fun K ↦ hW K.1) (fun K ↦ hQ _ K.2) fun K hK ↦ by
      obtain ⟨L, hL, ⟨e⟩⟩ := hQ' K hK
      exact ⟨⟨L, hL⟩, ⟨e.symm⟩⟩] at H
  obtain ⟨_, h, F, hF⟩ := H
  let e := catInfinityColimitIsoSubcategory.{u} 𝒦
  have he : categoricalEquivalences e.inv := categoricalEquivalences.of_isIso e.inv
  have := quasicategory_catInfinityColimit 𝒦
  refine ⟨h.of_categoricalEquivalences he, F ≫ e.inv, ?_⟩
  rw [← catInfinityColimitIsoSubcategory_hom_ι]
  exact isQuasicategoryLeftAdjoint_comp _ _ _ _ hF
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((congrArg (AreHomotopic · _) e.inv_hom_id).mpr (.refl _))
      ((congrArg (AreHomotopic · _) e.hom_inv_id).mpr (.refl _)))

end HigherAlgebra.Presentable
