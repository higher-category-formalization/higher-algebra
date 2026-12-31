module

public import HigherAlgebra.Stable.ColimitConesOfFiberSequences
public import HigherAlgebra.Stable.FibersOfConnectiveColimits
public import HigherToposTheory.Chapter6.CechDecalage
public import HigherToposTheory.Chapter6.FunctorFamilies
import HigherAlgebra.Stable.Evaluation
import HigherAlgebra.Stable.SuspensionLoopClass
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Limits.PullbackCancellation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.CechShiftedSquares
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

/-!
# Resolutions in the left class of a t-structure

Let `C` be a stable ∞-category with a t-structure `(P, Q)`. We consider the augmented simplicial
objects of `C` that are geometric realizations and have all their values in `P`, as objects of the
stable ∞-category of all augmented simplicial objects.

The shift of such a resolution `Y` has the terms `Y_{n+1}`, and it has a projection to `Y`. We show
that the fiber of this projection is again a resolution with values in `P`. In the degrees `n ≥ 0`
the projection has a section, and in the degree `-1` the fiber is the fiber of `Y₀ ⟶ Y₋₁`.

In a stable ∞-category the fiber of an edge `p` is also the fiber of a map from the term of degree
`n + 1` to the term of degree `n` in the Čech nerve of `p`. So all terms of the Čech nerve of the
projection from the shift are resolutions with values in `P`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite
open HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- The arrow of the shift at the object `a` is the projection `a ⋆ [0] ⟶ a`. -/
theorem lift_nerveVertex_comp_augmentedShiftArrow (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (nerveVertex a : augmentedSimplicialObjectIndex _⦋0⦌)) ≫
      augmentedShiftArrow.{u} =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (augmentedShiftProjection.{u}.app a) :
        augmentedSimplicialObjectIndex.{u} _⦋1⦌) := by
  let x : ((Δ[1] : SSet.{u}) ⊗ augmentedSimplicialObjectIndex.{u}) _⦋1⦌ := SSet.yonedaEquiv
    (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (nerveVertex a : augmentedSimplicialObjectIndex _⦋0⦌)))
  let y := ((SSet.stdSimplex.isoNerve.{u} 1).hom ▷ augmentedSimplicialObjectIndex.{u}).app _ x
  have key : SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (nerveVertex a : augmentedSimplicialObjectIndex _⦋0⦌)) ≫
        augmentedShiftArrow.{u}) =
      (nerveMap (Functor.uncurry.obj augmentedShiftArrowCurried.{u})).app (op ⦋1⦌)
        (y.1.prod' y.2) :=
    congrArg ((nerveMap (Functor.uncurry.obj augmentedShiftArrowCurried.{u})).app (op ⦋1⦌))
      (nerveProdComparison_app _ _ _ y)
  apply SSet.yonedaEquiv.injective
  refine key.trans (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans (?_ : _ = augmentedShiftProjection.{u}.app a)
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id (𝟭 _) a)).trans (Category.comp_id _)

variable {C : SSet.{u}} [C.Quasicategory]

/-! ### The shift of an augmented simplicial object -/

/-- The object `[n]` of the opposite augmented simplex category. -/
private abbrev ordinal (n : ℕ) : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj (WithInitial.of ⦋n⦌))

/-- The empty ordinal as an object of the opposite augmented simplex category. -/
private abbrev emptyOrdinal : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj WithInitial.star)

private theorem inclusion_app_degree (n : ℕ) :
    simplicialObjectAugmentationInclusion.{u}.app (op ⦋0⦌)
      ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
        (nerveVertex (op (AsSmall.up.obj ⦋n⦌)))) = nerveVertex (ordinal n) := by
  let i := nerveOpIso (AsSmall.{u} SimplexCategory)
  have h : i.hom ≫ simplicialObjectAugmentationInclusion.{u} = nerveMap
      (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op := by
    rw [simplicialObjectAugmentationInclusion_eq]
    exact i.hom_inv_id_assoc _
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans
    (ComposableArrows.ext₀ rfl)

private theorem exists_degree (k : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    ∃ n : ℕ, k = (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
      (nerveVertex (op (AsSmall.up.obj ⦋n⦌))) := by
  let i := nerveOpIso (AsSmall.{u} SimplexCategory)
  obtain ⟨x, rfl⟩ : ∃ x, k = i.hom.app (op ⦋0⦌) x := ⟨i.inv.app (op ⦋0⦌) k,
    (show i.hom.app (op ⦋0⦌) (i.inv.app (op ⦋0⦌) k) = k from
      ConcreteCategory.congr_hom (congr_app i.inv_hom_id (op ⦋0⦌)) k).symm⟩
  exact ⟨(AsSmall.down.obj (nerveEquiv x).unop).len, congrArg _
    (nerveEquiv.injective (nerveEquiv_nerveVertex _).symm)⟩

private theorem nonempty_edge_degree_zero (k : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    Nonempty (Edge k ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
      (nerveVertex (op (AsSmall.up.obj ⦋0⦌))))) := by
  obtain ⟨n, rfl⟩ := exists_degree k
  exact ⟨(nerve.edgeMk (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).op).map _⟩

omit [C.Quasicategory] in
/-- A simplicial resolution `V` is a colimit cone with the cone point `V₋₁` and the values `Vₙ`.
Each vertex of the base has an edge to the vertex of degree zero. -/
theorem _root_.HigherToposTheory.IsSimplicialResolution.exists_cone
    {V : AugmentedSimplicialObjectIn C} (hV : IsSimplicialResolution V) :
    ∃ (g : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ C)
      (k₀ : (simplexCategoryNerve.{u}).op _⦋0⦌), IsColimitDiagram g ∧
        colimitConeApex g = V.app (op ⦋0⦌) augmentedEmptyVertex ∧
          (∀ k, ∃ n : ℕ, coneValue g k = V.app (op ⦋0⦌) (augmentedSimplexVertex n)) ∧
            coneValue g k₀ = V.app (op ⦋0⦌) (augmentedSimplexVertex 0) ∧
              ∀ k, Nonempty (Edge k k₀) := by
  have hi (n : ℕ) : simplicialObjectAugmentationIso.{u}.hom.app (op ⦋0⦌)
      ((simplicialJoinInl _ Δ[0]).app (op ⦋0⦌)
        ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
          (nerveVertex (op (AsSmall.up.obj ⦋n⦌))))) = augmentedSimplexVertex n :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app simplicialObjectAugmentationIso_inl.{u}
      (op ⦋0⦌)) _).trans (inclusion_app_degree n)
  rw [IsSimplicialResolution, augmentedSimplicialObjectConeEquiv_apply] at hV
  refine ⟨_, _, hV, ?_, fun k ↦ ?_, congrArg (V.app (op ⦋0⦌)) (hi 0), nonempty_edge_degree_zero⟩
  · exact congrArg (V.app (op ⦋0⦌)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app simplicialObjectAugmentationIso_inr.{u} (op ⦋0⦌)) _)
  · obtain ⟨n, rfl⟩ := exists_degree k
    exact ⟨n, congrArg (V.app (op ⦋0⦌)) (hi n)⟩

omit [C.Quasicategory] in
/-- The value of a Čech nerve of `f : c ⟶ d` at the vertex of degree zero is `c`. -/
theorem _root_.HigherToposTheory.IsCechNerveOf.app_vertex_zero {V : AugmentedSimplicialObjectIn C}
    {c d : C _⦋0⦌} {f : Edge c d} (hV : IsCechNerveOf V f) :
    V.app (op ⦋0⦌) (augmentedSimplexVertex 0) = c := by
  refine Eq.trans ?_ hV.degree_zero
  rw [AugmentedSimplicialObjectIn.forget_degree]
  change _ = SSet.yonedaEquiv (SSet.const (augmentedSimplexVertex 0) ≫ V)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

omit [C.Quasicategory] in
private theorem HasFiberSequence.exists_of_edge_eq {a x b x' b' : C _⦋0⦌} {f : Edge a x}
    {g : Edge x b} (h : HasFiberSequence f g) {g' : Edge x' b'} (hg : g.edge = g'.edge) :
    ∃ f' : Edge a x', HasFiberSequence f' g' := by
  obtain rfl := g.src_eq.symm.trans ((congrArg _ hg).trans g'.src_eq)
  obtain rfl := g.tgt_eq.symm.trans ((congrArg _ hg).trans g'.tgt_eq)
  obtain rfl : g = g' := Edge.ext hg
  exact ⟨f, h⟩

omit [C.Quasicategory] in
private theorem HasFiberSequence.exists_of_eq {a x b x' b' : C _⦋0⦌} {f : Edge a x}
    {g : Edge x b} (h : HasFiberSequence f g) (hx : x = x') (hb : b = b') :
    ∃ (f' : Edge a x') (g' : Edge x' b'), HasFiberSequence f' g' := by
  subst hx hb
  exact ⟨f, g, h⟩

private theorem yonedaEquiv_δ_one {D : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ D) :
    D.δ 1 (SSet.yonedaEquiv F) = F.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const, SSet.const_comp,
    SSet.yonedaEquiv_const]

private theorem yonedaEquiv_δ_zero {D : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ D) :
    D.δ 0 (SSet.yonedaEquiv F) = F.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const, SSet.const_comp,
    SSet.yonedaEquiv_const]

private theorem curry_braiding_comp_evalAtVertex {S T D : SSet.{u}} (v : S _⦋0⦌) (G : T ⊗ S ⟶ D) :
    curry ((β_ S T).hom ≫ uncurry (curry G)) ≫ evalAtVertex v D =
      lift (𝟙 T) (SSet.const v) ≫ G := by
  rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom, uncurry_curry]

/-- The projection from the shift of an augmented simplicial object, as an edge of the quasicategory
of augmented simplicial objects. -/
noncomputable def shiftEdge (Y : AugmentedSimplicialObjectIn C) :
    Edge (SSet.functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C Y.decalage)
      (SSet.functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C Y) :=
  Edge.mk (SSet.yonedaEquiv (SliceClassification.swapFamily Y.decalageTransformation))
    ((yonedaEquiv_δ_one _).trans ((SliceClassification.swapFamily_app _ _).trans
      (congrArg _ Y.decalageTransformation_comp_arrowEndpoint_zero)))
    ((yonedaEquiv_δ_zero _).trans ((SliceClassification.swapFamily_app _ _).trans
      (congrArg _ Y.decalageTransformation_comp_arrowEndpoint_one)))

omit [C.Quasicategory] in
/-- The value of the projection from the shift at the object `a` is the value of the augmented
simplicial object on `a ⋆ [0] ⟶ a`. -/
theorem shiftEdge_map_evalAtVertex_edge (Y : AugmentedSimplicialObjectIn C)
    (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    ((shiftEdge Y).map (evalAtVertex (nerveVertex a) C)).edge =
      Y.app (op ⦋1⦌) (ComposableArrows.mk₁ (augmentedShiftProjection.{u}.app a)) := by
  have h : SliceClassification.swapFamily Y.decalageTransformation ≫
      evalAtVertex (nerveVertex a : augmentedSimplicialObjectIndex _⦋0⦌) C =
        SSet.yonedaEquiv.symm (Y.app (op ⦋1⦌)
          (ComposableArrows.mk₁ (augmentedShiftProjection.{u}.app a))) := by
    change curry ((β_ _ _).hom ≫ uncurry (curry (augmentedShiftArrow ≫ Y))) ≫ _ = _
    refine (curry_braiding_comp_evalAtVertex _ _).trans ?_
    rw [← Category.assoc]
    exact (congrArg (· ≫ Y) (lift_nerveVertex_comp_augmentedShiftArrow a)).trans
      (SSet.yonedaEquiv_symm_comp _ _)
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg _ h).trans (Equiv.apply_symm_apply _ _))

private theorem shiftProjection_section (n : ℕ) :
    ∃ s : ordinal.{u} n ⟶ augmentedShift.{u}.obj (ordinal n),
      s ≫ augmentedShiftProjection.{u}.app (ordinal n) = 𝟙 _ := by
  refine ⟨(AsSmall.up.map (WithInitial.incl.map (SimplexCategory.σ (Fin.last n)))).op, ?_⟩
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact Fin.predAbove_last_castSucc

variable {P Q : ObjectProperty C.HomotopyCategory}

/-- Let `Y` be a simplicial resolution whose values in the degrees `n ≥ 0` lie in the left class of
a t-structure. Then the fiber of `Y₀ ⟶ Y₋₁` lies in the left class. -/
private theorem left_fiber_augmentation (hC : IsStable C) (h : IsTStructure P Q)
    {Y : AugmentedSimplicialObjectIn C} (hY : IsSimplicialResolution Y)
    (hP : ∀ n : ℕ, P (mk (Y.app (op ⦋0⦌) (nerveVertex (ordinal n))))) {a x b : C _⦋0⦌}
    {f : Edge a x} {g : Edge x b} (hf : HasFiberSequence f g) (hg : g.edge =
      Y.app (op ⦋1⦌) (ComposableArrows.mk₁ (augmentedShiftProjection.{u}.app emptyOrdinal))) :
    P (mk a) := by
  obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  let k₀ := (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
    (nerveVertex (op (AsSmall.up.obj ⦋0⦌)))
  let i := simplicialObjectAugmentationIso.{u}
  rw [IsSimplicialResolution, augmentedSimplicialObjectConeEquiv_apply] at hY
  have hi (n : ℕ) : i.hom.app (op ⦋0⦌) ((simplicialJoinInl _ Δ[0]).app (op ⦋0⦌)
      ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
        (nerveVertex (op (AsSmall.up.obj ⦋n⦌))))) = nerveVertex (ordinal n) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app simplicialObjectAugmentationIso_inl.{u}
      (op ⦋0⦌)) _).trans (inclusion_app_degree n)
  have hz : i.hom.app (op ⦋0⦌) (SSet.yonedaEquiv
      (simplicialJoinInr (simplexCategoryNerve.{u}).op Δ[0])) = nerveVertex emptyOrdinal :=
    ConcreteCategory.congr_hom (NatTrans.congr_app simplicialObjectAugmentationIso_inr.{u}
      (op ⦋0⦌)) _
  have hinv {n : ℕ} (x) : i.inv.app (op ⦋n⦌) (i.hom.app (op ⦋n⦌) x) = x :=
    ConcreteCategory.congr_hom (congr_app i.hom_inv_id (op ⦋n⦌)) x
  have hhom {n : ℕ} (x) : i.hom.app (op ⦋n⦌) (i.inv.app (op ⦋n⦌) x) = x :=
    ConcreteCategory.congr_hom (congr_app i.inv_hom_id (op ⦋n⦌)) x
  let e₀ : Edge (X := augmentedSimplicialObjectIndex.{u}) (nerveVertex (ordinal 0))
    (nerveVertex emptyOrdinal) := nerve.edgeMk (augmentedShiftProjection.{u}.app emptyOrdinal)
  let e : Edge ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) k₀)
      (SSet.yonedaEquiv (simplicialJoinInr (simplexCategoryNerve.{u}).op Δ[0])) :=
        (e₀.map i.inv).ofEq ((congrArg (i.inv.app (op ⦋0⦌)) (hi 0)).symm.trans (hinv _))
          ((congrArg (i.inv.app (op ⦋0⦌)) hz).symm.trans (hinv _))
  obtain ⟨f', hf'⟩ := hf.exists_of_edge_eq (g' := e.map (i.hom ≫ Y))
    (hg.trans (congrArg (Y.app (op ⦋1⦌)) (hhom _).symm))
  refine h.left_of_isColimitDiagram hC (i.hom ≫ Y) hY k₀
    nonempty_edge_degree_zero (fun k ↦ ?_) e hf'
  obtain ⟨n, rfl⟩ := exists_degree k
  have := hP n
  rw [← hi n] at this
  exact this

private theorem exists_eq_nerveVertex (v : augmentedSimplicialObjectIndex.{u} _⦋0⦌) :
    (∃ n : ℕ, v = nerveVertex (ordinal n)) ∨ v = nerveVertex emptyOrdinal := by
  obtain ⟨⟨⟨a⟩⟩, rfl⟩ := nerveEquiv.symm.surjective v
  cases a with
  | of n => exact .inl ⟨n.len, rfl⟩
  | star => exact .inr rfl

/-- An augmented simplicial object is a resolution in `P` if it is a geometric realization and all
its values, also the one in degree `-1`, lie in `P`. -/
structure IsResolutionIn (P : ObjectProperty C.HomotopyCategory)
    (Y : ((ihom augmentedSimplicialObjectIndex.{u}).obj C) _⦋0⦌) : Prop where
  /-- The augmented simplicial object is a geometric realization. -/
  isSimplicialResolution :
    IsSimplicialResolution ((SSet.functionSpaceVertexEquiv augmentedSimplicialObjectIndex C).symm Y)
  /-- The values lie in `P`. -/
  prop (v : augmentedSimplicialObjectIndex.{u} _⦋0⦌) :
    P (mk ((evalAtVertex v C).app (op ⦋0⦌) Y))

omit [C.Quasicategory] in
private theorem evalAtVertex_app (Y : AugmentedSimplicialObjectIn C)
    (v : augmentedSimplicialObjectIndex.{u} _⦋0⦌) : (evalAtVertex v C).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv augmentedSimplicialObjectIndex C Y) = Y.app (op ⦋0⦌) v :=
  evalAtVertex_app_functionSpaceVertexEquiv _ _

omit [C.Quasicategory] in
private theorem prop_of_eq {y y' : C _⦋0⦌} (h : y = y') (hy : P (mk y)) : P (mk y') :=
  h ▸ hy

/-- The shift of a resolution in `P` is a resolution in `P`. -/
theorem IsResolutionIn.decalage {Y : AugmentedSimplicialObjectIn C}
    (hY : IsResolutionIn P (SSet.functionSpaceVertexEquiv _ C Y)) :
    IsResolutionIn P (SSet.functionSpaceVertexEquiv _ C Y.decalage) where
  isSimplicialResolution := by
    rw [Equiv.symm_apply_apply]
    exact Y.isGeometricRealization_decalage.2
  prop v := prop_of_eq (evalAtVertex_app Y.decalage v).symm
    (prop_of_eq (evalAtVertex_app Y _)
      (hY.prop ((nerveMap augmentedShift.{u}).app (op ⦋0⦌) v)))

/-- The fiber of the projection from the shift of a resolution in the left class of a t-structure is
a resolution in the left class. -/
theorem IsResolutionIn.fiber (hC : IsStable C) (h : IsTStructure P Q)
    {Y : AugmentedSimplicialObjectIn C}
    (hY : IsResolutionIn P (SSet.functionSpaceVertexEquiv _ C Y))
    {F : ((ihom augmentedSimplicialObjectIndex.{u}).obj C) _⦋0⦌} {f} (hf : HasFiberSequence
      (a := F) f (shiftEdge Y)) : IsResolutionIn P F where
  isSimplicialResolution := by
    have h₁ := hY.isSimplicialResolution
    have h₀ := hY.decalage.isSimplicialResolution
    rw [IsSimplicialResolution, augmentedSimplicialObjectConeEquiv_apply] at h₀ h₁ ⊢
    exact hf.isColimitDiagram_left hC h₀ h₁
  prop v := by
    have hv := hf.map (isExact_evalAtVertex hC v)
    have hP := hY.decalage.prop v
    obtain ⟨n, rfl⟩ | rfl := exists_eq_nerveVertex v
    · obtain ⟨s, hs⟩ := shiftProjection_section.{u} n
      obtain ⟨_, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
      let t : Edge (X := augmentedSimplicialObjectIndex.{u}) _ _ := nerve.edgeMk s
      let q : Edge (X := augmentedSimplicialObjectIndex.{u}) _ _ :=
        nerve.edgeMk (augmentedShiftProjection.{u}.app (ordinal n))
      have htq : homMk (t.map Y) ≫ homMk (q.map Y) = 𝟙 _ := by
        obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff _ _ _).2 hs
        exact (SSet.HomotopyCategory.homMk_comp_homMk (c.map Y)).trans
          ((congrArg (fun r ↦ homMk (r.map Y)) (nerve.edgeMk_id _)).trans
            ((congrArg homMk (Edge.map_id _ Y)).trans (SSet.HomotopyCategory.homMk_id _)))
      obtain ⟨f', hf'⟩ := hv.exists_of_edge_eq (g' := q.map Y)
        (shiftEdge_map_evalAtVertex_edge Y _)
      exact h.left_of_section hC hf' (prop_of_eq ((evalAtVertex_app Y.decalage _).trans
        (congrArg (Y.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))) hP) (homMk (t.map Y)) htq
    · refine left_fiber_augmentation hC h ?_ (fun n ↦ ?_) hv (shiftEdge_map_evalAtVertex_edge Y _)
      · simpa only [Equiv.symm_apply_apply] using hY.isSimplicialResolution
      · exact prop_of_eq (evalAtVertex_app Y _) (hY.prop _)

/-! ### The Čech nerve in a stable quasicategory -/

private theorem yonedaEquiv_symm_mk₁_app {J : Type u} [Category.{u} J] {a b : J} (g : a ⟶ b) :
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g : (nerve J) _⦋1⦌)).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0) = nerveVertex a ∧
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g : (nerve J) _⦋1⦌)).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 1) = nerveVertex b := by
  have h := (SSet.yonedaEquiv (X := nerve J) (n := ⦋1⦌)).apply_symm_apply
    (ComposableArrows.mk₁ g)
  exact ⟨(yonedaEquiv_δ_one _).symm.trans ((congrArg _ h).trans (ComposableArrows.ext₀ rfl)),
    (yonedaEquiv_δ_zero _).symm.trans ((congrArg _ h).trans (ComposableArrows.ext₀ rfl))⟩

private theorem augmentedShiftArrow_app (a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) :
    augmentedShiftArrow.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0, nerveVertex a) =
        nerveVertex (augmentedShift.obj a) ∧
      augmentedShiftArrow.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1, nerveVertex a) =
        nerveVertex a := by
  have h (i : Fin 2) := ConcreteCategory.congr_hom (NatTrans.congr_app
    (lift_nerveVertex_comp_augmentedShiftArrow a) (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm i)
  exact ⟨(h 0).trans (yonedaEquiv_symm_mk₁_app _).1, (h 1).trans (yonedaEquiv_symm_mk₁_app _).2⟩

/-- Let `W` be a Čech nerve of an edge `p` of a stable quasicategory. The fiber of `p` is also the
fiber of a map from the term of degree `n + 1` to the term of degree `n`. -/
private theorem exists_hasFiberSequence_of_isCechNerveOf (hC : IsStable C)
    {W : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {p : Edge c d} (hW : IsCechNerveOf W p)
    (n : ℕ) : ∃ (a : C _⦋0⦌) (f : Edge a c)
      (f' : Edge a (W.app (op ⦋0⦌) (nerveVertex (ordinal (n + 1)))))
      (g' : Edge (W.app (op ⦋0⦌) (nerveVertex (ordinal (n + 1))))
        (W.app (op ⦋0⦌) (nerveVertex (ordinal n)))),
      HasFiberSequence f p ∧ HasFiberSequence f' g' := by
  let e := augmentedEdgeToEmpty.{u} (ordinal n)
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := ((Δ[1] : SSet.{u}) ◁ e) ≫ augmentedShiftArrow ≫ W
  have hs : IsPullbackSquare s := by
    have h := (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1
      (AugmentedSimplicialObjectIn.isCartesianEdge_decalageTransformation_of_isCechNerve hW.1 n)
    rwa [uncurry_natural_left, AugmentedSimplicialObjectIn.decalageTransformation,
      uncurry_curry] at h
  let t := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ s
  have ht : IsPullbackSquare t := (isPullbackSquare_swap s).2 hs
  obtain ⟨T, hT, hl, ho⟩ := exists_prism_isFiberSequence ht (hC.hasFiber _)
  obtain ⟨f₁, g₁, h₁⟩ := hl.exists_hasFiberSequence
  obtain ⟨f₂, z, g₂, q, hs₂⟩ := exists_isSquareWithSides (outerSquareInclusion ≫ T)
  have h₂ : HasFiberSequence f₂ g₂ := ⟨_, _, _, _, ho, hs₂⟩
  have hv (i j : Fin 2) : (rightSquareInclusion ≫ T).app (op ⦋0⦌) (squareShapeVertex i j) =
      W.app (op ⦋0⦌) (augmentedShiftArrow.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j,
        e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i))) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hT (op ⦋0⦌)) _
  have he := yonedaEquiv_symm_mk₁_app (augmentedEmptyIsTerminal.from (ordinal.{u} n))
  have hs0 : augmentedShiftArrow.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0,
      nerveVertex (ordinal n)) = nerveVertex (ordinal (n + 1)) :=
    (augmentedShiftArrow_app _).1.trans (ComposableArrows.ext₀ rfl)
  have hl0 : (leftSquareInclusion ≫ T).app (op ⦋0⦌) (squareShapeVertex 1 0) =
      W.app (op ⦋0⦌) (nerveVertex (ordinal (n + 1))) :=
    (hv 0 0).trans (congrArg _ ((congrArg (fun x ↦ augmentedShiftArrow.{u}.app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0, x)) he.1).trans hs0))
  have hl1 : (leftSquareInclusion ≫ T).app (op ⦋0⦌) (squareShapeVertex 1 1) =
      W.app (op ⦋0⦌) (nerveVertex (ordinal n)) :=
    (hv 0 1).trans (congrArg _ ((congrArg (fun x ↦ augmentedShiftArrow.{u}.app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 1, x)) he.1).trans (augmentedShiftArrow_app _).2))
  obtain ⟨f', g', h'⟩ := h₁.exists_of_eq hl0 hl1
  have hg : g₂.edge = p.edge := by
    apply SSet.yonedaEquiv.symm.injective
    have ho1 : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
        outerSquareInclusion = lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
          rightSquareInclusion := by
      rw [outerSquareInclusion, rightSquareInclusion, lift_map, lift_map, SSet.const_comp,
        SSet.const_comp]
      rfl
    have ht1 : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ t =
        lift (𝟙 _) (SSet.const (nerveVertex emptyOrdinal)) ≫ augmentedShiftArrow ≫ W := by
      dsimp only [t, s]
      rw [← Category.assoc, lift_braiding_hom, ← Category.assoc, lift_whiskerLeft, SSet.const_comp]
      exact congrArg (fun x ↦ lift (𝟙 _) (SSet.const x) ≫ augmentedShiftArrow ≫ W) he.2
    have hp : (ComposableArrows.mk₁ (augmentedShiftProjection.{u}.app emptyOrdinal) :
        augmentedSimplicialObjectIndex.{u} _⦋1⦌) = augmentationEdge :=
      ComposableArrows.ext₁ rfl rfl (augmentedEmptyIsTerminal.hom_ext _ _)
    calc
      _ = _ := hs₂.bottom
      _ = _ := (Category.assoc _ _ T).symm.trans ((congrArg (· ≫ T) ho1).trans
        ((Category.assoc _ _ T).trans ((congrArg (_ ≫ ·) hT).trans ht1)))
      _ = _ := (Category.assoc _ _ W).symm.trans
        (congrArg (· ≫ W) (lift_nerveVertex_comp_augmentedShiftArrow _))
      _ = _ := (SSet.yonedaEquiv_symm_comp _ _).trans
        (congrArg SSet.yonedaEquiv.symm ((congrArg (W.app (op ⦋1⦌)) hp).trans hW.2))
  obtain ⟨f, hf⟩ := h₂.exists_of_edge_eq hg
  exact ⟨_, f, f', g', hf, h'⟩

/-- The resolutions in the left class of a t-structure are closed under extensions. -/
theorem IsResolutionIn.of_hasFiberSequence (hC : IsStable C) (h : IsTStructure P Q)
    {F Z G : ((ihom augmentedSimplicialObjectIndex.{u}).obj C) _⦋0⦌} {f : Edge F Z} {g : Edge Z G}
    (hfg : HasFiberSequence f g) (hF : IsResolutionIn P F) (hG : IsResolutionIn P G) :
    IsResolutionIn P Z where
  isSimplicialResolution := by
    have h₁ := hF.isSimplicialResolution
    have h₀ := hG.isSimplicialResolution
    rw [IsSimplicialResolution, augmentedSimplicialObjectConeEquiv_apply] at h₀ h₁ ⊢
    exact hfg.isColimitDiagram_middle hC h₁ h₀
  prop v := by
    have hp := h.isTruncationPair_add_one hC (-1)
    rw [neg_add_cancel, shift_zero hC h.1] at hp
    exact hp.left_of_hasFiberSequence hC (hfg.map (isExact_evalAtVertex hC v)) (hF.prop v)
      (hG.prop v)

/-- Let `Y` be a resolution in the left class of a t-structure. The terms of the Čech nerve of the
projection from the shift of `Y` are resolutions in the left class. -/
theorem IsResolutionIn.of_isCechNerveOf (hC : IsStable C) (h : IsTStructure P Q)
    {Y : AugmentedSimplicialObjectIn C}
    (hY : IsResolutionIn P (SSet.functionSpaceVertexEquiv _ C Y))
    {W : AugmentedSimplicialObjectIn ((ihom augmentedSimplicialObjectIndex.{u}).obj C)}
    (hW : IsCechNerveOf W (shiftEdge Y)) (n : ℕ) :
    IsResolutionIn P (W.app (op ⦋0⦌) (nerveVertex (op (AsSmall.up.obj (WithInitial.of ⦋n⦌))))) := by
  induction n with
  | zero =>
    exact hW.app_vertex_zero ▸ hY.decalage
  | succ n ih =>
    obtain ⟨F, f, f', g', hf, hg⟩ := exists_hasFiberSequence_of_isCechNerveOf
      (IsStable.functorCategory _ hC) hW n
    exact .of_hasFiberSequence hC h hg (hY.fiber hC h hf) ih

end HigherAlgebra.Stable
