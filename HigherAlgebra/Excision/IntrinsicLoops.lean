module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.Pointed.LoopFunctor
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SmallLimitReduction
import all HigherAlgebra.Excision.LoopComparison
import all HigherAlgebra.Pointed.SuspensionColimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Intrinsic loops on reduced excisive functors

For HA 1.4.2.16, write E for the full subcategory of reduced excisive
functors. Evaluating the suspension family gives squares in E with
corners F, zero, zero and F after suspension. These are loop squares in E
itself, even if the target of the functors has no zero object.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherToposTheory.CoefficientSheafIntersection
open LeanFormalizations.Quasicategories (IsPointed IsZero IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

-- An endofunctor taking its values in zero objects preserves all colimits.
omit [D.Quasicategory] in
private theorem zeroCorner (D : SSet.{u}) (hC : IsPointed C)
    (u : C ⟶ C) (hu : ∀ x, IsZero C (u.app (op ⦋0⦌) x)) :
    let E := reducedExcisiveFunctors C D
    ∃ f : (E : SSet.{u}) ⟶ (E : SSet.{u}), f ≫ E.ι = E.ι ≫ (pre u).app D := by
  refine restrictMap _ fun F he hr => ?_
  rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  refine ⟨fun σ hσ => he (σ ≫ u) ?_, fun x _ => hr _ (hu x).2⟩
  exact HigherAlgebra.Pointed.endpointColimit hC u (fun x => (hu x).2)
    (horn20RightConeIsoSquare.hom ≫ σ) hσ

omit [D.Quasicategory] in
private theorem cornerMap (hC : IsPointed C)
    {s : C ⟶ (ihom Q).obj C} (hs : IsSuspensionSection s)
    {T : (reducedExcisiveFunctors C D : SSet.{u}) ⟶ (reducedExcisiveFunctors C D : SSet.{u})}
    (hT : T ≫ (reducedExcisiveFunctors C D).ι =
      (reducedExcisiveFunctors C D).ι ≫ (pre (suspension s)).app D)
    (v : Q _⦋0⦌) :
    let E := reducedExcisiveFunctors C D
    ∃ f : (E : SSet.{u}) ⟶ (E : SSet.{u}),
      f ≫ E.ι = E.ι ≫ (pre (s ≫ evalAtVertex v C)).app D := by
  intro E
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
  obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
  rw [show v = squareShapeVertex i j from Prod.ext hi.symm hj.symm]
  fin_cases i <;> fin_cases j
  · refine ⟨𝟙 _, ?_⟩
    change 𝟙 _ ≫ E.ι = E.ι ≫ (pre (s ≫ evalAtVertex (squareShapeVertex 0 0) C)).app D
    rw [hs.comp_evalAtVertex_zero_zero, pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  · exact zeroCorner D hC _ fun x => (hs.isSuspensionSquare x).zero_one
  · exact zeroCorner D hC _ fun x => (hs.isSuspensionSquare x).one_zero
  · exact ⟨T, hT⟩

-- Exchange the square and source variables, keeping the functor as parameter.
private noncomputable def ambientSquares (s : C ⟶ (ihom Q).obj C) (D : SSet.{u}) :
    (reducedExcisiveFunctors C D : SSet.{u}) ⟶ (ihom Q).obj ((ihom C).obj D) :=
  curry (evaluated s (reducedExcisiveFunctors C D).ι) ≫ (functorSwapIso C Q D).hom

omit [C.Quasicategory] [D.Quasicategory] in
private theorem ambient_corner (s : C ⟶ (ihom Q).obj C) (D : SSet.{u}) (v : Q _⦋0⦌) :
    ambientSquares s D ≫ evalAtVertex v ((ihom C).obj D) =
      (reducedExcisiveFunctors C D).ι ≫ (pre (s ≫ evalAtVertex v C)).app D := by
  unfold ambientSquares
  rw [Category.assoc, functorSwapIso_hom_evalAtVertex]
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, evaluated_corner, uncurry_pre_app]

-- Restrict the evaluated family to E before comparing it to loop squares.
omit [D.Quasicategory] in
private theorem liftSquares (hC : IsPointed C)
    {s : C ⟶ (ihom Q).obj C} (hs : IsSuspensionSection s)
    {T : (reducedExcisiveFunctors C D : SSet.{u}) ⟶ (reducedExcisiveFunctors C D : SSet.{u})}
    (hT : T ≫ (reducedExcisiveFunctors C D).ι =
      (reducedExcisiveFunctors C D).ι ≫ (pre (suspension s)).app D) :
    let E := reducedExcisiveFunctors C D
    ∃ a : (E : SSet.{u}) ⟶ (ihom Q).obj (E : SSet.{u}),
      a ≫ (ihom Q).map E.ι = ambientSquares s D := by
  intro E
  let g := uncurry (ambientSquares s D)
  have vert (p : (Q ⊗ (E : SSet.{u})) _⦋0⦌) : g.app _ p ∈ E.obj (op ⦋0⦌) := by
    obtain ⟨f, hf⟩ := cornerMap hC hs hT p.1
    have e := (ambient_corner s D p.1).trans hf.symm
    rw [comp_evalAtVertex] at e
    have hv : (CartesianMonoidalCategory.lift (SSet.const p.1) (𝟙 (E : SSet.{u}))).app
        (op ⦋0⦌) p.2 = p :=
      Prod.ext (const_app_zero_vertex p.1 p.2) rfl
    have h := ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) p.2
    have hp : g.app (op ⦋0⦌) p = (f.app _ p.2).val :=
      (congrArg (g.app (op ⦋0⦌)) hv.symm).trans h
    rw [hp]
    exact (f.app _ p.2).2
  have hg : Subcomplex.range g ≤ E :=
    le_inf (range_le_fullSubcategory_of_vertices _ g fun p =>
      (mem_fullSubcategory_obj_zero _ _).mp (vert p).1)
      (range_le_fullSubcategory_of_vertices _ g fun p =>
        (mem_fullSubcategory_obj_zero _ _).mp (vert p).2)
  refine ⟨curry (Subcomplex.lift g hg), ?_⟩
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]

-- Evaluation at c of the ambient square at F is F applied to the suspension square at c.
omit [C.Quasicategory] [D.Quasicategory] in
private theorem ambient_eval (s : C ⟶ (ihom Q).obj C)
    (x : (reducedExcisiveFunctors C D : SSet.{u}) _⦋0⦌) (c : C _⦋0⦌) :
    (functionSpaceVertexEquiv Q _).symm ((ambientSquares s D).app _ x) ≫ evalAtVertex c D =
      (functionSpaceVertexEquiv Q C).symm (s.app _ c) ≫
        (functionSpaceVertexEquiv C D).symm x.val := by
  let H := (reducedExcisiveFunctors C D).ι
  have e : ambientSquares s D ≫ (ihom Q).map (evalAtVertex c D) =
      CartesianMonoidalCategory.lift (SSet.const c) (𝟙 _) ≫ evaluated s H := by
    rw [ambientSquares, Category.assoc, ← functorSwapIso_inv_evalAtVertex C Q D c,
      Iso.hom_inv_id_assoc, comp_evalAtVertex, uncurry_curry]
  have h := ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) x
  have hx : (CartesianMonoidalCategory.lift (SSet.const c)
      (𝟙 (reducedExcisiveFunctors C D : SSet.{u}))).app (op ⦋0⦌) x = (c, x) :=
    Prod.ext (const_app_zero_vertex c x) rfl
  refine Eq.trans ?_ (evaluated_vertex s H (c, x))
  apply (functionSpaceVertexEquiv Q D).injective
  rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h.trans (congrArg ((evaluated s H).app (op ⦋0⦌)) hx)

omit [C.Quasicategory] [D.Quasicategory] in
private theorem intrinsicCorners (s : C ⟶ (ihom Q).obj C)
    {a : (reducedExcisiveFunctors C D : SSet.{u}) ⟶
      (ihom Q).obj (reducedExcisiveFunctors C D : SSet.{u})}
    (ha : a ≫ (ihom Q).map (reducedExcisiveFunctors C D).ι = ambientSquares s D)
    (v : Q _⦋0⦌) :
    (a ≫ evalAtVertex v _) ≫ (reducedExcisiveFunctors C D).ι =
      (reducedExcisiveFunctors C D).ι ≫ (pre (s ≫ evalAtVertex v C)).app D := by
  rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, ha, ambient_corner]

omit [C.Quasicategory] in
private theorem loopAt (hE : IsPointed (reducedExcisiveFunctors C D : SSet.{u}))
    [qE : (reducedExcisiveFunctors C D : SSet.{u}).Quasicategory]
    {s : C ⟶ (ihom Q).obj C} (hs : IsSuspensionSection s)
    {a : (reducedExcisiveFunctors C D : SSet.{u}) ⟶
      (ihom Q).obj (reducedExcisiveFunctors C D : SSet.{u})}
    (ha : a ≫ (ihom Q).map (reducedExcisiveFunctors C D).ι = ambientSquares s D)
    (x : (reducedExcisiveFunctors C D : SSet.{u}) _⦋0⦌) :
    ∃ l y, IsLoopSquare l y (a.app _ x) := by
  let E := reducedExcisiveFunctors C D
  let G := (functionSpaceVertexEquiv Q (E : SSet.{u})).symm (a.app _ x)
  let F := (functionSpaceVertexEquiv C D).symm x.val
  have he : IsExcisive F := (mem_fullSubcategory_obj_zero _ _).mp x.2.1
  have hr : IsReduced F := (mem_fullSubcategory_obj_zero _ _).mp x.2.2
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have ff : SimplicialMap.IsFullyFaithful E.ι := by
    let P : ObjectProperty ((ihom C).obj D).HomotopyCategory := fun z =>
      let H := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv z)
      IsExcisive H ∧ IsReduced H
    have eq : E = fullSubcategory _ P := by
      ext n σ
      exact forall_and.symm
    rw [eq]
    exact isFullyFaithful_fullSubcategory_ι _
  have point (c : C _⦋0⦌) : (G ≫ E.ι) ≫ evalAtVertex c D =
      (functionSpaceVertexEquiv Q C).symm (s.app _ c) ≫ F := by
    have e : G ≫ E.ι = (functionSpaceVertexEquiv Q _).symm ((ambientSquares s D).app _ x) := by
      rw [← ha]
      apply (functionSpaceVertexEquiv Q _).injective
      rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
      exact (Equiv.apply_symm_apply _ _).symm
    rw [e]
    exact ambient_eval s x c
  have zero (v : Q _⦋0⦌)
      (hv : ∀ c, IsZero C (((functionSpaceVertexEquiv Q C).symm (s.app _ c)).app _ v)) :
      IsZero (E : SSet.{u}) ((evalAtVertex v _).app _ (a.app _ x)) := by
    rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q (E : SSet.{u})) (a.app _ x),
      evalAtVertex_app_functionSpaceVertexEquiv]
    obtain ⟨_, hz⟩ := hE
    apply isZero_of_isFinal hz
    apply isFinal_of_isFullyFaithful ff
    apply SliceClassification.isFinal_functor_of_pointwise
    intro c
    have e := ConcreteCategory.congr_hom (congr_app (point c) (op ⦋0⦌)) v
    change IsFinal D (((G ≫ E.ι) ≫ evalAtVertex c D).app (op ⦋0⦌) v)
    rw [e]
    exact hr _ (hv c).2
  refine ⟨_, _, ⟨⟨rfl, rfl, zero _ (fun c => ((isSuspensionSection_iff.mp hs).2 c).1),
    zero _ (fun c => ((isSuspensionSection_iff.mp hs).2 c).2.1)⟩, ?_⟩⟩
  apply isPullbackSquare_of_fullyFaithful ff G
  apply SliceClassification.isPullbackSquare_functor_of_pointwise
  intro c
  rw [point]
  exact he _ ((isSuspensionSection_iff.mp hs).2 c).2.2

/-- The actual endofunctor on E induced by source suspension, followed by
any loop functor of E itself, is homotopic to the identity. -/
theorem preSuspension_comp_loopFunctor (hC : IsPointed C)
    [qE : (reducedExcisiveFunctors C D : SSet.{u}).Quasicategory]
    (hE : IsPointed (reducedExcisiveFunctors C D : SSet.{u}))
    (hp : AdmitsPullbacks (reducedExcisiveFunctors C D : SSet.{u}))
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    {T : (reducedExcisiveFunctors C D : SSet.{u}) ⟶ (reducedExcisiveFunctors C D : SSet.{u})}
    (hT : T ≫ (reducedExcisiveFunctors C D).ι =
      (reducedExcisiveFunctors C D).ι ≫ (pre (suspension s)).app D)
    {t : (reducedExcisiveFunctors C D : SSet.{u}) ⟶
      (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj (reducedExcisiveFunctors C D : SSet.{u})}
    (ht : IsLoopSection t) : AreHomotopic (T ≫ loopFunctor t) (𝟙 _) := by
  let E := reducedExcisiveFunctors C D
  obtain ⟨a, ha⟩ := liftSquares hC hs hT
  have h := loopFamily hE hp ht (loopAt hE hs ha)
  have eq₁ : a ≫ evalAtVertex (squareShapeVertex 1 1) _ = T :=
    (cancel_mono E.ι).mp ((intrinsicCorners s ha _).trans hT.symm)
  have eq₀ : a ≫ evalAtVertex (squareShapeVertex 0 0) _ = 𝟙 _ := by
    apply (cancel_mono E.ι).mp
    rw [intrinsicCorners s ha, hs.comp_evalAtVertex_zero_zero, pre_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]
  rwa [← Category.assoc, eq₁, eq₀] at h

/-- In the finite-limit setting of HA 1.4.2.10 the intrinsic loop functor
on reduced excisive functors is an equivalence. Only the final object and
pullbacks of the target, pushouts of the source, and pointedness and
pullbacks of the full subcategory are needed. -/
theorem loopEquivalence_reducedExcisiveFunctors (hC : IsPointed C) (hc : AdmitsPushouts C)
    (hd : ∃ z, IsFinal D z) (hp : AdmitsPullbacks D)
    [qE : (reducedExcisiveFunctors C D : SSet.{u}).Quasicategory]
    (hE : IsPointed (reducedExcisiveFunctors C D : SSet.{u}))
    (he : AdmitsPullbacks (reducedExcisiveFunctors C D : SSet.{u})) :
    let E : SSet.{u} := reducedExcisiveFunctors C D
    (∃ t : E ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj E, IsLoopSection t) ∧
      ∀ t : E ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj E, IsLoopSection t →
        SSet.categoricalEquivalences (loopFunctor t) := by
  intro E
  refine ⟨exists_isLoopSection hE (hasFiber_of_admitsPullbacks hE he), fun t ht => ?_⟩
  obtain ⟨s, hs⟩ := exists_isSuspensionSection hC (hasCofiber_of_admitsPushouts hC hc)
  obtain ⟨T, hT, eT⟩ := exists_equivalence_preSuspension hC hc hd hp hs
  have h := preSuspension_comp_loopFunctor hC hE he hs hT ht
  have e := (categoricalEquivalences_iff_of_areHomotopic h).mpr
    (SSet.categoricalEquivalences.of_isIso _)
  have et := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ e
  exact (eT.of_precomp et).categoricalEquivalences

end HigherAlgebra.Excision
