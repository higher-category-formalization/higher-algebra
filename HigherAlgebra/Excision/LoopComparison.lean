module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.Pointed.LoopFunctor
public import HigherAlgebra.Pointed.SuspensionColimits
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Excision.PointedTarget
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Precomposition by suspension on reduced excisive functors

For HA 1.4.2.16, precomposition by suspension is an equivalence.
In the pointed target case its inverse postcomposes with loops. We use
the family of suspension squares evaluated by the universal family of
functors. Passing to pointed objects gives the general case.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsPointed IsZero IsFinal)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceLeft_uncurry)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {D : SSet.{u}} [D.Quasicategory]

/-- Pull back along the arrow from zero, by duality with the cofiber construction. -/
theorem hasFiber_of_admitsPullbacks (hD : IsPointed D) (hp : AdmitsPullbacks D)
    (f : (Δ[1] : SSet.{u}) ⟶ D) : HasFiber f := by
  obtain ⟨z, hz⟩ := hD
  obtain ⟨σ, hσ, ht⟩ := hasCofiber_of_admitsPushouts ⟨_, (isZero_op_iff z).mpr hz⟩
    (admitsPushouts_op_of_admitsPullbacks hp) (oppositeEdge f)
  obtain ⟨τ, rfl⟩ := oppositeSquare_surjective σ
  refine ⟨τ, (isCofiberSequence_oppositeSquare_iff τ).mp hσ, ?_⟩
  have : opFunctor.{u}.Faithful := SSet.opEquivalence.fullyFaithfulFunctor.faithful
  have he : oppositeEdge (squareRightEdge τ) = oppositeEdge f :=
    (squareTopEdge_oppositeSquare τ).symm.trans ht
  exact opFunctor.map_injective ((cancel_epi _).mp he)

end HigherAlgebra.Pointed

namespace HigherAlgebra.Excision

variable {C D X : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

private abbrev Q := (Δ[1] : SSet.{u}) ⊗ Δ[1]

omit [C.Quasicategory] in
private theorem loopTests (hD : IsPointed D) (hp : AdmitsPullbacks D)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t)
    (F : C ⟶ D) (he : IsExcisive F) (hr : IsReduced F) :
    IsExcisive (F ≫ loopFunctor t) ∧ IsReduced (F ≫ loopFunctor t) := by
  let : D.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨z, hz⟩ := hD
  have ho : IsPointed D.op := ⟨_, (isZero_op_iff z).mpr hz⟩
  have h := hasCofiber_of_admitsPushouts ho (admitsPushouts_op_of_admitsPullbacks hp)
  have hs := ht.isSuspensionSection_oppositeSection
  constructor
  · intro σ hσ
    rw [← Category.assoc, ← isPushoutSquare_oppositeSquare_iff]
    have k := hs.isColimitDiagram_comp ho h (horn20RightConeIsoSquare.hom ≫
      oppositeSquare (σ ≫ F)) ((isPushoutSquare_oppositeSquare_iff _).mpr (he σ hσ))
    rw [suspension_oppositeSection] at k
    simpa only [IsPushoutSquare, oppositeSquare, Functor.map_comp, Category.assoc] using k
  · intro x hx
    have k := hs.isZero_app ho h ((isZero_op_iff _).mpr (isZero_of_isFinal hz (hr x hx)))
    rw [suspension_oppositeSection] at k
    exact ((isZero_op_iff _).mp k).2

-- Loop square families are uniquely determined up to homotopy by their 11 vertices.
private theorem loopFamily {a : X ⟶ (ihom Q).obj D}
    (hD : IsPointed D) (hp : AdmitsPullbacks D)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t)
    (ha : ∀ x : X _⦋0⦌, ∃ l y, IsLoopSquare l y (a.app (op ⦋0⦌) x)) :
    AreHomotopic (a ≫ evalAtVertex (squareShapeVertex 1 1) D ≫ loopFunctor t)
      (a ≫ evalAtVertex (squareShapeVertex 0 0) D) := by
  let P : ObjectProperty ((ihom Q).obj D).HomotopyCategory := fun v =>
    ∃ l y, IsLoopSquare l y (HomotopyCategory.objEquiv v)
  let L := fullSubcategory _ P
  let p := L.ι ≫ evalAtVertex (squareShapeVertex 1 1) D
  have triv : trivialKanFibrations p := by
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
    intro A B i hi
    have : Mono i := hi
    refine ⟨fun {f b} sq => ?_⟩
    obtain ⟨c, h₁, h₂, h₃⟩ := exists_extension_isLoopSquare hD
      (hasFiber_of_admitsPullbacks hD hp) i (f ≫ L.ι)
      (fun x => (mem_fullSubcategory_obj_zero P _).mp (f.app _ x).2)
      b ((Category.assoc _ _ _).trans sq.w)
    exact ⟨⟨Subcomplex.lift c (range_le_fullSubcategory_of_vertices P _ h₁),
      (cancel_mono L.ι).mp h₂, h₃⟩⟩
  let l := Subcomplex.lift a (range_le_fullSubcategory_of_vertices P _ ha)
  let r := Subcomplex.lift t (range_le_fullSubcategory_of_vertices P _ fun x =>
    ⟨_, _, ht.isLoopSquare x⟩)
  have hl : l ≫ L.ι = a := Subcomplex.lift_ι _ _
  have hr : r ≫ L.ι = t := Subcomplex.lift_ι _ _
  have h : AreHomotopic ((a ≫ evalAtVertex (squareShapeVertex 1 1) D) ≫ r) l := by
    apply areHomotopic_of_comp_trivialKanFibration triv
    unfold p
    rw [Category.assoc, ← Category.assoc r, hr, ht.comp_evalAtVertex_one_one,
      Category.comp_id, ← Category.assoc, hl]
  have e := (h.comp_right L.ι).comp_right (evalAtVertex (squareShapeVertex 0 0) D)
  rwa [Category.assoc _ r, hr, hl, Category.assoc, Category.assoc, ← loopFunctor] at e

-- Apply each functor of a family to the square at each object.
private noncomputable def evaluated (s : C ⟶ (ihom Q).obj C)
    (H : X ⟶ (ihom C).obj D) : C ⊗ X ⟶ (ihom Q).obj D :=
  curry (lift (Q ◁ fst C X ≫ uncurry s) (snd Q _ ≫ snd C X) ≫ uncurry H)

omit [C.Quasicategory] [D.Quasicategory] in
private theorem evaluated_vertex (s : C ⟶ (ihom Q).obj C) (H : X ⟶ (ihom C).obj D)
    (x : (C ⊗ X) _⦋0⦌) :
    (functionSpaceVertexEquiv Q D).symm ((evaluated s H).app (op ⦋0⦌) x) =
      (functionSpaceVertexEquiv Q C).symm (s.app (op ⦋0⦌) x.1) ≫
      (functionSpaceVertexEquiv C D).symm (H.app (op ⦋0⦌) x.2) := by
  rw [← sliceLeft_uncurry, ← sliceLeft_uncurry, ← sliceLeft_uncurry]
  unfold evaluated sliceLeft
  rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
  rfl

omit [C.Quasicategory] [D.Quasicategory] in
private theorem evaluated_corner (s : C ⟶ (ihom Q).obj C) (H : X ⟶ (ihom C).obj D)
    (v : Q _⦋0⦌) :
    evaluated s H ≫ evalAtVertex v D = (s ≫ evalAtVertex v C) ▷ X ≫ uncurry H := by
  rw [comp_evalAtVertex, evaluated, uncurry_curry, ← Category.assoc]
  rfl

-- The 11 corner of the evaluated family is precomposition by suspension.
-- Its 00 corner is the original family. Compare the whole family over C ⊗ X
-- before currying back to functors parameterized by X.
omit [C.Quasicategory] in
private theorem comparison (hD : IsPointed D) (hp : AdmitsPullbacks D)
    {s : C ⟶ (ihom Q).obj C} (hs : IsSuspensionSection s)
    {t : D ⟶ (ihom Q).obj D} (ht : IsLoopSection t)
    (H : X ⟶ (ihom C).obj D)
    (good : ∀ x : X _⦋0⦌, let F := (functionSpaceVertexEquiv C D).symm (H.app _ x)
      IsExcisive F ∧ IsReduced F) :
    AreHomotopic ((H ≫ (pre (suspension s)).app D) ≫ (ihom C).map (loopFunctor t)) H := by
  have ha (x : (C ⊗ X) _⦋0⦌) : ∃ l y, IsLoopSquare l y ((evaluated s H).app _ x) := by
    obtain ⟨he, hr⟩ := good x.2
    obtain ⟨h₁, h₂, h₃⟩ := (isSuspensionSection_iff.mp hs).2 x.1
    obtain ⟨z, hz⟩ := hD
    refine ⟨_, _, ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩⟩
    · rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q D)
        ((evaluated s H).app (op ⦋0⦌) x), evalAtVertex_app_functionSpaceVertexEquiv,
        evaluated_vertex]
      exact isZero_of_isFinal hz (hr _ h₁.2)
    · rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv Q D)
        ((evaluated s H).app (op ⦋0⦌) x), evalAtVertex_app_functionSpaceVertexEquiv,
        evaluated_vertex]
      exact isZero_of_isFinal hz (hr _ h₂.2)
    · rw [evaluated_vertex]
      exact he _ h₃
  have h := loopFamily hD hp ht ha
  rw [← Category.assoc, evaluated_corner, evaluated_corner, hs.comp_evalAtVertex_zero_zero,
    id_whiskerRight, Category.id_comp] at h
  rw [← uncurry_pre_app, ← uncurry_natural_right] at h
  rwa [← areHomotopic_curry_iff, curry_uncurry, curry_uncurry] at h

omit [C.Quasicategory] [D.Quasicategory] in
private theorem restrictMap (g : (ihom C).obj D ⟶ (ihom C).obj D)
    (h : ∀ F : C ⟶ D, IsExcisive F → IsReduced F →
      let G := (functionSpaceVertexEquiv C D).symm (g.app _ (functionSpaceVertexEquiv C D F))
      IsExcisive G ∧ IsReduced G) :
    let E := reducedExcisiveFunctors C D
    ∃ f : (E : SSet.{u}) ⟶ (E : SSet.{u}), f ≫ E.ι = E.ι ≫ g := by
  intro E
  have test (x : (E : SSet.{u}) _⦋0⦌) :
      let G := (functionSpaceVertexEquiv C D).symm (g.app _ x.val)
      IsExcisive G ∧ IsReduced G := by
    have h' := h ((functionSpaceVertexEquiv C D).symm x.val)
      ((mem_fullSubcategory_obj_zero _ _).mp x.property.1)
      ((mem_fullSubcategory_obj_zero _ _).mp x.property.2)
    rwa [Equiv.apply_symm_apply] at h'
  have hg : Subcomplex.range (E.ι ≫ g) ≤ E :=
    le_inf (range_le_fullSubcategory_of_vertices _ _ fun x => (test x).1)
      (range_le_fullSubcategory_of_vertices _ _ fun x => (test x).2)
  exact ⟨Subcomplex.lift _ hg, Subcomplex.lift_ι _ hg⟩

omit [D.Quasicategory] in
private theorem restrictSuspension (D : SSet.{u}) (hC : IsPointed C) (hc : AdmitsPushouts C)
    {s : C ⟶ (ihom Q).obj C} (hs : IsSuspensionSection s) :
    let E := reducedExcisiveFunctors C D
    ∃ f : (E : SSet.{u}) ⟶ (E : SSet.{u}), f ≫ E.ι = E.ι ≫ (pre (suspension s)).app D := by
  refine restrictMap _ fun F he hr => ?_
  rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  have h := hasCofiber_of_admitsPushouts hC hc
  constructor
  · intro σ hσ
    exact he (σ ≫ suspension s) (hs.isColimitDiagram_comp hC h
      (horn20RightConeIsoSquare.hom ≫ σ) hσ)
  · intro x hx
    obtain ⟨z, hz⟩ := hC
    exact hr _ (hs.isZero_app ⟨z, hz⟩ h (isZero_of_isFinal hz hx)).2

/-- For a pointed target, postcomposition with loops and precomposition
with suspension give mutually inverse functors on reduced excisive functors.
Both inclusion equations hold in all simplicial degrees. -/
theorem preSuspension_postLoop (hC : IsPointed C) (hc : AdmitsPushouts C)
    (hD : IsPointed D) (hp : AdmitsPullbacks D)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    {t : D ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D} (ht : IsLoopSection t) :
    let E := reducedExcisiveFunctors C D
    ∃ T L : (E : SSet.{u}) ⟶ (E : SSet.{u}),
      T ≫ E.ι = E.ι ≫ (pre (suspension s)).app D ∧
      L ≫ E.ι = E.ι ≫ (ihom C).map (loopFunctor t) ∧
      AreHomotopic (T ≫ L) (𝟙 _) ∧ AreHomotopic (L ≫ T) (𝟙 _) ∧
      SimplicialMap.IsCategoricalEquivalence T := by
  intro E
  obtain ⟨T, hT⟩ := restrictSuspension D hC hc hs
  obtain ⟨L, hL⟩ := restrictMap ((ihom C).map (loopFunctor t)) (by
    intro F he hr
    rw [functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
    exact loopTests hD hp ht F he hr)
  have h := comparison hD hp hs ht E.ι fun x =>
    ⟨(mem_fullSubcategory_obj_zero _ _).mp x.property.1,
      (mem_fullSubcategory_obj_zero _ _).mp x.property.2⟩
  have full : ∃ P, E = fullSubcategory ((ihom C).obj D) P := by
    let P : ObjectProperty ((ihom C).obj D).HomotopyCategory := fun x =>
      let F := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)
      IsExcisive F ∧ IsReduced F
    refine ⟨P, ?_⟩
    ext n σ
    exact forall_and.symm
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have tl : AreHomotopic (T ≫ L) (𝟙 _) := by
    apply SliceClassification.areHomotopic_of_comp_fullSubcategory_ι full
    rw [Category.assoc, hL, ← Category.assoc, hT, Category.id_comp]
    exact h
  have lt : AreHomotopic (L ≫ T) (𝟙 _) := by
    apply SliceClassification.areHomotopic_of_comp_fullSubcategory_ι full
    rw [Category.assoc, hT, ← Category.assoc, hL, Category.assoc,
      (pre (suspension s)).naturality, ← Category.assoc, Category.id_comp]
    exact h
  refine ⟨T, L, hT, hL, tl, lt, ?_⟩
  have q : (E : SSet.{u}).Quasicategory := by
    obtain ⟨P, e⟩ := full
    rw [e]
    infer_instance
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).mpr
    ((SSet.categoricalEquivalences_iff_exists_inverse T).mpr
      ⟨L, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp tl,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp lt⟩)

/-- Precomposition by suspension is an equivalence on reduced excisive
functors even when the target has only a final object and pullbacks.
The pointed-target comparison descends along the forgetful equivalence. -/
theorem exists_equivalence_preSuspension (hC : IsPointed C) (hc : AdmitsPushouts C)
    (hd : ∃ z, IsFinal D z) (hp : AdmitsPullbacks D)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s) :
    let E := reducedExcisiveFunctors C D
    ∃ T : (E : SSet.{u}) ⟶ (E : SSet.{u}),
      T ≫ E.ι = E.ι ≫ (pre (suspension s)).app D ∧
      SimplicialMap.IsCategoricalEquivalence T := by
  intro E
  obtain ⟨T, hT⟩ := restrictSuspension D hC hc hs
  obtain ⟨u, hu, hf⟩ := exists_trivialKanFibration_reducedExcisiveFunctors hC hd hp
  have he : SimplicialMap.IsCategoricalEquivalence u := by
    rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
    apply SSet.categoricalEquivalence_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact hf
  let P : SSet.{u} := pointedObjects D
  have hP : IsPointed P := exists_isZeroObject_pointedObjects hd
  have hpb : AdmitsPullbacks P := by
    intro p
    obtain ⟨q, hq, h, _⟩ := exists_isLimitDiagram_pointedObjects hp p
    exact ⟨q, hq, h⟩
  obtain ⟨t, ht⟩ := exists_isLoopSection hP (hasFiber_of_admitsPullbacks hP hpb)
  obtain ⟨S, _, hS, _, _, _, es⟩ := preSuspension_postLoop hC hc hP hpb hs ht
  have w : u ≫ T = S ≫ u := by
    apply (cancel_mono E.ι).mp
    rw [Category.assoc, hT, ← Category.assoc, hu, Category.assoc,
      (pre (suspension s)).naturality, Category.assoc S, hu, ← Category.assoc S, hS,
      Category.assoc]
  refine ⟨T, hT, he.of_precomp ?_⟩
  rw [w]
  exact es.comp he

end HigherAlgebra.Excision
