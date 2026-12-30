module

public import HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete
import HigherAlgebra.Quasicategory.EssentiallySmall
import HigherAlgebra.Quasicategory.UniverseLift
import HigherToposTheory.Chapter4.CombinatorialModelNerveLimits
-- Public lemmas describe the comparison of a lifted cone with a cone on the lifted diagram only on
-- the diagram. The proof also needs its values on the cone point and on the faces.
import all HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams

/-!
# Small limits in subcategories of the quasicategory of quasicategories

Consider the quasicategory of small quasicategories and a subcategory of it that is given by a
condition on objects and a condition on functors. The library HigherToposTheory shows that such a
subcategory is closed under small limits if the conditions are compatible with small products and
with homotopy pullbacks. There the quasicategories live one universe above the size of the diagrams.
We prove the statement for quasicategories that live in the same universe as the diagrams.

We assume that the conditions extend to the next universe, and that the extended conditions are
compatible with products and homotopy pullbacks. The embedding `uliftCatInfinityToLarge` in the next
universe preserves small limits, because the essentially small quasicategories are closed under
them. So a limit cone, and an edge of cones, can be tested after the embedding.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory SSet
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open HigherToposTheory.SubcategoryLimitClosureComplete
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff uliftStdIso uliftStdJoinIso
  uliftStdJoinIso_inl uliftStdJoinIso_inr uliftStdJoinIso_naturality)
open scoped Simplicial Prod

universe u

namespace HigherAlgebra.Quasicategory

/-- The subcategory of `catInfinity` that belongs to a replete subcategory `C` consists of the
simplices whose vertices are objects of `C` and whose edges are morphisms of `C`. -/
theorem subcomplex_eq_catInfinitySubcategory (C : CatInfinitySubcategory.{u}) :
    C.subcomplex = catInfinitySubcategory (fun X => C.obj X.1) (fun _ _ F => C.hom F) := by
  have key (x : catInfinity.{u} _⦋1⦌) : x ∈ C.subcomplex.obj (op ⦋1⦌) ↔
      x ∈ (catInfinitySubcategory (fun X => C.obj X.1) (fun _ _ F => C.hom F)).obj (op ⦋1⦌) := by
    let e : catInfinity.{u}.Edge _ _ := Edge.mk' x
    have h := mem_catInfinitySubcategory_one_iff (P := fun X => C.obj X.1)
      (R := fun _ _ F => C.hom F) (fun X hX => have := X.2; C.hom_id X.1 hX)
      (coherentNerveEdgeOfEdge e)
    have hx : SSet.yonedaEquiv (coherentNerveEdgeOfEdge e).val = x := Equiv.apply_symm_apply _ _
    rw [hx] at h
    exact (C.mem_subcomplex_edge_iff e).trans h.symm
  ext n x
  rw [C.mem_subcomplex_iff_edges]
  refine ⟨fun h => ⟨fun i => ?_, fun θ => ?_⟩, fun h θ =>
    (key _).2 ((catInfinitySubcategory _ _).map θ.op h)⟩
  · have := ((key _).1 (h (SimplexCategory.σ 0 ≫ i))).1 (SimplexCategory.δ 0)
    rw [← Functor.map_comp_apply, ← op_comp, ← Category.assoc] at this
    rwa [Subsingleton.elim (SimplexCategory.δ 0 ≫ SimplexCategory.σ 0) (𝟙 ⦋0⦌),
      Category.id_comp] at this
  · have := ((key _).1 (h θ)).2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this

/-- The inclusion of small quasicategories in the next universe preserves small limits. -/
private theorem isLimitDiagram_lift {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    {c : simplicialLeftCone K ⟶ catInfinity.{u}} (hc : IsLimitDiagram c) :
    IsLimitDiagram ((uliftLeftConeIso.{u + 1, u + 2} K).inv ≫
      SSet.uliftFunctor.{u + 2, u + 1}.map c ≫ uliftCatInfinityToLarge.{u}) := by
  have hE : essSmallCatSubcomplex.{u} = essentiallySmallCatSubcategory.{u}.subcomplex :=
    (subcomplex_eq_catInfinitySubcategory essentiallySmallCatSubcategory.{u}).symm
  have := quasicategory_essSmallCatSubcomplex.{u}
  have : (SSet.uliftFunctor.{u + 2, u + 1}.obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : FunctorToTypes.Small.{u} (SSet.uliftFunctor.{u + 2, u + 1}.obj K) := fun d =>
    inferInstanceAs (Small.{u} (ULift.{u + 2} (K.obj d)))
  have h : PreservesSmallLimitsOfSize.{u, u + 2} essSmallCatSubcomplex.{u}.ι := by
    rw [hE]
    exact preservesSmallLimitsOfSize_subcomplex_ι _ essentiallySmallCatSubcategory_products
      essentiallySmallCatSubcategory_homotopyPullbacks
  have e : (uliftLeftConeIso.{u + 1, u + 2} K).inv ≫ SSet.uliftFunctor.{u + 2, u + 1}.map c ≫
      uliftCatInfinityToLarge.{u} = (((uliftLeftConeIso.{u + 1, u + 2} K).inv ≫
        SSet.uliftFunctor.{u + 2, u + 1}.map c) ≫ uliftCatInfinityToEssSmallSubcomplex.{u}) ≫
          essSmallCatSubcomplex.{u}.ι := by
    rw [← uliftCatInfinityToEssSmallSubcomplex_comp_ι]
    simp only [Category.assoc]
  refine (iff_of_eq (congrArg IsLimitDiagram e)).2 (h _
    ((isLimitDiagram_comp_iff_of_categoricalEquivalences
      categoricalEquivalences_uliftCatInfinityToEssSmallSubcomplex _).2
      ((isLimitDiagram_ulift_iff c).2 hc)))

section Transfer

variable {P : SmallQuasicategory.{u} → Prop}
  {R : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop} {P' : SmallQuasicategory.{u + 1} → Prop}
  {R' : ∀ C D : SmallQuasicategory.{u + 1}, (C.1 ⟶ D.1) → Prop}

/-- A diagram lies in the first subcategory exactly when its lift lies in the second. -/
private theorem range_lift_le_iff
    (hP : ∀ C, P' (liftedQuasicategory C) ↔ P C)
    (hR : ∀ (C D : SmallQuasicategory.{u}) (F : C.1 ⟶ D.1),
      R' (liftedQuasicategory C) (liftedQuasicategory D) (SSet.uliftFunctor.{u + 1, u}.map F) ↔
        R C D F) {X : SSet.{u + 1}} {Y : SSet.{u + 2}}
    (e : Y ≅ SSet.uliftFunctor.{u + 2, u + 1}.obj X) (f : X ⟶ catInfinity.{u}) :
    Subcomplex.range
        (e.hom ≫ SSet.uliftFunctor.{u + 2, u + 1}.map f ≫ uliftCatInfinityToLarge.{u}) ≤
      catInfinitySubcategory P' R' ↔ Subcomplex.range f ≤ catInfinitySubcategory P R := by
  constructor
  · rintro h n _ ⟨x, rfl⟩
    refine (uliftCatInfinityToLarge_mem_iff hP hR _).1 (h n ⟨e.inv.app n (ULift.up x), ?_⟩)
    have : e.hom.app n (e.inv.app n (ULift.up x)) = ULift.up x :=
      congrArg (fun g => g.app n (ULift.up x)) e.inv_hom_id
    exact congrArg (fun z => uliftCatInfinityToLarge.{u}.app n
      ((SSet.uliftFunctor.{u + 2, u + 1}.map f).app n z)) this
  · rintro h n _ ⟨y, rfl⟩
    exact (uliftCatInfinityToLarge_mem_iff hP hR _).2 (h n ⟨(e.hom.app n y).down, rfl⟩)

/-- Closure under small limit diagrams passes from the next universe to the given one, because it
can be tested after the embedding. -/
private theorem closed (hC : IsClosedUnderSmallLimitDiagrams.{u} (catInfinitySubcategory P' R'))
    (hP : ∀ C, P' (liftedQuasicategory C) ↔ P C)
    (hR : ∀ (C D : SmallQuasicategory.{u}) (F : C.1 ⟶ D.1),
      R' (liftedQuasicategory C) (liftedQuasicategory D) (SSet.uliftFunctor.{u + 1, u}.map F) ↔
        R C D F) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ catInfinity.{u}) (hc : IsLimitDiagram c)
    (hp : Subcomplex.range (simplicialJoinInr _ K ≫ c) ≤ catInfinitySubcategory P R) :
    Subcomplex.range c ≤ catInfinitySubcategory P R ∧
      ∀ F : simplicialJoin (Δ[1] : SSet.{u + 1}) K ⟶ catInfinity.{u},
        simplicialJoinInr _ K ≫ F = simplicialJoinInr _ K ≫ c →
        Subcomplex.range (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ F) ≤
          catInfinitySubcategory P R →
        simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ F = c →
        Subcomplex.range (simplicialJoinInl _ K ≫ F) ≤ catInfinitySubcategory P R := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let I := uliftCatInfinityToLarge.{u}
  have : FunctorToTypes.Small.{u} (L.obj K) := fun d =>
    inferInstanceAs (Small.{u} (ULift.{u + 2} (K.obj d)))
  let e (n : ℕ) : simplicialJoin (Δ[n] : SSet.{u + 2}) (L.obj K) ≅ L.obj (simplicialJoin Δ[n] K) :=
    (uliftStdJoinIso.{u + 1, u + 2} ⦋n⦌ K).symm
  have hr (n : ℕ) : simplicialJoinInr _ (L.obj K) ≫ (e n).hom = L.map (simplicialJoinInr _ K) :=
    (Iso.comp_inv_eq _).2 (uliftStdJoinIso_inr ⦋n⦌ K).symm
  have hl (n : ℕ) : simplicialJoinInl _ (L.obj K) ≫ (e n).hom =
      (uliftStdIso ⦋n⦌).inv ≫ L.map (simplicialJoinInl _ K) := by
    refine (Iso.comp_inv_eq _).2 (((Category.assoc _ _ _).trans ?_).symm)
    exact (Iso.inv_comp_eq _).2 (uliftStdJoinIso_inl ⦋n⦌ K)
  have hf (i : Fin 2) :
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ i ×ₘ 𝟙 (L.obj K)) ≫ (e 1).hom =
      (e 0).hom ≫ L.map (simplicialJoinBifunctor.map (SSet.stdSimplex.δ i ×ₘ 𝟙 K)) := by
    refine (Iso.comp_inv_eq _).2 (((Category.assoc _ _ _).trans ?_).symm)
    exact (Iso.inv_comp_eq _).2 (uliftStdJoinIso_naturality K (SimplexCategory.δ i))
  have le {X : SSet.{u + 1}} {Y : SSet.{u + 2}} (e : Y ≅ L.obj X) (f : X ⟶ catInfinity.{u}) :=
    range_lift_le_iff hP hR e f
  obtain ⟨h₁, h₂⟩ := hC ((e 0).hom ≫ L.map c ≫ I)
    (by rw [← Category.assoc, hr, ← Category.assoc, ← Functor.map_comp]
        simpa using (le (Iso.refl _) _).2 hp) (isLimitDiagram_lift hc)
  refine ⟨(le (e 0) c).1 h₁, fun F hF h₃ h₄ => ?_⟩
  have := h₂ ((e 1).hom ≫ L.map F ≫ I)
    (by simp only [← Category.assoc, hr, ← Functor.map_comp, hF])
    (by rw [← Category.assoc, hf, Category.assoc, ← Functor.map_comp_assoc]
        exact (le (e 0) _).2 h₃)
    (by rw [← Category.assoc, hf, Category.assoc, ← Functor.map_comp_assoc, h₄])
  rw [← Category.assoc, hl, Category.assoc, ← Functor.map_comp_assoc] at this
  exact (le (uliftStdIso ⦋1⦌).symm _).1 this

end Transfer

section Limits

variable (C : CatInfinitySubcategory.{u + 1}) (hProd : SatisfiesSmallProductLimitCriterion.{u} C)
  (hPb : C.SatisfiesHomotopyPullbackLimitCriterion) {P : SmallQuasicategory.{u} → Prop}
  {R : ∀ X Y : SmallQuasicategory.{u}, (X.1 ⟶ Y.1) → Prop}
  (hP : ∀ X : SmallQuasicategory.{u}, C.obj (SSet.uliftFunctor.{u + 1, u}.obj X.1) ↔ P X)
  (hR : ∀ (X Y : SmallQuasicategory.{u}) (F : X.1 ⟶ Y.1),
    C.hom (SSet.uliftFunctor.{u + 1, u}.map F) ↔ R X Y F)
  {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]

include C hProd hPb hP hR

private theorem isLimitDiagram_of_comp_ι
    (c : simplicialLeftCone K ⟶ (catInfinitySubcategory P R : SSet.{u + 1}))
    (hc : IsLimitDiagram (c ≫ (catInfinitySubcategory P R).ι)) : IsLimitDiagram c := by
  have hC : IsClosedUnderSmallLimitDiagrams.{u} C.subcomplex :=
    isClosedUnderSmallLimitDiagrams_subcomplex C hProd hPb
  rw [subcomplex_eq_catInfinitySubcategory] at hC
  refine isLimitDiagram_of_isEdgeDeterminedSubcomplex
    (catInfinitySubcategory_isEdgeDetermined P R) c hc (closed hC hP hR (K := K) _ hc ?_).2
  rintro n _ ⟨x, rfl⟩
  exact (c.app n _).2

/-- A subcategory of the quasicategory of small quasicategories has small limits, and these are
limits of quasicategories, if its conditions extend to conditions in the next universe that are
compatible with small products and homotopy pullbacks. -/
theorem exists_isLimitDiagram_catInfinitySubcategory
    (p : K ⟶ (catInfinitySubcategory P R : SSet.{u + 1})) :
    ∃ c : simplicialLeftCone K ⟶ (catInfinitySubcategory P R : SSet.{u + 1}),
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c ∧
        IsLimitDiagram (c ≫ (catInfinitySubcategory P R).ι) := by
  have hC : IsClosedUnderSmallLimitDiagrams.{u} C.subcomplex :=
    isClosedUnderSmallLimitDiagrams_subcomplex C hProd hPb
  rw [subcomplex_eq_catInfinitySubcategory] at hC
  obtain ⟨c, hcp, hc⟩ := exists_small_limitDiagram_catInfinity (p ≫ (catInfinitySubcategory P R).ι)
  have h := (closed hC hP hR (K := K) c hc (by
    refine (iff_of_eq (congrArg (fun q => Subcomplex.range q ≤ _) hcp)).2 ?_
    rintro n _ ⟨x, rfl⟩
    exact (p.app n x).2)).1
  obtain ⟨c', rfl⟩ : ∃ c' : simplicialLeftCone K ⟶ (catInfinitySubcategory P R : SSet.{u + 1}),
      c' ≫ (catInfinitySubcategory P R).ι = c := ⟨Subcomplex.lift c h, Subcomplex.lift_ι c h⟩
  exact ⟨c', (cancel_mono (catInfinitySubcategory P R).ι).1 ((Category.assoc _ _ _).trans hcp),
    isLimitDiagram_of_comp_ι C hProd hPb hP hR c' hc, hc⟩

/-- Under the same conditions, a small cone in the subcategory is a limit cone exactly when it is a
limit cone of quasicategories. -/
theorem isLimitDiagram_iff_comp_ι_catInfinitySubcategory
    (c : simplicialLeftCone K ⟶ (catInfinitySubcategory P R : SSet.{u + 1})) :
    IsLimitDiagram c ↔ IsLimitDiagram (c ≫ (catInfinitySubcategory P R).ι) := by
  refine ⟨fun h => ?_, isLimitDiagram_of_comp_ι C hProd hPb hP hR c⟩
  obtain ⟨c', hp, h₁, h₂⟩ := exists_isLimitDiagram_catInfinitySubcategory C hProd hPb hP hR
    (K := K) (simplicialLeftConeDiagram.app K ≫ c)
  exact isLimitDiagram_comp_ι_of_isLimitDiagram c c' hp.symm h h₁ h₂

end Limits

end HigherAlgebra.Quasicategory
