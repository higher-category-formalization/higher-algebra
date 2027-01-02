module

public import HigherAlgebra.ModelCategory.QuillenCofibrantNerve
public import HigherAlgebra.ModelCategory.StrictDiagramLocalization.UniverseLift
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
-- The functorial replacements are private there.
import all HigherAlgebra.ModelCategory.ReplacementNerves

/-!
# Equivalences between small copies of model categories

Categories in different universes can be compared after passing to small copies in a common
universe. We show that the following functors give Cartesian equivalences between the marked nerves
of the small copies: functors with an inverse up to natural weak equivalences
(`absoluteCartesianEquivalences_smallCopyMap`), the inclusion of the cofibrant objects, and the
restriction of a left Quillen equivalence to the bifibrant objects. The inverses are given by
functorial replacements.
-/

public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory HigherToposTheory.MarkedSSet
open MorphismProperty

universe s t w v₁ v₂ u₁ u₂

namespace HigherAlgebra.ModelCategory

noncomputable section

attribute [local instance] smallCopyWeakEquivalences containsIdentities_smallCopyWeakEquivalences
  isStableUnderComposition_smallCopyWeakEquivalences

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The functor between small copies that is given by a functor. -/
@[expose] def smallCopyMap (F : C ⥤ D) : AsSmall.{s} C ⥤ AsSmall.{t} D :=
  AsSmall.down ⋙ F ⋙ AsSmall.up

/-- A natural transformation between functors gives one between the functors of small copies. -/
private def smallCopyTrans {F G : C ⥤ D} (α : F ⟶ G) :
    smallCopyMap.{s, t} F ⟶ smallCopyMap.{s, t} G where
  app X := AsSmall.up.{v₂, u₂, t}.map (α.app (AsSmall.down.obj X))
  naturality _ _ f := congrArg AsSmall.up.{v₂, u₂, t}.map (α.naturality (AsSmall.down.map f))

variable [CategoryWithWeakEquivalences C] [CategoryWithWeakEquivalences D]

/-- If a functor preserves weak equivalences, then so does the functor of small copies. -/
theorem weakEquivalence_smallCopyMap {F : C ⥤ D}
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (F.map f))
    ⦃X Y : AsSmall.{s} C⦄ (f : X ⟶ Y) (hf : WeakEquivalence f) :
    WeakEquivalence ((smallCopyMap.{s, t} F).map f) :=
  (weakEquivalence_smallCopy_iff _).2 (hF _ ((weakEquivalence_smallCopy_iff _).1 hf))

variable [(weakEquivalences C).ContainsIdentities] [(weakEquivalences D).ContainsIdentities]
  [(weakEquivalences C).IsStableUnderComposition] [(weakEquivalences D).IsStableUnderComposition]

/-- A functor with an inverse up to natural weak equivalences gives an equivalence between the
marked nerves of the small copies. -/
theorem absoluteCartesianEquivalences_smallCopyMap {F : C ⥤ D}
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (F.map f)) (G : D ⥤ C)
    (hG : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (G.map f))
    {P : C ⥤ C} {Q : D ⥤ D}
    (hP : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (P.map f))
    (hQ : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (Q.map f))
    (p : P ⟶ 𝟭 C) (a : P ⟶ F ⋙ G) (b : G ⋙ F ⟶ Q) (q : 𝟭 D ⟶ Q)
    (hp : ∀ X, WeakEquivalence (p.app X)) (ha : ∀ X, WeakEquivalence (a.app X))
    (hb : ∀ Y, WeakEquivalence (b.app Y)) (hq : ∀ Y, WeakEquivalence (q.app Y)) :
    absoluteCartesianEquivalences
      (relativeNerveMap (smallCopyMap.{max u₂ v₂ t, max u₁ v₁ t} F)
        (weakEquivalence_smallCopyMap hF)) :=
  absoluteCartesianEquivalences_relativeNerveMap_of_inverse _
    (smallCopyMap.{max u₁ v₁ t, max u₂ v₂ t} G)
    (weakEquivalence_smallCopyMap hF) (weakEquivalence_smallCopyMap hG)
    (smallCopyMap.{max u₂ v₂ t, max u₂ v₂ t} P) (smallCopyMap.{max u₁ v₁ t, max u₁ v₁ t} Q)
    (weakEquivalence_smallCopyMap hP) (weakEquivalence_smallCopyMap hQ)
    (smallCopyTrans.{max u₂ v₂ t, max u₂ v₂ t} p) (smallCopyTrans.{max u₂ v₂ t, max u₂ v₂ t} a)
    (smallCopyTrans.{max u₁ v₁ t, max u₁ v₁ t} b) (smallCopyTrans.{max u₁ v₁ t, max u₁ v₁ t} q)
    (fun _ ↦ (weakEquivalence_smallCopy_iff _).2 (hp _))
    (fun _ ↦ (weakEquivalence_smallCopy_iff _).2 (ha _))
    (fun _ ↦ (weakEquivalence_smallCopy_iff _).2 (hb _))
    (fun _ ↦ (weakEquivalence_smallCopy_iff _).2 (hq _))

/-- The projection from a small copy gives an equivalence between the marked nerves of the small
copies. -/
theorem absoluteCartesianEquivalences_smallCopyMap_down :
    absoluteCartesianEquivalences
      (relativeNerveMap
        (smallCopyMap.{max u₁ v₁ t, max u₁ v₁ s t} (AsSmall.down : AsSmall.{s} C ⥤ C))
        (weakEquivalence_smallCopyMap fun _ _ f hf ↦ (weakEquivalence_smallCopy_iff f).1 hf)) :=
  absoluteCartesianEquivalences_smallCopyMap.{t}
    (fun _ _ f hf ↦ (weakEquivalence_smallCopy_iff f).1 hf) AsSmall.up
    (fun _ _ _ hf ↦ (weakEquivalence_smallCopy_iff _).2 hf) (P := 𝟭 _) (Q := 𝟭 _)
    (fun _ _ _ hf ↦ hf) (fun _ _ _ hf ↦ hf) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
    (fun X ↦ inferInstanceAs (WeakEquivalence (𝟙 X)))
    (fun X ↦ inferInstanceAs (WeakEquivalence (𝟙 X)))
    (fun X ↦ inferInstanceAs (WeakEquivalence (𝟙 X)))
    (fun X ↦ inferInstanceAs (WeakEquivalence (𝟙 X)))

section Quillen

variable {M : Type u₁} [Category.{v₁} M] [ModelCategory M] {N : Type u₂} [Category.{v₂} N]
  [ModelCategory N]

/-- A combinatorial model category has a functorial cofibrant replacement. -/
private theorem exists_cofibrantReplacement (hM : IsCombinatorialModelCategory.{w} M) :
    ∃ (Q : M ⥤ M) (π : Q ⟶ 𝟭 M), ∀ X, IsCofibrant (Q.obj X) ∧
      Fibration (π.app X) ∧ WeakEquivalence (π.app X) := by
  have := hM.isLocallyPresentable
  obtain ⟨I, _, _, _, hc, -, hi, -⟩ := hM.exists_generators
  have h := hasFunctorialFactorization_smallObject I
  rw [← hc, hi] at h
  exact cofibrantReplacementData M

/-- A combinatorial model category has a functorial fibrant replacement. -/
private theorem exists_fibrantReplacement (hM : IsCombinatorialModelCategory.{w} M) :
    ∃ (R : M ⥤ M) (η : 𝟭 M ⟶ R), ∀ X, IsFibrant (R.obj X) ∧
      Cofibration (η.app X) ∧ WeakEquivalence (η.app X) := by
  have := hM.isLocallyPresentable
  obtain ⟨_, J, _, _, -, ht, -, hj⟩ := hM.exists_generators
  have h := hasFunctorialFactorization_smallObject J
  rw [← ht, hj] at h
  exact fibrantReplacementData M

/-- A functor with a natural weak equivalence to the identity preserves weak equivalences. -/
private theorem weakEquivalence_map_of_counit {Q : M ⥤ M} (π : Q ⟶ 𝟭 M)
    (h : ∀ X, WeakEquivalence (π.app X)) ⦃X Y : M⦄ (f : X ⟶ Y) (hf : WeakEquivalence f) :
    WeakEquivalence (Q.map f) := by
  have := h X
  have := h Y
  exact weakEquivalence_of_postcomp_of_fac (π.naturality f)
    (hfg := inferInstanceAs (WeakEquivalence (π.app X ≫ f)))

/-- A functor with a natural weak equivalence from the identity preserves weak equivalences. -/
private theorem weakEquivalence_map_of_unit {R : M ⥤ M} (η : 𝟭 M ⟶ R)
    (h : ∀ X, WeakEquivalence (η.app X)) ⦃X Y : M⦄ (f : X ⟶ Y) (hf : WeakEquivalence f) :
    WeakEquivalence (R.map f) := by
  have := h X
  have := h Y
  have : WeakEquivalence ((𝟭 M).map f ≫ η.app Y) :=
    inferInstanceAs (WeakEquivalence (f ≫ η.app Y))
  exact weakEquivalence_of_precomp_of_fac (η.naturality f).symm

/-- The inclusion of the cofibrant objects of a combinatorial model category gives an equivalence
between the marked nerves of the small copies. -/
theorem absoluteCartesianEquivalences_smallCopyMap_cofibrantObject
    (hM : IsCombinatorialModelCategory.{w} M)
    (hF : ∀ ⦃X Y : CofibrantObject M⦄ (f : X ⟶ Y), WeakEquivalence f →
      WeakEquivalence (CofibrantObject.ι.map f)) :
    absoluteCartesianEquivalences
      (relativeNerveMap (smallCopyMap.{max u₁ v₁ t, max u₁ v₁ t} (CofibrantObject.ι (C := M)))
        (weakEquivalence_smallCopyMap hF)) := by
  obtain ⟨Q, π, hQ⟩ := exists_cofibrantReplacement hM
  have hQw := weakEquivalence_map_of_counit π fun X ↦ (hQ X).2.2
  have hi {X Y : CofibrantObject M} (f : X ⟶ Y) := weakEquivalence_iff_of_objectProperty M f
  let G := (cofibrantObjects M).lift Q fun X ↦ (hQ X).1
  exact absoluteCartesianEquivalences_smallCopyMap.{t} hF G (fun _ _ f hf ↦ (hi _).2 (hQw f hf))
    (P := CofibrantObject.ι ⋙ G) (Q := 𝟭 M)
    (fun _ _ f hf ↦ (hi _).2 (hQw _ ((hi f).1 hf))) (fun _ _ _ hf ↦ hf)
    { app X := ObjectProperty.homMk (π.app X.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ (π.naturality f.hom) } (𝟙 _) π (𝟙 _)
    (fun X ↦ (hi _).2 (hQ X.obj).2.2)
    (fun X ↦ inferInstanceAs (WeakEquivalence (𝟙 ((CofibrantObject.ι ⋙ G).obj X))))
    (fun X ↦ (hQ X).2.2) (fun X ↦ inferInstanceAs (WeakEquivalence (𝟙 X)))

/-- A left Quillen equivalence of combinatorial model categories, restricted to the bifibrant
objects, gives an equivalence between the marked nerves of the small copies. -/
theorem absoluteCartesianEquivalences_smallCopyMap_bifibrantObject {F : M ⥤ N} {G : N ⥤ M}
    {adj : F ⊣ G} (q : IsQuillenAdjunction adj) (hq : q.WeakEquivalenceCriterion)
    (hM : IsCombinatorialModelCategory.{w} M) (hN : IsCombinatorialModelCategory.{t} N)
    (hF : ∀ ⦃X Y : BifibrantObject M⦄ (f : X ⟶ Y), WeakEquivalence f →
      WeakEquivalence ((BifibrantObject.ι ⋙ F).map f)) :
    absoluteCartesianEquivalences
      (relativeNerveMap (smallCopyMap.{max u₂ v₂ s, max u₁ v₁ s} (BifibrantObject.ι ⋙ F))
        (weakEquivalence_smallCopyMap hF)) := by
  obtain ⟨Q, π, hQ⟩ := exists_cofibrantReplacement hM
  obtain ⟨R, η, hR⟩ := exists_fibrantReplacement hN
  have hQw := weakEquivalence_map_of_counit π fun X ↦ (hQ X).2.2
  have hRw := weakEquivalence_map_of_unit η fun X ↦ (hR X).2.2
  have hi {X Y : BifibrantObject M} (f : X ⟶ Y) := weakEquivalence_iff_of_objectProperty M f
  have hQf (X : M) (hX : IsFibrant X) : bifibrantObjects M (Q.obj X) := by
    have := (hQ X).2.1
    have : IsFibrant ((𝟭 M).obj X) := hX
    exact ⟨(hQ X).1, isFibrant_of_fibration (π.app X)⟩
  have hG (Y : N) : IsFibrant (G.obj (R.obj Y)) := by
    have := (hR Y).1
    exact q.isFibrant_obj _
  let G' : N ⥤ BifibrantObject M := (bifibrantObjects M).lift (R ⋙ G ⋙ Q) fun Y ↦ hQf _ (hG Y)
  let P : BifibrantObject M ⥤ BifibrantObject M :=
    (bifibrantObjects M).lift (BifibrantObject.ι ⋙ Q) fun X ↦ hQf _ X.property.2
  refine absoluteCartesianEquivalences_smallCopyMap.{s} hF G' (fun Y Y' f hf ↦ (hi _).2 ?_)
    (P := P) (Q := R) (fun _ _ f hf ↦ (hi _).2 (hQw _ ((hi f).1 hf))) hRw
    { app X := ObjectProperty.homMk (π.app X.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ (π.naturality f.hom) }
    { app X := ObjectProperty.homMk (Q.map (adj.homEquiv X.obj _ (η.app (F.obj X.obj))))
      naturality X X' f := ObjectProperty.hom_ext _ ((Q.map_comp _ _).symm.trans
        ((congrArg Q.map (adj.homEquiv_naturality_left_square _ _ _ _
          (η.naturality (F.map f.hom)))).trans (Q.map_comp _ _))) }
    { app Y := (adj.homEquiv _ (R.obj Y)).symm (π.app (G.obj (R.obj Y)))
      naturality Y Y' g := adj.homEquiv_naturality_right_square _ _ _ _
        (π.naturality (G.map (R.map g))) } η
    (fun X ↦ (hi _).2 (hQ X.obj).2.2) (fun X ↦ (hi _).2 (hQw _ ?_)) (fun Y ↦ ?_)
    (fun Y ↦ (hR Y).2.2)
  · have := (hR Y).1
    have := (hR Y').1
    have := hRw f hf
    exact hQw _ (q.map_fibrant_weakEquivalence (R.map f))
  · have := (hR (F.obj X.obj)).1
    have : IsCofibrant X.obj := X.property.1
    refine (hq X.obj (R.obj (F.obj X.obj)) _).2 ?_
    change WeakEquivalence ((adj.homEquiv X.obj (R.obj (F.obj X.obj))).symm
      (adj.homEquiv X.obj (R.obj (F.obj X.obj)) (η.app (F.obj X.obj))))
    rw [Equiv.symm_apply_apply]
    exact (hR _).2.2
  · have := (hQ (G.obj (R.obj Y))).1
    have := (hR Y).1
    exact (hq _ (R.obj Y) _).1 (hQ (G.obj (R.obj Y))).2.2

end Quillen

end

end HigherAlgebra.ModelCategory
