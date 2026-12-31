module

public import HigherAlgebra.ModelCategory.RelativeNerveComparison
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
import HigherToposTheory.Chapter1.SmallObjectPreservation
public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence

/-!
# Left Quillen equivalences on marked cofibrant nerves

Higher Algebra (September 2017), Lemma 1.3.4.21, pp. 117–118.
Factor the initial and terminal maps functorially to obtain replacements
π : P ⟶ id and η : id ⟶ Q. On cofibrant objects we use P and Q as the two
intermediate functors in the comparison with the inverse Q ⋙ G ⋙ P.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open MorphismProperty

universe u v w z

namespace HigherAlgebra.ModelCategory
noncomputable section

variable {C D : Type u} [Category.{z} C] [Category.{z} D] [ModelCategory C] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G}

private structure SourceReplacement (C : Type u) [Category.{z} C] [ModelCategory C] where
  P : C ⥤ C
  π : P ⟶ 𝟭 C
  cof : ∀ X, IsCofibrant (P.obj X)
  weak : ∀ X, WeakEquivalence (π.app X)

private structure TargetReplacement (D : Type u) [Category.{z} D] [ModelCategory D] where
  Q : D ⥤ D
  η : 𝟭 D ⟶ Q
  fib : ∀ Y, IsFibrant (Q.obj Y)
  cof : ∀ Y, Cofibration (η.app Y)
  weak : ∀ Y, WeakEquivalence (η.app Y)

private theorem sourceReplacement (h : IsCombinatorialModelCategory.{v} C) :
    Nonempty (SourceReplacement C) := by
  have := h.isLocallyPresentable
  obtain ⟨I, _, _, _, hc, _, ht, _⟩ := h.exists_generators
  have hd := hasFunctorialFactorization_smallObject I
  rw [← hc, ht] at hd
  let d := functorialFactorizationData (cofibrations C) (trivialFibrations C)
  let L : C ⥤ Arrow C :=
    { obj X := Arrow.mk (initial.to X)
      map f := Arrow.homMk (𝟙 _) f (initial.hom_ext _ _) }
  constructor
  refine ⟨L ⋙ d.Z,
    ⟨fun X ↦ d.p.app (L.obj X), fun _ _ f ↦ d.p.naturality (L.map f)⟩, ?_, ?_⟩
  · intro X
    have := (cofibration_iff _).mpr (d.hi (L.obj X))
    have h₀ : IsCofibrant (Arrow.leftFunc.obj (L.obj X)) := by
      change IsCofibrant (⊥_ C)
      rw [isCofibrant_iff, initial.hom_ext (initial.to (⊥_ C)) (𝟙 _)]
      infer_instance
    exact isCofibrant_of_cofibration (d.i.app (L.obj X))
  · exact fun X ↦ ((mem_trivialFibrations_iff _).mp (d.hp (L.obj X))).2

private theorem targetReplacement (h : IsCombinatorialModelCategory.{w} D) :
    Nonempty (TargetReplacement D) := by
  have := h.isLocallyPresentable
  obtain ⟨_, J, _, _, _, hc, _, ht⟩ := h.exists_generators
  have hd := hasFunctorialFactorization_smallObject J
  rw [← hc, ht] at hd
  let d := functorialFactorizationData (trivialCofibrations D) (fibrations D)
  let R : D ⥤ Arrow D :=
    { obj Y := Arrow.mk (terminal.from Y)
      map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _) }
  constructor
  refine ⟨R ⋙ d.Z,
    ⟨fun Y ↦ d.i.app (R.obj Y), fun _ _ f ↦ d.i.naturality (R.map f)⟩, ?_, ?_, ?_⟩
  · intro Y
    have := (fibration_iff _).mpr (d.hp (R.obj Y))
    have h₁ : IsFibrant (Arrow.rightFunc.obj (R.obj Y)) := by
      change IsFibrant (⊤_ D)
      rw [isFibrant_iff, terminal.hom_ext (terminal.from (⊤_ D)) (𝟙 _)]
      infer_instance
    exact isFibrant_of_fibration (d.p.app (R.obj Y))
  · exact fun Y ↦ ((mem_trivialCofibrations_iff _).mp (d.hi (R.obj Y))).1
  · exact fun Y ↦ ((mem_trivialCofibrations_iff _).mp (d.hi (R.obj Y))).2

private theorem SourceReplacement.map_weak (A : SourceReplacement C) {X Y : C}
    (f : X ⟶ Y) (hf : WeakEquivalence f) : WeakEquivalence (A.P.map f) := by
  have := A.weak X
  have := A.weak Y
  refine weakEquivalence_of_postcomp_of_fac (A.π.naturality f) (hfg := ?_)
  exact inferInstanceAs (WeakEquivalence (A.π.app X ≫ f))

private theorem TargetReplacement.map_weak (B : TargetReplacement D) {X Y : D}
    (f : X ⟶ Y) (hf : WeakEquivalence f) : WeakEquivalence (B.Q.map f) := by
  have := B.weak X
  have := B.weak Y
  have h : WeakEquivalence ((𝟭 D).map f ≫ B.η.app Y) :=
    inferInstanceAs (WeakEquivalence (f ≫ B.η.app Y))
  exact weakEquivalence_of_precomp_of_fac (B.η.naturality f).symm

private def restrict (F : C ⥤ D) (h : ∀ X : CofibrantObject C, IsCofibrant (F.obj X.obj)) :
    CofibrantObject C ⥤ CofibrantObject D :=
  (cofibrantObjects D).lift (CofibrantObject.ι ⋙ F) h

/-- The full subcategory of cofibrant objects with the inherited weak equivalences marked. -/
@[expose] public def cofibrantMarkedNerve (C : Type u) [Category.{z} C] [ModelCategory C] :
    MarkedSSet.{max u z} := relativeNerve (CofibrantObject C)

/-- Restriction of the given left Quillen functor, followed by the marked nerve. -/
@[expose] public def cofibrantMarkedNerveMap (q : IsQuillenAdjunction adj) :
    cofibrantMarkedNerve C ⟶ cofibrantMarkedNerve D :=
  relativeNerveMap ((cofibrantObjects D).lift (CofibrantObject.ι ⋙ F)
    (fun X ↦ q.isCofibrant_obj X.obj)) (by
      intro X Y f hf
      have := (weakEquivalence_iff_of_objectProperty C f).mp hf
      exact (weakEquivalence_iff_of_objectProperty D _).mpr (q.map_cofibrant_weakEquivalence f.hom))

private theorem compare (q : IsQuillenAdjunction adj) (eqv : q.WeakEquivalenceCriterion)
    (A : SourceReplacement C) (B : TargetReplacement D) :
    MarkedSSet.absoluteCartesianEquivalences (cofibrantMarkedNerveMap q) := by
  let L := restrict F (fun X ↦ q.isCofibrant_obj X.obj)
  let R := restrict (B.Q ⋙ G ⋙ A.P) (fun Y ↦ A.cof _)
  let P := restrict A.P (fun X ↦ A.cof _)
  have qc (Y : CofibrantObject D) : IsCofibrant (B.Q.obj Y.obj) := by
    have := B.cof Y.obj
    have : IsCofibrant ((𝟭 D).obj Y.obj) := Y.property
    exact isCofibrant_of_cofibration (B.η.app Y.obj)
  let Q := restrict B.Q qc
  let p : P ⟶ 𝟭 _ :=
    { app X := ObjectProperty.homMk (A.π.app X.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ (A.π.naturality f.hom) }
  let η : 𝟭 _ ⟶ Q :=
    { app Y := ObjectProperty.homMk (B.η.app Y.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ (B.η.naturality f.hom) }
  let a : P ⟶ L ⋙ R :=
    { app X := ObjectProperty.homMk (A.P.map
        (adj.homEquiv X.obj _ (B.η.app (F.obj X.obj))))
      naturality X X' f := by
        apply ObjectProperty.hom_ext
        exact (A.P.map_comp _ _).symm.trans
          ((congrArg A.P.map (adj.homEquiv_naturality_left_square _ _ _ _
            (B.η.naturality (F.map f.hom)))).trans (A.P.map_comp _ _)) }
  let b : R ⋙ L ⟶ Q :=
    { app Y := ObjectProperty.homMk
        ((adj.homEquiv _ (B.Q.obj Y.obj)).symm (A.π.app (G.obj (B.Q.obj Y.obj))))
      naturality Y Y' g := by
        apply ObjectProperty.hom_ext
        exact adj.homEquiv_naturality_right_square _ _ _ _
          (A.π.naturality (G.map (B.Q.map g.hom))) }
  have hL ⦃X Y : CofibrantObject C⦄ (f : X ⟶ Y) (hf : WeakEquivalence f) :
      WeakEquivalence (L.map f) := by
    have := (weakEquivalence_iff_of_objectProperty C f).mp hf
    exact (weakEquivalence_iff_of_objectProperty D _).mpr (q.map_cofibrant_weakEquivalence f.hom)
  refine absoluteCartesianEquivalences_relativeNerveMap_of_inverse L R hL ?_ P Q ?_ ?_
    p a b η ?_ ?_ ?_ ?_
  · intro X Y f hf
    have := B.fib X.obj
    have := B.fib Y.obj
    have := B.map_weak f.hom ((weakEquivalence_iff_of_objectProperty D f).mp hf)
    exact (weakEquivalence_iff_of_objectProperty C _).mpr
      (A.map_weak _ (q.map_fibrant_weakEquivalence (B.Q.map f.hom)))
  · intro X Y f hf
    exact (weakEquivalence_iff_of_objectProperty C _).mpr
      (A.map_weak _ ((weakEquivalence_iff_of_objectProperty C f).mp hf))
  · intro X Y f hf
    exact (weakEquivalence_iff_of_objectProperty D _).mpr
      (B.map_weak _ ((weakEquivalence_iff_of_objectProperty D f).mp hf))
  · exact fun X ↦ (weakEquivalence_iff_of_objectProperty C _).mpr (A.weak X.obj)
  · intro X
    have := B.fib (F.obj X.obj)
    refine (weakEquivalence_iff_of_objectProperty C _).mpr (A.map_weak _ ?_)
    apply (eqv X.obj (B.Q.obj (F.obj X.obj))
      (adj.homEquiv X.obj _ (B.η.app (F.obj X.obj)))).mpr
    rw [Equiv.symm_apply_apply]
    exact B.weak _
  · intro Y
    have := A.cof (G.obj (B.Q.obj Y.obj))
    have := B.fib Y.obj
    exact (weakEquivalence_iff_of_objectProperty D _).mpr
      ((eqv _ (B.Q.obj Y.obj) _).mp (A.weak (G.obj (B.Q.obj Y.obj))))
  · exact fun Y ↦ (weakEquivalence_iff_of_objectProperty D _).mpr (B.weak Y.obj)

/-- Higher Algebra, Lemma 1.3.4.21. For a left Quillen equivalence of combinatorial
model categories, the induced morphism on the nerves of the full subcategories of
cofibrant objects, with precisely the weak equivalences marked, is a weak equivalence
in the Cartesian model structure over the point. -/
public theorem absoluteCartesianEquivalences_cofibrantMarkedNerveMap
    (hC : IsCombinatorialModelCategory.{v} C) (hD : IsCombinatorialModelCategory.{w} D)
    (q : IsQuillenAdjunction adj) (eqv : q.WeakEquivalenceCriterion) :
    MarkedSSet.absoluteCartesianEquivalences (cofibrantMarkedNerveMap q) := by
  obtain ⟨A⟩ := sourceReplacement hC
  obtain ⟨B⟩ := targetReplacement hD
  exact compare q eqv A B

end

end HigherAlgebra.ModelCategory
